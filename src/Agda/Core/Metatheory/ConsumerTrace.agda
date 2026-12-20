{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.ErasureCorrectness
  using (EvalC; EvalC-det; EvCAppBeta; EvCLam; EvCCaseBranch; EvCDefSome; EvCDataCon; EvCLZero; EvCLSuc)
import Agda.Core.Metatheory.BranchingRankAudit as T
open import Agda.Core.Metatheory.TreeFieldAudit
open import Agda.Core.Metatheory.FieldExecution using (module Model)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-cons-weaken)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id)

module Agda.Core.Metatheory.ConsumerTrace where

private
  instance
    @0 ig : Globals
    ig = T.audit-globals
    @0 sig : Signature
    sig = T.sig

open T using (numeral; leaf-tree; step-tree; limit; run; Exact)

-- Instrument the consumer independently of ranks and graph edges.
-- Indices count recursive transitions and output successors, in order.
data Trace (m : Nat) : Term mempty → Nat → Nat → Set where
  stop : ∀ {t} → EvalC t leaf-tree → Trace m t zero zero
  down : ∀ {t u k a} → EvalC t (step-tree u) → Trace m u k a →
    Trace m t (suc k) (suc a)
  branch : ∀ {t f k a} → EvalC t (limit f) → Trace m (TApp f (numeral m)) k a →
    Trace m t (suc k) a

@0 from-value : ∀ m {t v k} → EvalC t v → Value v (Just k) → Trace m t k k
from-value m p leaf = stop p
from-value m p (step q w) = down p (from-value m q w)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings T.sig T.Tree T.leaf-tree
    T.step-tree T.limit T.stepC T.lim T.leafC T.run T.runTree T.numeral

  @0 observe : ∀ {h f} → R.Field Nothing f (Input h) → ∀ m →
    Trace m (limit f) (suc (h m)) (h m)
  observe cert m with R.Field.produces cert (pick m)
  ... | v , q , w = branch EvCDataCon (from-value m q w)

  @0 unique : ∀ {m t k a j b} → Trace m t k a → Trace m t j b → (k ≡ j) × (a ≡ b)
  unique (stop p) (stop q) = refl , refl
  unique (stop p) (down q _) with EvalC-det p q
  ... | ()
  unique (stop p) (branch q _) with EvalC-det p q
  ... | ()
  unique (down p _) (stop q) with EvalC-det p q
  ... | ()
  unique (down p r) (down q s) with EvalC-det p q
  ... | refl = let (i , j) = unique r s in cong suc i , cong suc j
  unique (down p _) (branch q _) with EvalC-det p q
  ... | ()
  unique (branch p _) (stop q) with EvalC-det p q
  ... | ()
  unique (branch p _) (down q _) with EvalC-det p q
  ... | ()
  unique (branch p r) (branch q s) with EvalC-det p q
  ... | refl = let (i , j) = unique r s in cong suc i , j

  @0 cancel : ∀ m (t : Term mempty) → substTerm (SNil ▹ "x" ↦ numeral m)
    (weakenTerm (subBindDrop subRefl) t) ≡ t
  cancel m t = trans (substTerm-cons-weaken SNil (numeral m) t) (substTerm-SNil-id t)

  @0 lift-branch : ∀ {t f m a} → EvalC t (limit f) →
    Exact (run (TApp f (numeral m)) m) a → Exact (run t m) a
  lift-branch {f = f} {m} p (T.done e) = T.done
    (EvCAppBeta (EvCAppBeta (EvCDefSome refl EvCLam) (EvCCaseBranch p refl EvCLam))
      (transport (λ t → EvalC (run (TApp t (numeral m)) m) TLZero) (sym (cancel m f)) e))
  lift-branch {f = f} {m} p (T.tick {u = u} e q) = T.tick
    (EvCAppBeta (EvCAppBeta (EvCDefSome refl EvCLam) (EvCCaseBranch p refl EvCLam))
      (transport (λ t → EvalC (run (TApp t (numeral m)) m) (TLSuc u)) (sym (cancel m f)) e)) q

  @0 sound : ∀ {t m k a} → Trace m t k a → Exact (run t m) a
  sound (stop e) = T.done (EvCAppBeta (EvCAppBeta (EvCDefSome refl EvCLam)
    (EvCCaseBranch e refl EvCLam)) EvCLZero)
  sound {m = m} (down {u = u} e p) =
    T.tick (EvCAppBeta (EvCAppBeta (EvCDefSome refl EvCLam)
      (EvCCaseBranch e refl EvCLam)) EvCLSuc)
      (transport (λ t → Exact (run t m) _) (sym (cancel m u)) (sound p))
  sound (branch e p) = lift-branch e (sound p)

  -- Read each edge from the trace. Determinism identifies the exposed
  -- constructor with the one in the rank witness at that exact term.
  @0 reveal : ∀ {t u i} → R.Rank t [] i → EvalC t u → Value u i
  reveal {i = i} (_ , q , w) p = transport (λ v → Value v i) (EvalC-det q p) w

  @0 finite-path : ∀ h {m t k a i} → R.Rank t [] (Just i) → Trace m t k a →
    Model.K.Steps h k (Just i , m) (Just zero , m) × (a ≡ i)
  finite-path h r (stop p) with reveal r p
  ... | leaf = Model.K.idle , refl
  finite-path h {m} r (down p tr) with reveal r p
  ... | step {n = n} q w =
    let (ps , ans) = finite-path h (_ , q , w) tr
    in Model.K.next (Model.peel n m) ps , cong suc ans
  finite-path h r (branch p tr) with reveal r p
  ... | ()

  @0 path : ∀ {h f m k a} → R.Field Nothing f (Input h) →
    Trace m (limit f) k a →
    Model.K.Steps h k (Nothing , m) (Just zero , m) × (a ≡ h m)
  path cert (stop ())
  path cert (down () _)
  path {h} {m = m} cert (branch EvCDataCon tr) =
    let (ps , ans) = finite-path h (R.Field.produces cert (pick m)) tr
    in Model.K.next (Model.select-child m) ps , ans
