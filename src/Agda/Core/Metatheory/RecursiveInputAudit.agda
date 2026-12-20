{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvalC-det; EvCCaseBranch; EvCAnn; EvCDataCon)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract; ok)
open import Agda.Core.Metatheory.OpenResultAudit using
  (audit-raw; sig; checked; last-name; invoke; N; L; nil; more; module C; total)
open import Agda.Core.Metatheory.RecursivePreservationAudit using
  (num; list; empty; pair; z; Items; stop; cell; indexed-last; none; indices; module D; module X)
open import Agda.Core.Metatheory.ConversionConfluence using (subId-nil)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id; substType-SNil-id; ctxSubst-empty; ctxSubst-cons-let)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (weaken-instConIndTel; weaken-dataConstructorType)
open import Agda.Core.Metatheory.SpineReplay using (backward)
import Agda.Core.Metatheory.CheckedReduction as SR
import Agda.Core.Metatheory.RecursivePreservationAudit as A
import Agda.Core.Metatheory.TypedTreeReplay as T
import Agda.Core.Metatheory.ProductionCorrectness as PC
import Agda.Core.Metatheory.TypedSubstitution as TS

module Agda.Core.Metatheory.RecursiveInputAudit where

private
  instance
    @0 ig : Globals
    ig = buildGlobals audit-raw
  open module @0 G = Globals ig
  @0 ε : Scope Name
  ε = mempty


opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    last-name N L nil more invoke extScope subExtScope G.AllNameCon num list empty pair TS.run

  -- A tree's height includes the heads. Recover the actual spine length
  -- independently, since only the tail is passed to the recursive call.
  @0 recover : ∀ {xs h} (v : D.Tree (Just L) xs h) → T.Valid v list →
    Σ[ k ∈ Nat ] Items xs k
  recover (D.node {c = ⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)} ev D.nil) (p , _) =
    zero , stop p ev
  recover (D.node {c = ⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)} ev
    (D.cons m (D.cons ms D.nil)))
    (p , _ , TSNil , TyCons _ (TyCons _ TyNil) , head , tail , _) =
    let k , rest = recover ms tail
    in suc k , cell p ev (T.kept m (TyData {d = N} TyNil TyNil) head) rest

  @0 join : ∀ {n xs h j} (a : D.Tree (Just N) n h) (b : D.Tree (Just L) xs j) →
    T.Valid a num → T.Valid b list → X.Indexed (invoke n xs) num none indices
  join {h = h} {j} a b p q =
    indexed-last (T.kept a (TyData {d = N} TyNil TyNil) p) (snd (recover b q))
      (h , a) (j , b)

@0 direct : ∀ {n xs h j} (a : D.Tree (Just N) n h) (b : D.Tree (Just L) xs j) →
  T.Plain a → T.Plain b → CtxEmpty ⊢ n ∶ num → CtxEmpty ⊢ xs ∶ list →
  X.Indexed (invoke n xs) num none indices
direct a b ha hb p q = join a b (T.derive a ha p) (T.derive b hb q)

module @0 P = PC.WithRawSig audit-raw using (wfFullSig-defs; lookupWfDefTab)

@0 find-tree : (k : Fuel) (d : NameData) (t : Term ε) → TCM (D.Value (Just d) t)
find-tree k d t = case C.closed total k (Just d) t of λ where
  Nothing → tcError "Expected a finite constructor tree"
  (Just v) → return v

-- Check both roots and replay the supplied traces once, independently
-- of the consumer that will use their typed field evidence.
@0 with-inputs : ∀ {B : Set} → Fuel → (n xs : Term ε) →
  (∀ {h j} (a : D.Tree (Just N) n h) (b : D.Tree (Just L) xs j) →
    T.Valid a num → T.Valid b list → B) → TCM B
with-inputs k n xs finish = do
  _ , a ← find-tree k N n
  _ , b ← find-tree k L xs
  p ← checkType CtxEmpty n num
  q ← checkType CtxEmpty xs list
  u ← T.Replay.tree (P.wfFullSig-defs checked) a p
  v ← T.Replay.tree (P.wfFullSig-defs checked) b q
  return (finish a b u v)

@0 check : Fuel → (n xs : Term ε) → TCM (X.Indexed (invoke n xs) num none indices)
check k n xs = with-inputs k n xs join

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    last-name N L nil more invoke extScope subExtScope G.AllNameCon num list empty pair z TS.run
    C.closed C.closed-fields C.closed-args P.wfFullSig-defs P.lookupWfDefTab checked
    substTerm-SNil-id substType-SNil-id ctxSubst-empty ctxSubst-cons-let subId-nil
    weaken-instConIndTel weaken-dataConstructorType

  @0 one : Term ε
  one = TDataCon {d = N} (⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) (TSCons z TSNil)

  @0 literal : Term ε
  literal = TAnn (pair z (pair one empty)) list

  @0 computed : Term ε
  computed = pair (TLet "y" (TAnn one num) (TVar (⟨ "y" ⟩ inHere))) empty

  @0 checked-literal : X.Indexed (invoke z literal) num none indices
  checked-literal = extract (runTCM (check (fuel 12) z literal) (MkTCEnv (sing sig) (fuel 32))) tt

  @0 checked-computation : X.Indexed (invoke z computed) num none indices
  checked-computation = extract (runTCM (check (fuel 12) z computed) (MkTCEnv (sing sig) (fuel 32))) tt

  @0 malformed : Term ε
  malformed = pair (TAnn z list) empty

  @0 finite-malformed : D.Value (Just L) malformed
  finite-malformed = extract (runTCM (find-tree (fuel 12) L malformed)
    (MkTCEnv (sing sig) (fuel 32))) tt

  @0 rejected : ok (runTCM (check (fuel 12) z malformed) (MkTCEnv (sing sig) (fuel 32))) → ⊥
  rejected ()

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    last-name N L nil more invoke extScope subExtScope G.AllNameCon num list empty pair z TS.run

  -- No search depth is needed for the entire literal fragment.
  @0 numeral : Nat → Term ε
  numeral zero = z
  numeral (suc n) = TDataCon {d = N} (⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩))
    (TSCons (numeral n) TSNil)

  @0 encode : List Nat → Term ε
  encode [] = empty
  encode (n ∷ ns) = TAnn (pair (numeral n) (encode ns)) list

  @0 Ready : NameData → Term ε → Type ε → Set
  Ready d t A = Σ[ v ∈ D.Value (Just d) t ] (T.Plain (snd v) × (CtxEmpty ⊢ t ∶ A))

  @0 number : ∀ n → Ready N (numeral n) num
  number zero = (0 , D.node EvCDataCon D.nil) , (tt , tt) , TyDataCon {pars = TSNil} TyNil
  number (suc n) =
    let (h , v) , plain , p = number n
    in (suc h , D.node EvCDataCon (D.cons v D.nil)) , (tt , plain , tt) ,
       TyDataCon {pars = TSNil} (TyCons p TyNil)

  @0 elements : ∀ ns → Ready L (encode ns) list
  elements [] = (0 , D.node EvCDataCon D.nil) , (tt , tt) , TyDataCon {pars = TSNil} TyNil
  elements (n ∷ ns) =
    let (_ , v) , h , p = number n
        (_ , vs) , hs , ps = elements ns
    in
      (_ , D.node (EvCAnn EvCDataCon) (D.cons v (D.cons vs D.nil))) , (tt , h , hs , tt) ,
      TyAnn TyLZero (TyData {d = L} TyNil TyNil)
        (TyDataCon {pars = TSNil} (TyCons p (TyCons ps TyNil)))

  @0 all-literals : ∀ n ns → X.Indexed (invoke (numeral n) (encode ns)) num none indices
  all-literals n ns =
    let (_ , v) , h , p = number n
        (_ , vs) , hs , ps = elements ns
    in direct v vs h hs p ps

-- Independent reference function on Agda naturals.
reference : Nat → List Nat → Nat
reference n [] = n
reference _ (m ∷ ms) = reference m ms

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    last-name N L nil more invoke extScope subExtScope G.AllNameCon num list empty pair z TS.run
    A.body A.arms A.base A.again A.scr A.close A.motive numeral encode

  @0 numeral-eval : ∀ n → EvalC (numeral n) (numeral n)
  numeral-eval zero = EvCDataCon
  numeral-eval (suc n) = EvCDataCon

  @0 computes : ∀ n ns →
    EvalC (invoke (numeral n) (encode ns)) (numeral (reference n ns))
  computes n [] = backward (A.unfolds (numeral n) empty)
    (EvCCaseBranch EvCDataCon refl
      (transport (λ t → EvalC t (numeral n)) (sym (substTerm-SNil-id (numeral n))) (numeral-eval n)))
  computes n (m ∷ ms) = backward (A.unfolds (numeral n) (encode (m ∷ ms)))
    (EvCCaseBranch (EvCAnn EvCDataCon) refl (computes m ms))

  @0 agrees : ∀ n ns (p : SR.Preserved (invoke (numeral n) (encode ns)) num) →
    SR.Preserved.valueC p ≡ numeral (reference n ns)
  agrees n ns p = EvalC-det (SR.Preserved.runs p) (computes n ns)

  @0 certificate : ∀ {t} → X.Indexed t num none indices → SR.Preserved t num
  certificate (X.Indexed.verified kept _ _ _ _) = kept

  @0 certified-result : ∀ n ns →
    SR.Preserved.valueC (certificate (all-literals n ns)) ≡ numeral (reference n ns)
  certified-result n ns = agrees n ns (certificate (all-literals n ns))
