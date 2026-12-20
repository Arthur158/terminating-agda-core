{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Raw
open import Agda.Core.Rules.Termination
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SpineReplay using (apps)
open import Agda.Core.Metatheory.ErasureCorrectness
  using (EvalC; EvalC-det; EvCAppBeta; EvCLam; EvCDefSome; EvCCaseBranch; EvCDataCon)
import Agda.Core.Metatheory.BranchingRankAudit as T
import Agda.Core.Metatheory.FieldObservations as F

module Agda.Core.Metatheory.TreeFieldAudit where

private
  instance
    @0 ig : Globals
    ig = T.audit-globals
    @0 sig : Signature
    sig = T.sig

open T using (grow; child; numeral; leaf-tree; step-tree; limit)

-- Only constructor values have ranks. Step observations recursively
-- evaluate the suspended subtree. Limit outcomes are distinguished.
data Value : Term mempty → Maybe Nat → Set where
  leaf : Value leaf-tree (Just zero)
  step : ∀ {t v n} → EvalC t v → Value v (Just n) → Value (step-tree t) (Just (suc n))
  top : ∀ f → Value (limit f) Nothing

module R = F (T.B.domain T.branch-wf) Value

data Input (height : Nat → Nat) : List (Term mempty) → Maybe Nat → Set where
  pick : ∀ n → Input height (numeral n ∷ []) (Just (height n))

@0 finite : ∀ n → R.Rank (child n) [] (Just n)
finite zero = _ , T.grow-zero , leaf
finite (suc n) = let (v , e , a) = finite n in _ , T.grow-next n , step e a

data Short : Term mempty → Set where
  zero-tree : Short leaf-tree
  successor : ∀ t → Short (step-tree t)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings T.sig T.numeral T.grow
    T.one T.sizes T.locals T.instantiateBranch
    T.fvar T.sel lookupSizeEnv extScope extendSizeEnvR T.N T.Tree
    T.leaf-tree T.step-tree T.limit T.stepC T.lim T.leafC T.z T.s

  @0 functional : ∀ v i j → Value v i → Value v j → i ≡ j
  functional _ _ _ leaf leaf = refl
  functional _ _ _ (top _) (top _) = refl
  functional _ _ _ (step p a) (step q b) with EvalC-det p q
  ... | refl with functional _ _ _ a b
  ...   | refl = refl

  @0 output : ∀ {u v} → EvalC (TApp grow u) v → Short v
  output (EvCAppBeta (EvCDefSome refl EvCLam)
    (EvCCaseBranch {c = ⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)} _ refl EvCDataCon)) = zero-tree
  output (EvCAppBeta (EvCDefSome refl EvCLam)
    (EvCCaseBranch {c = ⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)} _ refl EvCDataCon)) = successor _

  @0 not-lambda : ∀ {@0 x} {b} → Short (TLam x b) → ⊥
  not-lambda ()

  @0 extra : ∀ {t u v} → (∀ {@0 x} {b} → EvalC t (TLam x b) → ⊥) →
    ∀ xs → EvalC (apps (TApp t u) xs) v → ⊥
  extra no [] (EvCAppBeta e _) = no e
  extra {t} {u} no (a ∷ xs) = extra {TApp t u} {a} (λ where (EvCAppBeta e _) → no e) xs

  @0 lower : ∀ v b → Short v → Value v b → T.B.Below b Nothing
  lower _ _ zero-tree leaf = T.B.edge (T.choose _)
  lower _ _ (successor _) (step _ _) = T.B.edge (T.choose _)

  @0 below : R.smaller Nothing grow
  below [] _ (_ , EvCDefSome refl EvCLam , ())
  below (u ∷ []) b (v , e , a) = lower v b (output e) a
  below (u ∷ v ∷ xs) b (_ , e , _) with extra {TApp grow u} {v}
    (λ p → not-lambda (output p)) xs e
  ... | ()

  @0 original : R.Field Nothing grow (Input id)
  original = R.field-ok below λ where (pick n) → finite n

  @0 environment : ∀ {f height} → R.Field Nothing f (Input height) → ∀ n →
    R.O.Env (T.vector Nothing) T.sizes (T.instantiateBranch (limit f) f n)
  environment {f} h n =
    R.O.extend (P.branch (TVar (⟨ "x" ⟩ inHere))
      (sing (Erased "f" ∷ [])) (TSCons f TSNil)
      (R.O.extend R.O.empty (R.O.input Zero T.one λ where
        _ (_ , EvCDataCon , top _) → refl)) tt
      (_ , EvCDataCon , top f) (R.Field.below h , tt))
      (R.O.untracked T.one)
    where
    module P = R.O.InScope T.one (SEExtend {x = "x"} (unitRow Zero T.one) SEEmpty) []
      (SNil ▹ "x" ↦ limit f) (T.vector Nothing)

  -- The matrix is derived by the actual open-argument traversal.
  @0 measured : ∀ {f height} → R.Field Nothing f (Input height) → ∀ n →
    T.M.SatMat (T.matrix OLe) (T.vector (Just (height n))) (T.vector Nothing)
  measured {f} {height} h n = S.matrix-sound {w = T.vector (Just (height n))} OLe {n = T.one}
    {args = TApp (TVar T.fvar) (TVar T.sel) ∷ TVar T.sel ∷ []}
    (environment h n) (Left refl)
    (S.arg (tt , R.push {f = f} {u = numeral n}) (R.Field.produces h (pick n)) S.done)
    where
    module S = R.O.InScope T.one T.sizes [] (T.instantiateBranch (limit f) f n) (T.vector Nothing)
