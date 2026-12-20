{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter using (synEqType)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Valid; empty; extend)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)
open import Agda.Core.Metatheory.IntrinsicUniverses using (sort-formed; level-kind)
open import Agda.Core.Metatheory.OpenLevelChecker
import Agda.Core.Metatheory.SymbolicLevels as S
import Agda.Core.Metatheory.OpenLevels as O

module Agda.Core.Metatheory.OpenUniverseAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

opaque
  unfolding ScopeThings subToSubst
  @0 Γ : Context (mempty ▸ "x" ▸ "y")
  Γ = CtxExtend (CtxExtend CtxEmpty "x" levelType) "y" levelType

  @0 valid : Valid Γ
  valid = extend (extend empty TyLevel
    (attach TyLevel (sort-formed {s = levelSort} level-kind) 0 tt)) TyLevel
    (attach TyLevel (sort-formed {s = levelSort} level-kind) 0 tt)

  @0 x y lhs rhs wrong : Term (mempty ▸ "x" ▸ "y")
  x = TVar (⟨ "x" ⟩ (inThere inHere))
  y = TVar (⟨ "y" ⟩ inHere)
  lhs = TLSuc (TLMax x y)
  rhs = TLMax (TLSuc x) (TLSuc y)
  wrong = TLMax (TLSuc x) y

  @0 a : Typed Γ x
  a = free refl refl
  @0 b : Typed Γ y
  b = free refl refl

  @0 expected : Type (mempty ▸ "x" ▸ "y")
  expected = sortType (STyp (TLSuc rhs))

  @0 distinct : synEqType (sortType (STyp (TLSuc lhs))) expected ≡ Nothing
  distinct = refl

  @0 accepted : (rs : Singleton sig) → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl →
    Σ[ d ∈ (Γ ⊢ TSort (STyp lhs) ∶ expected) ]
      (runTCM (checkType Γ (TSort (STyp lhs)) expected) (MkTCEnv rs fl) ≡ Right d) × Certified d)
  accepted rs = check-set rs valid (s (mx a b)) (mx (s a) (s b)) (λ _ → refl)

  @0 inferred : (rs : Singleton sig) → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl →
    Σ[ d ∈ (Γ ⊢ lhs ∶ levelType) ]
      (runTCM (inferType Γ lhs) (MkTCEnv rs fl) ≡ Right (levelType , d)) × Certified d)
  inferred rs = infer-level rs valid (s (mx a b))

  -- At x = y = 0 the expressions agree. At x = 0 and y = 1 they differ.
  @0 rejected : ∀ env → TCMOk env
    (checkType Γ (TSort (STyp lhs)) (sortType (STyp (TLSuc wrong)))) → ⊥
  rejected env ok = case S.set-sound (O.symbolic (expr (s (mx a b))))
    (O.symbolic (expr (mx (s a) b))) env ok (λ where Zero → 1 ; (Suc _) → 0) of λ ()
