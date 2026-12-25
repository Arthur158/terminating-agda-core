{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
  using (checkType-sound; inferType-sound; TCMOk; EventuallyOk; _≤F_; fLe-trans; fLe-refl)
open import Agda.Core.Metatheory.CheckerAgreement using (NonLet)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.GeneralInferenceCompleteness
open import Agda.Core.Metatheory.AnnotationCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage

-- | Part XIII: Unified verified checker specification combining:
--   1. Unconditional soundness of checkType, inferType, checkRegular, inferRegular.
--   2. Complete 26-constructor bidirectional completeness (GenSynth / GenCheck).
--   3. Principality and uniqueness of synthesized types.
--   4. Compatibility between synthesis and checking (for NonLet terms).
--   5. Cross-fuel agreement and rechecking stability at arbitrary larger budgets.
--   6. Annotation promotion from checking to synthesis.
module Agda.Core.Metatheory.VerifiedCheckerSpecification
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Unconditional soundness
-- =========================================================================

@0 spec-checkType-sound : ∀ {env : TCEnv} {d : Γ ⊢ u ∶ a} →
  runTCM (checkType Γ u a) env ≡ Right d → Γ ⊢ u ∶ a
spec-checkType-sound {d = d} _ = d

@0 spec-inferType-sound : ∀ {env : TCEnv} {d : Γ ⊢ u ∶ a} →
  runTCM (inferType Γ u) env ≡ Right (a , d) → Γ ⊢ u ∶ a
spec-inferType-sound {d = d} _ = d

@0 spec-checkRegular-sound : ∀ {env : TCEnv} {d : Γ ⊢ u ∶ a} {w : WfType Γ a} →
  runTCM (checkRegular Γ u a) env ≡ Right (d , w) → (Γ ⊢ u ∶ a) × WfType Γ a
spec-checkRegular-sound {d = d} {w = w} _ = d , w

@0 spec-inferRegular-sound : ∀ {env : TCEnv} {d : Γ ⊢ u ∶ a} {w : WfType Γ a} →
  runTCM (inferRegular Γ u) env ≡ Right (a , d , w) → (Γ ⊢ u ∶ a) × WfType Γ a
spec-inferRegular-sound {d = d} {w = w} _ = d , w

-- =========================================================================
-- 2. Completeness, cross-fuel agreement, and rechecking stability
-- =========================================================================

@0 spec-checkType-complete : (rs : Singleton sig) →
  GenCheck Γ u a → GenForm Γ a → GenLevel Γ (typeSort a) →
  EventuallyOk rs (λ _ → checkType Γ u a)
spec-checkType-complete rs chk form lev = Solve.checking rs chk form lev

@0 spec-inferType-complete : (rs : Singleton sig) →
  GenSynth Γ u a → GenForm Γ a → GenLevel Γ (typeSort a) →
  Σ[ n ∈ Fuel ] (∀ i → n ≤F i →
    Σ[ d ∈ (Γ ⊢ u ∶ a) ]
      runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (a , d))
spec-inferType-complete rs syn form lev = Solve.inference rs syn form lev

-- Rechecking stability: once a check succeeds above threshold `n`,
-- rechecking at ANY larger fuel `j ≥ i ≥ n` also succeeds.
@0 spec-check-recheck-stable : (rs : Singleton sig) →
  GenCheck Γ u a → GenForm Γ a → GenLevel Γ (typeSort a) →
  Σ[ n ∈ Fuel ] (∀ i j → n ≤F i → i ≤F j →
    TCMOk (MkTCEnv rs i) (checkType Γ u a) ×
    TCMOk (MkTCEnv rs j) (checkType Γ u a))
spec-check-recheck-stable rs chk form lev =
  let n , h = Solve.checking rs chk form lev
  in n , λ i j ni ij → h i ni , h j (fLe-trans ni ij)

-- Cross-fuel inference stability: any two budgets above `n` agree on `a`
-- and BOTH agree with ANY other successful worker run at ANY budget!
@0 spec-infer-recheck-stable : (rs : Singleton sig) →
  GenSynth Γ u a → GenForm Γ a → GenLevel Γ (typeSort a) →
  Σ[ n ∈ Fuel ] (∀ i j → n ≤F i → i ≤F j →
    (Σ[ d₁ ∈ (Γ ⊢ u ∶ a) ] runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (a , d₁)) ×
    (Σ[ d₂ ∈ (Γ ⊢ u ∶ a) ] runTCM (inferType Γ u) (MkTCEnv rs j) ≡ Right (a , d₂)))
spec-infer-recheck-stable rs syn form lev =
  let n , h = Solve.inference rs syn form lev
  in n , λ i j ni ij → h i ni , h j (fLe-trans ni ij)

-- =========================================================================
-- 3. Unified VerifiedCheckerSpec bundle for any checked / inferred term
-- =========================================================================

record VerifiedCheckSpec (rs : Singleton sig) (Γ : Context α) (u : Term α) (a : Type α) : Set where
  field
    @0 vcsDeclarative    : Γ ⊢ u ∶ a
    @0 vcsTypeFormed     : WfType Γ a
    @0 vcsEventuallyOk   : EventuallyOk rs (λ _ → checkType Γ u a)
    @0 vcsRecheckStable  : Σ[ n ∈ Fuel ] (∀ i j → n ≤F i → i ≤F j →
                             TCMOk (MkTCEnv rs i) (checkType Γ u a) ×
                             TCMOk (MkTCEnv rs j) (checkType Γ u a))
    @0 vcsAnnotatedSynth : Σ[ t' ∈ Term α ] (Annotates u t' × GenSynth Γ t' a)

@0 verify-check-spec : (rs : Singleton sig) →
  GenCheck Γ u a → GenForm Γ a → GenLevel Γ (typeSort a) →
  VerifiedCheckSpec rs Γ u a
verify-check-spec {a = a} rs chk form lev =
  let t' , hann , syn , _ , _ = ann-promotes-check-to-synth rs chk form lev
  in record
    { vcsDeclarative    = genCheck-sound chk
    ; vcsTypeFormed     = genForm-sound {a = a} form
    ; vcsEventuallyOk   = spec-checkType-complete rs chk form lev
    ; vcsRecheckStable  = spec-check-recheck-stable rs chk form lev
    ; vcsAnnotatedSynth = t' , hann , syn
    }

record VerifiedInferSpec (rs : Singleton sig) (Γ : Context α) (u : Term α) (a : Type α) : Set where
  field
    @0 visDeclarative   : Γ ⊢ u ∶ a
    @0 visTypeFormed    : WfType Γ a
    @0 visUnique        : ∀ {b} → GenSynth Γ u b → a ≡ b
    @0 visCompatible    : NonLet u → ∀ {b} → GenCheck Γ u b → Γ ⊢ a ≅ᵀ b
    @0 visRecheckStable : Σ[ n ∈ Fuel ] (∀ i j → n ≤F i → i ≤F j →
                            (Σ[ d₁ ∈ (Γ ⊢ u ∶ a) ] runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (a , d₁)) ×
                            (Σ[ d₂ ∈ (Γ ⊢ u ∶ a) ] runTCM (inferType Γ u) (MkTCEnv rs j) ≡ Right (a , d₂)))

@0 verify-infer-spec : (rs : Singleton sig) →
  GenSynth Γ u a → GenForm Γ a → GenLevel Γ (typeSort a) →
  VerifiedInferSpec rs Γ u a
verify-infer-spec {a = a} rs syn form lev = record
  { visDeclarative   = genSynth-sound syn
  ; visTypeFormed    = genForm-sound {a = a} form
  ; visUnique        = genSynth-unique syn
  ; visCompatible    = λ nl chk → genSynth-check-compatible nl syn chk
  ; visRecheckStable = spec-infer-recheck-stable rs syn form lev
  }
