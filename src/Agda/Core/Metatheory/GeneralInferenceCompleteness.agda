{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (synEqType)
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary; NonLet; conversion)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.InferencePrincipality as P
import Agda.Core.Metatheory.CrossFuelAgreement as X
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness

-- | Part VII: General inference completeness, synthesis uniqueness,
-- principality, cross-fuel agreement, and checking-inference coherence
-- for the full 26-constructor GenSynth / GenCheck system.
module Agda.Core.Metatheory.GeneralInferenceCompleteness
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α
  @0 rs : Singleton sig

-- =========================================================================
-- 1. Principality and uniqueness of synthesized types
-- =========================================================================

@0 genSynth-principal : GenSynth Γ u a → Σ[ d ∈ (Γ ⊢ u ∶ a) ] P.Principal d
genSynth-principal {Γ = Γ} {u} p =
  let n , h = Solve.syn (sing sig) p
      d , e = h n n (fLe-refl n) (fLe-refl n)
  in d , P.worker n (MkTCEnv (sing sig) n) Γ u e

@0 genSynth-unique : GenSynth Γ u a → GenSynth Γ u b → a ≡ b
genSynth-unique p q =
  let d , hp = genSynth-principal p
      e , hq = genSynth-principal q
  in P.compare-results d e hp hq

-- Any successful worker inference run at ANY fuel budget must agree
-- syntactically on the inferred type with GenSynth.
@0 genSynth-agrees-with-any-run :
  GenSynth Γ u a →
  ∀ (fl : Fuel) (env : TCEnv) (b : Type α) (e : Γ ⊢ u ∶ b) →
  runTCM (inferTypeF {{fl = fl}} Γ u) env ≡ Right (b , e) →
  a ≡ b
genSynth-agrees-with-any-run {Γ = Γ} {u} p fl env b e eq =
  let d , hp = genSynth-principal p
      hq = P.worker fl env Γ u eq
  in P.compare-results d e hp hq

-- =========================================================================
-- 2. Compatibility between synthesis and checking
-- =========================================================================

@0 genSynth-check-compatible : NonLet u → GenSynth Γ u a → GenCheck Γ u b → Γ ⊢ a ≅ᵀ b
genSynth-check-compatible {u = u} {Γ = Γ} nl p q =
  let rs = sing sig
      n , hp = Solve.syn rs p
      m , hq = Solve.chk rs q
      d , i = hp n n (fLe-refl n) (fLe-refl n)
      e , j = hq m m (fLe-refl m) (fLe-refl m)
      _ , _ , tr = X.across n m (MkTCEnv rs n) (MkTCEnv rs m) Γ u i j
  in conversion nl tr

-- =========================================================================
-- 3. Checking-inference coherence & simultaneous runs
-- =========================================================================

@0 genSynth-to-check : Ordinary u → GenSynth Γ u a → Fragment Γ a b → GenCheck Γ u b
genSynth-to-check = GenCheck.via

@0 genSynth-check-self : Ordinary u → GenSynth Γ u a →
  synEqType a a ≡ Just (Erased refl) → GenCheck Γ u a
genSynth-check-self ord syn eq = GenCheck.via ord syn (Fragment.same eq)

-- Simultaneous public inference and checking runs at independent budgets.
@0 GenRunsBoth : Singleton sig → Context α → Term α → Type α → Set
GenRunsBoth rs Γ u a =
  Σ[ n ∈ Fuel ] (∀ i j → n ≤F i → n ≤F j →
    (Σ[ d ∈ (Γ ⊢ u ∶ a) ]
      runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (a , d)) ×
    TCMOk (MkTCEnv rs j) (checkType Γ u a))

@0 gen-runs-both : (rs : Singleton sig) →
  GenSynth Γ u a → GenCheck Γ u a →
  GenForm Γ a → GenCheck Γ (annotationLevel (typeSort a)) levelType →
  GenRunsBoth rs Γ u a
gen-runs-both rs p q w lev =
  let n , hp = Solve.inference rs p w lev
      m , hq = Solve.checking rs q w lev
  in maxFuel n m , λ i j l r →
    hp i (fLe-trans (fLe-maxL n m) l) ,
    hq j (fLe-trans (fLe-maxR n m) r)

-- Cross-fuel agreement for public inferType: any two budgets above the
-- threshold produce the exact same inferred type `a` (and derivations).
@0 genInfer-crossFuel-agree : (rs : Singleton sig) →
  GenSynth Γ u a → GenForm Γ a →
  GenCheck Γ (annotationLevel (typeSort a)) levelType →
  Σ[ n ∈ Fuel ] (∀ i j → n ≤F i → n ≤F j →
    Σ[ d₁ ∈ (Γ ⊢ u ∶ a) ] Σ[ d₂ ∈ (Γ ⊢ u ∶ a) ]
      (runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (a , d₁)) ×
      (runTCM (inferType Γ u) (MkTCEnv rs j) ≡ Right (a , d₂)))
genInfer-crossFuel-agree rs p w lev =
  let n , h = Solve.inference rs p w lev
  in n , λ i j li lj →
    let d₁ , e₁ = h i li
        d₂ , e₂ = h j lj
    in d₁ , d₂ , e₁ , e₂
