{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.DependentApplication
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.RecursiveValidity as R

module Agda.Core.Metatheory.PolyAuditSupport
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

@0 ρ : TCEnv
ρ = MkTCEnv (sing sig) (fuel 20)

@0 witness : ∀ {A B : Set} (e : Either A B) → ok e → Σ[ b ∈ B ] e ≡ Right b
witness (Right b) _ = b , refl

@0 accepted : ∀ {@0 α} {Γ : Context α} {u a} → Exact Γ u a →
    ok (runTCM (inferType Γ u) ρ) →
    Σ[ d ∈ Γ ⊢ u ∶ a ] (runTCM (inferType Γ u) ρ ≡ Right (a , d) × R.Every R.Local d)
accepted {Γ = Γ} {u} h pass with witness (runTCM (inferType Γ u) ρ) pass
... | (b , d) , eq with public-result h ρ eq
...   | refl , c = d , eq , R.necessary d c

@0 check-run : ∀ {@0 α} {Γ : Context α} {u a} → C.Checks Γ u a →
    ok (runTCM (checkType Γ u a) ρ) → Σ[ d ∈ Γ ⊢ u ∶ a ] Certified d
check-run {Γ = Γ} {u} {a} h pass with witness (runTCM (checkType Γ u a) ρ) pass
... | d , e = d , C.public-check h ρ e
