{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substType-id)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-weaken-drop; CastStable)
open import Agda.Core.Metatheory.ReductionSubst using (Law; equations; from-context)
open import Agda.Core.Metatheory.IntrinsicLets using (define-law)
open import Agda.Core.Metatheory.IntrinsicApplication using (direct)
open import Agda.Core.Metatheory.EquationConversion using (TypesOK; types)
open import Agda.Core.Metatheory.CheckerAgreement
open import Agda.Core.Metatheory.EquationInspection using (inspect-types)

module Agda.Core.Metatheory.TraceConversion
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α

-- Only the innermost conversion matters. Each checkLetF wrapper converts
-- an instantiated weakening back to the original target.
@0 Safe : ∀ {ρ} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} → Trace ρ d e → Set
Safe (one {cv = cv} _ _) = TypesOK cv
Safe (under _ _ tr _) = Safe tr

@0 image : ∀ {σ : α ⇒ β} {Γ Δ ρ u a b} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → Law σ Γ Δ → (tr : Trace ρ d e) → Safe tr → Δ ⊢ substType σ a ≅ᵀ substType σ b
image {σ = σ} {Γ} {Δ} h (one {cv = cv} _ _) p = types (equations h) cv p
image {σ = σ} {Γ} {Δ} h (under {x = x} {u} {a} {b} {c = c} _ _ tr _) p =
  transport (λ l → Δ ⊢ l ≅ᵀ substType σ b) (sym (direct {x = x} σ (singScope Γ) u c))
    (transport (λ r → Δ ⊢ substType (σ ▹ x ↦ substTerm σ u) c ≅ᵀ r)
      (substType-weaken-drop {x = x} σ (substTerm σ u) b)
      (image (define-law {x = x} {σ} {Γ} {Δ} {a} {u} h) tr p))

@0 stable : ∀ {ρ} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → (tr : Trace ρ d e) → Safe tr → CastStable Γ a b
stable tr p cs = image (from-context cs) tr p

@0 agreement : ∀ {ρ} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → (tr : Trace ρ d e) → Safe tr → Γ ⊢ a ≅ᵀ b
agreement {Γ = Γ} {a = a} {b = b} tr p =
  transport (λ l → Γ ⊢ l ≅ᵀ b) (substType-id r a)
    (transport (λ t → Γ ⊢ substType (idSubst r) a ≅ᵀ t) (substType-id r b) (image law tr p))
  where
  r = singScope Γ
  @0 law : Law (idSubst r) Γ Γ
  law {w} k v eq = Right (k , substTerm-id r (TVar (⟨ w ⟩ k)) ,
    trans eq (cong Just (sym (substTerm-id r v))))

@0 inspect : ∀ {ρ} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → (tr : Trace ρ d e) → Maybe (Safe tr)
inspect (one {cv = cv} _ _) = inspect-types cv
inspect (under _ _ tr _) = inspect tr

@0 certify : ∀ {ρ} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → Trace ρ d e → Maybe ((Γ ⊢ a ≅ᵀ b) × CastStable Γ a b)
certify tr with inspect tr
... | Nothing = Nothing
... | Just p = Just (agreement tr p , stable tr p)
