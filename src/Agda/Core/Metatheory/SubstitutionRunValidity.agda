{-# OPTIONS --erasure #-}
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-comp; substType-comp)
open import Agda.Core.Rules.Intrinsic using (_⊢ⁱ_∶_)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.IntrinsicApplication using (Site; argument; binding; instantiate)
open import Agda.Core.Metatheory.ReplayImages using (Mapping; mapping)
import Agda.Core.Metatheory.IntrinsicLets as L
import Agda.Core.Metatheory.BodyFamilies as B
import Agda.Core.Metatheory.ReplayDischarge as R
import Agda.Core.Metatheory.ResultFormation as F

module Agda.Core.Metatheory.SubstitutionRunValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 x : Name
  @0 a : Type α
  @0 v : Term α

-- Keep the derivation even when the argument has a neutral conversion.
-- The family is recovered from the other worker premise, independently
-- of the argument's certification and of any later environment.
record Frame (Γ : Context α) (@0 x : Name) (a : Type α) (v : Term α)
             (c : Type (α ▸ x)) : Set where
  constructor frame
  field
    @0 context : Context (α ▸ x)
    @0 site : Site Γ x a v context
    @0 value : Γ ⊢ v ∶ a
    @0 family : Maybe (B.Evidence context c)

@0 app : ∀ {s q u} {c : Type (α ▸ x)} →
  Γ ⊢ u ∶ El s (TPi q x a c) → Γ ⊢ v ∶ a → Frame Γ x a v c
app f t = frame _ argument t (B.codomain f)

@0 local : ∀ {u} {c : Type (α ▸ x)} →
  Γ ⊢ v ∶ a → CtxLet Γ x v a ⊢ u ∶ c → Frame Γ x a v c
local t b = frame _ binding t (B.body b)

@0 now : ∀ {c : Type (α ▸ x)} → Frame Γ x a v c → Maybe (F.Result Γ a v c)
now {c = c} (frame _ site t fam) = F.from-premises site t c fam

-- A failed replay is inconclusive. The same frame can be tried again
-- at a more informative image. No validation of the parent is used.
@0 resume : ∀ {c : Type (α ▸ x)} (p : Frame Γ x a v c) →
  Fuel → (σ : α ⇒ β) (Δ : Context β) → Mapping σ Γ Δ →
  Maybe (B.Evidence Δ (substType σ (substTop {t = Type} {x = x} (singScope Γ) v c)))
resume {x = x} {Γ = Γ} {a = a} {v = v} {c = c} (frame _ site t fam) fl σ Δ (mapping law future) = do
  B.evidence h ← fam
  B.persistent m ← R.after fl σ {Γ} Δ law (L.necessary {σ = σ} {Γ} {Δ} future) t
  Just (B.evidence (λ {τ} {ρ} {Θ} e →
    transport (Formed Θ) (sym (substType-comp σ ρ (substTop {t = Type} {x = x} (singScope Γ) v c)))
      (instantiate {c = c} site h (future e)
        (transport (λ z → Θ ⊢ⁱ z ∶ substType (composeSubst σ ρ) a)
          (substTerm-comp σ ρ v)
          (transport (λ b → Θ ⊢ⁱ substTerm ρ (substTerm σ v) ∶ b)
            (substType-comp σ ρ a) (m e))))))
