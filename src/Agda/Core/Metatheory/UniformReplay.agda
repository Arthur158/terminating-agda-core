{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-comp; substType-comp)
open import Agda.Core.Metatheory.IntrinsicLets using (Env; Stable; Law; Persistent; compose)
open import Agda.Core.Metatheory.IntrinsicApplication using (Family; from-body)
open import Agda.Core.Metatheory.ComputedSyntax using (same-type)
open import Agda.Core.Metatheory.ReductionSubst using (equations)
open import Agda.Core.Metatheory.EquationInspection using (inspect-sorts)
open import Agda.Core.Metatheory.EquationConversion using (SortsOK)
open import Agda.Core.Metatheory.LocalSearch using (Pivot; pivot)
open import Agda.Core.Metatheory.ReductionReplay using (Continue; transfer)
open import Agda.Core.Metatheory.ContextualConversion using (inspect-heads)
import Agda.Core.Metatheory.ResumedConversion as R
import Agda.Core.Metatheory.DeclarationFamilies as D

module Agda.Core.Metatheory.UniformReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v a t : Term α
  @0 b : Type α

-- Keep the only missing run explicit. The result works even in
-- environments in which the common reduct changes its head.
@0 Under : Context α → Term α → Term α → Type α → Set
Under {α} Γ t a b = ∀ {@0 β} {σ : α ⇒ β} {Δ w} → Env σ Γ Δ →
  ReducesTo Δ (substTerm σ t) w → Δ ⊢ⁱ substTerm σ a ∶ substType σ b

@0 discharge : Under Γ t a b → R.Ready Γ t → Stable Γ a b
discharge h n e = h e (snd (n e))

-- Specialization may expose a terminating head that was unknown in Γ.
-- Transport the pending run as well as the result, so this can iterate.
@0 specialize : ∀ {σ : α ⇒ β} {Γ Δ t a b} → Law σ Γ Δ → Persistent σ Γ Δ →
  Under Γ t a b → Under Δ (substTerm σ t) (substTerm σ a) (substType σ b)
specialize {σ = σ} {Γ} {Δ} {t} {a} {b} law im h {σ = τ} {Θ} e
  rewrite substTerm-comp σ τ t | substTerm-comp σ τ a | substType-comp σ τ b =
  h (compose {σ = σ} {τ} {Γ} {Δ} {Θ} law im e)

@0 replay : ∀ {s k} (p : Γ ⊢ s ≅ˢ k) → SortsOK p → (z : Pivot Γ u v) →
  Under Γ (fst z) a (El s u) → Family Γ (El k v) → Under Γ (fst z) a (El k v)
replay {Γ = Γ} {u = u} {v} p ok (_ , l , r) source target {σ = σ} {Δ} e run =
  let eq = equations (snd e)
  in R.cast {σ = σ} {Γ} {Δ} {u = u} {v} eq p ok
    (_ , l eq run , r eq run) (source e run) (target e)

@0 Plan : Context α → Term α → Type α → Set
Plan {α} Γ a b = Σ[ t ∈ Term α ] (Continue Γ (unType b) t × Under Γ t a b)

-- Recover both typing premises independently of the reduction path.
@0 prepare : ∀ {s k} → Γ ⊢ a ∶ El s u → Γ ⊢ s ≅ˢ k → Γ ⊢ u ≅ᵀᵐ v →
  Maybe (Plan Γ a (El k v))
prepare {Γ = Γ} {a} {u} {v} {k = k} d p q = do
  ok ← inspect-sorts p
  z ← pivot q
  D.persistent source ← D.structural d
  D.evidence target ← D.declared Γ (El k v)
  Just (fst z , snd (snd z) , replay {Γ = Γ} {u = u} {v} {a} p ok z (λ e _ → source e) target)

-- A bare variable need not be a stable type under arbitrary images.
-- When a cast returns to the original type, its stable inhabitant
-- independently supplies formation. Compare the entire type first.
@0 original : ∀ {Γ : Context α} {a c} → Γ ⊢ a ∶ c → (b : Type α) → Maybe (D.Evidence Γ b)
original (TyConv d _) b = original d b
original {Γ = Γ} {a} {c} d b = do
  Erased refl ← same-type c b
  D.persistent h ← D.structural d
  Just (D.evidence (from-body {Γ = Γ} {a} {c} h))

@0 formation : ∀ {Γ : Context α} {a c} → Γ ⊢ a ∶ c → (b : Type α) → Maybe (D.Evidence Γ b)
formation {Γ = Γ} d b with D.declared Γ b
... | Just h = Just h
... | Nothing = original d b

-- Reuse the very same run through a chain of casts. Each step
-- still has its own formation proof and sort comparison.
@0 append : ∀ {s k} → Γ ⊢ a ∶ El s u → Plan Γ a (El s u) → Γ ⊢ s ≅ˢ k → Γ ⊢ u ≅ᵀᵐ v →
  Maybe (Plan Γ a (El k v))
append {Γ = Γ} {a} {u} {v} {k = k} d (t , left , source) p q = do
  ok ← inspect-sorts p
  -- The previous target is the new source. Transport its run across
  -- this comparison even when it exposes a different common term.
  path ← inspect-heads q
  D.evidence target ← formation d (El k v)
  let z : Pivot Γ u v
      z = t , left , (λ e run → fst (transfer path) e (left e run))
  Just (t , snd (snd z) , replay {Γ = Γ} {u = u} {v} {a} p ok z source target)

@0 recover : Γ ⊢ a ∶ b → Maybe (Plan Γ a b)
recover (TyConv d CTypeRefl) = recover d
recover {Γ = Γ} {a} (TyConv d (CType {u = u} {v} p q)) with prepare d p q
... | Just plan = Just plan
... | Nothing = do
  prior ← recover d
  append {Γ = Γ} {a} {u} {v} d prior p q
recover _ = Nothing
