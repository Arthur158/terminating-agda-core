{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-comp; substType-comp)
open import Agda.Core.Metatheory.StableConversion using (same-head)
import Agda.Core.Metatheory.IntrinsicLets as L
import Agda.Core.Metatheory.DeclarationFamilies as D
import Agda.Core.Metatheory.ReplayDischarge as R

module Agda.Core.Metatheory.ReplayImages
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

-- The target need not have a certified identity environment.
-- Keep the let law separately from the action on future images.
record Mapping (σ : α ⇒ β) (Γ : Context α) (Δ : Context β) : Set where
  constructor mapping
  field
    @0 law : L.Law σ Γ Δ
    @0 future : ∀ {@0 γ} {τ : β ⇒ γ} {Θ} → L.Env τ Δ Θ → L.Env (composeSubst σ τ) Γ Θ

opaque
  unfolding ScopeThings
  @0 extend-image : ∀ {Γ : Context α} {Δ : Context β} {σ x a u} →
    Mapping σ Γ Δ → L.Stable Δ u (substType σ a) →
    Mapping (σ ▹ x ↦ u) (CtxExtend Γ x a) Δ
  extend-image {Γ = Γ} {Δ} {σ} {x} {a} {u} (mapping law future) h =
    mapping (L.bind-law {x = x} {σ} {Γ} {Δ} a u law) go
    where
    @0 go : ∀ {@0 γ} {τ : _ ⇒ γ} {Θ} → L.Env τ Δ Θ →
      L.Env (composeSubst (σ ▹ x ↦ u) τ) (CtxExtend Γ x a) Θ
    go {τ = τ} {Θ} e = L.extend {x = x} {composeSubst σ τ} {Γ} {Θ} {a} {substTerm τ u}
      (future e) (transport (λ b → Θ ⊢ⁱ substTerm τ u ∶ b) (substType-comp σ τ a) (h e))

  @0 define : ∀ {Γ : Context α} {Δ : Context β} {σ x a v} →
    Mapping σ Γ Δ → L.Stable Δ (substTerm σ v) (substType σ a) →
    Mapping (σ ▹ x ↦ substTerm σ v) (CtxLet Γ x v a) Δ
  define {Γ = Γ} {Δ} {σ} {x} {a} {v} (mapping law future) h =
    mapping (L.define-law {x = x} {σ} {Γ} {Δ} {a} {v} law) go
    where
    @0 go : ∀ {@0 γ} {τ : _ ⇒ γ} {Θ} → L.Env τ Δ Θ →
      L.Env (composeSubst (σ ▹ x ↦ substTerm σ v) τ) (CtxLet Γ x v a) Θ
    go {τ = τ} {Θ} e rewrite substTerm-comp σ τ v =
      L.define {x = x} {composeSubst σ τ} {Γ} {Θ} {a} {v} (future e)
        (transport (λ b → Θ ⊢ⁱ substTerm (composeSubst σ τ) v ∶ b) (substType-comp σ τ a)
          (transport (λ w → Θ ⊢ⁱ w ∶ substType τ (substType σ a)) (substTerm-comp σ τ v) (h e)))

  @0 image : Fuel → (Δ : Context β) (u : Term β) (a : Type β) → Maybe (D.Persistent Δ u a)
  image f Δ u a with runTCM (checkType Δ u a) (MkTCEnv (sing sig) f)
  ... | Left _ = Nothing
  ... | Right d = R.solve f d

  @0 search : Fuel → (Δ : Context β) (Γ : Context α) (σ : α ⇒ β) → Maybe (Mapping σ Γ Δ)
  search f Δ CtxEmpty SNil = Just (mapping (snd (L.empty {Δ = Δ})) (λ _ → L.empty))
  search f Δ (CtxExtend Γ x a) (SCons σ u) = do
    m ← search f Δ Γ σ
    D.persistent h ← image f Δ u (substType σ a)
    Just (extend-image {Γ = Γ} {Δ} {σ} {x} {a} {u} m h)
  search f Δ (CtxLet Γ x v a) (SCons σ u) with same-head u (substTerm σ v)
  ... | Nothing = Nothing
  ... | Just (Erased refl) = do
    m ← search f Δ Γ σ
    D.persistent h ← image f Δ (substTerm σ v) (substType σ a)
    Just (define {Γ = Γ} {Δ} {σ} {x} {a} {v} m h)

@0 replay-images : Fuel → (Δ : Context β) (σ : α ⇒ β) → ∀ {Γ : Context α} {u a} →
  Γ ⊢ u ∶ a → Maybe (D.Persistent Δ (substTerm σ u) (substType σ a))
replay-images f Δ σ {Γ} d = do
  mapping law future ← search f Δ Γ σ
  R.after f σ {Γ} Δ law (L.necessary {σ = σ} {Γ} {Δ} future) d
