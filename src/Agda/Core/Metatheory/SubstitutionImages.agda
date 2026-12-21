{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
import Agda.Core.Metatheory.WeakeningImages as W
open import Agda.Core.Metatheory.CoreTypingMetatheory using (DirectTy)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (CtxSubst; ctxSubst-empty)

module Agda.Core.Metatheory.SubstitutionImages
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

record Image (Δ : Context β) (u : Term β) (a : Type β) : Set where
  constructor image
  field
    @0 typing : Δ ⊢ u ∶ a
    @0 direct : DirectTy typing

-- Transport both fields together, including the proof indexed by typing.
@0 align : ∀ {Γ : Context α} {u v a b} →
  u ≡ v → a ≡ b → Image Γ u a → Image Γ v b
align refl refl i = i

@0 extend : ∀ {Γ : Context α} {Δ : Context β} {σ x u a} →
  CtxSubst σ Γ Δ → Image Δ u (substType σ a) → CtxSubst (σ ▹ x ↦ u) (Γ , x ∶ a) Δ
extend cs (image t d) = W.extend cs (W.direct t d)

@0 define : ∀ {Γ : Context α} {Δ : Context β} {σ x b u a} →
  CtxSubst σ Γ Δ → u ≡ substTerm σ b → Image Δ u (substType σ a) →
  CtxSubst (σ ▹ x ↦ u) (CtxLet Γ x b a) Δ
define cs refl (image t d) = W.define cs (W.direct t d)

@0 stable-image : ∀ {Γ : Context α} {u a} → Image Γ u a → W.Stable Γ u a
stable-image (image t h) = W.direct t h

-- Each type is instantiated by the prefix to its left. Definitions
-- additionally constrain the image itself, even at a constant type.
opaque
  unfolding ScopeThings
  @0 Fits : Context β → Context α → α ⇒ β → Set
  Fits Δ CtxEmpty SNil = ⊤
  Fits Δ (CtxExtend Γ x a) (SCons θ u) = Fits Δ Γ θ × W.Stable Δ u (substType θ a)
  Fits Δ (CtxLet Γ x b a) (SCons θ u) =
    Fits Δ Γ θ × ((u ≡ substTerm θ b) × W.Stable Δ u (substType θ a))

  @0 realize : (Δ : Context β) (Γ : Context α) (σ : α ⇒ β) → Fits Δ Γ σ → CtxSubst σ Γ Δ
  realize Δ CtxEmpty SNil _ = ctxSubst-empty
  realize Δ (CtxExtend Γ x a) (SCons θ u) (h , i) =
    W.extend (realize Δ Γ θ h) i
  realize Δ (CtxLet Γ x b a) (SCons θ u) (h , eq , i) =
    W.define-as (realize Δ Γ θ h) eq i
