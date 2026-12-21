{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.SubstitutionImages
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.Metatheory.CoreSubjectReduction using (CtxSubst)
open import Agda.Core.Metatheory.DirectInspection using (decideDirectTy)

module Agda.Core.Metatheory.SubstitutionSearch
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

-- Already typed images need no syntax-directed inference.
@0 from-typing : ∀ {Δ : Context β} {u a} → Δ ⊢ u ∶ a → TCM (Image Δ u a)
from-typing t =
  ifDec (decideDirectTy t)
    (λ {{d}} → return (image t d))
    (λ {{_}} → tcError "Image typing requires a unification branch without direct weakening evidence")

@0 inspect : (Δ : Context β) (u : Term β) (a : Type β) → TCM (Image Δ u a)
inspect Δ u a = do
  t ← checkType Δ u a
  from-typing t

opaque
  unfolding ScopeThings Fits
  @0 search : (Δ : Context β) (Γ : Context α) (σ : α ⇒ β) → TCM (Fits Δ Γ σ)
  search Δ CtxEmpty SNil = return tt
  search Δ (CtxExtend Γ x a) (SCons θ u) = do
    h ← search Δ Γ θ
    i ← inspect Δ u (substType θ a)
    return (h , stable-image i)
  search Δ (CtxLet Γ x b a) (SCons θ u) with synEqTerm u (substTerm θ b)
  ... | Nothing = tcError "Residual let binding disagrees with its definition"
  ... | Just (Erased refl) = do
    h ← search Δ Γ θ
    i ← inspect Δ (substTerm θ b) (substType θ a)
    return (h , refl , stable-image i)

@0 validate : (Δ : Context β) (Γ : Context α) (σ : α ⇒ β) → TCM (CtxSubst σ Γ Δ)
validate Δ Γ σ = realize Δ Γ σ <$> search Δ Γ σ
