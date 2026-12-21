{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.SubstitutionImages
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.Metatheory.CoreSubjectReduction using (CtxSubst)
import Agda.Core.Metatheory.CheckedReduction as CR

module Agda.Core.Metatheory.SubstitutionSearch
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

@0 inspect : (Δ : Context β) (u : Term β) (a : Type β) → TCM (Image Δ u a)
inspect Δ u a = do
  t ← checkType Δ u a
  d , _ ← CR.inspect-typing t
  return (image t d)

opaque
  unfolding ScopeThings Fits
  @0 search : (Δ : Context β) (Γ : Context α) (σ : α ⇒ β) → TCM (Fits Δ Γ σ)
  search Δ CtxEmpty SNil = return tt
  search Δ (CtxExtend Γ x a) (SCons θ u) = do
    h ← search Δ Γ θ
    i ← inspect Δ u (substType θ a)
    return (h , i)
  search Δ (CtxLet Γ x b a) (SCons θ u) with synEqTerm u (substTerm θ b)
  ... | Nothing = tcError "Residual let binding disagrees with its definition"
  ... | Just (Erased refl) = do
    h ← search Δ Γ θ
    i ← inspect Δ (substTerm θ b) (substType θ a)
    return (h , refl , i)

@0 validate : (Δ : Context β) (Γ : Context α) (σ : α ⇒ β) → TCM (CtxSubst σ Γ Δ)
validate Δ Γ σ = realize Δ Γ σ <$> search Δ Γ σ
