{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (convertType; synEqTerm)
open import Agda.Core.Metatheory.ConversionConfluence using (convSort-sym)
open import Agda.Core.Metatheory.CoreSubjectReduction using (eqPrimType-sound)

module Agda.Core.Metatheory.ReverseDomain
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- Reverse recorded reductions without evaluating either endpoint.
-- Dependent comparisons can change context, so leave those to a
-- separate check unless syntax equality already suffices.
@0 heads : Γ ⊢ u ≅ᵀᵐ v → Maybe (Γ ⊢ v ≅ᵀᵐ u)
heads CTRefl = Just CTRefl
heads (CTRedL r p) = CTRedR r <$> heads p
heads (CTRedR r p) = CTRedL r <$> heads p
heads (CTSort s) = Just (CTSort (convSort-sym s))
heads CTLevel = Just CTLevel
heads (CTPrimTy p q eq) with eqPrimType-sound {p1 = p} {p2 = q} eq
... | refl = Just CTRefl
heads {u = u} {v} _ with synEqTerm u v
... | Just (Erased refl) = Just CTRefl
... | Nothing = Nothing

@0 backward : Γ ⊢ a ≅ᵀ b → TCM (Γ ⊢ b ≅ᵀ a)
backward CTypeRefl = return CTypeRefl
backward {Γ = Γ} {a} {b} (CType s h) with heads h
... | Just p = return (CType (convSort-sym s) p)
... | Nothing = convertType Γ b a
