{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction
open import Agda.Core.Metatheory.NeutralReduction using (neutral-left; neutral)

module Agda.Core.Metatheory.ConversionHeads
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v w z : Term α
  @0 a : Type α

-- Expose either endpoint in place. The other endpoint and the direction
-- of comparison are fixed, including for dependent Pi comparisons.
@0 expose-left : ReducesTo Γ u w → Γ ⊢ u ≅ᵀᵐ v → Γ ⊢ w ≅ᵀᵐ v
expose-left r CTRefl = CTRedR r CTRefl
expose-left r (CTRedL p d) with ReducesTo-det r p
... | refl = d
expose-left r (CTRedR p d) = CTRedR p (expose-left r d)
expose-left r d@(CTSort _) with ReducesTo-det r ReducesTo-refl-Sort
... | refl = d
expose-left r d@CTLevel with ReducesTo-det r ReducesTo-refl-Level
... | refl = d
expose-left r d@(CTPrimTy _ _ _) with ReducesTo-det r ReducesTo-refl-PrimTy
... | refl = d
expose-left r d@(CTPi _ _) with ReducesTo-det r ReducesTo-refl-Pi
... | refl = d
expose-left r d@(CTData _ _ _) with ReducesTo-det r ReducesTo-refl-Data
... | refl = d
expose-left r d@(CTRec _ _) with ReducesTo-det r ReducesTo-refl-Rec
... | refl = d
expose-left r d@(CTNeu n) with ReducesTo-det r (neutral-left n)
... | refl = d

@0 expose-right : ReducesTo Γ v w → Γ ⊢ u ≅ᵀᵐ v → Γ ⊢ u ≅ᵀᵐ w
expose-right r CTRefl = CTRedL r CTRefl
expose-right r (CTRedR p d) with ReducesTo-det r p
... | refl = d
expose-right r (CTRedL p d) = CTRedL p (expose-right r d)
expose-right r d@(CTSort _) with ReducesTo-det r ReducesTo-refl-Sort
... | refl = d
expose-right r d@CTLevel with ReducesTo-det r ReducesTo-refl-Level
... | refl = d
expose-right r d@(CTPrimTy _ _ _) with ReducesTo-det r ReducesTo-refl-PrimTy
... | refl = d
expose-right r d@(CTPi _ _) with ReducesTo-det r ReducesTo-refl-Pi
... | refl = d
expose-right r d@(CTData _ _ _) with ReducesTo-det r ReducesTo-refl-Data
... | refl = d
expose-right r d@(CTRec _ _) with ReducesTo-det r ReducesTo-refl-Rec
... | refl = d
expose-right r d@(CTNeu n) with ReducesTo-det r (neutral n)
... | refl = d

@0 expose-both : ReducesTo Γ u w → ReducesTo Γ v z → Γ ⊢ u ≅ᵀᵐ v → Γ ⊢ w ≅ᵀᵐ z
expose-both p q d = expose-right q (expose-left p d)

-- A known head on one side suffices even in an open context.
@0 preserve : (d : Γ ⊢ u ≅ᵀᵐ v) → ConvHeadSafe d
preserve ct HKSort (_ , r) =
  let (s , r' , _) = ConvTypeTerm-whnf-Sort (expose-left r ct) in s , r'
preserve ct HKLevel r = ConvTypeTerm-whnf-Level (expose-left r ct)
preserve ct (HKPrimTy p) r = ConvTypeTerm-whnf-PrimTy (expose-left r ct)
preserve ct (HKPi q) (⟨ x ⟩ (_ , _ , r)) = ConvTypeTerm-whnf-Pi (expose-left r ct)
preserve ct (HKData d) (_ , _ , r) = ConvTypeTerm-whnf-Data (expose-left r ct)
preserve ct (HKRec rn) (_ , r) = ConvTypeTerm-whnf-Rec (expose-left r ct)

-- Only outer casts matter for canonical forms.
@0 spine : (d : Γ ⊢ u ∶ a) → SpineHeadSafe d
spine (TyConv d CTypeRefl) = spine d
spine (TyConv d (CType _ ct)) = spine d , preserve ct
spine TyTVar = tt
spine TyDef = tt
spine (TyData _ _) = tt
spine (TyRec _) = tt
spine (TyDataCon _) = tt
spine (TyRecCon _) = tt
spine (TyLam _) = tt
spine (TyApp _ _) = tt
spine (TyCase _ _ _ _) = tt
spine (TyProj _ _ _) = tt
spine (TyPi _ _ _ _) = tt
spine (TyType _) = tt
spine (TyProp _) = tt
spine (TySSet _) = tt
spine TyInf = tt
spine TyPropInf = tt
spine TySSetInf = tt
spine TyLevel = tt
spine TyLZero = tt
spine (TyLSuc _) = tt
spine (TyLMax _ _) = tt
spine (TyPrimTy _) = tt
spine (TyLit _) = tt
spine (TyLet _ _) = tt
spine (TyAnn _ _ _) = tt
