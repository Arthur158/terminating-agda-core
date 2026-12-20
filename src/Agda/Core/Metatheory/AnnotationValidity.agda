{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Rules.Regular using (annotation-formed)

module Agda.Core.Metatheory.AnnotationValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α

-- Invert the annotation itself, regardless of the final type.
@0 level : Γ ⊢ TAnn u a ∶ b → Γ ⊢ annotationLevel (typeSort a) ∶ levelType
level (TyConv t _) = level t
level (TyAnn l _ _) = l

@0 universe : (s : Sort α) → Γ ⊢ annotationLevel s ∶ levelType → WfSort Γ s
universe (STyp _) l = WfSortTyp l
universe (SProp _) l = WfSortProp l
universe (SSSet _) l = WfSortSSet l
universe (SInf _) _ = WfSortInf
universe (SPropInf _) _ = WfSortPropInf
universe (SSSetInf _) _ = WfSortSSetInf

@0 valid : Γ ⊢ TAnn u a ∶ b → WfSort Γ (typeSort a) × WfType Γ a
valid {a = a} t = universe (typeSort a) (level t) , annotation-formed t
