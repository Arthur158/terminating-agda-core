{-# OPTIONS --erasure #-}

-- Public typing with explicit result formation. TyTerm is the raw
-- derivation language used by the conversion and substitution machinery.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType; WfDef; MkWfFunDef; MkWfAxiomDef)

module Agda.Core.Rules.Regular
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α

infix 3 _⊢ʳ_∶_
_⊢ʳ_∶_ : (Γ : Context α) → Term α → Type α → Set
Γ ⊢ʳ u ∶ a = (Γ ⊢ u ∶ a) × WfType Γ a

@0 validity : Γ ⊢ʳ u ∶ a → WfType Γ a
validity = snd

-- Raw conversion can expand to an ill-formed expression. Never infer
-- formation from conversion, even if the source is known to be formed.
@0 convert : Γ ⊢ʳ u ∶ a → Γ ⊢ a ≅ᵀ b → WfType Γ b → Γ ⊢ʳ u ∶ b
convert (t , _) cv wb = TyConv t cv , wb

@0 annotate : Γ ⊢ annotationLevel (typeSort a) ∶ levelType → Γ ⊢ʳ u ∶ a → Γ ⊢ʳ TAnn u a ∶ a
annotate l (t , wa) = TyAnn l wa t , wa

@0 annotation-formed : ∀ {b} → Γ ⊢ TAnn u a ∶ b → WfType Γ a
annotation-formed (TyAnn _ wa _) = wa
annotation-formed (TyConv t _) = annotation-formed t

@0 lambda : ∀ {@0 x q} {v : Term (α ▸ x)} {c : Type (α ▸ x)}
  → Γ ⊢ annotationLevel (typeSort a) ∶ levelType
  → (Γ , x ∶ a) ⊢ annotationLevel (typeSort c) ∶ levelType
  → WfType Γ a → (Γ , x ∶ a) ⊢ʳ v ∶ c
  → Γ ⊢ʳ TLam x v ∶ El (piSort (typeSort a) (typeSort c)) (TPi q x a c)
lambda {a = El _ _} {c = El _ _} l k wa (t , wc) = TyLam t , TyPi l k wa wc

@0 definition : ∀ {f : NameIn defScope} → WfDef f → CtxEmpty ⊢ʳ TDef f ∶ getType sig f
definition (MkWfFunDef _ _ _ wa _) = TyDef , wa
definition (MkWfAxiomDef _ _ wa) = TyDef , wa
