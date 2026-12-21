{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.Metatheory.CoreSubjectReduction using (TypeHead; ReducesToHead; HKPi)
open import Agda.Core.Metatheory.ConversionHeads using (expose-both; preserve)
open import Agda.Core.Metatheory.ConversionConfluence using (ConvTypeTerm-TPi-inv)
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Chain; start; step; casts)
open import Agda.Core.Metatheory.CheckerCompleteness using (synthesis)

module Agda.Core.Metatheory.TypedCastHeads
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 a b : Type α
  @0 u : Term α

@0 comparison : Γ ⊢ a ≅ᵀ b → Γ ⊢ unType a ≅ᵀᵐ unType b
comparison CTypeRefl = CTRefl
comparison (CType _ ct) = ct

@0 follow : Chain Γ a b → (h : TypeHead) →
  ReducesToHead Γ (unType a) h → ReducesToHead Γ (unType b) h
follow (start _) h r = r
follow (step p cv _) h r = preserve (comparison cv) h (follow p h r)

@0 synthesized : (d : Γ ⊢ u ∶ a) → Certified d → (h : TypeHead) →
  ReducesToHead Γ (unType (synthesis d)) h → ReducesToHead Γ (unType a) h
synthesized d ok = follow (casts d ok)

-- A dependent codomain comparison lives over the preceding domain.
-- Keep it there, avoiding any global assumption of context conversion.
module Pi {@0 α} (Γ : Context α) (q : Qty) where
  data Path (a : Type α) : ∀ {@0 x} → Type α → Type (α ▸ x) → Type α → Set where
    first : ∀ {@0 x} {d e} → ReducesTo Γ (unType a) (TPi q x d e) →
      Path a d e a
    extend : ∀ {@0 x y} {b c d d′} {e : Type (α ▸ x)} {e′ : Type (α ▸ y)} →
      Path a d e b → ReducesTo Γ (unType c) (TPi q y d′ e′) →
      Γ ⊢ d ≅ᵀ d′ → Γ , x ∶ d ⊢ e ≅ᵀ renameTopType (singScope Γ) e′ →
      Path a d′ e′ c

  @0 Result : Type α → Type α → Set
  Result a b = Σ0[ x ∈ Name ] Σ[ d ∈ Type α ] Σ[ e ∈ Type (α ▸ x) ]
    (ReducesTo Γ (unType b) (TPi q x d e) × Path a d e b)

  @0 observe : ∀ {a b} → Chain Γ a b →
    ReducesToHead Γ (unType a) (HKPi q) → Result a b
  observe (start _) (⟨ x ⟩ (d , e , r)) = ⟨ x ⟩ (d , e , r , first r)
  observe (step p cv _) r with observe p r
  ... | ⟨ x ⟩ (d , e , l , path)
    with preserve (comparison cv) (HKPi q) (⟨ x ⟩ (d , e , l))
  ... | ⟨ y ⟩ (d′ , e′ , k) =
    let (_ , dom , cod) = ConvTypeTerm-TPi-inv (expose-both l k (comparison cv))
    in ⟨ y ⟩ (d′ , e′ , k , extend path k dom cod)

  @0 recover : ∀ {u a} (d : Γ ⊢ u ∶ a) → Certified d →
    ReducesToHead Γ (unType (synthesis d)) (HKPi q) → Result (synthesis d) a
  recover d ok = observe (casts d ok)
