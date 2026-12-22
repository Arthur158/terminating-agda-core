{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicSubstitution using
  (Formed; formed; zero-level)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntrinsicUniverses
open import Agda.Core.Metatheory.IntroductionCoverage using (pi-formation)

module Agda.Core.Metatheory.ProductFormation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 a : Type α

-- Any intrinsically formed type also certifies its own sort annotation.
@0 sort-kind : Formed Γ a → Kind Γ (typeSort a)
sort-kind {a = El s t} w = kind-of {s = s} (formed (fst (snd w) , formation {a = El s t} w))

@0 annotation : (s : Sort α) → Kind Γ s → Γ ⊢ⁱ annotationLevel s ∶ levelType
annotation (STyp _) (n , t , h) = t , n , h
annotation (SProp _) (n , t , h) = t , n , h
annotation (SSSet _) (n , t , h) = t , n , h
annotation (SInf _) _ = zero-level
annotation (SPropInf _) _ = zero-level
annotation (SSSetInf _) _ = zero-level

@0 form-pi : ∀ {@0 x} (q : Qty) {b : Type α} {c : Type (α ▸ x)} →
  Formed Γ b → Formed (Γ , x ∶ b) c → Kind Γ (piSort (typeSort b) (typeSort c)) →
  Formed Γ (El (piSort (typeSort b) (typeSort c)) (TPi q x b c))
form-pi {x = x} q {b} {c} dom cod = pi-formation {x = x} q {b} {c}
  (annotation (typeSort b) (sort-kind {a = b} dom))
  (annotation (typeSort c) (sort-kind {a = c} cod))
  (fst (snd dom)) (formation {a = b} dom)
  (fst (snd cod)) (formation {a = c} cod)
