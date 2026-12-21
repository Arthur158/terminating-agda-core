{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.LevelCut
open import Agda.Core.Metatheory.OpenLevels using (Expr; var; base; rise; join; symbolic)
open import Agda.Core.Metatheory.SymbolicLevels using (fixed)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)

module Agda.Core.Metatheory.OpenLevelCut
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v w : Term α
  @0 i j : Index
  @0 s t r : Sort α

-- Completeness of structural evidence for the entire open level grammar.
-- Reduction cannot change such a head, and neutral comparison is a variable.
@0 recover : Expr Γ u → Expr Γ v → Γ ⊢ u +[ i ]≤ˡ v → Bound u i v
recover a b LLRefl = ident
recover a b LLZero = bottom
recover (rise a) b (LLSucL p) = riseL (recover a b p)
recover a (rise b) (LLSucR p) = riseR (recover a b p)
recover a (rise b) (LLSucBoth p) = both (recover a b p)
recover (join a b) c (LLMaxL p q) = split (recover a c p) (recover b c q)
recover a (join b c) (LLMaxR1 p) = max₁ (recover a b p)
recover a (join b c) (LLMaxR2 p) = max₂ (recover a c p)
recover a b (LLRedL h p) with ReducesTo-det h (fixed (symbolic a))
... | refl = recover a b p
recover a b (LLRedR h p) with ReducesTo-det h (fixed (symbolic b))
... | refl = recover a b p
recover (var _) b (LLNeu (CNVar _)) = ident

@0 trans-level : Expr Γ u → Expr Γ v → Expr Γ w →
  Γ ⊢ u +[ i ]≤ˡ v → Γ ⊢ v +[ j ]≤ˡ w → Γ ⊢ u +[ plus i j ]≤ˡ w
trans-level a b c p q = emit (compose-bound (recover a b p) (recover b c q))

data OpenSort (Γ : Context α) : Sort α → Set where
  set-level : Expr Γ u → OpenSort Γ (STyp u)
  prop-level : Expr Γ u → OpenSort Γ (SProp u)
  strict-level : Expr Γ u → OpenSort Γ (SSSet u)
  inf : ∀ n → OpenSort Γ (SInf n)
  prop-inf : ∀ n → OpenSort Γ (SPropInf n)
  strict-inf : ∀ n → OpenSort Γ (SSSetInf n)

@0 recover-sort : OpenSort Γ s → OpenSort Γ t → Γ ⊢ s ≅ˢ t → Related s t
recover-sort a b CSortRefl = exact
recover-sort (set-level a) (set-level b) (CSortTyp p q) = typ (recover a b p) (recover b a q)
recover-sort (prop-level a) (prop-level b) (CSortProp p q) = prop (recover a b p) (recover b a q)
recover-sort (strict-level a) (strict-level b) (CSortSSet p q) = sset (recover a b p) (recover b a q)
recover-sort a b (CSortInf _ _ refl) = exact
recover-sort a b (CSortPropInf _ _ refl) = exact
recover-sort a b (CSortSSetInf _ _ refl) = exact

@0 trans-sort : OpenSort Γ s → OpenSort Γ t → OpenSort Γ r →
  Γ ⊢ s ≅ˢ t → Γ ⊢ t ≅ˢ r → Γ ⊢ s ≅ˢ r
trans-sort a b c p q = emit-sort (compose-sort (recover-sort a b p) (recover-sort b c q))

@0 substitute : ∀ (σ : α ⇒ β) {Γ Δ s t} → OpenSort Γ s → OpenSort Γ t →
  Γ ⊢ s ≅ˢ t → Δ ⊢ substSort σ s ≅ˢ substSort σ t
substitute σ a b p = emit-sort (subst-related σ (recover-sort a b p))
