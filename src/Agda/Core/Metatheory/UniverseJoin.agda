{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.LevelCut
open import Agda.Core.Metatheory.CoreSubjectReduction using (CastStable)
open import Agda.Core.Metatheory.ReductionSubst using (Law; from-context)
open import Agda.Core.Metatheory.TraceJoin using (map-join; read)
open import Agda.Core.Metatheory.StableConversion using (TypeEq; typed; Join; chain; reverse-join; same; common)
open import Agda.Core.Metatheory.DerivationJoin using (module Search)

module Agda.Core.Metatheory.UniverseJoin
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 a b c : Type α

data Link (Γ : Context α) : Type α → Type α → Set where
  link : ∀ {s t u v} → SortBy (computed Γ) s t → Join Γ u v → Link Γ (El s u) (El t v)

@0 self : Link Γ a a
self {a = El _ _} = link exact same

@0 turn : Link Γ a b → Link Γ b a
turn (link p j) = link (flip-sort p) (reverse-join j)

@0 combine : Link Γ a b → Link Γ b c → Link Γ a c
combine (link p j) (link q k) = link (compose-sort p q) (chain j k)

@0 move : ∀ {σ : α ⇒ β} {Γ Δ a b} → Law σ Γ Δ → Link Γ a b →
  Link Δ (substType σ a) (substType σ b)
move {σ = σ} h (link p j) = link (move-sort h p) (map-join h j)

@0 raw : Link Γ a b → Γ ⊢ a ≅ᵀ b
raw (link p same) = CType (emit-computed-sort p) CTRefl
raw (link p (common l r _)) = CType (emit-computed-sort p) (CTRedL l (CTRedR r CTRefl))

data Agreement (Γ : Context α) (a b : Type α) : Set where
  formed : WfType Γ a → WfType Γ b → Link Γ a b → Agreement Γ a b

@0 embed : TypeEq Γ a b → Agreement Γ a b
embed (typed l r j) = formed l r (link exact j)

@0 symmetric : Agreement Γ a b → Agreement Γ b a
symmetric (formed l r j) = formed r l (turn j)

@0 transitive : Agreement Γ a b → Agreement Γ b c → Agreement Γ a c
transitive (formed l _ j) (formed _ r k) = formed l r (combine j k)

@0 cast : Agreement Γ a b → Γ ⊢ a ≅ᵀ b
cast (formed _ _ j) = raw j

@0 stable : Agreement Γ a b → CastStable Γ a b
stable (formed _ _ j) cs = raw (move (from-context cs) j)

@0 leaf : Γ ⊢ a ≅ᵀ b → Maybe (Link Γ a b)
leaf CTypeRefl = Just self
leaf (CType p q) = do
  s ← read-computed-sort p
  j ← read q
  Just (link s j)

open Search Link Agreement self leaf move combine turn formed public
