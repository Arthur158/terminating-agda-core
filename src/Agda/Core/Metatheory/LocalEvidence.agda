{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CoreSubjectReduction using (CtxSubst)
open import Agda.Core.Metatheory.LocalSubstitution
import Agda.Core.Metatheory.EquationConversion as C
import Agda.Core.Metatheory.PersistentTyping as P

module Agda.Core.Metatheory.LocalEvidence
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

-- Keep instance search private to requests for Build. Recurse over
-- obligations, independently of the shape of the typing derivation.
record Build (A : Set) : Set where
  constructor supply
  field
    @0 witness : A

instance
  @0 trivial : Build ⊤
  trivial = supply tt

  @0 both : ∀ {A B : Set} → {{@0 l : Build A}} → {{@0 r : Build B}} → Build (A × B)
  both {{supply l}} {{supply r}} = supply (l , r)

  @0 identical : ∀ {A : Set} {x : A} → Build (x ≡ x)
  identical = supply refl

  @0 conversion : ∀ {σ : α ⇒ β} {Γ Δ a b} {cv : Γ ⊢ a ≅ᵀ b} →
    {{@0 h : Build (C.TypesOK cv)}} → Build (Cast σ Δ cv)
  conversion {{supply h}} = supply (structural h)

@0 auto : ∀ {A : Set} → {{@0 h : Build A}} → A
auto {{supply h}} = h

@0 substitute : ∀ {σ : α ⇒ β} {Γ Δ u a} → CtxSubst σ Γ Δ → (d : Γ ⊢ u ∶ a) →
  {{@0 h : Build (NeedsTerm σ Δ d)}} → Δ ⊢ substTerm σ u ∶ substType σ a
substitute cs d {{supply h}} = TyTerm-local cs d h

@0 persistent : ∀ {Γ : Context α} {u a} → (d : Γ ⊢ u ∶ a) →
  (∀ {@0 β} {σ : α ⇒ β} {Δ} → CtxSubst σ Γ Δ → NeedsTerm σ Δ d) →
  P.Valid Γ (P.has u a)
persistent d h = P.valid d (λ cs → TyTerm-local cs d (h cs))
