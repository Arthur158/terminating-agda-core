{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.LevelTermination

module Agda.Core.Metatheory.GlobalLevels (rs : RawSignature) where

open SC.Scoped rs
private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings
  @0 lookup-calls : ∀ {@0 sig : Signature} {g} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
    → WfTermTab sig g α f → (x : NameIn α) → DefCallsCovered {{sig = sig}} g (f x)
  lookup-calls WTTNil (⟨ _ ⟩ (_ ⟨ () ⟩))
  lookup-calls (WTTCons w _) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = w
  lookup-calls (WTTCons _ r) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩)) = lookup-calls r (⟨ _ ⟩ (n ⟨ p ⟩))

module Levels {{@0 sig : Signature}} (selected : NameIn defScope → Set)
  (bodies : ∀ f → selected f → ∀ u → getDefinition sig f ≡ FunctionDef u → Expression selected u) where

  @0 from-termination : WfTermination sig → ∀ {u} → Expression selected u → Result u
  from-termination (MkWfTermination g tab cl tr) =
    Slice.Graph.evaluate selected bodies g (lookup-calls tab) cl tr

  @0 from-signature : WfFullSignature sig → ∀ {u} → Expression selected u → Result u
  from-signature (MkWfFullSignature _ _ _ _ _ _ t) = from-termination t
