{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCAppBeta; EvCLam)

module Agda.Core.Metatheory.SemanticFunction
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

@0 Predicate : Set₁
Predicate = Term mempty → Set

@0 Closed : Predicate → Set
Closed P = ∀ {u v} → (∀ {w} → EvalC u w → EvalC v w) → P u → P v

-- Keep the actual argument in the result predicate. Constant families
-- recover simple arrows and functions returning computed levels.
module Pi (@0 A : Predicate) (@0 B : Term mempty → Predicate) where
  @0 Holds : Predicate
  Holds t = Σ0[ x ∈ Name ] Σ[ b ∈ Term (mempty ▸ x) ]
    EvalC t (TLam x b) × (∀ {u} → A u → B u (substTerm (SNil ▹ x ↦ u) b))

  @0 expand : Closed Holds
  expand step (⟨ x ⟩ (b , e , h)) = ⟨ x ⟩ (b , step e , h)

  @0 halts : ∀ {t} → Holds t → Σ[ v ∈ Term mempty ] EvalC t v
  halts (⟨ x ⟩ (b , e , _)) = TLam x b , e

  @0 intro : ∀ {@0 x} {b : Term (mempty ▸ x)} →
    (∀ {u} → A u → B u (substTerm (SNil ▹ x ↦ u) b)) → Holds (TLam x b)
  intro {x} {b} h = ⟨ x ⟩ (b , EvCLam , h)

  @0 apply : ∀ {f u} → Closed (B u) → Holds f → A u → B u (TApp f u)
  apply back (⟨ _ ⟩ (_ , ev , h)) r = back (EvCAppBeta ev) (h r)
