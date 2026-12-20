{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.SizeDomain using (Access; enter)
open import Agda.Core.Metatheory.SpineReplay using (Same; both; compose; equal; under; beta; backward)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCDefNone; EvCDefSome)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id)
import Agda.Core.Metatheory.CheckedReduction as SR

module Agda.Core.Metatheory.RecursivePreservation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

  private open module @0 G = Globals globals

  @0 binary : ∀ {f : NameIn defScope} {@0 x y} (b : Term ((mempty ▸ x) ▸ y)) →
    getBody sig f ≡ Just (TLam x (TLam y b)) → ∀ u v →
    Same (TApp (TApp (TDef f) u) v) (substTerm ((SNil ▹ x ↦ u) ▹ y ↦ v) b)
  binary {f} {x} {y} b hit u v =
    let body = TLam x (TLam y b)
    in compose (under (u ∷ v ∷ []) (both forward (EvCDefSome hit)))
         (compose (under (u ∷ v ∷ []) (equal (sym (substTerm-SNil-id body))))
           (compose (under (v ∷ []) (beta SNil (TLam y b) u))
             (beta (SNil ▹ x ↦ u) b v)))
    where
    @0 forward : ∀ {w} → EvalC (TDef f) w → EvalC (TLam x (TLam y b)) w
    forward {w} (EvCDefSome eq ev) =
      transport (λ t → EvalC t w) (just-inj (trans (sym eq) hit)) ev
    forward (EvCDefNone eq) with trans (sym eq) hit
    ... | ()

  -- In particular, stored definition unfolding and a whole beta spine
  -- can be handled independently of the body's case analysis.
  @0 rewind : ∀ {t u : Term mempty} {A} → Same t u →
    CtxEmpty ⊢ t ∶ A → SR.Preserved u A → SR.Preserved t A
  rewind eq src (SR.certified wf _ v ev typed) =
    SR.certified wf src v (backward eq ev) typed

  -- A state can represent a family of calls with the same measures.
  -- Each call still has its own source term and dependent result type.
  module Calls {State : Set} (Edge : State → State → Set) (Args : State → Set)
      (@0 term : ∀ i → Args i → Term mempty) (@0 result : ∀ i → Args i → Type mempty) where

    @0 Goal : State → Set
    Goal i = ∀ a → SR.Preserved (term i a) (result i a)

    @0 Step : Set
    Step = ∀ i → (∀ j → Edge i j → Goal j) → Goal i

    private
      @0 solve : Step → ∀ i → Access Edge i → Goal i
      solve step i (enter rec) = step i (λ j e → solve step j (rec j e))

    @0 prove : (∀ i → Access Edge i) → Step → ∀ i → Goal i
    prove access step i = solve step i (access i)
