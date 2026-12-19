{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SpineReplay using (local-let)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id)
import Agda.Core.Metatheory.ResultTermination as U
import Agda.Core.Metatheory.MixedTermination as M

module Agda.Core.Metatheory.LetReplay (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

module Whole {{@0 sig : Signature}} (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
  module @0 R = U rs
  module @0 C = R.Whole {{sig}} fl s ok
  module @0 D = C.D

  module At (f : NameIn defScope) where
    module @0 I = C.In f

    @0 Body : Term mempty → Set
    Body = I.Plan D.none SEEmpty [] (C.family f)

    opaque
      unfolding ScopeThings

      @0 inline : ∀ {x} u (b : Term (mempty ▸ x)) →
        Body (substTerm (SNil ▹ x ↦ u) b) → Body (TLet x u b)
      inline {x} u b p v rec SNil F ρ = D.rewind (local-let SNil u b)
        (transport (D.Value (C.family f))
          (trans (substTerm-SNil-id (substTerm (SNil ▹ x ↦ u) b))
            (cong (λ t → substTerm (SNil ▹ x ↦ t) b) (sym (substTerm-SNil-id u))))
          (p v rec SNil F ρ))

    -- Keep the original caller, graph, result family and induction hypothesis.
    -- Each retry consumes fuel even if substitution increases term size.
    @0 retry : Fuel → (t : Term mempty) → Maybe (Body t)
    retry None _ = Nothing
    retry (More {{k}}) (TLet x u b) = inline u b <$> retry k (substTerm (SNil ▹ x ↦ u) b)
    retry (More {{k}}) t = I.inspect fl R.direct D.none SEEmpty [] (C.family f) t

    @0 fallback : ∀ i (t : Term mempty) → Maybe (I.Peel D.none SEEmpty Zero i t)
    fallback Zero t@(TLet _ _ _) = I.done <$> retry fl t
    fallback _ _ = Nothing

    @0 recover : ∀ mb → getBody sig f ≡ mb → Maybe (C.Stored f)
    recover Nothing _ = Nothing
    recover (Just t) def = (λ p → t , def , p) <$> fallback I.ar t

  @0 fetch : ∀ f → Maybe (C.Stored f)
  fetch f with C.fetch f
  ... | Just p = Just p
  ... | Nothing = At.recover f (getBody sig f) refl

  @0 collect : ∀ names → Maybe (C.Entries names)
  collect [] = Just (λ h ())
  collect (h ∷ rest) = do
    p ← fetch h
    ps ← collect rest
    Just (λ where .h M.first → p ; k (M.later i) → ps k i)

  @0 certify : Maybe C.Total
  certify = C.total <$> collect (fst (C.W.enumerate s))
