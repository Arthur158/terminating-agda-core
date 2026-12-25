{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.Metatheory.AnnotationCompleteness using (tann-reduces-to)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.AnnotationPreservation

-- | Part I: Refined Typed Annotation Correspondence (`HeadTransparent` &
-- `StableAnnotation`).
--
-- Extends C08's `TypedAnnotated` with explicit operational head-reduction
-- transparency (`HeadTransparent Γ u u' : ∀ w → ReducesTo Γ u w → ReducesTo Γ u' w`).
--
-- Distinct layers preserved cleanly:
--   1. `AnnotatedTerm u u'`       — purely structural annotation correspondence
--   2. `TypedAnnotated Γ u u' a`   — structural + well-typed source & target
--   3. `HeadTransparent Γ u u'`   — operational WHNF reduction simulation
--   4. `StableAnnotation Γ u u' a` — all three combined (implies definitional
--      conversion `Γ ⊢ u' ≅ᵀᵐ u` whenever `u` has a WHNF, WITHOUT assuming
--      conversion preservation for arbitrary ill-typed structural annotations!).
module Agda.Core.Metatheory.TypedAnnotationCorrespondence
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v w : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Operational head-reduction transparency (`HeadTransparent`)
-- =========================================================================

-- `HeadTransparent Γ u u'` states that every WHNF reduction of `u` is
-- simulated by `u'` in the production reducer (`Reduce.agda`).
record HeadTransparent (Γ : Context α) (u u' : Term α) : Set where
  constructor mkHeadTrans
  field
    @0 htSim : ∀ (w : Term α) → ReducesTo Γ u w → ReducesTo Γ u' w

open HeadTransparent public

@0 ht-refl : ∀ {Γ : Context α} {u : Term α} → HeadTransparent Γ u u
ht-refl = mkHeadTrans (λ _ r → r)

@0 ht-trans : ∀ {Γ : Context α} {u₁ u₂ u₃ : Term α} →
  HeadTransparent Γ u₁ u₂ → HeadTransparent Γ u₂ u₃ → HeadTransparent Γ u₁ u₃
ht-trans p q = mkHeadTrans (λ w r → htSim q w (htSim p w r))

-- Wrapping any term in `TAnn` preserves every WHNF reduction!
@0 ht-wrap : ∀ {Γ : Context α} {u u' : Term α} (a : Type α) →
  HeadTransparent Γ u u' → HeadTransparent Γ u (TAnn u' a)
ht-wrap {Γ = Γ} {u' = u'} a p =
  mkHeadTrans (λ w r → tann-reduces-to Γ u' a w (htSim p w r))

-- Wrapping the head of `TApp`, `TProj`, or `TCase` preserves every WHNF reduction!
@0 ht-app-head : ∀ {Γ : Context α} (u v : Term α) (a : Type α) →
  HeadTransparent Γ (TApp u v) (TApp (TAnn u a) v)
ht-app-head {Γ = Γ} u v a =
  mkHeadTrans (λ w r → tann-app-reduces-to Γ u v a w r)

@0 ht-proj-head : ∀ {Γ : Context α} {rn : NameRec} (u : Term α) (a : Type α) (f : NameProj rn) →
  HeadTransparent Γ (TProj u f) (TProj (TAnn u a) f)
ht-proj-head {Γ = Γ} u a f =
  mkHeadTrans (λ w r → tann-proj-reduces-to Γ u a f w r)

@0 ht-case-head : ∀ {Γ : Context α} {d : NameData} (r : Singleton (dataIxScope d))
  (u : Term α) (a : Type α) (bs : Branches α d (AllNameCon d))
  (m : Type (α ◂▸ dataIxScope d ▸ x)) →
  HeadTransparent Γ (TCase {x = x} d r u bs m) (TCase {x = x} d r (TAnn u a) bs m)
ht-case-head {Γ = Γ} r u a bs m =
  mkHeadTrans (λ w red → tann-case-reduces-to Γ r u a bs m w red)

-- Whenever `u` has a WHNF `w`, `HeadTransparent Γ u u'` yields definitional
-- conversion `Γ ⊢ u' ≅ᵀᵐ u` (and symmetric `Γ ⊢ u ≅ᵀᵐ u'`)!
@0 ht-whnf-conv : ∀ {Γ : Context α} {u u' w : Term α} →
  HeadTransparent Γ u u' → ReducesTo Γ u w → Γ ⊢ u' ≅ᵀᵐ u
ht-whnf-conv ht red = CTRedL (htSim ht _ red) (CTRedR red CTRefl)

@0 ht-whnf-conv-sym : ∀ {Γ : Context α} {u u' w : Term α} →
  HeadTransparent Γ u u' → ReducesTo Γ u w → Γ ⊢ u ≅ᵀᵐ u'
ht-whnf-conv-sym ht red = CTRedL red (CTRedR (htSim ht _ red) CTRefl)

-- =========================================================================
-- 2. StableAnnotation: Structural + Well-Typed + HeadTransparent
-- =========================================================================

record StableAnnotation (Γ : Context α) (u u' : Term α) (a : Type α) : Set where
  constructor mkStableAnn
  field
    @0 saTyped : TypedAnnotated Γ u u' a
    @0 saHead  : HeadTransparent Γ u u'

open StableAnnotation public

@0 saStruct : StableAnnotation Γ u v a → AnnotatedTerm u v
saStruct sa = taStruct (saTyped sa)

@0 saSource : StableAnnotation Γ u v a → Γ ⊢ u ∶ a
saSource sa = taSource (saTyped sa)

@0 saTarget : StableAnnotation Γ u v a → Γ ⊢ v ∶ a
saTarget sa = taTarget (saTyped sa)

@0 saStrip : StableAnnotation Γ u v a → stripTerm v ≡ stripTerm u
saStrip sa = typedAnn-strip (saTyped sa)

@0 saWhnfConv : StableAnnotation Γ u v a → ReducesTo Γ u w → Γ ⊢ v ≅ᵀᵐ u
saWhnfConv sa red = ht-whnf-conv (saHead sa) red

@0 sa-refl : ∀ {Γ : Context α} {u : Term α} {a : Type α} →
  Γ ⊢ u ∶ a → StableAnnotation Γ u u a
sa-refl d = mkStableAnn (typedAnn-refl d) ht-refl

@0 sa-trans : ∀ {Γ : Context α} {u₁ u₂ u₃ : Term α} {a : Type α} →
  StableAnnotation Γ u₁ u₂ a → StableAnnotation Γ u₂ u₃ a → StableAnnotation Γ u₁ u₃ a
sa-trans p q = mkStableAnn (typedAnn-trans (saTyped p) (saTyped q))
                           (ht-trans (saHead p) (saHead q))

@0 sa-wrap : ∀ {Γ : Context α} {u u' : Term α} {a : Type α} →
  (Γ ⊢ annotationLevel (typeSort a) ∶ levelType) →
  WfType Γ a →
  StableAnnotation Γ u u' a →
  StableAnnotation Γ u (TAnn u' a) a
sa-wrap {a = a} dl wa sa =
  mkStableAnn (typedAnn-wrap dl wa (saTyped sa)) (ht-wrap a (saHead sa))

@0 sa-conv : ∀ {Γ : Context α} {u u' : Term α} {a b : Type α} →
  StableAnnotation Γ u u' a → Γ ⊢ a ≅ᵀ b → StableAnnotation Γ u u' b
sa-conv sa cv = mkStableAnn (typedAnn-conv (saTyped sa) cv) (saHead sa)

-- Wrapping an application head in a well-formed TAnn produces a StableAnnotation!
@0 sa-app-wrap-head : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α}
  {b : Type α} {c : Type (α ▸ x)} {u v : Term α} →
  (Γ ⊢ annotationLevel k ∶ levelType) →
  WfType Γ (El k (TPi q x b c)) →
  (Γ ⊢ u ∶ El k (TPi q x b c)) →
  (Γ ⊢ v ∶ b) →
  StableAnnotation Γ (TApp u v) (TApp (TAnn u (El k (TPi q x b c))) v) (substTop (singScope Γ) v c)
sa-app-wrap-head {q = q} {x = x} {k = k} {b = b} {c = c} {u = u} {v = v} dl wPi du dv =
  mkStableAnn (typedAnn-app-head (typedAnn-wrap dl wPi (typedAnn-refl du)) dv)
              (ht-app-head u v (El k (TPi q x b c)))
