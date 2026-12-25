{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.AnnotationDiscovery using (requiresHeadAnnotation)
open import Agda.Core.Metatheory.HintDirectedElaboration
  using (ElabHints; hNone; hWrap; hApp; hLam; hLet; hProj; hLSuc; hLMax;
         maybeWrapHead; elaborateWithHints)
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan

-- | Part II (2/2): Complete Binder-Aware Executable Plan Discovery & Coherence.
--
-- Repairs the C09 binder disagreement (`BinderHintBoundary.lambda-plan-skips-body`
-- and `let-plan-skips-body`) by discovering a binder-aware `TermPlan u` across
-- ALL hint constructors — including `hLam` and `hLet` bodies — and proving the
-- unconditional general coherence theorem:
--
--   `discovery-coherence : ∀ (h : ElabHints) (u : Term α) →
--      applyDiscoveredPlan h u ≡ elaborateWithHints h u`
--
-- Zero postulates, zero function extensionality, zero erased runtime access!
module Agda.Core.Metatheory.ExecutablePlanCoherence
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

-- =========================================================================
-- 1. Executable Binder-Aware Plan Discovery (`discoverPlanComplete`)
-- =========================================================================

maybeWrapTermPlan : Maybe (Type α) → (u : Term α) → TermPlan u → TermPlan u
maybeWrapTermPlan (Just ty) u p =
  if requiresHeadAnnotation u then tpWrap ty p else p
maybeWrapTermPlan Nothing _ p = p

discoverPlanComplete : ElabHints {α = α} → (u : Term α) → TermPlan u
discoverPlanComplete hNone             _            = tpKeep
discoverPlanComplete (hWrap a h)       u            = tpWrap a (discoverPlanComplete h u)
discoverPlanComplete (hApp mty hu hv)  (TApp u v)   =
  tpApp (maybeWrapTermPlan mty u (discoverPlanComplete hu u)) (discoverPlanComplete hv v)
discoverPlanComplete (hApp _ _ _)      _            = tpKeep
discoverPlanComplete (hLam h)          (TLam x u)   =
  tpLam (discoverPlanComplete (h {y = x}) u)
discoverPlanComplete (hLam _)          _            = tpKeep
discoverPlanComplete (hLet mty hu hv)  (TLet x u v) =
  tpLet (maybeWrapTermPlan mty u (discoverPlanComplete hu u)) (discoverPlanComplete (hv {y = x}) v)
discoverPlanComplete (hLet _ _ _)      _            = tpKeep
discoverPlanComplete (hProj mty hu)    (TProj u _)  =
  tpProj (maybeWrapTermPlan mty u (discoverPlanComplete hu u))
discoverPlanComplete (hProj _ _)       _            = tpKeep
discoverPlanComplete (hLSuc h)         (TLSuc u)    = tpLSuc (discoverPlanComplete h u)
discoverPlanComplete (hLSuc _)         _            = tpKeep
discoverPlanComplete (hLMax hu hv)     (TLMax u v)  =
  tpLMax (discoverPlanComplete hu u) (discoverPlanComplete hv v)
discoverPlanComplete (hLMax _ _)       _            = tpKeep

-- Genuinely computes and applies the discovered `TermPlan u`!
applyDiscoveredPlan : ElabHints {α = α} → Term α → Term α
applyDiscoveredPlan h u = applyTermPlan u (discoverPlanComplete h u)

-- =========================================================================
-- 2. GENERAL COHERENCE THEOREM (`discovery-coherence`)
-- =========================================================================

private
  @0 maybeWrapTermPlan-coherence : ∀ (mty : Maybe (Type α)) (u : Term α) (p : TermPlan u) {u' : Term α} →
    applyTermPlan u p ≡ u' →
    applyTermPlan u (maybeWrapTermPlan mty u p) ≡ maybeWrapHead mty u u'
  maybeWrapTermPlan-coherence Nothing _ _ eq = eq
  maybeWrapTermPlan-coherence (Just ty) u p eq with requiresHeadAnnotation u
  ... | True  = cong (λ t → TAnn t ty) eq
  ... | False = eq

@0 discovery-coherence : (h : ElabHints {α = α}) (u : Term α) →
  applyDiscoveredPlan h u ≡ elaborateWithHints h u
discovery-coherence hNone             _            = refl
discovery-coherence (hWrap a h)       u            =
  cong (λ t → TAnn t a) (discovery-coherence h u)
discovery-coherence (hApp mty hu hv)  (TApp u v)   =
  cong₂ TApp
    (maybeWrapTermPlan-coherence mty u (discoverPlanComplete hu u) (discovery-coherence hu u))
    (discovery-coherence hv v)
discovery-coherence (hApp _ _ _)      (TVar _)     = refl
discovery-coherence (hApp _ _ _)      (TDef _)     = refl
discovery-coherence (hApp _ _ _)      (TData _ _ _) = refl
discovery-coherence (hApp _ _ _)      (TRec _ _)   = refl
discovery-coherence (hApp _ _ _)      (TDataCon _ _) = refl
discovery-coherence (hApp _ _ _)      (TRecCon _ _) = refl
discovery-coherence (hApp _ _ _)      (TLam _ _)   = refl
discovery-coherence (hApp _ _ _)      (TProj _ _)  = refl
discovery-coherence (hApp _ _ _)      (TCase _ _ _ _ _) = refl
discovery-coherence (hApp _ _ _)      (TPi _ _ _ _) = refl
discovery-coherence (hApp _ _ _)      (TSort _)    = refl
discovery-coherence (hApp _ _ _)      TLevel       = refl
discovery-coherence (hApp _ _ _)      TLZero       = refl
discovery-coherence (hApp _ _ _)      (TLSuc _)    = refl
discovery-coherence (hApp _ _ _)      (TLMax _ _)  = refl
discovery-coherence (hApp _ _ _)      (TPrimTy _)  = refl
discovery-coherence (hApp _ _ _)      (TLit _)     = refl
discovery-coherence (hApp _ _ _)      (TLet _ _ _) = refl
discovery-coherence (hApp _ _ _)      (TAnn _ _)   = refl
discovery-coherence (hLam h)          (TLam x u)   =
  cong (TLam x) (discovery-coherence (h {y = x}) u)
discovery-coherence (hLam _)          (TVar _)     = refl
discovery-coherence (hLam _)          (TDef _)     = refl
discovery-coherence (hLam _)          (TData _ _ _) = refl
discovery-coherence (hLam _)          (TRec _ _)   = refl
discovery-coherence (hLam _)          (TDataCon _ _) = refl
discovery-coherence (hLam _)          (TRecCon _ _) = refl
discovery-coherence (hLam _)          (TApp _ _)   = refl
discovery-coherence (hLam _)          (TProj _ _)  = refl
discovery-coherence (hLam _)          (TCase _ _ _ _ _) = refl
discovery-coherence (hLam _)          (TPi _ _ _ _) = refl
discovery-coherence (hLam _)          (TSort _)    = refl
discovery-coherence (hLam _)          TLevel       = refl
discovery-coherence (hLam _)          TLZero       = refl
discovery-coherence (hLam _)          (TLSuc _)    = refl
discovery-coherence (hLam _)          (TLMax _ _)  = refl
discovery-coherence (hLam _)          (TPrimTy _)  = refl
discovery-coherence (hLam _)          (TLit _)     = refl
discovery-coherence (hLam _)          (TLet _ _ _) = refl
discovery-coherence (hLam _)          (TAnn _ _)   = refl
discovery-coherence (hLet mty hu hv)  (TLet x u v) =
  cong₂ (TLet x)
    (maybeWrapTermPlan-coherence mty u (discoverPlanComplete hu u) (discovery-coherence hu u))
    (discovery-coherence (hv {y = x}) v)
discovery-coherence (hLet _ _ _)      (TVar _)     = refl
discovery-coherence (hLet _ _ _)      (TDef _)     = refl
discovery-coherence (hLet _ _ _)      (TData _ _ _) = refl
discovery-coherence (hLet _ _ _)      (TRec _ _)   = refl
discovery-coherence (hLet _ _ _)      (TDataCon _ _) = refl
discovery-coherence (hLet _ _ _)      (TRecCon _ _) = refl
discovery-coherence (hLet _ _ _)      (TLam _ _)   = refl
discovery-coherence (hLet _ _ _)      (TApp _ _)   = refl
discovery-coherence (hLet _ _ _)      (TProj _ _)  = refl
discovery-coherence (hLet _ _ _)      (TCase _ _ _ _ _) = refl
discovery-coherence (hLet _ _ _)      (TPi _ _ _ _) = refl
discovery-coherence (hLet _ _ _)      (TSort _)    = refl
discovery-coherence (hLet _ _ _)      TLevel       = refl
discovery-coherence (hLet _ _ _)      TLZero       = refl
discovery-coherence (hLet _ _ _)      (TLSuc _)    = refl
discovery-coherence (hLet _ _ _)      (TLMax _ _)  = refl
discovery-coherence (hLet _ _ _)      (TPrimTy _)  = refl
discovery-coherence (hLet _ _ _)      (TLit _)     = refl
discovery-coherence (hLet _ _ _)      (TAnn _ _)   = refl
discovery-coherence (hProj mty hu)    (TProj u f)  =
  cong (λ t → TProj t f)
    (maybeWrapTermPlan-coherence mty u (discoverPlanComplete hu u) (discovery-coherence hu u))
discovery-coherence (hProj _ _)       (TVar _)     = refl
discovery-coherence (hProj _ _)       (TDef _)     = refl
discovery-coherence (hProj _ _)       (TData _ _ _) = refl
discovery-coherence (hProj _ _)       (TRec _ _)   = refl
discovery-coherence (hProj _ _)       (TDataCon _ _) = refl
discovery-coherence (hProj _ _)       (TRecCon _ _) = refl
discovery-coherence (hProj _ _)       (TLam _ _)   = refl
discovery-coherence (hProj _ _)       (TApp _ _)   = refl
discovery-coherence (hProj _ _)       (TCase _ _ _ _ _) = refl
discovery-coherence (hProj _ _)       (TPi _ _ _ _) = refl
discovery-coherence (hProj _ _)       (TSort _)    = refl
discovery-coherence (hProj _ _)       TLevel       = refl
discovery-coherence (hProj _ _)       TLZero       = refl
discovery-coherence (hProj _ _)       (TLSuc _)    = refl
discovery-coherence (hProj _ _)       (TLMax _ _)  = refl
discovery-coherence (hProj _ _)       (TPrimTy _)  = refl
discovery-coherence (hProj _ _)       (TLit _)     = refl
discovery-coherence (hProj _ _)       (TLet _ _ _) = refl
discovery-coherence (hProj _ _)       (TAnn _ _)   = refl
discovery-coherence (hLSuc h)         (TLSuc u)    = cong TLSuc (discovery-coherence h u)
discovery-coherence (hLSuc _)         (TVar _)     = refl
discovery-coherence (hLSuc _)         (TDef _)     = refl
discovery-coherence (hLSuc _)         (TData _ _ _) = refl
discovery-coherence (hLSuc _)         (TRec _ _)   = refl
discovery-coherence (hLSuc _)         (TDataCon _ _) = refl
discovery-coherence (hLSuc _)         (TRecCon _ _) = refl
discovery-coherence (hLSuc _)         (TLam _ _)   = refl
discovery-coherence (hLSuc _)         (TApp _ _)   = refl
discovery-coherence (hLSuc _)         (TProj _ _)  = refl
discovery-coherence (hLSuc _)         (TCase _ _ _ _ _) = refl
discovery-coherence (hLSuc _)         (TPi _ _ _ _) = refl
discovery-coherence (hLSuc _)         (TSort _)    = refl
discovery-coherence (hLSuc _)         TLevel       = refl
discovery-coherence (hLSuc _)         TLZero       = refl
discovery-coherence (hLSuc _)         (TLMax _ _)  = refl
discovery-coherence (hLSuc _)         (TPrimTy _)  = refl
discovery-coherence (hLSuc _)         (TLit _)     = refl
discovery-coherence (hLSuc _)         (TLet _ _ _) = refl
discovery-coherence (hLSuc _)         (TAnn _ _)   = refl
discovery-coherence (hLMax hu hv)     (TLMax u v)  =
  cong₂ TLMax (discovery-coherence hu u) (discovery-coherence hv v)
discovery-coherence (hLMax _ _)       (TVar _)     = refl
discovery-coherence (hLMax _ _)       (TDef _)     = refl
discovery-coherence (hLMax _ _)       (TData _ _ _) = refl
discovery-coherence (hLMax _ _)       (TRec _ _)   = refl
discovery-coherence (hLMax _ _)       (TDataCon _ _) = refl
discovery-coherence (hLMax _ _)       (TRecCon _ _) = refl
discovery-coherence (hLMax _ _)       (TLam _ _)   = refl
discovery-coherence (hLMax _ _)       (TApp _ _)   = refl
discovery-coherence (hLMax _ _)       (TProj _ _)  = refl
discovery-coherence (hLMax _ _)       (TCase _ _ _ _ _) = refl
discovery-coherence (hLMax _ _)       (TPi _ _ _ _) = refl
discovery-coherence (hLMax _ _)       (TSort _)    = refl
discovery-coherence (hLMax _ _)       TLevel       = refl
discovery-coherence (hLMax _ _)       TLZero       = refl
discovery-coherence (hLMax _ _)       (TLSuc _)    = refl
discovery-coherence (hLMax _ _)       (TPrimTy _)  = refl
discovery-coherence (hLMax _ _)       (TLit _)     = refl
discovery-coherence (hLMax _ _)       (TLet _ _ _) = refl
discovery-coherence (hLMax _ _)       (TAnn _ _)   = refl

-- =========================================================================
-- 3. Unconditional Annotation & Strip Corollaries
-- =========================================================================

@0 applyDiscoveredPlan-annotated : (h : ElabHints {α = α}) (u : Term α) →
  AnnotatedTerm u (applyDiscoveredPlan h u)
applyDiscoveredPlan-annotated h u = applyTermPlan-annotated u (discoverPlanComplete h u)

@0 applyDiscoveredPlan-strip : (h : ElabHints {α = α}) (u : Term α) →
  stripTerm (applyDiscoveredPlan h u) ≡ stripTerm u
applyDiscoveredPlan-strip h u = applyTermPlan-strip u (discoverPlanComplete h u)

-- Direct repair of C09's `BinderHintBoundary` counterexamples!
@0 discovery-lam-body-fixed : ∀ (h : ∀ {@0 y : Name} → ElabHints {α = α ▸ y})
  (@0 x : Name) (body : Term (α ▸ x)) →
  applyDiscoveredPlan (hLam h) (TLam x body) ≡ TLam x (elaborateWithHints (h {y = x}) body)
discovery-lam-body-fixed h x body = discovery-coherence (hLam h) (TLam x body)

@0 discovery-let-body-fixed : ∀ (mty : Maybe (Type α)) (hu : ElabHints {α = α})
  (hv : ∀ {@0 y : Name} → ElabHints {α = α ▸ y})
  (@0 x : Name) (u : Term α) (v : Term (α ▸ x)) →
  applyDiscoveredPlan (hLet mty hu hv) (TLet x u v)
    ≡ TLet x (maybeWrapHead mty u (elaborateWithHints hu u)) (elaborateWithHints (hv {y = x}) v)
discovery-let-body-fixed mty hu hv x u v = discovery-coherence (hLet mty hu hv) (TLet x u v)

@0 discovery-no-waste-app : ∀ (ty : Type α) (hu hv : ElabHints {α = α}) (u v : Term α) →
  requiresHeadAnnotation u ≡ False →
  discoverPlanComplete (hApp (Just ty) hu hv) (TApp u v)
    ≡ tpApp (discoverPlanComplete hu u) (discoverPlanComplete hv v)
discovery-no-waste-app _ _ _ u _ eq with requiresHeadAnnotation u
discovery-no-waste-app _ _ _ _ _ refl | False = refl
