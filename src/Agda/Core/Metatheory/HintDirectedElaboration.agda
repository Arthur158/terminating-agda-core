{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.ConversionElaboration
open import Agda.Core.Metatheory.AnnotationDiscovery

-- | Part XIII: Executable Hint-Directed Elaboration & Plan Discovery (Level P3).
--
-- Resolves C08 Limitation E (Level P3): provides a genuinely executable
-- (NON-`@0`) runtime elaborator `elaborateWithHints` and plan generator
-- `discoverPlan` that inspect the syntax of `Term α` via `requiresHeadAnnotation`
-- and insert `TAnn` wrappers ONLY when a check-only introduction head
-- (`TLam`, `TDataCon`, `TRecCon`) appears in an inference position (`TApp` head,
-- `TLet` bound term, `TProj` target), or when an explicit conversion hint
-- `hWrap` is requested.
--
-- Crucially, `ElabHints` supplies only local type hints (NEVER the target
-- elaborated term and NEVER `GenCheck` derivations).
module Agda.Core.Metatheory.HintDirectedElaboration
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α : Scope Name

-- =========================================================================
-- 1. Executable (non-erased!) local type-hint structure
-- =========================================================================

data ElabHints : ∀ {@0 α : Scope Name} → Set where
  hNone : ElabHints {α = α}
  hWrap : (a : Type α) → ElabHints {α = α} → ElabHints {α = α}
  hApp  : Maybe (Type α) → ElabHints {α = α} → ElabHints {α = α} → ElabHints {α = α}
  hLam  : (∀ {@0 y : Name} → ElabHints {α = α ▸ y}) → ElabHints {α = α}
  hLet  : Maybe (Type α) → ElabHints {α = α} → (∀ {@0 y : Name} → ElabHints {α = α ▸ y}) → ElabHints {α = α}
  hProj : Maybe (Type α) → ElabHints {α = α} → ElabHints {α = α}
  hLSuc : ElabHints {α = α} → ElabHints {α = α}
  hLMax : ElabHints {α = α} → ElabHints {α = α} → ElabHints {α = α}

-- =========================================================================
-- 2. Executable hint-directed elaborator using `requiresHeadAnnotation`
-- =========================================================================

maybeWrapHead : Maybe (Type α) → Term α → Term α → Term α
maybeWrapHead (Just ty) orig elab =
  if requiresHeadAnnotation orig then TAnn elab ty else elab
maybeWrapHead Nothing _ elab = elab

elaborateWithHints : ElabHints {α = α} → Term α → Term α
elaborateWithHints hNone             u            = u
elaborateWithHints (hWrap a h)       u            = TAnn (elaborateWithHints h u) a
elaborateWithHints (hApp mty hu hv)  (TApp u v)   =
  TApp (maybeWrapHead mty u (elaborateWithHints hu u)) (elaborateWithHints hv v)
elaborateWithHints (hApp _ _ _)      u            = u
elaborateWithHints (hLam h)          (TLam x u)   = TLam x (elaborateWithHints (h {y = x}) u)
elaborateWithHints (hLam _)          u            = u
elaborateWithHints (hLet mty hu hv)  (TLet x u v) =
  TLet x (maybeWrapHead mty u (elaborateWithHints hu u)) (elaborateWithHints (hv {y = x}) v)
elaborateWithHints (hLet _ _ _)      u            = u
elaborateWithHints (hProj mty hu)    (TProj u f)  =
  TProj (maybeWrapHead mty u (elaborateWithHints hu u)) f
elaborateWithHints (hProj _ _)       u            = u
elaborateWithHints (hLSuc h)         (TLSuc u)    = TLSuc (elaborateWithHints h u)
elaborateWithHints (hLSuc _)         u            = u
elaborateWithHints (hLMax hu hv)     (TLMax u v)  =
  TLMax (elaborateWithHints hu u) (elaborateWithHints hv v)
elaborateWithHints (hLMax _ _)       u            = u

-- Executable AnnotationPlan discovery using `requiresHeadAnnotation`.
maybeWrapPlan : Maybe (Type α) → Term α → AnnotationPlan {α = α} → AnnotationPlan {α = α}
maybeWrapPlan (Just ty) orig p =
  if requiresHeadAnnotation orig then pWrap ty p else p
maybeWrapPlan Nothing _ p = p

discoverPlan : ElabHints {α = α} → Term α → AnnotationPlan {α = α}
discoverPlan hNone             _            = pKeep
discoverPlan (hWrap a h)       u            = pWrap a (discoverPlan h u)
discoverPlan (hApp mty hu hv)  (TApp u v)   =
  pApp (maybeWrapPlan mty u (discoverPlan hu u)) (discoverPlan hv v)
discoverPlan (hApp _ _ _)      _            = pKeep
discoverPlan (hLam _)          _            = pKeep
discoverPlan (hLet mty hu _)   (TLet _ u _) =
  pLet (maybeWrapPlan mty u (discoverPlan hu u)) (λ {_} → pKeep)
discoverPlan (hLet _ _ _)      _            = pKeep
discoverPlan (hProj mty hu)    (TProj u _)  =
  pProj (maybeWrapPlan mty u (discoverPlan hu u))
discoverPlan (hProj _ _)       _            = pKeep
discoverPlan (hLSuc h)         (TLSuc u)    = pLSuc (discoverPlan h u)
discoverPlan (hLSuc _)         _            = pKeep
discoverPlan (hLMax hu hv)     (TLMax u v)  = pLMax (discoverPlan hu u) (discoverPlan hv v)
discoverPlan (hLMax _ _)       _            = pKeep

-- =========================================================================
-- 3. Unconditional Structural & Behavioral Properties
-- =========================================================================

@0 maybeWrapHead-annotated : ∀ (mty : Maybe (Type α)) {u u' : Term α} →
  AnnotatedTerm u u' → AnnotatedTerm u (maybeWrapHead mty u u')
maybeWrapHead-annotated Nothing   p = p
maybeWrapHead-annotated (Just ty) {u = u} p with requiresHeadAnnotation u
... | True  = atWrap ty p
... | False = p

@0 elaborateWithHints-annotated : (h : ElabHints {α = α}) (u : Term α) →
  AnnotatedTerm u (elaborateWithHints h u)
elaborateWithHints-annotated hNone            u            = annTerm-refl u
elaborateWithHints-annotated (hWrap a h)      u            = atWrap a (elaborateWithHints-annotated h u)
elaborateWithHints-annotated (hApp mty hu hv) (TApp u v)   =
  atApp (maybeWrapHead-annotated mty (elaborateWithHints-annotated hu u))
        (elaborateWithHints-annotated hv v)
elaborateWithHints-annotated (hApp _ _ _)     u@(TVar _)   = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TDef _)   = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TData _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TRec _ _) = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TDataCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TRecCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TLam _ _) = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TProj _ _) = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TCase _ _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TPi _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TSort _)  = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     TLevel       = atLevel
elaborateWithHints-annotated (hApp _ _ _)     TLZero       = atLZero
elaborateWithHints-annotated (hApp _ _ _)     u@(TLSuc _)  = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TLMax _ _) = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TPrimTy _) = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TLit _)   = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TLet _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hApp _ _ _)     u@(TAnn _ _) = annTerm-refl u
elaborateWithHints-annotated (hLam h)         (TLam x u)   = atLam (elaborateWithHints-annotated (h {y = x}) u)
elaborateWithHints-annotated (hLam _)         u@(TVar _)   = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TDef _)   = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TData _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TRec _ _) = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TDataCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TRecCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TApp _ _) = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TProj _ _) = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TCase _ _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TPi _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TSort _)  = annTerm-refl u
elaborateWithHints-annotated (hLam _)         TLevel       = atLevel
elaborateWithHints-annotated (hLam _)         TLZero       = atLZero
elaborateWithHints-annotated (hLam _)         u@(TLSuc _)  = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TLMax _ _) = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TPrimTy _) = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TLit _)   = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TLet _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLam _)         u@(TAnn _ _) = annTerm-refl u
elaborateWithHints-annotated (hLet mty hu hv) (TLet x u v) =
  atLet (maybeWrapHead-annotated mty (elaborateWithHints-annotated hu u))
        (elaborateWithHints-annotated (hv {y = x}) v)
elaborateWithHints-annotated (hLet _ _ _)     u@(TVar _)   = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TDef _)   = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TData _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TRec _ _) = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TDataCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TRecCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TLam _ _) = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TApp _ _) = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TProj _ _) = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TCase _ _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TPi _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TSort _)  = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     TLevel       = atLevel
elaborateWithHints-annotated (hLet _ _ _)     TLZero       = atLZero
elaborateWithHints-annotated (hLet _ _ _)     u@(TLSuc _)  = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TLMax _ _) = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TPrimTy _) = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TLit _)   = annTerm-refl u
elaborateWithHints-annotated (hLet _ _ _)     u@(TAnn _ _) = annTerm-refl u
elaborateWithHints-annotated (hProj mty hu)   (TProj u f)  =
  atProj f (maybeWrapHead-annotated mty (elaborateWithHints-annotated hu u))
elaborateWithHints-annotated (hProj _ _)      u@(TVar _)   = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TDef _)   = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TData _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TRec _ _) = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TDataCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TRecCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TLam _ _) = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TApp _ _) = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TCase _ _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TPi _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TSort _)  = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      TLevel       = atLevel
elaborateWithHints-annotated (hProj _ _)      TLZero       = atLZero
elaborateWithHints-annotated (hProj _ _)      u@(TLSuc _)  = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TLMax _ _) = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TPrimTy _) = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TLit _)   = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TLet _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hProj _ _)      u@(TAnn _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc h)        (TLSuc u)    = atLSuc (elaborateWithHints-annotated h u)
elaborateWithHints-annotated (hLSuc _)        u@(TVar _)   = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TDef _)   = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TData _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TRec _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TDataCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TRecCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TLam _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TApp _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TProj _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TCase _ _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TPi _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TSort _)  = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        TLevel       = atLevel
elaborateWithHints-annotated (hLSuc _)        TLZero       = atLZero
elaborateWithHints-annotated (hLSuc _)        u@(TLMax _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TPrimTy _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TLit _)   = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TLet _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLSuc _)        u@(TAnn _ _) = annTerm-refl u
elaborateWithHints-annotated (hLMax hu hv)    (TLMax u v)  =
  atLMax (elaborateWithHints-annotated hu u) (elaborateWithHints-annotated hv v)
elaborateWithHints-annotated (hLMax _ _)      u@(TVar _)   = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TDef _)   = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TData _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TRec _ _) = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TDataCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TRecCon _ _) = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TLam _ _) = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TApp _ _) = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TProj _ _) = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TCase _ _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TPi _ _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TSort _)  = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      TLevel       = atLevel
elaborateWithHints-annotated (hLMax _ _)      TLZero       = atLZero
elaborateWithHints-annotated (hLMax _ _)      u@(TLSuc _)  = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TPrimTy _) = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TLit _)   = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TLet _ _ _) = annTerm-refl u
elaborateWithHints-annotated (hLMax _ _)      u@(TAnn _ _) = annTerm-refl u

@0 elaborateWithHints-strip : (h : ElabHints {α = α}) (u : Term α) →
  stripTerm (elaborateWithHints h u) ≡ stripTerm u
elaborateWithHints-strip h u = annotatedTerm-strip (elaborateWithHints-annotated h u)

@0 discoverPlan-annotated : (h : ElabHints {α = α}) (u : Term α) →
  AnnotatedTerm u (applyPlan (discoverPlan h u) u)
discoverPlan-annotated h u = applyPlan-annotated (discoverPlan h u) u

@0 discoverPlan-strip : (h : ElabHints {α = α}) (u : Term α) →
  stripTerm (applyPlan (discoverPlan h u) u) ≡ stripTerm u
discoverPlan-strip h u = applyPlan-strip (discoverPlan h u) u

-- Zero-waste guarantee: when the head of an application is already synthesizable,
-- `discoverPlan` and `elaborateWithHints` insert ZERO `TAnn` wrappers even when
-- a hint is supplied!
@0 discoverPlan-no-waste-app : ∀ (ty : Type α) (u v : Term α) →
  requiresHeadAnnotation u ≡ False →
  discoverPlan (hApp (Just ty) hNone hNone) (TApp u v) ≡ pApp pKeep pKeep
discoverPlan-no-waste-app ty u v eq with requiresHeadAnnotation u
discoverPlan-no-waste-app _ _ _ refl | False = refl

@0 elaborateWithHints-no-waste-app : ∀ (ty : Type α) (u v : Term α) →
  requiresHeadAnnotation u ≡ False →
  elaborateWithHints (hApp (Just ty) hNone hNone) (TApp u v) ≡ TApp u v
elaborateWithHints-no-waste-app ty u v eq with requiresHeadAnnotation u
elaborateWithHints-no-waste-app _ _ _ refl | False = refl

-- Exact insertion on check-only heads (TLam, TDataCon, TRecCon):
@0 discoverPlan-inserts-on-lam : ∀ (ty : Type α) (@0 x : Name) (body : Term (α ▸ x)) (v : Term α) →
  discoverPlan (hApp (Just ty) hNone hNone) (TApp (TLam x body) v) ≡ pApp (pWrap ty pKeep) pKeep
discoverPlan-inserts-on-lam _ _ _ _ = refl

@0 elaborateWithHints-inserts-on-lam : ∀ (ty : Type α) (@0 x : Name) (body : Term (α ▸ x)) (v : Term α) →
  elaborateWithHints (hApp (Just ty) hNone hNone) (TApp (TLam x body) v) ≡ TApp (TAnn (TLam x body) ty) v
elaborateWithHints-inserts-on-lam _ _ _ _ = refl

-- =========================================================================
-- 4. Soundness & Public `checkType` Completeness
-- =========================================================================

@0 ValidHints : (Γ : Context α) (h : ElabHints {α = α}) (u : Term α) (a : Type α) → Set
ValidHints Γ h u a = GenCheck Γ (elaborateWithHints h u) a

@0 elaborateWithHints-sound : ∀ {Γ : Context α} (h : ElabHints {α = α}) {u : Term α} {a : Type α} →
  ValidHints Γ h u a → ElaboratedCheck Γ u a
elaborateWithHints-sound h {u = u} chk =
  mkElabCheck (elaborateWithHints h u) (elaborateWithHints-annotated h u) chk

@0 elaborateWithHints-public : (rs : Singleton sig) →
  ∀ {Γ : Context α} (h : ElabHints {α = α}) {u : Term α} {a : Type α} →
  ValidHints Γ h u a → GenForm Γ a → GenLevel Γ (typeSort a) →
  EventuallyOk rs (λ _ → checkType Γ (elaborateWithHints h u) a)
elaborateWithHints-public rs h chk formA levA =
  elabCheck-public rs (elaborateWithHints-sound h chk) formA levA
