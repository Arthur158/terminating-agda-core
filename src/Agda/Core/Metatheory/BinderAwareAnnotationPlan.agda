{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.AnnotationDiscovery

-- | Part II (1/2): Binder-Aware Executable Annotation Plan (`TermPlan`).
--
-- Resolves the scope-polymorphic binder obstruction in C09's `AnnotationPlan`
-- (where `pLam`/`pLet` quantified over `∀ {@0 y : Name} → ...`, preventing
-- executable discovery from inspecting a concrete `TLam x body` or `TLet x u v`).
--
-- `TermPlan u` is indexed by `@0 u : Term α`:
--   * Zero erased data at runtime (`@0 u` is purely a compile-time index).
--   * Exact scope alignment under `TLam x u` and `TLet x u v` with NO
--     name-equality assumptions, NO function extensionality, and NO postulates.
--   * Fully backward-compatible with C09's `AnnotationPlan` via
--     `embedAnnotationPlan` and `embedAnnotationPlan-compat`.
module Agda.Core.Metatheory.BinderAwareAnnotationPlan
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

-- =========================================================================
-- 1. Term-indexed executable annotation plan (ZERO erased runtime data!)
-- =========================================================================

data TermPlan : ∀ {@0 α : Scope Name} → @0 Term α → Set where
  tpKeep : ∀ {@0 u : Term α} → TermPlan u
  tpWrap : ∀ {@0 u : Term α} (a : Type α) → TermPlan u → TermPlan u
  tpApp  : ∀ {@0 u v : Term α} → TermPlan u → TermPlan v → TermPlan (TApp u v)
  tpLam  : ∀ {@0 x : Name} {@0 u : Term (α ▸ x)} → TermPlan u → TermPlan (TLam x u)
  tpLet  : ∀ {@0 x : Name} {@0 u : Term α} {@0 v : Term (α ▸ x)} →
           TermPlan u → TermPlan v → TermPlan (TLet x u v)
  tpProj : ∀ {@0 rn : NameRec} {@0 u : Term α} {@0 f : NameProj rn} →
           TermPlan u → TermPlan (TProj {rn = rn} u f)
  tpLSuc : ∀ {@0 u : Term α} → TermPlan u → TermPlan (TLSuc u)
  tpLMax : ∀ {@0 u v : Term α} → TermPlan u → TermPlan v → TermPlan (TLMax u v)

-- Exact number of `TAnn` wrappers specified by a `TermPlan`.
termPlanInsertCount : ∀ {@0 u : Term α} → TermPlan u → Nat
termPlanInsertCount tpKeep       = zero
termPlanInsertCount (tpWrap _ p) = suc (termPlanInsertCount p)
termPlanInsertCount (tpApp p q)  = termPlanInsertCount p + termPlanInsertCount q
termPlanInsertCount (tpLam p)    = termPlanInsertCount p
termPlanInsertCount (tpLet p q)  = termPlanInsertCount p + termPlanInsertCount q
termPlanInsertCount (tpProj p)   = termPlanInsertCount p
termPlanInsertCount (tpLSuc p)   = termPlanInsertCount p
termPlanInsertCount (tpLMax p q) = termPlanInsertCount p + termPlanInsertCount q

-- Executable (non-`@0`) application of a `TermPlan` to its term!
applyTermPlan : (u : Term α) → TermPlan u → Term α
applyTermPlan u            tpKeep       = u
applyTermPlan u            (tpWrap a p) = TAnn (applyTermPlan u p) a
applyTermPlan (TApp u v)   (tpApp p q)  = TApp (applyTermPlan u p) (applyTermPlan v q)
applyTermPlan (TLam x u)   (tpLam p)    = TLam x (applyTermPlan u p)
applyTermPlan (TLet x u v) (tpLet p q)  = TLet x (applyTermPlan u p) (applyTermPlan v q)
applyTermPlan (TProj u f)  (tpProj p)   = TProj (applyTermPlan u p) f
applyTermPlan (TLSuc u)    (tpLSuc p)   = TLSuc (applyTermPlan u p)
applyTermPlan (TLMax u v)  (tpLMax p q) = TLMax (applyTermPlan u p) (applyTermPlan v q)

-- =========================================================================
-- 2. Unconditional Structural & Source-Fidelity Theorems
-- =========================================================================

@0 applyTermPlan-annotated : (u : Term α) (p : TermPlan u) →
  AnnotatedTerm u (applyTermPlan u p)
applyTermPlan-annotated u            tpKeep       = annTerm-refl u
applyTermPlan-annotated u            (tpWrap a p) = atWrap a (applyTermPlan-annotated u p)
applyTermPlan-annotated (TApp u v)   (tpApp p q)  = atApp (applyTermPlan-annotated u p) (applyTermPlan-annotated v q)
applyTermPlan-annotated (TLam _ u)   (tpLam p)    = atLam (applyTermPlan-annotated u p)
applyTermPlan-annotated (TLet _ u v) (tpLet p q)  = atLet (applyTermPlan-annotated u p) (applyTermPlan-annotated v q)
applyTermPlan-annotated (TProj u f)  (tpProj p)   = atProj f (applyTermPlan-annotated u p)
applyTermPlan-annotated (TLSuc u)    (tpLSuc p)   = atLSuc (applyTermPlan-annotated u p)
applyTermPlan-annotated (TLMax u v)  (tpLMax p q) = atLMax (applyTermPlan-annotated u p) (applyTermPlan-annotated v q)

@0 applyTermPlan-strip : (u : Term α) (p : TermPlan u) →
  stripTerm (applyTermPlan u p) ≡ stripTerm u
applyTermPlan-strip u p = annotatedTerm-strip (applyTermPlan-annotated u p)

-- =========================================================================
-- 3. Compatibility Embedding from C09's `AnnotationPlan`
-- =========================================================================

embedAnnotationPlan : AnnotationPlan {α = α} → (u : Term α) → TermPlan u
embedAnnotationPlan pKeep       _            = tpKeep
embedAnnotationPlan (pWrap a p) u            = tpWrap a (embedAnnotationPlan p u)
embedAnnotationPlan (pApp p q)  (TApp u v)   = tpApp (embedAnnotationPlan p u) (embedAnnotationPlan q v)
embedAnnotationPlan (pApp _ _)  _            = tpKeep
embedAnnotationPlan (pLam p)    (TLam x u)   = tpLam (embedAnnotationPlan (p {y = x}) u)
embedAnnotationPlan (pLam _)    _            = tpKeep
embedAnnotationPlan (pLet p q)  (TLet x u v) = tpLet (embedAnnotationPlan p u) (embedAnnotationPlan (q {y = x}) v)
embedAnnotationPlan (pLet _ _)  _            = tpKeep
embedAnnotationPlan (pProj p)   (TProj u _)  = tpProj (embedAnnotationPlan p u)
embedAnnotationPlan (pProj _)   _            = tpKeep
embedAnnotationPlan (pLSuc p)   (TLSuc u)    = tpLSuc (embedAnnotationPlan p u)
embedAnnotationPlan (pLSuc _)   _            = tpKeep
embedAnnotationPlan (pLMax p q) (TLMax u v)  = tpLMax (embedAnnotationPlan p u) (embedAnnotationPlan q v)
embedAnnotationPlan (pLMax _ _) _            = tpKeep

@0 embedAnnotationPlan-compat : (p : AnnotationPlan {α = α}) (u : Term α) →
  applyTermPlan u (embedAnnotationPlan p u) ≡ applyPlan p u
embedAnnotationPlan-compat pKeep       _            = refl
embedAnnotationPlan-compat (pWrap a p) u            = cong (λ t → TAnn t a) (embedAnnotationPlan-compat p u)
embedAnnotationPlan-compat (pApp p q)  (TApp u v)   =
  cong₂ TApp (embedAnnotationPlan-compat p u) (embedAnnotationPlan-compat q v)
embedAnnotationPlan-compat (pApp _ _)  (TVar _)     = refl
embedAnnotationPlan-compat (pApp _ _)  (TDef _)     = refl
embedAnnotationPlan-compat (pApp _ _)  (TData _ _ _) = refl
embedAnnotationPlan-compat (pApp _ _)  (TRec _ _)   = refl
embedAnnotationPlan-compat (pApp _ _)  (TDataCon _ _) = refl
embedAnnotationPlan-compat (pApp _ _)  (TRecCon _ _) = refl
embedAnnotationPlan-compat (pApp _ _)  (TLam _ _)   = refl
embedAnnotationPlan-compat (pApp _ _)  (TProj _ _)  = refl
embedAnnotationPlan-compat (pApp _ _)  (TCase _ _ _ _ _) = refl
embedAnnotationPlan-compat (pApp _ _)  (TPi _ _ _ _) = refl
embedAnnotationPlan-compat (pApp _ _)  (TSort _)    = refl
embedAnnotationPlan-compat (pApp _ _)  TLevel       = refl
embedAnnotationPlan-compat (pApp _ _)  TLZero       = refl
embedAnnotationPlan-compat (pApp _ _)  (TLSuc _)    = refl
embedAnnotationPlan-compat (pApp _ _)  (TLMax _ _)  = refl
embedAnnotationPlan-compat (pApp _ _)  (TPrimTy _)  = refl
embedAnnotationPlan-compat (pApp _ _)  (TLit _)     = refl
embedAnnotationPlan-compat (pApp _ _)  (TLet _ _ _) = refl
embedAnnotationPlan-compat (pApp _ _)  (TAnn _ _)   = refl
embedAnnotationPlan-compat (pLam p)    (TLam x u)   = cong (TLam x) (embedAnnotationPlan-compat (p {y = x}) u)
embedAnnotationPlan-compat (pLam _)    (TVar _)     = refl
embedAnnotationPlan-compat (pLam _)    (TDef _)     = refl
embedAnnotationPlan-compat (pLam _)    (TData _ _ _) = refl
embedAnnotationPlan-compat (pLam _)    (TRec _ _)   = refl
embedAnnotationPlan-compat (pLam _)    (TDataCon _ _) = refl
embedAnnotationPlan-compat (pLam _)    (TRecCon _ _) = refl
embedAnnotationPlan-compat (pLam _)    (TApp _ _)   = refl
embedAnnotationPlan-compat (pLam _)    (TProj _ _)  = refl
embedAnnotationPlan-compat (pLam _)    (TCase _ _ _ _ _) = refl
embedAnnotationPlan-compat (pLam _)    (TPi _ _ _ _) = refl
embedAnnotationPlan-compat (pLam _)    (TSort _)    = refl
embedAnnotationPlan-compat (pLam _)    TLevel       = refl
embedAnnotationPlan-compat (pLam _)    TLZero       = refl
embedAnnotationPlan-compat (pLam _)    (TLSuc _)    = refl
embedAnnotationPlan-compat (pLam _)    (TLMax _ _)  = refl
embedAnnotationPlan-compat (pLam _)    (TPrimTy _)  = refl
embedAnnotationPlan-compat (pLam _)    (TLit _)     = refl
embedAnnotationPlan-compat (pLam _)    (TLet _ _ _) = refl
embedAnnotationPlan-compat (pLam _)    (TAnn _ _)   = refl
embedAnnotationPlan-compat (pLet p q)  (TLet x u v) =
  cong₂ (TLet x) (embedAnnotationPlan-compat p u) (embedAnnotationPlan-compat (q {y = x}) v)
embedAnnotationPlan-compat (pLet _ _)  (TVar _)     = refl
embedAnnotationPlan-compat (pLet _ _)  (TDef _)     = refl
embedAnnotationPlan-compat (pLet _ _)  (TData _ _ _) = refl
embedAnnotationPlan-compat (pLet _ _)  (TRec _ _)   = refl
embedAnnotationPlan-compat (pLet _ _)  (TDataCon _ _) = refl
embedAnnotationPlan-compat (pLet _ _)  (TRecCon _ _) = refl
embedAnnotationPlan-compat (pLet _ _)  (TLam _ _)   = refl
embedAnnotationPlan-compat (pLet _ _)  (TApp _ _)   = refl
embedAnnotationPlan-compat (pLet _ _)  (TProj _ _)  = refl
embedAnnotationPlan-compat (pLet _ _)  (TCase _ _ _ _ _) = refl
embedAnnotationPlan-compat (pLet _ _)  (TPi _ _ _ _) = refl
embedAnnotationPlan-compat (pLet _ _)  (TSort _)    = refl
embedAnnotationPlan-compat (pLet _ _)  TLevel       = refl
embedAnnotationPlan-compat (pLet _ _)  TLZero       = refl
embedAnnotationPlan-compat (pLet _ _)  (TLSuc _)    = refl
embedAnnotationPlan-compat (pLet _ _)  (TLMax _ _)  = refl
embedAnnotationPlan-compat (pLet _ _)  (TPrimTy _)  = refl
embedAnnotationPlan-compat (pLet _ _)  (TLit _)     = refl
embedAnnotationPlan-compat (pLet _ _)  (TAnn _ _)   = refl
embedAnnotationPlan-compat (pProj p)   (TProj u f)  = cong (λ t → TProj t f) (embedAnnotationPlan-compat p u)
embedAnnotationPlan-compat (pProj _)   (TVar _)     = refl
embedAnnotationPlan-compat (pProj _)   (TDef _)     = refl
embedAnnotationPlan-compat (pProj _)   (TData _ _ _) = refl
embedAnnotationPlan-compat (pProj _)   (TRec _ _)   = refl
embedAnnotationPlan-compat (pProj _)   (TDataCon _ _) = refl
embedAnnotationPlan-compat (pProj _)   (TRecCon _ _) = refl
embedAnnotationPlan-compat (pProj _)   (TLam _ _)   = refl
embedAnnotationPlan-compat (pProj _)   (TApp _ _)   = refl
embedAnnotationPlan-compat (pProj _)   (TCase _ _ _ _ _) = refl
embedAnnotationPlan-compat (pProj _)   (TPi _ _ _ _) = refl
embedAnnotationPlan-compat (pProj _)   (TSort _)    = refl
embedAnnotationPlan-compat (pProj _)   TLevel       = refl
embedAnnotationPlan-compat (pProj _)   TLZero       = refl
embedAnnotationPlan-compat (pProj _)   (TLSuc _)    = refl
embedAnnotationPlan-compat (pProj _)   (TLMax _ _)  = refl
embedAnnotationPlan-compat (pProj _)   (TPrimTy _)  = refl
embedAnnotationPlan-compat (pProj _)   (TLit _)     = refl
embedAnnotationPlan-compat (pProj _)   (TLet _ _ _) = refl
embedAnnotationPlan-compat (pProj _)   (TAnn _ _)   = refl
embedAnnotationPlan-compat (pLSuc p)   (TLSuc u)    = cong TLSuc (embedAnnotationPlan-compat p u)
embedAnnotationPlan-compat (pLSuc _)   (TVar _)     = refl
embedAnnotationPlan-compat (pLSuc _)   (TDef _)     = refl
embedAnnotationPlan-compat (pLSuc _)   (TData _ _ _) = refl
embedAnnotationPlan-compat (pLSuc _)   (TRec _ _)   = refl
embedAnnotationPlan-compat (pLSuc _)   (TDataCon _ _) = refl
embedAnnotationPlan-compat (pLSuc _)   (TRecCon _ _) = refl
embedAnnotationPlan-compat (pLSuc _)   (TLam _ _)   = refl
embedAnnotationPlan-compat (pLSuc _)   (TApp _ _)   = refl
embedAnnotationPlan-compat (pLSuc _)   (TProj _ _)  = refl
embedAnnotationPlan-compat (pLSuc _)   (TCase _ _ _ _ _) = refl
embedAnnotationPlan-compat (pLSuc _)   (TPi _ _ _ _) = refl
embedAnnotationPlan-compat (pLSuc _)   (TSort _)    = refl
embedAnnotationPlan-compat (pLSuc _)   TLevel       = refl
embedAnnotationPlan-compat (pLSuc _)   TLZero       = refl
embedAnnotationPlan-compat (pLSuc _)   (TLMax _ _)  = refl
embedAnnotationPlan-compat (pLSuc _)   (TPrimTy _)  = refl
embedAnnotationPlan-compat (pLSuc _)   (TLit _)     = refl
embedAnnotationPlan-compat (pLSuc _)   (TLet _ _ _) = refl
embedAnnotationPlan-compat (pLSuc _)   (TAnn _ _)   = refl
embedAnnotationPlan-compat (pLMax p q) (TLMax u v)  =
  cong₂ TLMax (embedAnnotationPlan-compat p u) (embedAnnotationPlan-compat q v)
embedAnnotationPlan-compat (pLMax _ _) (TVar _)     = refl
embedAnnotationPlan-compat (pLMax _ _) (TDef _)     = refl
embedAnnotationPlan-compat (pLMax _ _) (TData _ _ _) = refl
embedAnnotationPlan-compat (pLMax _ _) (TRec _ _)   = refl
embedAnnotationPlan-compat (pLMax _ _) (TDataCon _ _) = refl
embedAnnotationPlan-compat (pLMax _ _) (TRecCon _ _) = refl
embedAnnotationPlan-compat (pLMax _ _) (TLam _ _)   = refl
embedAnnotationPlan-compat (pLMax _ _) (TApp _ _)   = refl
embedAnnotationPlan-compat (pLMax _ _) (TProj _ _)  = refl
embedAnnotationPlan-compat (pLMax _ _) (TCase _ _ _ _ _) = refl
embedAnnotationPlan-compat (pLMax _ _) (TPi _ _ _ _) = refl
embedAnnotationPlan-compat (pLMax _ _) (TSort _)    = refl
embedAnnotationPlan-compat (pLMax _ _) TLevel       = refl
embedAnnotationPlan-compat (pLMax _ _) TLZero       = refl
embedAnnotationPlan-compat (pLMax _ _) (TLSuc _)    = refl
embedAnnotationPlan-compat (pLMax _ _) (TPrimTy _)  = refl
embedAnnotationPlan-compat (pLMax _ _) (TLit _)     = refl
embedAnnotationPlan-compat (pLMax _ _) (TLet _ _ _) = refl
embedAnnotationPlan-compat (pLMax _ _) (TAnn _ _)   = refl
