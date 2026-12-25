{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge using (GenCheck)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.ConversionElaboration

-- | Part XII: Direction-Sensitive Annotation Discovery & Executable Annotation Plans.
--
-- Explicitly separates:
--   A. Proof-directed elaboration (`DerivationElaboration`), which inspects
--      erased declarative typing derivations (`@0 Γ ⊢ u ∶ a`).
--   B. Executable plan-directed elaboration (`AnnotationPlan`, `applyPlan`),
--      which runs at runtime on ordinary `Term α` values without any erased
--      typing derivations!
--
-- Proves unconditionally:
--   * `requiresHeadAnnotation` classifies check-only introduction heads
--     (`TLam`, `TDataCon`, `TRecCon`) vs directly synthesizable heads.
--   * `applyPlan-annotated : (p : AnnotationPlan α) (u : Term α) → AnnotatedTerm u (applyPlan p u)`
--   * `applyPlan-strip     : (p : AnnotationPlan α) (u : Term α) → stripTerm (applyPlan p u) ≡ stripTerm u`
module Agda.Core.Metatheory.AnnotationDiscovery
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α : Scope Name

-- =========================================================================
-- 1. Executable bidirectional head classifier
-- =========================================================================

data BidirMode : Set where
  InferMode : BidirMode
  CheckMode : BidirMode

-- Returns True iff `u` is a check-only introduction form that MUST be wrapped
-- in `TAnn` before appearing in an inference position (e.g., `inferType`,
-- `TApp` head, `TLet` bound term, `TProj` target, `TCase` scrutinee).
requiresHeadAnnotation : Term α → Bool
requiresHeadAnnotation (TLam _ _)     = True
requiresHeadAnnotation (TDataCon _ _) = True
requiresHeadAnnotation (TRecCon _ _)  = True
requiresHeadAnnotation _              = False

-- =========================================================================
-- 2. Executable (non-erased!) AnnotationPlan & applyPlan
-- =========================================================================

-- A runtime plan specifying where to insert `TAnn` wrappers into a `Term α`.
data AnnotationPlan : ∀ {@0 α : Scope Name} → Set where
  pKeep : AnnotationPlan {α = α}
  pWrap : (a : Type α) → AnnotationPlan {α = α} → AnnotationPlan {α = α}
  pApp  : AnnotationPlan {α = α} → AnnotationPlan {α = α} → AnnotationPlan {α = α}
  pLam  : (∀ {@0 y : Name} → AnnotationPlan {α = α ▸ y}) → AnnotationPlan {α = α}
  pLet  : AnnotationPlan {α = α} → (∀ {@0 y : Name} → AnnotationPlan {α = α ▸ y}) → AnnotationPlan {α = α}
  pProj : AnnotationPlan {α = α} → AnnotationPlan {α = α}
  pLSuc : AnnotationPlan {α = α} → AnnotationPlan {α = α}
  pLMax : AnnotationPlan {α = α} → AnnotationPlan {α = α} → AnnotationPlan {α = α}

-- Exact number of `TAnn` wrappers specified by a plan.
planInsertCount : AnnotationPlan {α = α} → Nat
planInsertCount pKeep       = zero
planInsertCount (pWrap _ p) = suc (planInsertCount p)
planInsertCount (pApp p q)  = planInsertCount p + planInsertCount q
planInsertCount (pLam p)    = planInsertCount (p {y = "_"})
planInsertCount (pLet p q)  = planInsertCount p + planInsertCount (q {y = "_"})
planInsertCount (pProj p)   = planInsertCount p
planInsertCount (pLSuc p)   = planInsertCount p
planInsertCount (pLMax p q) = planInsertCount p + planInsertCount q

-- Executable application of an AnnotationPlan to a Term α.
-- If a structural plan node does not match the term constructor, it safely
-- leaves the term unchanged (preserving `AnnotatedTerm u (applyPlan p u)` unconditionally!).
applyPlan : AnnotationPlan {α = α} → Term α → Term α
applyPlan pKeep        u             = u
applyPlan (pWrap a p)  u             = TAnn (applyPlan p u) a
applyPlan (pApp p q)   (TApp u v)    = TApp (applyPlan p u) (applyPlan q v)
applyPlan (pApp _ _)   u             = u
applyPlan (pLam p)     (TLam x u)    = TLam x (applyPlan (p {y = x}) u)
applyPlan (pLam _)     u             = u
applyPlan (pLet p q)   (TLet x u v)  = TLet x (applyPlan p u) (applyPlan (q {y = x}) v)
applyPlan (pLet _ _)   u             = u
applyPlan (pProj p)    (TProj u f)   = TProj (applyPlan p u) f
applyPlan (pProj _)    u             = u
applyPlan (pLSuc p)    (TLSuc u)     = TLSuc (applyPlan p u)
applyPlan (pLSuc _)    u             = u
applyPlan (pLMax p q)  (TLMax u v)   = TLMax (applyPlan p u) (applyPlan q v)
applyPlan (pLMax _ _)  u             = u

-- =========================================================================
-- 3. Unconditional Structural & Source-Fidelity Correctness of applyPlan
-- =========================================================================

@0 applyPlan-annotated : (p : AnnotationPlan {α = α}) (u : Term α) →
  AnnotatedTerm u (applyPlan p u)
applyPlan-annotated pKeep       u            = annTerm-refl u
applyPlan-annotated (pWrap a p) u            = atWrap a (applyPlan-annotated p u)
applyPlan-annotated (pApp p q)  (TApp u v)   = atApp (applyPlan-annotated p u) (applyPlan-annotated q v)
applyPlan-annotated (pApp _ _)  u@(TVar _)   = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TDef _)   = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TData _ _ _) = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TRec _ _) = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TDataCon _ _) = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TRecCon _ _) = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TLam _ _) = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TProj _ _) = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TCase _ _ _ _ _) = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TPi _ _ _ _) = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TSort _)  = annTerm-refl u
applyPlan-annotated (pApp _ _)  TLevel       = atLevel
applyPlan-annotated (pApp _ _)  TLZero       = atLZero
applyPlan-annotated (pApp _ _)  u@(TLSuc _)  = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TLMax _ _) = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TPrimTy _) = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TLit _)   = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TLet _ _ _) = annTerm-refl u
applyPlan-annotated (pApp _ _)  u@(TAnn _ _) = annTerm-refl u
applyPlan-annotated (pLam p)    (TLam x u)   = atLam (applyPlan-annotated (p {y = x}) u)
applyPlan-annotated (pLam _)    u@(TVar _)   = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TDef _)   = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TData _ _ _) = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TRec _ _) = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TDataCon _ _) = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TRecCon _ _) = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TApp _ _) = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TProj _ _) = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TCase _ _ _ _ _) = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TPi _ _ _ _) = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TSort _)  = annTerm-refl u
applyPlan-annotated (pLam _)    TLevel       = atLevel
applyPlan-annotated (pLam _)    TLZero       = atLZero
applyPlan-annotated (pLam _)    u@(TLSuc _)  = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TLMax _ _) = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TPrimTy _) = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TLit _)   = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TLet _ _ _) = annTerm-refl u
applyPlan-annotated (pLam _)    u@(TAnn _ _) = annTerm-refl u
applyPlan-annotated (pLet p q)  (TLet x u v) = atLet (applyPlan-annotated p u) (applyPlan-annotated (q {y = x}) v)
applyPlan-annotated (pLet _ _)  u@(TVar _)   = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TDef _)   = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TData _ _ _) = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TRec _ _) = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TDataCon _ _) = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TRecCon _ _) = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TLam _ _) = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TApp _ _) = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TProj _ _) = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TCase _ _ _ _ _) = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TPi _ _ _ _) = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TSort _)  = annTerm-refl u
applyPlan-annotated (pLet _ _)  TLevel       = atLevel
applyPlan-annotated (pLet _ _)  TLZero       = atLZero
applyPlan-annotated (pLet _ _)  u@(TLSuc _)  = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TLMax _ _) = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TPrimTy _) = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TLit _)   = annTerm-refl u
applyPlan-annotated (pLet _ _)  u@(TAnn _ _) = annTerm-refl u
applyPlan-annotated (pProj p)   (TProj u f)  = atProj f (applyPlan-annotated p u)
applyPlan-annotated (pProj _)   u@(TVar _)   = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TDef _)   = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TData _ _ _) = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TRec _ _) = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TDataCon _ _) = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TRecCon _ _) = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TLam _ _) = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TApp _ _) = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TCase _ _ _ _ _) = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TPi _ _ _ _) = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TSort _)  = annTerm-refl u
applyPlan-annotated (pProj _)   TLevel       = atLevel
applyPlan-annotated (pProj _)   TLZero       = atLZero
applyPlan-annotated (pProj _)   u@(TLSuc _)  = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TLMax _ _) = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TPrimTy _) = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TLit _)   = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TLet _ _ _) = annTerm-refl u
applyPlan-annotated (pProj _)   u@(TAnn _ _) = annTerm-refl u
applyPlan-annotated (pLSuc p)   (TLSuc u)    = atLSuc (applyPlan-annotated p u)
applyPlan-annotated (pLSuc _)   u@(TVar _)   = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TDef _)   = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TData _ _ _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TRec _ _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TDataCon _ _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TRecCon _ _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TLam _ _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TApp _ _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TProj _ _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TCase _ _ _ _ _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TPi _ _ _ _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TSort _)  = annTerm-refl u
applyPlan-annotated (pLSuc _)   TLevel       = atLevel
applyPlan-annotated (pLSuc _)   TLZero       = atLZero
applyPlan-annotated (pLSuc _)   u@(TLMax _ _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TPrimTy _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TLit _)   = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TLet _ _ _) = annTerm-refl u
applyPlan-annotated (pLSuc _)   u@(TAnn _ _) = annTerm-refl u
applyPlan-annotated (pLMax p q) (TLMax u v)  = atLMax (applyPlan-annotated p u) (applyPlan-annotated q v)
applyPlan-annotated (pLMax _ _) u@(TVar _)   = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TDef _)   = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TData _ _ _) = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TRec _ _) = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TDataCon _ _) = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TRecCon _ _) = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TLam _ _) = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TApp _ _) = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TProj _ _) = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TCase _ _ _ _ _) = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TPi _ _ _ _) = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TSort _)  = annTerm-refl u
applyPlan-annotated (pLMax _ _) TLevel       = atLevel
applyPlan-annotated (pLMax _ _) TLZero       = atLZero
applyPlan-annotated (pLMax _ _) u@(TLSuc _)  = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TPrimTy _) = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TLit _)   = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TLet _ _ _) = annTerm-refl u
applyPlan-annotated (pLMax _ _) u@(TAnn _ _) = annTerm-refl u

@0 applyPlan-strip : (p : AnnotationPlan {α = α}) (u : Term α) →
  stripTerm (applyPlan p u) ≡ stripTerm u
applyPlan-strip p u = annotatedTerm-strip (applyPlan-annotated p u)

-- ValidAnnotationPlan: connects an executable plan `p` to GenCheck acceptance!
@0 ValidAnnotationPlan : (Γ : Context α) (p : AnnotationPlan {α = α}) (u : Term α) (a : Type α) → Set
ValidAnnotationPlan Γ p u a = GenCheck Γ (applyPlan p u) a

@0 validPlan-to-elaboratedCheck : ∀ {Γ : Context α} (p : AnnotationPlan {α = α})
  {u : Term α} {a : Type α} →
  ValidAnnotationPlan Γ p u a → ElaboratedCheck Γ u a
validPlan-to-elaboratedCheck p {u = u} chk =
  mkElabCheck (applyPlan p u) (applyPlan-annotated p u) chk
