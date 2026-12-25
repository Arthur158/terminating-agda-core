{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Checkers.Converter using (synEqType)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.AnnotationDiscovery using (requiresHeadAnnotation)
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan

-- | Part X (P3): Executable Runtime Bidirectional Hint & Plan Inference.
--
-- Provides a genuinely executable (NON-`@0`) runtime algorithm
-- `inferTermPlan : Fuel → Context α → (u : Term α) → Type α → Maybe (TermPlan u)`
-- (plus `inferSynthType : Fuel → Context α → Term α → Maybe (Type α)`) that
-- automatically synthesizes missing `TAnn` wrappers WITHOUT user-supplied
-- `ElabHints` on a useful bidirectional fragment, including:
--   * Variables, global definitions, constants, literals, existing annotations
--   * Level successor & maximum (`TLSuc`, `TLMax`)
--   * Lambda expressions checked against an expected `TPi` type
--   * Unannotated beta-redexes `(λ x → body) v` where `v` has a synthesizable
--     domain type `dom` and expected result type `res`, automatically inferring
--     the missing non-dependent Pi annotation `dom → res`!
--   * Applications with synthesizable heads (`TApp u v` when `u` synthesizes `TPi`)
--   * Let expressions with synthesizable bound terms (`TLet x u v`)
--   * Nested lambda and let expressions
--
-- Explicitly returns `Nothing` outside the inferable fragment (e.g., an
-- unannotated let-bound lambda `let f = (λ x → ...) in ...` whose domain and
-- codomain types are undetermined by syntax alone).
--
-- Proves:
--   * `inferTermPlan-annotated` (UNCONDITIONAL: any inferred plan satisfies `AnnotatedTerm`)
--   * `inferTermPlan-strip`     (UNCONDITIONAL: stripped syntax is preserved)
--   * `infer-beta-redex-example` (executable runtime inference on `(λ x → lzero) lzero`!)
module Agda.Core.Metatheory.ExecutableHintInference
  {{@0 globals : Globals}} {{sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

-- =========================================================================
-- 1. Executable Runtime Type Synthesis & Plan Inference (NON-`@0`!)
-- =========================================================================

inferSynthType : Fuel → Context α → Term α → Maybe (Type α)
inferTermPlan  : Fuel → Context α → (u : Term α) → Type α → Maybe (TermPlan u)

inferSynthType None           _ _            = Nothing
inferSynthType (More {{_}})   Γ (TVar v)     = Just (lookupVar Γ v)
inferSynthType (More {{_}})   _ (TDef f)     = Just (getType sig f)
inferSynthType (More {{_}})   _ TLevel       = Just (sortType levelSort)
inferSynthType (More {{_}})   _ TLZero       = Just levelType
inferSynthType (More {{_}})   _ (TLSuc _)    = Just levelType
inferSynthType (More {{_}})   _ (TLMax _ _)  = Just levelType
inferSynthType (More {{_}})   _ (TPrimTy _)  = Just (sortType levelSort)
inferSynthType (More {{_}})   _ (TLit l)     = Just (El levelSort (TPrimTy (litType l)))
inferSynthType (More {{_}})   _ (TAnn _ a)   = Just a
inferSynthType (More {{_}})   _ (TSort (SInf n))     = Just (sortType (SInf (1 + n)))
inferSynthType (More {{_}})   _ (TSort (SPropInf n)) = Just (sortType (SInf (1 + n)))
inferSynthType (More {{_}})   _ (TSort (SSSetInf n)) = Just (sortType (SSSetInf (1 + n)))
inferSynthType (More {{_}})   _ (TSort (STyp l))     = Just (sortType (STyp (TLSuc l)))
inferSynthType (More {{_}})   _ (TSort (SProp l))    = Just (sortType (STyp (TLSuc l)))
inferSynthType (More {{_}})   _ (TSort (SSSet l))    = Just (sortType (SSSet (TLSuc l)))
inferSynthType (More {{fl}})  Γ (TApp u v)   =
  case inferSynthType fl Γ u of λ where
    (Just (El _ (TPi _ _ _ cod))) → Just (substTop (singScope Γ) v cod)
    _                             → Nothing
inferSynthType (More {{_}})   _ _            = Nothing

inferTermPlan None          _ _              _ = Nothing
inferTermPlan (More {{_}})  _ (TVar _)       _ = Just tpKeep
inferTermPlan (More {{_}})  _ (TDef _)       _ = Just tpKeep
inferTermPlan (More {{_}})  _ TLevel         _ = Just tpKeep
inferTermPlan (More {{_}})  _ TLZero         _ = Just tpKeep
inferTermPlan (More {{_}})  _ (TPrimTy _)    _ = Just tpKeep
inferTermPlan (More {{_}})  _ (TLit _)       _ = Just tpKeep
inferTermPlan (More {{_}})  _ (TAnn _ _)     _ = Just tpKeep
inferTermPlan (More {{_}})  _ (TSort _)      _ = Just tpKeep
inferTermPlan (More {{_}})  _ (TPi _ _ _ _)  _ = Just tpKeep
inferTermPlan (More {{fl}}) Γ (TLSuc u)      _ = tpLSuc <$> inferTermPlan fl Γ u levelType
inferTermPlan (More {{fl}}) Γ (TLMax u v)    _ =
  tpLMax <$> inferTermPlan fl Γ u levelType <*> inferTermPlan fl Γ v levelType
inferTermPlan (More {{fl}}) Γ (TLam x body) (El _ (TPi _ y dom cod)) =
  tpLam <$> inferTermPlan fl (Γ , x ∶ dom) body (renameTopType {x = y} {y = x} (singScope Γ) cod)
inferTermPlan (More {{_}})  _ (TLam _ _)     _ = Nothing
-- Automatic beta-redex annotation inference! Given `(λ x → body) v` at expected
-- type `res`, infer `dom` from `v`, build `piTy = dom → res`, infer `body`'s plan,
-- and wrap `(λ x → body)` in `tpWrap piTy`!
inferTermPlan (More {{fl}}) Γ (TApp (TLam x body) v) res =
  case inferSynthType fl Γ v of λ where
    Nothing    → Nothing
    (Just dom) →
      let wRes : Type (_ ▸ x)
          wRes = weakenType (subBindDrop {y = x} subRefl) res
          piTy : Type _
          piTy = El (piSort (typeSort dom) (typeSort wRes)) (TPi QOmega x dom wRes)
      in case inferTermPlan fl (Γ , x ∶ dom) body wRes of λ where
           Nothing      → Nothing
           (Just pBody) → Just (tpApp (tpWrap piTy (tpLam pBody)) tpKeep)
-- General application with synthesizable head (zero extra head `TAnn`!)
inferTermPlan (More {{fl}}) Γ (TApp u v) _ =
  case inferSynthType fl Γ u of λ where
    (Just (El _ (TPi _ _ dom _))) → tpApp tpKeep <$> inferTermPlan fl Γ v dom
    _                             → Nothing
-- Let expression with synthesizable bound term (zero extra bound `TAnn`!)
inferTermPlan (More {{fl}}) Γ (TLet x u v) res =
  case inferSynthType fl Γ u of λ where
    Nothing  → Nothing
    (Just a) →
      tpLet tpKeep <$> inferTermPlan fl (CtxLet Γ x u a) v (weakenType (subBindDrop {y = x} subRefl) res)
inferTermPlan (More {{_}}) _ _ _ = Nothing

-- Executable end-to-end elaboration by inferred plan!
elaborateByInference : Fuel → Context α → Term α → Type α → Maybe (Term α)
elaborateByInference fl Γ u a = applyTermPlan u <$> inferTermPlan fl Γ u a

-- =========================================================================
-- 2. Unconditional Fidelity & Behavioral Theorems
-- =========================================================================

@0 inferTermPlan-annotated : ∀ (fl : Fuel) (Γ : Context α) (u : Term α) (a : Type α) {p : TermPlan u} →
  inferTermPlan fl Γ u a ≡ Just p →
  AnnotatedTerm u (applyTermPlan u p)
inferTermPlan-annotated _ _ u _ {p} _ = applyTermPlan-annotated u p

@0 inferTermPlan-strip : ∀ (fl : Fuel) (Γ : Context α) (u : Term α) (a : Type α) {p : TermPlan u} →
  inferTermPlan fl Γ u a ≡ Just p →
  stripTerm (applyTermPlan u p) ≡ stripTerm u
inferTermPlan-strip _ _ u _ {p} _ = applyTermPlan-strip u p

-- Concrete runtime verification: on an unannotated beta-redex `(λ x → lzero) lzero`,
-- `inferTermPlan` with ZERO user hints AUTOMATICALLY infers the exact `TAnn` wrapper
-- with `piSort (STyp TLZero) (STyp TLZero) = STyp (TLMax TLZero TLZero)`!
@0 infer-beta-redex-automatic : ∀ (fl : Fuel) (Γ : Context α) (@0 x : Name) →
  let u = TApp (TLam x TLZero) TLZero
      expectedPi = El (STyp (TLMax TLZero TLZero)) (TPi QOmega x levelType levelType)
  in elaborateByInference (More {{More {{fl}}}}) Γ u levelType
       ≡ Just (TApp (TAnn (TLam x TLZero) expectedPi) TLZero)
infer-beta-redex-automatic _ _ _ = refl

-- Boundary: an unannotated let-bound lambda `let f = (λ x → lzero) in lzero` has
-- no expected Pi type for `f`, so `inferTermPlan` cleanly returns `Nothing`!
@0 infer-let-lam-returns-nothing : ∀ (fl : Fuel) (Γ : Context α) (@0 f x : Name) →
  inferTermPlan (More {{More {{fl}}}}) Γ (TLet f (TLam x TLZero) TLZero) levelType ≡ Nothing
infer-let-lam-returns-nothing _ _ _ _ = refl
