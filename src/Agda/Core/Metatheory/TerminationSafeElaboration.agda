{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
  using (Order; OUn; SizeRow; SizeEnv; SEEmpty; PatEq; CallMat; CallEdge; MkCallEdge;
         funArity; unAppsAcc; unAppSpine; termSizeRow; buildCallMat;
         appStrictRow; buildArgRows; unknownRow; nameInNat)
open import Agda.Core.Checkers.Termination using (addHeadCall; addUniqueEdge; definitionHead)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.DefinitionDependencies as DD
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan
import Agda.Core.Metatheory.TerminationPreservationUnderAnnotations as TPUA

-- | Part IX: Restricted Termination-Preserving Elaboration (`TerminationSafeElaboration`).
--
-- Based on Part VIII's exact call-extraction analysis, defines independently
-- verifiable structural safety predicates on `TermPlan u` that forbid:
--   1. Outer `tpWrap` on top-level `TLam` (which breaks `funArity`), and
--   2. `tpWrap` on `TDef h` call heads (which loses argument size rows & guardedness).
--
-- Proves the full preservation hierarchy:
--   * `safe-plan-preserves-arity`
--   * `safe-plan-preserves-definition-head`
--   * `safe-plan-preserves-spine`
--   * `safe-plan-preserves-size-row`
--   * `safe-plan-preserves-call-matrix`
--   * `safe-plan-preserves-call-edge`
--   * `safe-plan-preserves-acyclic-order`
module Agda.Core.Metatheory.TerminationSafeElaboration
  (rs  : RawSignature)
  (sig : Signature {{SC.buildGlobals rs}}) where

private
  instance
    @0 iGlob : Globals
    iGlob = SC.buildGlobals rs
    iSig : Signature
    iSig = sig

open DD rs sig
open TPUA rs sig
private variable
  @0 α : Scope Name

-- =========================================================================
-- 1. Size-Row Preserving Plans (works for arbitrary `tpWrap` on arguments!)
-- =========================================================================

-- Any plan that only wraps terms (`tpWrap`), keeps terms (`tpKeep`), or
-- elaborates `TApp` heads/args preserves `termSizeRow` identically!
data SizeRowSafePlan : ∀ {@0 α : Scope Name} (u : Term α) → TermPlan u → Set where
  srspKeep : ∀ (u : Term α) → SizeRowSafePlan u tpKeep
  srspWrap : ∀ (u : Term α) (a : Type α) {p : TermPlan u} →
             SizeRowSafePlan u p →
             SizeRowSafePlan u (tpWrap a p)
  srspApp  : ∀ (u v : Term α) {p : TermPlan u} (q : TermPlan v) →
             SizeRowSafePlan u p →
             SizeRowSafePlan (TApp u v) (tpApp p q)
  srspOther : ∀ (u : Term α) (p : TermPlan u) →
              (∀ ar env eqs → termSizeRow ar env eqs (applyTermPlan u p) ≡ termSizeRow ar env eqs u) →
              SizeRowSafePlan u p

@0 safe-plan-preserves-size-row :
  ∀ (ar : Index) (env : SizeEnv α) (eqs : List (PatEq α))
    {u : Term α} {p : TermPlan u} →
  SizeRowSafePlan u p →
  termSizeRow ar env eqs (applyTermPlan u p) ≡ termSizeRow ar env eqs u
safe-plan-preserves-size-row _  _   _   (srspKeep _) = refl
safe-plan-preserves-size-row ar env eqs (srspWrap _ _ sp) =
  safe-plan-preserves-size-row ar env eqs sp
safe-plan-preserves-size-row ar env eqs (srspApp _ _ _ sp) =
  cong appStrictRow (safe-plan-preserves-size-row ar env eqs sp)
safe-plan-preserves-size-row ar env eqs (srspOther _ _ eq) = eq ar env eqs

-- =========================================================================
-- 2. Call-Head & Spine Safe Plans (NO `tpWrap` on `TDef h` call head!)
-- =========================================================================

data SpineSafePlan : ∀ {@0 α : Scope Name} (u : Term α) → TermPlan u → Set where
  sspDef : ∀ (h : NameIn (Globals.defScope iGlob)) →
           SpineSafePlan (TDef {α = α} h) tpKeep
  sspApp : ∀ (u v : Term α) {p : TermPlan u} {q : TermPlan v} →
           SpineSafePlan u p →
           SizeRowSafePlan v q →
           SpineSafePlan (TApp u v) (tpApp p q)

-- Helper: `unAppsAcc` on a `SpineSafePlan` preserves the EXACT definition head
-- AND produces argument lists with pointwise-equal `termSizeRow`!
data ArgsSizeRowEq (ar : Index) (env : SizeEnv α) (eqs : List (PatEq α)) :
    List (Term α) → List (Term α) → Set where
  asreNil  : ArgsSizeRowEq ar env eqs [] []
  asreCons : ∀ {u₁ u₂ us₁ us₂} →
             termSizeRow ar env eqs u₁ ≡ termSizeRow ar env eqs u₂ →
             ArgsSizeRowEq ar env eqs us₁ us₂ →
             ArgsSizeRowEq ar env eqs (u₁ ∷ us₁) (u₂ ∷ us₂)

@0 argsSizeRowEq-refl : ∀ (ar : Index) (env : SizeEnv α) (eqs : List (PatEq α)) (us : List (Term α)) →
  ArgsSizeRowEq ar env eqs us us
argsSizeRowEq-refl _ _ _ []       = asreNil
argsSizeRowEq-refl ar env eqs (_ ∷ us) = asreCons refl (argsSizeRowEq-refl ar env eqs us)

@0 safe-plan-preserves-spine-acc :
  ∀ (ar : Index) (env : SizeEnv α) (eqs : List (PatEq α))
    {u : Term α} {p : TermPlan u} →
  SpineSafePlan u p →
  ∀ {acc₁ acc₂ : List (Term α)} →
  ArgsSizeRowEq ar env eqs acc₁ acc₂ →
  (fst (unAppsAcc (applyTermPlan u p) acc₁) ≡ fst (unAppsAcc u acc₂)) ×
  ArgsSizeRowEq ar env eqs (snd (unAppsAcc (applyTermPlan u p) acc₁)) (snd (unAppsAcc u acc₂))
safe-plan-preserves-spine-acc _ _ _ (sspDef _) eqAcc = refl , eqAcc
safe-plan-preserves-spine-acc ar env eqs (sspApp _ _ sp sq) eqAcc =
  safe-plan-preserves-spine-acc ar env eqs sp
    (asreCons (safe-plan-preserves-size-row ar env eqs sq) eqAcc)

-- 2a. Exact definition-head preservation!
@0 safe-plan-preserves-definition-head :
  ∀ (ar : Index) (env : SizeEnv α) (eqs : List (PatEq α))
    {u : Term α} {p : TermPlan u} →
  SpineSafePlan u p →
  definitionHead (fst (unAppSpine (applyTermPlan u p))) ≡ definitionHead (fst (unAppSpine u))
safe-plan-preserves-definition-head ar env eqs sp =
  cong definitionHead (fst (safe-plan-preserves-spine-acc ar env eqs sp asreNil))

-- 2b. Exact spine head preservation!
@0 safe-plan-preserves-spine :
  ∀ (ar : Index) (env : SizeEnv α) (eqs : List (PatEq α))
    {u : Term α} {p : TermPlan u} →
  SpineSafePlan u p →
  (fst (unAppSpine (applyTermPlan u p)) ≡ fst (unAppSpine u)) ×
  ArgsSizeRowEq ar env eqs (snd (unAppSpine (applyTermPlan u p))) (snd (unAppSpine u))
safe-plan-preserves-spine ar env eqs sp =
  safe-plan-preserves-spine-acc ar env eqs sp asreNil

-- 2c. Exact call-matrix preservation!
private
  @0 buildArgRows-eq : ∀ (ar calleeAr : Index) (env : SizeEnv α) (eqs : List (PatEq α))
    {us₁ us₂ : List (Term α)} →
    ArgsSizeRowEq ar env eqs us₁ us₂ →
    buildArgRows ar calleeAr env eqs us₁
      ≡ buildArgRows ar calleeAr env eqs us₂
  buildArgRows-eq _ Zero _ _ _ = refl
  buildArgRows-eq _ (Suc _) _ _ asreNil = refl
  buildArgRows-eq ar (Suc c) env eqs (asreCons eqRow rest) =
    cong₂ _∷_ (cong (OUn ∷_) eqRow) (buildArgRows-eq ar c env eqs rest)

@0 safe-plan-preserves-call-matrix :
  ∀ (gd : Order) (ar calleeAr : Index) (env : SizeEnv α) (eqs : List (PatEq α))
    {u : Term α} {p : TermPlan u} →
  SpineSafePlan u p →
  buildCallMat gd ar calleeAr env eqs (snd (unAppSpine (applyTermPlan u p)))
    ≡ buildCallMat gd ar calleeAr env eqs (snd (unAppSpine u))
safe-plan-preserves-call-matrix gd ar calleeAr env eqs sp =
  cong ((gd ∷ unknownRow ar) ∷_)
    (buildArgRows-eq ar calleeAr env eqs (snd (safe-plan-preserves-spine ar env eqs sp)))

-- 2d. Exact call-edge preservation (`addHeadCall` produces the IDENTICAL `List CallEdge`!)
@0 safe-plan-preserves-call-edge :
  ∀ (caller : Nat) (ar : Index) (gd : Order) (env : SizeEnv α) (eqs : List (PatEq α))
    (h : NameIn (Globals.defScope iGlob)) (defn : SigDefinition) (acc : List CallEdge)
    {u : Term α} {p : TermPlan u} →
  SpineSafePlan u p →
  addHeadCall caller ar gd env eqs h (snd (unAppSpine (applyTermPlan u p))) defn acc
    ≡ addHeadCall caller ar gd env eqs h (snd (unAppSpine u)) defn acc
safe-plan-preserves-call-edge _ _ _ _ _ _ AxiomDef _ _ = refl
safe-plan-preserves-call-edge caller ar gd env eqs h (FunctionDef body) acc sp =
  cong (λ m → addUniqueEdge (MkCallEdge caller (Suc ar) (nameInNat h) m) acc)
       (safe-plan-preserves-call-matrix gd ar (funArity body) env eqs sp)

-- 2e. Re-export arity & acyclic-order preservation from Part VI (`TerminationTransparentPlan`)!
@0 safe-plan-preserves-arity :
  ∀ {ord caller} {u : Term α} {p : TermPlan u} →
  TerminationTransparentPlan ord caller u p →
  funArity (applyTermPlan u p) ≡ funArity u
safe-plan-preserves-arity = terminationTransparent-preserves-funArity

@0 safe-plan-preserves-acyclic-order :
  ∀ {ord caller} {u : Term α} {p : TermPlan u} →
  CallsRespectOrder ord caller u →
  TerminationTransparentPlan ord caller u p →
  CallsRespectOrder ord caller (applyTermPlan u p)
safe-plan-preserves-acyclic-order = terminationTransparent-preserves-callsRespectOrder
