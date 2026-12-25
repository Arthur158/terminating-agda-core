{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
  using (Order; OLt; OLe; OUn; SizeRow; SizeEnv; SEEmpty; SEExtend; PatEq;
         CallMat; CallEdge; MkCallEdge; funArity; unAppSpine; termSizeRow;
         buildCallMat; unknownRow)
open import Agda.Core.Checkers.Termination
  using (addHeadCall; addUniqueEdge; collectTermCallsF)
open import Agda.Core.TCM.TCM
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.RawScopeCompleteness using (lenL)
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan
open import Agda.Core.Metatheory.AnnotatedCallExtraction
import Agda.Core.Metatheory.TerminationSafeElaboration

-- | Part XI (3/3): Executable Call-Extraction & Termination-Safe Elaboration Audit.
--
-- Mechanically demonstrates every P0 / Parts VIII–IX finding on concrete
-- production `Checkers.Termination` executions:
--   1. Exact `collectTermCallsF` comparison on `TApp (TDef h) (TVar x)` vs
--      `TApp (TAnn (TDef h) levelType) (TVar x)` (accounting for extra fuel).
--   2. Structurally decreasing recursive call `TApp (TDef h) (TVar x)` with `OLt`:
--      a) `annotated-unary-matrix-conservative` (`MatWeaker`: local comparison).
--      b) `annotated-call-head-loses-strict-descent` (loss of precision:
--         unannotated matrix has `OLt`, annotated matrix has `OUn`!).
--   3. Guarded recursive call (`gd = OLt`):
--      `annotated-call-head-loses-guardedness` (guardedness drops to `OUn`!).
--   4. Annotation type containing a definition reference `TDef k`:
--      `annotation-type-adds-call-edge` (extra call edge `caller → k` emitted!).
--   5. Termination-safe elaboration (`SizeRowSafePlan` + `SpineSafePlan`) on a
--      recursive call with an ANNOTATED ARGUMENT `TApp (TDef h) (TAnn (TVar x) levelType)`:
--      `safe-plan-preserves-call-matrix` AND `safe-plan-preserves-call-edge`
--      (EXACT matrix & edge equality, NOT merely conservative!).
module Agda.Core.Metatheory.AnnotatedCallExtractionAudit
  (rs  : RawSignature)
  (sig : Signature {{SC.buildGlobals rs}}) where

private
  instance
    @0 iGlob : Globals
    iGlob = SC.buildGlobals rs
    iSig : Signature
    iSig = sig

open Agda.Core.Metatheory.TerminationSafeElaboration rs sig

-- =========================================================================
-- Audit 1: Exact `collectTermCallsF` on Unannotated vs Annotated Call Head
-- =========================================================================

@0 call-audit-01-exact-extraction :
  ∀ (fl : Fuel) (caller : Nat) (ar : Index) (gd : Order) {@0 α : Scope Name}
    (env : SizeEnv α) (eqs : List (PatEq α))
    (h : NameIn (Globals.defScope iGlob)) (x : NameIn α) (acc : List CallEdge) →
  (runTCM
    (collectTermCallsF {{fl = More {{More {{fl}}}}}} caller ar gd env eqs
      (TApp (TDef h) (TVar x)) acc)
    (MkTCEnv (sing sig) fl)
   ≡ Right (addHeadCall caller ar gd env eqs h (TVar x ∷ []) (getDefinition sig h) acc))
  ×
  (runTCM
    (collectTermCallsF {{fl = More {{More {{More {{More {{fl}}}}}}}}}} caller ar gd env eqs
      (TApp (TAnn (TDef h) levelType) (TVar x)) acc)
    (MkTCEnv (sing sig) fl)
   ≡ Right (addHeadCall caller ar OUn env eqs h [] (getDefinition sig h) acc))
call-audit-01-exact-extraction fl caller ar gd env eqs h x acc =
  unannotated-var-call-exact fl caller ar gd env eqs h x acc ,
  annotated-var-call-exact fl caller ar gd env eqs h x acc

-- =========================================================================
-- Audit 2: Structurally Decreasing Call — Conservative (Sound) Yet Strictly Weaker
-- =========================================================================

@0 call-audit-02a-conservative-sound :
  ∀ (gd : Order) (ar : Index) {@0 α : Scope Name}
    (env : SizeEnv α) (eqs : List (PatEq α)) (x : NameIn α) →
  lenL (termSizeRow ar env eqs (TVar x)) ≡ lenL (unknownRow ar) →
  MatWeaker
    (buildCallMat OUn ar (Suc Zero) env eqs [])
    (buildCallMat gd  ar (Suc Zero) env eqs (TVar x ∷ []))
call-audit-02a-conservative-sound gd ar env eqs x eqLen =
  annotated-unary-matrix-conservative gd ar env eqs x eqLen

@0 call-audit-02b-loses-strict-descent :
  ∀ {@0 x : Name} (gd : Order) →
  let env : SizeEnv (mempty ▸ x)
      env = SEExtend (OLt ∷ []) SEEmpty
      unannMat = buildCallMat gd  (Suc Zero) (Suc Zero) env [] (TVar (⟨ x ⟩ inHere) ∷ [])
      annMat   = buildCallMat OUn (Suc Zero) (Suc Zero) env [] []
  in annMat ≡ unannMat → ⊥
call-audit-02b-loses-strict-descent = annotated-call-head-loses-strict-descent

-- =========================================================================
-- Audit 3: Guarded Call — Guardedness Lost on Annotated Call Head
-- =========================================================================

@0 call-audit-03-loses-guardedness :
  ∀ (ar : Index) {@0 α : Scope Name}
    (env : SizeEnv α) (eqs : List (PatEq α)) (args : List (Term α)) →
  buildCallMat OUn ar Zero env eqs [] ≡ buildCallMat OLt ar Zero env eqs args → ⊥
call-audit-03-loses-guardedness ar env eqs args =
  annotated-call-head-loses-guardedness ar env eqs args

-- =========================================================================
-- Audit 4: Annotation Type Containing `TDef k` Adds Call Edge `caller → k`
-- =========================================================================

@0 call-audit-04-annotation-type-adds-edge :
  ∀ (fl : Fuel) (caller : Nat) (ar : Index) (gd : Order) {@0 α : Scope Name}
    (env : SizeEnv α) (eqs : List (PatEq α))
    (k : NameIn (Globals.defScope iGlob)) (bodyK : Term mempty) →
  getDefinition sig k ≡ FunctionDef bodyK →
  runTCM (collectTermCallsF {{fl = More {{fl}}}} caller ar gd env eqs TLZero []) (MkTCEnv (sing sig) fl)
    ≡ Right [] ×
  (runTCM (collectTermCallsF {{fl = More {{More {{More {{fl}}}}}}}} caller ar gd env eqs
      (TAnn TLZero (El (STyp (TDef k)) TLevel)) []) (MkTCEnv (sing sig) fl)
    ≡ Right [] → ⊥)
call-audit-04-annotation-type-adds-edge fl caller ar gd env eqs k bodyK eqK =
  annotation-type-adds-call-edge fl caller ar gd env eqs k bodyK eqK

-- =========================================================================
-- Audit 5: Safe Elaboration on Recursive Call Argument Preserves EXACT Matrix & Edge!
-- =========================================================================

private
  calleeArity : SigDefinition → Index
  calleeArity (FunctionDef body) = funArity body
  calleeArity AxiomDef           = Zero

@0 call-audit-05a-safe-arg-preserves-matrix :
  ∀ (ar : Index) (gd : Order) {@0 α : Scope Name}
    (env : SizeEnv α) (eqs : List (PatEq α))
    (h : NameIn (Globals.defScope iGlob)) (x : NameIn α) →
  let call : Term α
      call = TApp (TDef h) (TVar x)
      plan : TermPlan call
      plan = tpApp tpKeep (tpWrap levelType tpKeep)
  in buildCallMat gd ar (calleeArity (getDefinition sig h)) env eqs (snd (unAppSpine (applyTermPlan call plan)))
     ≡ buildCallMat gd ar (calleeArity (getDefinition sig h)) env eqs (snd (unAppSpine call))
call-audit-05a-safe-arg-preserves-matrix ar gd env eqs h x =
  safe-plan-preserves-call-matrix gd ar (calleeArity (getDefinition sig h)) env eqs
    (sspApp (TDef h) (TVar x) (sspDef h) (srspWrap (TVar x) levelType (srspKeep (TVar x))))

@0 call-audit-05b-safe-arg-preserves-edge :
  ∀ (caller : Nat) (ar : Index) (gd : Order) {@0 α : Scope Name}
    (env : SizeEnv α) (eqs : List (PatEq α))
    (h : NameIn (Globals.defScope iGlob)) (x : NameIn α) (acc : List CallEdge) →
  let call : Term α
      call = TApp (TDef h) (TVar x)
      plan : TermPlan call
      plan = tpApp tpKeep (tpWrap levelType tpKeep)
      sp'  = unAppSpine (applyTermPlan call plan)
      sp   = unAppSpine call
  in addHeadCall caller ar gd env eqs h (snd sp') (getDefinition sig h) acc
     ≡ addHeadCall caller ar gd env eqs h (snd sp) (getDefinition sig h) acc
call-audit-05b-safe-arg-preserves-edge caller ar gd env eqs h x acc =
  safe-plan-preserves-call-edge caller ar gd env eqs h (getDefinition sig h) acc
    (sspApp (TDef h) (TVar x) (sspDef h) (srspWrap (TVar x) levelType (srspKeep (TVar x))))

-- A function-shaped annotation also loses the argument row. This tests
-- extraction alone and makes no assumption about the declared type of h.
@0 call-audit-pi-head :
  ∀ (fl : Fuel) (caller : Nat) (ar : Index) (gd : Order) {@0 α : Scope Name}
    (env : SizeEnv α) (eqs : List (PatEq α))
    (h : NameIn (Globals.defScope iGlob)) (x : NameIn α) (acc : List CallEdge) →
  let a = El levelSort (TPi QOmega "z" levelType levelType)
  in runTCM
    (collectTermCallsF {{fl = More {{More {{More {{More {{More {{fl}}}}}}}}}}}} caller ar gd env eqs
      (TApp (TAnn (TDef h) a) (TVar x)) acc)
    (MkTCEnv (sing sig) fl)
  ≡ Right (addHeadCall caller ar OUn env eqs h [] (getDefinition sig h) acc)
call-audit-pi-head _ _ _ _ _ _ _ _ _ = refl
