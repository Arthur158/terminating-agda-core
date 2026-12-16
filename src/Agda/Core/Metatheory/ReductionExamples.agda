{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.TCM
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC)
open import Agda.Core.Metatheory.Examples
import Agda.Core.Metatheory.ProductionCorrectness as PC
import Agda.Core.Metatheory.CheckedReduction as SR
import Agda.Core.Metatheory.TotalCompiler as TC
open import Agda.Core.Metatheory.IntrinsicReduction using (collect)

open import Agda.Core.Metatheory.ConversionConfluence using (subId-nil; substType-renameTop-closed)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (weaken-dataConstructorType; weaken-instConIndTel)
open import Agda.Core.Metatheory.CoreSubjectReduction using (subst-caseReturnType; ctxSubst-cons-extend; substType-SNil-id; ctxSubst-empty)
module Agda.Core.Metatheory.ReductionExamples where

module One where
  module Compiler = TC Ex1_IdBool.rs
  open Ex1_IdBool
  open SC.Scoped rs
  open PC.WithRawSig rs
  private instance
    @0 ig : Globals
    ig = buildGlobals rs

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig fMain wfsig wfFullSig-defs lookupWfDefTab subId-nil substType-renameTop-closed subst-caseReturnType ctxSubst-cons-extend substType-SNil-id ctxSubst-empty collect weaken-dataConstructorType weaken-instConIndTel
    @0 validated-entry : Compiler.ValidatedEntry fuel50 fMain
    validated-entry = getRight (Compiler.validateEntry fuel50 (fuelN 40) fMain) tt

    @0 validation : Either String (SR.Preserved {{sig = sig}} (TDef fMain) (getType sig fMain))
    validation = runTCM {{sig = sig}}
      (SR.validate-def {{sig = sig}} (wfFullSig-defs wfsig) (fuelN 40) fMain)
      (MkTCEnv {{sig = sig}} (sing sig) (fuelN 40))

    @0 preserved : ∀ {v} → EvalC {{sig = sig}} (TDef fMain) v
      → TyTerm {{sig = sig}} CtxEmpty v (getType sig fMain)
    preserved = SR.Preserved.subject-reduction {{sig = sig}} (getRight validation tt)

module Two where
  open Ex2_PolyId
  open SC.Scoped rs
  open PC.WithRawSig rs
  private instance
    @0 ig : Globals
    ig = buildGlobals rs

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig fMain wfsig wfFullSig-defs lookupWfDefTab subId-nil substType-renameTop-closed subst-caseReturnType
    @0 validation : Either String (SR.Preserved {{sig = sig}} (TDef fMain) (getType sig fMain))
    validation = runTCM {{sig = sig}}
      (SR.validate-def {{sig = sig}} (wfFullSig-defs wfsig) (fuelN 40) fMain)
      (MkTCEnv {{sig = sig}} (sing sig) (fuelN 40))

    @0 preserved : ∀ {v} → EvalC {{sig = sig}} (TDef fMain) v
      → TyTerm {{sig = sig}} CtxEmpty v (getType sig fMain)
    preserved = SR.Preserved.subject-reduction {{sig = sig}} (getRight validation tt)

module Three where
  open Ex3_Const0
  open SC.Scoped rs
  open PC.WithRawSig rs
  private instance
    @0 ig : Globals
    ig = buildGlobals rs

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig fMain wfsig wfFullSig-defs lookupWfDefTab subId-nil substType-renameTop-closed subst-caseReturnType
    @0 validation : Either String (SR.Preserved {{sig = sig}} (TDef fMain) (getType sig fMain))
    validation = runTCM {{sig = sig}}
      (SR.validate-def {{sig = sig}} (wfFullSig-defs wfsig) (fuelN 40) fMain)
      (MkTCEnv {{sig = sig}} (sing sig) (fuelN 40))

    @0 preserved : ∀ {v} → EvalC {{sig = sig}} (TDef fMain) v
      → TyTerm {{sig = sig}} CtxEmpty v (getType sig fMain)
    preserved = SR.Preserved.subject-reduction {{sig = sig}} (getRight validation tt)

module Four where
  open Ex4_NotBool
  open SC.Scoped rs
  open PC.WithRawSig rs
  private instance
    @0 ig : Globals
    ig = buildGlobals rs

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig fMain wfsig wfFullSig-defs lookupWfDefTab subId-nil substType-renameTop-closed subst-caseReturnType
    @0 validation : Either String (SR.Preserved {{sig = sig}} (TDef fMain) (getType sig fMain))
    validation = runTCM {{sig = sig}}
      (SR.validate-def {{sig = sig}} (wfFullSig-defs wfsig) (fuelN 40) fMain)
      (MkTCEnv {{sig = sig}} (sing sig) (fuelN 40))

    @0 preserved : ∀ {v} → EvalC {{sig = sig}} (TDef fMain) v
      → TyTerm {{sig = sig}} CtxEmpty v (getType sig fMain)
    preserved = SR.Preserved.subject-reduction {{sig = sig}} (getRight validation tt)

module Five where
  open Ex5_VecHead
  open SC.Scoped rs
  open PC.WithRawSig rs
  private instance
    @0 ig : Globals
    ig = buildGlobals rs

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig fMain wfsig wfFullSig-defs lookupWfDefTab subId-nil substType-renameTop-closed subst-caseReturnType
    @0 validation : Either String (SR.Preserved {{sig = sig}} (TDef fMain) (getType sig fMain))
    validation = runTCM {{sig = sig}}
      (SR.validate-def {{sig = sig}} (wfFullSig-defs wfsig) (fuelN 40) fMain)
      (MkTCEnv {{sig = sig}} (sing sig) (fuelN 40))

    @0 preserved : ∀ {v} → EvalC {{sig = sig}} (TDef fMain) v
      → TyTerm {{sig = sig}} CtxEmpty v (getType sig fMain)
    preserved = SR.Preserved.subject-reduction {{sig = sig}} (getRight validation tt)
