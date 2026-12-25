{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Checkers.WellFormed
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked
open import Agda.Core.Metatheory.SignatureEventual as SE
open import Agda.Core.Metatheory.ContextCompleteness as CC
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped)
open import Agda.Core.Metatheory.DefinitionRankCompleteness using (StructurallyBoundedDef)
import Agda.Core.Metatheory.GeneralPositivityRank as GPR
open import Agda.Core.Metatheory.IndexedDatatypeCompleteness
  using (StructuralIndexedDatatype; StructuralIndexedCon)
open import Agda.Core.Metatheory.DependentRecordCompleteness using (StructuralRecord)
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
open import Agda.Core.Metatheory.DependentSignatureCompleteness
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage

-- | Part XI: Bridge from the independent 26-constructor bidirectional
-- specification (`GenCheck` / `GenForm` / `GenLevel`) to C01–C06's
-- declaration and whole-program verification completeness:
--
--   GenDef f  ──▶  CoveredDef rs f  ──▶  EvTCM rs (checkWfDef f)
--   GenSignatureDefs rs  ──▶  DependentStructuralSignature rs
--                        ──▶  EventuallyDep (verify rs)
--
-- Replaces operational `CoveredCheck` / `DC.Checks` / `EventuallyOkGen`
-- inside declaration and whole-signature completeness with purely
-- independent bidirectional derivations.
module Agda.Core.Metatheory.DeclarativeSignatureBridge where

-- =========================================================================
-- 1. Term, Type, and Definition bridges (parameterized by globals & sig)
-- =========================================================================

module GenInSig {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private open module @0 G = Globals globals
  open SE.InSig {{globals}} {{sig}}
  private variable
    @0 α : Scope Name
    @0 Γ : Context α
    @0 u : Term α
    @0 a : Type α

  -- Compile GenCheck + GenForm + GenLevel directly into ContextCompleteness.CoveredCheck.
  @0 genCheck-to-coveredCheck : {rs : Singleton sig} →
    GenCheck Γ u a →
    GenForm Γ a →
    GenLevel Γ (typeSort a) →
    CC.CoveredCheck rs Γ u a
  genCheck-to-coveredCheck {rs = rs} chk form lev =
    Solve.chk rs chk , Solve.chk rs form , Solve.chk rs lev

  -- Compile GenForm + sort formation directly into ContextCompleteness.CoveredWfType.
  @0 genForm-to-coveredWfType : {rs : Singleton sig} →
    GenForm Γ a →
    GenForm Γ (sortType (typeSort a)) →
    GenLevel Γ (sucSort (typeSort a)) →
    CC.CoveredWfType rs Γ a
  genForm-to-coveredWfType {rs = rs} formA formSort levSuc =
    Solve.chk rs formA , Solve.chk rs formSort , Solve.chk rs levSuc

  -- Independent bidirectional definition body requirement (no checker calls!).
  @0 GenDefBody : Type mempty → SigDefinition → Set
  GenDefBody _  AxiomDef           = ⊤
  GenDefBody ty (FunctionDef body) = GenCheck CtxEmpty body ty

  -- Complete independent bidirectional specification of a top-level definition.
  record GenDef (f : NameIn defScope) : Set where
    constructor mkGenDef
    field
      gdTypeForm     : GenForm CtxEmpty (getType sig f)
      gdTypeSortForm : GenForm CtxEmpty (sortType (typeSort (getType sig f)))
      gdTypeLevel    : GenLevel CtxEmpty (typeSort (getType sig f))
      gdTypeSucLevel : GenLevel CtxEmpty (sucSort (typeSort (getType sig f)))
      gdBody         : GenDefBody (getType sig f) (getDefinition sig f)

  open GenDef public

  @0 genDefBody-to-covered : {rs : Singleton sig} {ty : Type mempty} {def : SigDefinition} →
    GenForm CtxEmpty ty →
    GenLevel CtxEmpty (typeSort ty) →
    GenDefBody ty def →
    CC.CoveredDefBody rs ty def
  genDefBody-to-covered {def = AxiomDef}        _    _   _   = tt
  genDefBody-to-covered {rs = rs} {def = FunctionDef _} form lev chk =
    genCheck-to-coveredCheck {rs = rs} chk form lev

  @0 genDef-to-coveredDef : {rs : Singleton sig} (f : NameIn defScope) →
    GenDef f → CC.CoveredDef rs f
  genDef-to-coveredDef {rs = rs} f gd =
    CC.coveredDef
      (genForm-to-coveredWfType {a = getType sig f} {rs = rs} (gdTypeForm gd) (gdTypeSortForm gd) (gdTypeSucLevel gd))
      (genDefBody-to-covered {rs = rs} {def = getDefinition sig f}
        (gdTypeForm gd) (gdTypeLevel gd) (gdBody gd))

  @0 checkWfDef-gen-complete : {rs : Singleton sig} (f : NameIn defScope) →
    GenDef f → EvTCM rs (checkWfDef f)
  checkWfDef-gen-complete {rs = rs} f gd =
    CC.checkWfDef-complete {rs = rs} f (genDef-to-coveredDef {rs = rs} f gd)

-- =========================================================================
-- 2. Whole-signature bridge into DependentStructuralSignature & public verify
-- =========================================================================

record GenDependentSignature (rs : RawSignature) : Set where
  constructor mkGenDependentSignature
  field
    @0 gdsScoped   : RawSignatureScoped rs
    @0 gdsPos      : PosRankEvidence rs (scopedSigOf gdsScoped)
    @0 gdsDatas    : let sig = scopedSigOf gdsScoped
                     in ∀ (d : Globals.NameData (SC.buildGlobals rs)) →
                        StructuralIndexedDatatype {{SC.buildGlobals rs}} {{sig}} (sing sig) d
    @0 gdsDefRanks : let sig = scopedSigOf gdsScoped
                         pr  = posRankOf gdsPos
                     in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                        StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f
    @0 gdsCons     : let sig = scopedSigOf gdsScoped
                         pr  = posRankOf gdsPos
                     in ∀ (d : Globals.NameData (SC.buildGlobals rs))
                          (c : Globals.NameDataCon (SC.buildGlobals rs) d) →
                        StructuralIndexedCon {{SC.buildGlobals rs}} {{sig}} pr d c
    @0 gdsRecs     : let sig = scopedSigOf gdsScoped
                         pr  = posRankOf gdsPos
                     in ∀ (r : Globals.NameRec (SC.buildGlobals rs)) →
                        StructuralRecord {{SC.buildGlobals rs}} {{sig}} pr r
    -- Independent 26-constructor bidirectional definitions (ZERO CoveredDef/checker calls!)
    @0 gdsDefs     : let sig = scopedSigOf gdsScoped
                     in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                        GenInSig.GenDef {{SC.buildGlobals rs}} {{sig}} f
    @0 gdsTerm     : GeneralTermEvidence rs (scopedSigOf gdsScoped)

open GenDependentSignature public

@0 genDependent-to-structural : ∀ {rs : RawSignature} →
  GenDependentSignature rs → DependentStructuralSignature rs
genDependent-to-structural {rs} gds =
  dependentStructuralSignature
    (gdsScoped gds)
    (gdsPos gds)
    (gdsDatas gds)
    (gdsDefRanks gds)
    (gdsCons gds)
    (gdsRecs gds)
    (λ f →
      let sig = scopedSigOf (gdsScoped gds)
      in GenInSig.genDef-to-coveredDef {{SC.buildGlobals rs}} {{sig}}
           {rs = sing sig} f (gdsDefs gds f))
    (gdsTerm gds)

-- Whole-program `checkRawSignature` and public `verify` completeness from GenDependentSignature!
@0 genDependent-signature-complete : ∀ {rs : RawSignature} →
  GenDependentSignature rs → EventuallyEither (SC.Scoped.checkRawSignature rs)
genDependent-signature-complete gds =
  dependent-signature-complete (genDependent-to-structural gds)

@0 genDependent-verify-complete : ∀ {rs : RawSignature} →
  GenDependentSignature rs → EventuallyDep (verify rs)
genDependent-verify-complete gds =
  dependent-verify-complete (genDependent-to-structural gds)
