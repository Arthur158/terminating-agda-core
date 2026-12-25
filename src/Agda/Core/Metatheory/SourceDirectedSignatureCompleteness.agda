{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked using (verify)
open import Agda.Core.Metatheory.SignatureEventual using (EventuallyEither)
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped; AllL)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
import Agda.Core.Metatheory.DefinitionDependencies as DD
open import Agda.Core.Metatheory.DependentSignatureCompleteness using (dteAcyclic)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.DeclarativeSignatureBridge using (GenDependentSignature)
open import Agda.Core.Metatheory.ConversionElaboration using (ecTerm)
open import Agda.Core.Metatheory.AnnotationDiscovery using (applyPlan)
open import Agda.Core.Metatheory.SignatureElaboration using (AnnotatedRawSignature)
open import Agda.Core.Metatheory.GeneralDerivationElaboration
open import Agda.Core.Metatheory.AnnotationPlanConstruction
open import Agda.Core.Metatheory.HintDirectedElaboration
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.ConstructiveSignatureElaboration
open import Agda.Core.Metatheory.GeneralVerifiedElaboration
open import Agda.Core.Metatheory.DefinitionOnlyCertification
open import Agda.Core.Metatheory.ExecutablePlanCoherence
open import Agda.Core.Metatheory.SourceHintAdmissibility
open import Agda.Core.Metatheory.CertifiedHintElaboration

-- | Part V: Source-Directed Completeness for Arbitrary Definition-Only Signatures.
--
-- Eliminates ALL of the following target-side obligations that C09's
-- `mkDefOnlySourceElabSig` still demanded:
--   * `PosRankEvidence rs' sig'`       — constructed automatically by `DefOnlyCert`!
--   * `StructurallyBoundedDef pr f`     — constructed automatically by `DefOnlyCert`!
--   * `StructuralIndexedDatatype/Con/Record` — discharged automatically!
--   * `RawSignatureScoped rs'`          — constructed automatically by `applyRawSigPlan-scoped`!
--   * `GenDependentSignature rs'`       — constructed as CONCLUSION!
--   * `SourceElaboratedSignature rs`    — constructed as CONCLUSION!
--   * `sdbDirect` / `ValidHints`        — replaced by independent `AdmissibleHints`,
--                                         `GeneralElabCond`, or `PlanCond`!
--
-- Works for ANY finite list of definitions `defs : List RawDefEntry` (single
-- definitions, axioms, multi-definition signatures, acyclic references to
-- earlier definitions).
module Agda.Core.Metatheory.SourceDirectedSignatureCompleteness where

-- =========================================================================
-- 1. Independent Source-Directed Definition Body Certification (NO `sdbDirect`!)
-- =========================================================================

module SourceDefCert {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private open module @0 G = Globals globals

  data SourceBodyCert (ty : Type mempty) : SigDefinition → Set where
    sbcAxiom      : SourceBodyCert ty AxiomDef
    sbcAdmissible : ∀ {u body' : Term mempty} (h : ElabHints {α = mempty}) →
                    AdmissibleHints CtxEmpty h u ty →
                    applyDiscoveredPlan h u ≡ body' →
                    SourceBodyCert ty (FunctionDef body')
    sbcGeneral    : ∀ {u body' : Term mempty} (d : CtxEmpty ⊢ u ∶ ty)
                    (c : GeneralElabCond d) →
                    ecTerm (elaborate-general-check d c) ≡ body' →
                    SourceBodyCert ty (FunctionDef body')
    sbcPlan       : ∀ {u body' : Term mempty} (d : CtxEmpty ⊢ u ∶ ty)
                    (c : PlanCond d) →
                    applyPlan (pecPlan (construct-plan-check d c)) u ≡ body' →
                    SourceBodyCert ty (FunctionDef body')

  @0 sourceBodyCert-to-defBody : ∀ {ty : Type mempty} {def : SigDefinition} →
    SourceBodyCert ty def → DefElab.SourceDefBodyElab {{globals}} {{sig}} ty def
  sourceBodyCert-to-defBody sbcAxiom = DefElab.sdbAxiom
  sourceBodyCert-to-defBody (sbcAdmissible {u = u} h adm eq) =
    DefElab.sdbHints h (admissible-hints-sound adm) (trans (sym (discovery-coherence h u)) eq)
  sourceBodyCert-to-defBody (sbcGeneral d c eq) = DefElab.sdbGeneral d c eq
  sourceBodyCert-to-defBody (sbcPlan d c eq) = DefElab.sdbPlan d c eq

  record SourceDefEntryCert (f : NameIn defScope) : Set where
    constructor mkSourceDefEntryCert
    field
      sdecTypeForm     : GenForm CtxEmpty (getType sig f)
      sdecTypeSortForm : GenForm CtxEmpty (sortType (typeSort (getType sig f)))
      sdecTypeLevel    : GenLevel CtxEmpty (typeSort (getType sig f))
      sdecTypeSucLevel : GenLevel CtxEmpty (sucSort (typeSort (getType sig f)))
      sdecBody         : SourceBodyCert (getType sig f) (getDefinition sig f)

  open SourceDefEntryCert public

  @0 sourceDefEntryCert-to-elab : (f : NameIn defScope) →
    SourceDefEntryCert f → DefElab.SourceDefElab {{globals}} {{sig}} f
  sourceDefEntryCert-to-elab f c =
    DefElab.mkSourceDefElab
      (sdecTypeForm c)
      (sdecTypeSortForm c)
      (sdecTypeLevel c)
      (sdecTypeSucLevel c)
      (sourceBodyCert-to-defBody (sdecBody c))

-- =========================================================================
-- 2. Source-Directed Conditions for Arbitrary Definition-Only Signatures
-- =========================================================================

record SourceDefinitionConditions (defs : List RawDefEntry) : Set where
  constructor mkSourceDefConditions
  field
    sdcPlans     : List RawAnnotationPlan
    @0 sdcScoped : RawSignatureScoped (MkRawSignature defs [] [])
    @0 sdcPlanOk : AllL (RawPlanScoped (MkRawSignature defs [] []) 0) sdcPlans
    -- Only acyclic ordering + independent definition certs are needed;
    -- positivity, rank bounds, scope preservation, empty data/rec tables, and
    -- GenDependentSignature are ALL constructed automatically!
    @0 sdcOrd    : let rs'  = applyRawSigPlan sdcPlans (MkRawSignature defs [] [])
                       sc'  = applyRawSigPlan-scoped sdcPlans sdcScoped sdcPlanOk
                   in DD.DefOrder rs' (scopedSigOf sc')
    @0 sdcAcyc   : let rs'  = applyRawSigPlan sdcPlans (MkRawSignature defs [] [])
                       sc'  = applyRawSigPlan-scoped sdcPlans sdcScoped sdcPlanOk
                   in DD.AcyclicDefinitions rs' (scopedSigOf sc') sdcOrd
    @0 sdcDefs   : let rs'  = applyRawSigPlan sdcPlans (MkRawSignature defs [] [])
                       sc'  = applyRawSigPlan-scoped sdcPlans sdcScoped sdcPlanOk
                       sig' = scopedSigOf sc'
                   in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs'))) →
                      SourceDefCert.SourceDefEntryCert {{SC.buildGlobals rs'}} {{sig'}} f

open SourceDefinitionConditions public

-- =========================================================================
-- 3. MAIN PART V THEOREMS: Constructive Certificate & Public `verify`!
-- =========================================================================

@0 source-definitions-to-sourceElab : ∀ {defs : List RawDefEntry} →
  SourceDefinitionConditions defs →
  SourceElaboratedSignature (MkRawSignature defs [] [])
source-definitions-to-sourceElab {defs = defs} sdc =
  let rs   = MkRawSignature defs [] []
      ps   = sdcPlans sdc
      sc'  = applyRawSigPlan-scoped ps (sdcScoped sdc) (sdcPlanOk sdc)
      rs'  = applyRawSigPlan ps rs
      sig' = scopedSigOf sc'
      open DefOnlyCert (rawDefs rs') sig'
  in mkDefOnlySourceElabSig ps (sdcScoped sdc) (sdcPlanOk sdc)
       defOnly-posRankEvidence
       defOnly-defRanks
       (λ f → SourceDefCert.sourceDefEntryCert-to-elab {{SC.buildGlobals rs'}} {{sig'}} f (sdcDefs sdc f))
       (dteAcyclic (sdcOrd sdc) (sdcAcyc sdc))

@0 source-definitions-complete : ∀ {defs : List RawDefEntry} →
  SourceDefinitionConditions defs →
  Σ[ rs' ∈ RawSignature ]
    (AnnotatedRawSignature (MkRawSignature defs [] []) rs' ×
     (GenDependentSignature rs' ×
      EventuallyDep (verify rs')))
source-definitions-complete sdc =
  let ses = source-definitions-to-sourceElab sdc
      hAnn , ver = general-signature-elaborate-verify ses
  in sesTarget ses , (hAnn , (constructive-build-genDependent ses , ver))

@0 source-definitions-checkRaw : ∀ {defs : List RawDefEntry} →
  SourceDefinitionConditions defs →
  Σ[ rs' ∈ RawSignature ]
    (AnnotatedRawSignature (MkRawSignature defs [] []) rs' ×
     EventuallyEither (SC.Scoped.checkRawSignature rs'))
source-definitions-checkRaw sdc =
  let ses = source-definitions-to-sourceElab sdc
      hAnn , chk = general-signature-elaborate-checkRaw ses
  in sesTarget ses , (hAnn , chk)
