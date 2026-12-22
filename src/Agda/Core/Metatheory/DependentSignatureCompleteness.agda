{-# OPTIONS --erasure #-}

-- | Part VIII of C05: Reusable Dependent Signature Completeness Framework.
--
-- Unifies Parts I–VII (`StructuralTel`, `StructuralBoundedTel`,
-- `NestedSPStructTel`, `StructuralIndexedDatatype`, `StructuralIndexedCon`,
-- `StructuralRecord`) with C02/C03/C04 (`RawSignatureScoped`,
-- `GeneralStructuralPositivity`, `StructurallyBoundedDef`, `SourceRecDefs`,
-- `LexStructRecGraph`, `PhaseRecGraph`) into:
--
--   1. `GeneralTermEvidence rs sig`: supports acyclic, `SourceRecDefs`,
--      `StructRecGraph`, 2-component lexicographic (`LexStructRecGraph`),
--      and weak-then-strict mutual (`PhaseRecGraph`) termination evidence!
--   2. `DependentStructuralSignature rs`: replaces C01–C03's manual
--      `CoveredDatatype`, `CoveredDataConstructor`, `CoveredRecord`, and
--      operational `cspGeneral` positivity obligations with purely structural
--      `StructuralIndexedDatatype`, `StructuralIndexedCon`, `StructuralRecord`.
--   3. `dependent-to-supported`, `dependent-signature-complete`,
--      `dependent-verify-complete`, `dependent-recheck-complete`.
--   4. `DependentRecursiveSignature rs`: specialized to purely syntactic
--      `SourceRecDefs`, compiling directly to `SourceRecursiveSignature`,
--      `GraphStructuralSignature`, `checkRawSignature`, and public `verify`!
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Rules.Termination
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.DefinitionRankCompleteness
import Agda.Core.Metatheory.GeneralPositivityRank as GPR
import Agda.Core.Metatheory.DefinitionDependencies as DD
import Agda.Core.Metatheory.AcyclicSignatureTermination as AST
import Agda.Core.Metatheory.StructuralRecursionCompleteness as SRC
import Agda.Core.Metatheory.SourceStructuralRecursion as SSR
import Agda.Core.Metatheory.SourceTerminationCompleteness as STC
import Agda.Core.Metatheory.ExtendedStructuralRecursion as ESR
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.GraphStructuralSignature
open import Agda.Core.Metatheory.SourceRecursiveSignature
open import Agda.Core.Metatheory.PublicVerifierCompleteness
open import Agda.Core.Metatheory.IndexedDatatypeCompleteness
open import Agda.Core.Metatheory.DependentRecordCompleteness

module Agda.Core.Metatheory.DependentSignatureCompleteness where

------------------------------------------------------------------------
-- 1. General Termination Evidence (unifying C03 + C04 Parts V & X)

data GeneralTermEvidence (rs : RawSignature) (sig : Signature {{SC.buildGlobals rs}}) : Set where
  dteAcyclic   : (ord : DD.DefOrder rs sig) →
                 DD.AcyclicDefinitions rs sig ord →
                 GeneralTermEvidence rs sig
  dteSourceRec : (ord : DD.DefOrder rs sig) →
                 (decArg : Nat → Index) →
                 SSR.SourceRecDefs rs sig ord decArg →
                 GeneralTermEvidence rs sig
  dteStructRec : (ord : DD.DefOrder rs sig) →
                 (decArg : Nat → Index) →
                 SRC.StructRecGraph rs sig ord decArg (AST.extractedCallGraph rs sig) →
                 GeneralTermEvidence rs sig
  dteLexRec    : (ord : DD.DefOrder rs sig) →
                 (p1 p2 : Nat → Index) →
                 ESR.LexStructRecGraph rs sig ord p1 p2 (AST.extractedCallGraph rs sig) →
                 GeneralTermEvidence rs sig
  dtePhaseRec  : (ord : DD.DefOrder rs sig) →
                 (phase : Nat → Nat) →
                 (decArg : Nat → Index) →
                 ESR.PhaseRecGraph rs sig ord phase decArg (AST.extractedCallGraph rs sig) →
                 GeneralTermEvidence rs sig

@0 generalTermEvidence-complete :
  ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}} →
  GeneralTermEvidence rs sig →
  EventuallyEither (SC.Scoped.checkWfTermination rs sig)
generalTermEvidence-complete {rs} {sig} (dteAcyclic ord hAcy) =
  AST.checkWfTermination-acyclic-complete rs sig ord hAcy
generalTermEvidence-complete {rs} {sig} (dteSourceRec _ _ hSR) =
  STC.sourceStructural-termination-complete rs sig hSR
generalTermEvidence-complete {rs} {sig} (dteStructRec ord decArg hG) =
  SRC.checkWfTermination-structRec-complete rs sig ord decArg hG
generalTermEvidence-complete {rs} {sig} (dteLexRec ord p1 p2 hLex) =
  ESR.checkWfTermination-lexStructRec-complete rs sig ord p1 p2 hLex
generalTermEvidence-complete {rs} {sig} (dtePhaseRec ord phase decArg hPh) =
  ESR.checkWfTermination-phaseRec-complete rs sig ord phase decArg hPh

------------------------------------------------------------------------
-- 1b. General Positivity Rank Evidence (unifying `GeneralStructuralPositivity`
--     with nested/dependent-application constructor fields like `Rose` & `Sigma`)

data PosRankEvidence (rs : RawSignature) (sig : Signature {{SC.buildGlobals rs}}) : Set where
  preGeneral : GPR.GeneralStructuralPositivity rs sig →
               PosRankEvidence rs sig
  preValue   : (pr : PosRanks) →
               EventuallyValue (SC.Scoped.computePosRanks rs sig) pr →
               PosRankEvidence rs sig

@0 posRankOf : ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}} →
               PosRankEvidence rs sig → PosRanks
posRankOf {rs} {sig} (preGeneral gsp) = fst (GPR.computePosRanks-general-val rs sig gsp)
posRankOf            (preValue pr _)  = pr

@0 posRankEvOf : ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}}
                 (pe : PosRankEvidence rs sig) →
                 EventuallyValue (SC.Scoped.computePosRanks rs sig) (posRankOf pe)
posRankEvOf {rs} {sig} (preGeneral gsp) = fst (snd (GPR.computePosRanks-general-val rs sig gsp))
posRankEvOf            (preValue _ ev)  = ev

------------------------------------------------------------------------
-- 2. Main `DependentStructuralSignature` Record

record DependentStructuralSignature (rs : RawSignature) : Set where
  constructor dependentStructuralSignature
  field
    @0 dssScoped   : RawSignatureScoped rs
    @0 dssPos      : PosRankEvidence rs (scopedSigOf dssScoped)
    @0 dssDatas    : let sig = scopedSigOf dssScoped
                     in ∀ (d : Globals.NameData (SC.buildGlobals rs)) →
                        StructuralIndexedDatatype {{SC.buildGlobals rs}} {{sig}} (sing sig) d
    @0 dssDefRanks : let sig = scopedSigOf dssScoped
                         pr  = posRankOf dssPos
                     in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                        StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f
    @0 dssCons     : let sig = scopedSigOf dssScoped
                         pr  = posRankOf dssPos
                     in ∀ (d : Globals.NameData (SC.buildGlobals rs))
                          (c : Globals.NameDataCon (SC.buildGlobals rs) d) →
                        StructuralIndexedCon {{SC.buildGlobals rs}} {{sig}} pr d c
    @0 dssRecs     : let sig = scopedSigOf dssScoped
                         pr  = posRankOf dssPos
                     in ∀ (rn : Globals.NameRec (SC.buildGlobals rs)) →
                        StructuralRecord {{SC.buildGlobals rs}} {{sig}} pr rn
    @0 dssDefs     : let sig = scopedSigOf dssScoped
                     in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                        CoveredDef {{SC.buildGlobals rs}} {{sig}} (sing sig) f
    @0 dssTerm     : GeneralTermEvidence rs (scopedSigOf dssScoped)
open DependentStructuralSignature public

------------------------------------------------------------------------
-- 3. Compilation to `SupportedRawSignature`, `checkRawSignature`, `verify`, `recheck`

@0 dependent-to-supported :
  ∀ {rs : RawSignature} →
  DependentStructuralSignature rs →
  SupportedRawSignature rs
dependent-to-supported {rs = rs} dss =
  let sig   = scopedSigOf (dssScoped dss)
      eqSig = scopedEqOf (dssScoped dss)
      pr    = posRankOf (dssPos dss)
      evPr  = posRankEvOf (dssPos dss)
  in supportedRawSignature
       sig
       eqSig
       pr
       evPr
       (λ d → structuralIndexedDatatype-to-covered {{SC.buildGlobals rs}} {{sig}} (dssDatas dss d))
       (λ f → structurallyBounded-to-coveredDefRank {{SC.buildGlobals rs}} {{sig}} {rs = sing sig} pr f (dssDefRanks dss f))
       (λ d c → structuralIndexedCon-to-covered {{SC.buildGlobals rs}} {{sig}} (dssCons dss d c))
       (λ rn → structuralRecord-to-covered {{SC.buildGlobals rs}} {{sig}} (dssRecs dss rn))
       (dssDefs dss)
       (generalTermEvidence-complete (dssTerm dss))

@0 dependent-signature-complete :
  ∀ {rs : RawSignature} →
  DependentStructuralSignature rs →
  EventuallyEither (SC.Scoped.checkRawSignature rs)
dependent-signature-complete dss =
  checkRawSignature-complete (dependent-to-supported dss)

@0 dependent-verify-complete :
  ∀ {rs : RawSignature} →
  DependentStructuralSignature rs →
  EventuallyDep (verify rs)
dependent-verify-complete dss =
  verify-complete (dependent-to-supported dss)

@0 dependent-recheck-complete :
  ∀ (base : RawSignature) (f : RawTerm → RawTerm)
    (nm : Name) {q} (ty : RawType) (body : RawTerm) →
  let entry = MkRawDefEntry nm q ty (RFunctionDef body) in
  DependentStructuralSignature (extendWith base entry) →
  DependentStructuralSignature (extendWith base (rewriteBody f entry)) →
  EventuallyDep (λ fl → recheck base fl f entry)
dependent-recheck-complete base f nm {q} ty body dss1 dss2 =
  recheck-complete base f nm {q} ty body
    (dependent-verify-complete dss1)
    (dependent-verify-complete dss2)

------------------------------------------------------------------------
-- 4. `DependentRecursiveSignature` (bridging into `SourceRecursiveSignature` & `GraphStructuralSignature`)

record DependentRecursiveSignature (rs : RawSignature) : Set where
  constructor dependentRecursiveSignature
  field
    @0 drsScoped    : RawSignatureScoped rs
    @0 drsPos       : PosRankEvidence rs (scopedSigOf drsScoped)
    @0 drsDatas     : let sig = scopedSigOf drsScoped
                      in ∀ (d : Globals.NameData (SC.buildGlobals rs)) →
                         StructuralIndexedDatatype {{SC.buildGlobals rs}} {{sig}} (sing sig) d
    @0 drsDefRanks  : let sig = scopedSigOf drsScoped
                          pr  = posRankOf drsPos
                      in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                         StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f
    @0 drsCons      : let sig = scopedSigOf drsScoped
                          pr  = posRankOf drsPos
                      in ∀ (d : Globals.NameData (SC.buildGlobals rs))
                           (c : Globals.NameDataCon (SC.buildGlobals rs) d) →
                         StructuralIndexedCon {{SC.buildGlobals rs}} {{sig}} pr d c
    @0 drsRecs      : let sig = scopedSigOf drsScoped
                          pr  = posRankOf drsPos
                      in ∀ (rn : Globals.NameRec (SC.buildGlobals rs)) →
                         StructuralRecord {{SC.buildGlobals rs}} {{sig}} pr rn
    @0 drsDefs      : let sig = scopedSigOf drsScoped
                      in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                         CoveredDef {{SC.buildGlobals rs}} {{sig}} (sing sig) f
    drsOrd          : DD.DefOrder rs (scopedSigOf drsScoped)
    drsDecArg       : Nat → Index
    @0 drsSourceRec : SSR.SourceRecDefs rs (scopedSigOf drsScoped) drsOrd drsDecArg
open DependentRecursiveSignature public

@0 dependentRecursive-to-sourceRecursive :
  ∀ {rs : RawSignature} (drs : DependentRecursiveSignature rs) →
  (gsp : GPR.GeneralStructuralPositivity rs (scopedSigOf (drsScoped drs))) →
  drsPos drs ≡ preGeneral gsp →
  SourceRecursiveSignature rs
dependentRecursive-to-sourceRecursive {rs = rs}
  (dependentRecursiveSignature sc .(preGeneral gsp) dts drs' cons recs defs ord dec hRec) gsp refl =
  let sig = scopedSigOf sc
  in sourceRecursiveSignature sc gsp
       (λ d → structuralIndexedDatatype-to-covered {{SC.buildGlobals rs}} {{sig}} (dts d))
       drs'
       (λ d c → structuralIndexedCon-to-covered {{SC.buildGlobals rs}} {{sig}} (cons d c))
       (λ rn → structuralRecord-to-covered {{SC.buildGlobals rs}} {{sig}} (recs rn))
       defs ord dec hRec

@0 dependentRecursive-to-graphStructural :
  ∀ {rs : RawSignature} (drs : DependentRecursiveSignature rs) →
  (gsp : GPR.GeneralStructuralPositivity rs (scopedSigOf (drsScoped drs))) →
  drsPos drs ≡ preGeneral gsp →
  GraphStructuralSignature rs
dependentRecursive-to-graphStructural drs gsp eq =
  sourceRecursive-to-graphStructural (dependentRecursive-to-sourceRecursive drs gsp eq)

@0 dependentRecursive-to-dependent :
  ∀ {rs : RawSignature} →
  DependentRecursiveSignature rs →
  DependentStructuralSignature rs
dependentRecursive-to-dependent drs =
  dependentStructuralSignature
    (drsScoped drs)
    (drsPos drs)
    (drsDatas drs)
    (drsDefRanks drs)
    (drsCons drs)
    (drsRecs drs)
    (drsDefs drs)
    (dteSourceRec (drsOrd drs) (drsDecArg drs) (drsSourceRec drs))

@0 dependentRecursive-verify-complete :
  ∀ {rs : RawSignature} →
  DependentRecursiveSignature rs →
  EventuallyDep (verify rs)
dependentRecursive-verify-complete drs =
  dependent-verify-complete (dependentRecursive-to-dependent drs)
