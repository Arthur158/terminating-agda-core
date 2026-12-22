{-# OPTIONS --erasure #-}

-- | Part VII of C04: Whole-Signature Source-Recursive Completeness.
--
-- Integrates source-level structural recursion evidence (`SourceRecDefs`)
-- directly into C03's `GraphStructuralSignature` and C01/C02's
-- `SupportedRawSignature` / `verify` / `recheck` pipeline:
--
--   1. `SourceRecursiveSignature rs`: replaces `GraphTermEvidence` with
--      purely syntactic `SourceRecDefs rs sig srsOrd srsDecArg` (zero
--      references to `StructRecGraph`, `extractedCallGraph`, or checker runs).
--   2. `sourceRecursive-to-graphStructural`: compiles `SourceRecursiveSignature`
--      to `GraphStructuralSignature` via `sourceStructural-to-graph`.
--   3. `sourceRecursive-to-supported`, `sourceRecursive-signature-complete`,
--      `sourceRecursive-verify-complete`, `sourceRecursive-recheck-complete`.
--   4. `SourceRecursiveDefOnlySignature ds`: lightweight specialization for
--      definition-only recursive signatures.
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
import Agda.Core.Metatheory.PositivityRankCompleteness as PRC
import Agda.Core.Metatheory.GeneralPositivityRank as GPR
import Agda.Core.Metatheory.DefinitionDependencies as DD
import Agda.Core.Metatheory.SourceStructuralRecursion as SSR
import Agda.Core.Metatheory.SourceTerminationCompleteness as STC
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.GraphStructuralSignature
open import Agda.Core.Metatheory.PublicVerifierCompleteness

module Agda.Core.Metatheory.SourceRecursiveSignature where

------------------------------------------------------------------------
-- 1. Full source-recursive signature certificate (`SourceRecursiveSignature`)

record SourceRecursiveSignature (rs : RawSignature) : Set where
  constructor sourceRecursiveSignature
  field
    @0 srsScoped     : RawSignatureScoped rs
    @0 srsPositivity : GPR.GeneralStructuralPositivity rs (scopedSigOf srsScoped)
    @0 srsDatas      : ∀ (d : NameIn (Globals.dataScope (SC.buildGlobals rs))) →
                         CoveredDatatype {{SC.buildGlobals rs}} {{scopedSigOf srsScoped}}
                           (sing (scopedSigOf srsScoped)) d
    @0 srsDefRanks   : let sig = scopedSigOf srsScoped
                           pr  = fst (GPR.computePosRanks-general-val rs sig srsPositivity)
                       in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                            StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f
    @0 srsCons       : let sig = scopedSigOf srsScoped
                           pr  = fst (GPR.computePosRanks-general-val rs sig srsPositivity)
                       in ∀ (d : NameIn (Globals.dataScope (SC.buildGlobals rs))) (c : Globals.NameDataCon (SC.buildGlobals rs) d) →
                            CoveredDataConstructor {{SC.buildGlobals rs}} {{sig}} (sing sig) pr d c
    @0 srsRecs       : let sig = scopedSigOf srsScoped
                           pr  = fst (GPR.computePosRanks-general-val rs sig srsPositivity)
                       in ∀ (rn : NameIn (Globals.recScope (SC.buildGlobals rs))) →
                            CoveredRecord {{SC.buildGlobals rs}} {{sig}} (sing sig) pr rn
    @0 srsDefs       : ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                         CoveredDef {{SC.buildGlobals rs}} {{scopedSigOf srsScoped}}
                           (sing (scopedSigOf srsScoped)) f
    srsOrd           : DD.DefOrder rs (scopedSigOf srsScoped)
    srsDecArg        : Nat → Index
    @0 srsSourceRec  : SSR.SourceRecDefs rs (scopedSigOf srsScoped) srsOrd srsDecArg
open SourceRecursiveSignature public

------------------------------------------------------------------------
-- 2. Compilation to `GraphStructuralSignature`, `SupportedRawSignature`, `verify`, `recheck`

@0 sourceRecursive-to-graphStructural :
  ∀ {rs : RawSignature} →
  SourceRecursiveSignature rs →
  GraphStructuralSignature rs
sourceRecursive-to-graphStructural {rs = rs} srs =
  graphStructuralSignature
    (srsScoped srs)
    (srsPositivity srs)
    (srsDatas srs)
    (srsDefRanks srs)
    (srsCons srs)
    (srsRecs srs)
    (srsDefs srs)
    (gteStructRec (srsOrd srs) (srsDecArg srs)
      (STC.sourceStructural-to-graph rs (scopedSigOf (srsScoped srs)) (srsSourceRec srs)))

@0 sourceRecursive-to-supported :
  ∀ {rs : RawSignature} →
  SourceRecursiveSignature rs →
  SupportedRawSignature rs
sourceRecursive-to-supported srs =
  graphStructural-to-supported (sourceRecursive-to-graphStructural srs)

@0 sourceRecursive-signature-complete :
  ∀ {rs : RawSignature} →
  SourceRecursiveSignature rs →
  EventuallyEither (SC.Scoped.checkRawSignature rs)
sourceRecursive-signature-complete srs =
  graphStructural-signature-complete (sourceRecursive-to-graphStructural srs)

@0 sourceRecursive-verify-complete :
  ∀ {rs : RawSignature} →
  SourceRecursiveSignature rs →
  EventuallyDep (verify rs)
sourceRecursive-verify-complete srs =
  graphStructural-verify-complete (sourceRecursive-to-graphStructural srs)

@0 sourceRecursive-recheck-complete :
  ∀ (base : RawSignature) (f : RawTerm → RawTerm)
    (nm : Name) {q} (ty : RawType) (body : RawTerm) →
  let entry = MkRawDefEntry nm q ty (RFunctionDef body) in
  SourceRecursiveSignature (extendWith base entry) →
  SourceRecursiveSignature (extendWith base (rewriteBody f entry)) →
  EventuallyDep (λ fl → recheck base fl f entry)
sourceRecursive-recheck-complete base f nm {q} ty body srs1 srs2 =
  graphStructural-recheck-complete base f nm {q} ty body
    (sourceRecursive-to-graphStructural srs1)
    (sourceRecursive-to-graphStructural srs2)

------------------------------------------------------------------------
-- 3. Definition-only source-recursive signature specialization

record SourceRecursiveDefOnlySignature (ds : List RawDefEntry) : Set where
  constructor sourceRecursiveDefOnlySignature
  field
    @0 srdoScoped    : RawSignatureScoped (MkRawSignature ds [] [])
    @0 srdoDefRanks  : let rs  = MkRawSignature ds [] []
                           sig = scopedSigOf srdoScoped
                           pr  = fst (PRC.computePosRanks-defOnly-val rs sig
                                        (noDataInEmpty {ds = ds}) (noRecInEmpty {ds = ds}))
                       in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                            StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f
    @0 srdoDefs      : let rs = MkRawSignature ds [] []
                       in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                            CoveredDef {{SC.buildGlobals rs}} {{scopedSigOf srdoScoped}}
                              (sing (scopedSigOf srdoScoped)) f
    srdoOrd          : DD.DefOrder (MkRawSignature ds [] []) (scopedSigOf srdoScoped)
    srdoDecArg       : Nat → Index
    @0 srdoSourceRec : SSR.SourceRecDefs (MkRawSignature ds [] []) (scopedSigOf srdoScoped) srdoOrd srdoDecArg
open SourceRecursiveDefOnlySignature public

@0 sourceRecursiveDefOnly-to-graphDefOnly :
  ∀ {ds : List RawDefEntry} →
  SourceRecursiveDefOnlySignature ds →
  GraphStructuralDefOnlySignature ds
sourceRecursiveDefOnly-to-graphDefOnly {ds = ds} srdo =
  graphStructuralDefOnlySignature
    (srdoScoped srdo)
    (srdoDefRanks srdo)
    (srdoDefs srdo)
    (gteStructRec (srdoOrd srdo) (srdoDecArg srdo)
      (STC.sourceStructural-to-graph (MkRawSignature ds [] []) (scopedSigOf (srdoScoped srdo)) (srdoSourceRec srdo)))

@0 sourceRecursiveDefOnly-complete :
  ∀ {ds : List RawDefEntry} →
  SourceRecursiveDefOnlySignature ds →
  EventuallyEither (SC.Scoped.checkRawSignature (MkRawSignature ds [] []))
sourceRecursiveDefOnly-complete srdo =
  graphStructural-defOnly-complete (sourceRecursiveDefOnly-to-graphDefOnly srdo)

@0 sourceRecursiveDefOnly-verify-complete :
  ∀ {ds : List RawDefEntry} →
  SourceRecursiveDefOnlySignature ds →
  EventuallyDep (verify (MkRawSignature ds [] []))
sourceRecursiveDefOnly-verify-complete srdo =
  graphStructural-defOnly-verify-complete (sourceRecursiveDefOnly-to-graphDefOnly srdo)
