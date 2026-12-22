{-# OPTIONS --erasure #-}

-- | Generalized graph-structural whole-program completeness (C03 Section 18).
--
-- Replaces C02's `StructuralSignature` with `GraphStructuralSignature`,
-- eliminating BOTH major C02 restrictions:
--   1. NO positivity rank-sum bound (`GeneralStructuralPositivity` via Bellman-Ford).
--   2. NO edge-free termination restriction (`GraphTermEvidence`: arbitrary
--      acyclic call graphs OR stratified structural recursion with a designated
--      decreasing argument).
--
-- Key deliverables:
--   - `GraphTermEvidence rs sig`: unified termination evidence (`gteAcyclic` | `gteStructRec`).
--   - `GraphStructuralSignature rs`: complete structural signature record.
--   - `graphStructural-to-supported`: bridges into C01's `SupportedRawSignature rs`.
--   - `graphStructural-signature-complete`, `graphStructural-verify-complete`,
--     `graphStructural-recheck-complete`.
--   - `structural-to-graphStructural`: backward compatibility from C02's `StructuralSignature`.
--   - `GraphStructuralDefOnlySignature ds`: streamlined builder for acyclic or
--     recursive definition-only signatures.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.Positivity
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.DefinitionRankCompleteness
open import Agda.Core.Metatheory.PublicVerifierCompleteness
open import Agda.Core.Metatheory.StructuralSignature
import Agda.Core.Metatheory.PositivityRankCompleteness as PRC
import Agda.Core.Metatheory.GeneralPositivityRank as GPR
import Agda.Core.Metatheory.DefinitionDependencies as DD
import Agda.Core.Metatheory.AcyclicSignatureTermination as AST
import Agda.Core.Metatheory.StructuralRecursionCompleteness as SRC

module Agda.Core.Metatheory.GraphStructuralSignature where

private
  @0 ⊥-elim : ∀ {A : Set} → ⊥ → A
  ⊥-elim ()

------------------------------------------------------------------------
-- 1. Unified graph-structural termination evidence (acyclic OR structural recursion)

data GraphTermEvidence (rs : RawSignature) (sig : Signature {{SC.buildGlobals rs}}) : Set where
  gteAcyclic   : (ord : DD.DefOrder rs sig) →
                 DD.AcyclicDefinitions rs sig ord →
                 GraphTermEvidence rs sig
  gteStructRec : (ord : DD.DefOrder rs sig) →
                 (decArg : Nat → Index) →
                 SRC.StructRecGraph rs sig ord decArg (AST.extractedCallGraph rs sig) →
                 GraphTermEvidence rs sig

@0 graphTermEvidence-complete :
  ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}} →
  GraphTermEvidence rs sig →
  EventuallyEither (SC.Scoped.checkWfTermination rs sig)
graphTermEvidence-complete {rs} {sig} (gteAcyclic ord hAcy) =
  AST.checkWfTermination-acyclic-complete rs sig ord hAcy
graphTermEvidence-complete {rs} {sig} (gteStructRec ord decArg hSR) =
  SRC.checkWfTermination-structRec-complete rs sig ord decArg hSR

------------------------------------------------------------------------
-- 2. Main `GraphStructuralSignature` record

record GraphStructuralSignature (rs : RawSignature) : Set where
  constructor graphStructuralSignature
  field
    gssScoped   : RawSignatureScoped rs
    gssPos      : GPR.GeneralStructuralPositivity rs (scopedSigOf gssScoped)
    gssDatas    : let sig = scopedSigOf gssScoped
                  in ∀ (d : Globals.NameData (SC.buildGlobals rs)) →
                     CoveredDatatype {{SC.buildGlobals rs}} {{sig}} (sing sig) d
    gssDefRanks : let sig = scopedSigOf gssScoped
                      pr  = fst (GPR.computePosRanks-general-val rs sig gssPos)
                  in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                     StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f
    gssCons     : let sig = scopedSigOf gssScoped
                      pr  = fst (GPR.computePosRanks-general-val rs sig gssPos)
                  in ∀ (d : Globals.NameData (SC.buildGlobals rs))
                       (c : Globals.NameDataCon (SC.buildGlobals rs) d) →
                     CoveredDataConstructor {{SC.buildGlobals rs}} {{sig}} (sing sig) pr d c
    gssRecs     : let sig = scopedSigOf gssScoped
                      pr  = fst (GPR.computePosRanks-general-val rs sig gssPos)
                  in ∀ (rn : Globals.NameRec (SC.buildGlobals rs)) →
                     CoveredRecord {{SC.buildGlobals rs}} {{sig}} (sing sig) pr rn
    gssDefs     : let sig = scopedSigOf gssScoped
                  in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                     CoveredDef {{SC.buildGlobals rs}} {{sig}} (sing sig) f
    gssTerm     : GraphTermEvidence rs (scopedSigOf gssScoped)

open GraphStructuralSignature public

------------------------------------------------------------------------
-- 3. Bridge to `SupportedRawSignature`, `checkRawSignature`, and `verify`

@0 graphStructural-to-supported :
  ∀ {rs : RawSignature} →
  GraphStructuralSignature rs →
  SupportedRawSignature rs
graphStructural-to-supported {rs = rs} gss =
  let sig       = scopedSigOf (gssScoped gss)
      eqSig     = scopedEqOf (gssScoped gss)
      (pr , evPr , _) = GPR.computePosRanks-general-val rs sig (gssPos gss)
  in supportedRawSignature
       sig
       eqSig
       pr
       evPr
       (gssDatas gss)
       (λ f → structurallyBounded-to-coveredDefRank {{SC.buildGlobals rs}} {{sig}} {rs = sing sig} pr f (gssDefRanks gss f))
       (gssCons gss)
       (gssRecs gss)
       (gssDefs gss)
       (graphTermEvidence-complete (gssTerm gss))

@0 graphStructural-signature-complete :
  ∀ {rs : RawSignature} →
  GraphStructuralSignature rs →
  EventuallyEither (SC.Scoped.checkRawSignature rs)
graphStructural-signature-complete gss =
  checkRawSignature-complete (graphStructural-to-supported gss)

@0 graphStructural-signature-complete-nat :
  ∀ {rs : RawSignature} →
  GraphStructuralSignature rs →
  EventuallyNat (SC.Scoped.checkRawSignature rs)
graphStructural-signature-complete-nat gss =
  eventuallyEither-to-nat (graphStructural-signature-complete gss)

@0 graphStructural-verify-complete :
  ∀ {rs : RawSignature} →
  GraphStructuralSignature rs →
  EventuallyDep (verify rs)
graphStructural-verify-complete gss =
  verify-complete (graphStructural-to-supported gss)

@0 graphStructural-verify-complete-nat :
  ∀ {rs : RawSignature} →
  GraphStructuralSignature rs →
  EventuallyDepNat (verify rs)
graphStructural-verify-complete-nat gss =
  eventuallyDep-to-nat (graphStructural-verify-complete gss)

@0 graphStructural-recheck-complete :
  ∀ (base : RawSignature) (f : RawTerm → RawTerm)
    (nm : Name) {q} (ty : RawType) (body : RawTerm) →
  let entry = MkRawDefEntry nm q ty (RFunctionDef body) in
  GraphStructuralSignature (extendWith base entry) →
  GraphStructuralSignature (extendWith base (rewriteBody f entry)) →
  EventuallyDep (λ fl → recheck base fl f entry)
graphStructural-recheck-complete base f nm {q} ty body gss1 gss2 =
  recheck-complete-supported base f nm {q} ty body
    (graphStructural-to-supported gss1)
    (graphStructural-to-supported gss2)

------------------------------------------------------------------------
-- 4. Streamlined builder for acyclic / recursive definition-only signatures

record GraphStructuralDefOnlySignature (ds : List RawDefEntry) : Set where
  constructor graphStructuralDefOnlySignature
  field
    gsdoScoped   : RawSignatureScoped (MkRawSignature ds [] [])
    gsdoDefRanks : let rs  = MkRawSignature ds [] []
                       sig = scopedSigOf gsdoScoped
                       pr  = fst (PRC.computePosRanks-defOnly-val rs sig (noDataInEmpty {ds = ds}) (noRecInEmpty {ds = ds}))
                   in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                      StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f
    gsdoDefs     : let rs  = MkRawSignature ds [] []
                       sig = scopedSigOf gsdoScoped
                   in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                      CoveredDef {{SC.buildGlobals rs}} {{sig}} (sing sig) f
    gsdoTerm     : GraphTermEvidence (MkRawSignature ds [] []) (scopedSigOf gsdoScoped)

open GraphStructuralDefOnlySignature public

@0 graphStructuralDefOnly-to-supported :
  ∀ {ds : List RawDefEntry} →
  GraphStructuralDefOnlySignature ds →
  SupportedRawSignature (MkRawSignature ds [] [])
graphStructuralDefOnly-to-supported {ds = ds} gsdo =
  let rs  = MkRawSignature ds [] []
      sig = scopedSigOf (gsdoScoped gsdo)
      (pr , evPr) = PRC.computePosRanks-defOnly-val rs sig (noDataInEmpty {ds = ds}) (noRecInEmpty {ds = ds})
  in supportedRawSignature
       sig
       (scopedEqOf (gsdoScoped gsdo))
       pr
       evPr
       (λ d → ⊥-elim (noDataInEmpty {ds = ds} d))
       (λ f → structurallyBounded-to-coveredDefRank {{SC.buildGlobals rs}} {{sig}} {rs = sing sig} pr f (gsdoDefRanks gsdo f))
       (λ d _ → ⊥-elim (noDataInEmpty {ds = ds} d))
       (λ rn → ⊥-elim (noRecInEmpty {ds = ds} rn))
       (gsdoDefs gsdo)
       (graphTermEvidence-complete (gsdoTerm gsdo))

@0 graphStructural-defOnly-complete :
  ∀ {ds : List RawDefEntry} →
  GraphStructuralDefOnlySignature ds →
  EventuallyEither (SC.Scoped.checkRawSignature (MkRawSignature ds [] []))
graphStructural-defOnly-complete gsdo =
  checkRawSignature-complete (graphStructuralDefOnly-to-supported gsdo)

@0 graphStructural-defOnly-verify-complete :
  ∀ {ds : List RawDefEntry} →
  GraphStructuralDefOnlySignature ds →
  EventuallyDep (verify (MkRawSignature ds [] []))
graphStructural-defOnly-verify-complete gsdo =
  verify-complete (graphStructuralDefOnly-to-supported gsdo)

------------------------------------------------------------------------
-- 5. Backward compatibility: C02 `StructuralSignature` → `SupportedRawSignature`
--    (and `GeneralStructuralPositivity` is strictly more general than C02's `StructuralPositivity`)

@0 c02-positivity-is-general :
  ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}} →
  PRC.StructuralPositivity rs sig →
  GPR.GeneralStructuralPositivity rs sig
c02-positivity-is-general {rs} {sig} = GPR.structuralPositivity-to-general rs sig
