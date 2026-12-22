{-# OPTIONS --erasure #-}

-- | Structural whole-program completeness & computable fuel bounds (C02 Sections 13 & 15).
--
-- Unifies all C02 assumption-elimination modules into `StructuralSignature rs`:
--   - `ssScoped`     (`RawSignatureScoped rs`) replaces `srsScoped` via `RawScopeCompleteness`.
--   - `ssPositivity` (`StructuralPositivity`) replaces `srsPosRanksOk` via `PositivityRankCompleteness`.
--   - `ssDefRanks`   (`StructurallyBoundedDef`) replaces `srsDefRanks` via `DefinitionRankCompleteness`.
--   - `ssTerm`       (`EdgeFreeDef`) replaces `srsTerm` via `AcyclicTerminationCompleteness`.
--
-- Proves:
--   - `structural-to-supported : StructuralSignature rs → SupportedRawSignature rs`
--   - `structural-signature-complete : StructuralSignature rs → EventuallyEither (checkRawSignature rs)`
--   - `structural-verify-complete : StructuralSignature rs → EventuallyDep (verify rs)`
--   - `StructuralDefOnlySignature`: streamlined constructor for definition-only signatures
--     that discharges datatype/constructor/record/positivity obligations automatically!
--   - `signatureBudget`, `signatureBudgetNat`, `signatureBudget-sufficient`,
--     `signatureBudget-verify-sufficient`: explicit fuel bounds with soundness proofs.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
module Agda.Core.Metatheory.StructuralSignature where

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection using (checkCore)
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.BatchLaws
open import Agda.Core.Reflection.CheckedPipeline

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.DefinitionRankCompleteness
import Agda.Core.Metatheory.PositivityRankCompleteness as PRC
import Agda.Core.Metatheory.AcyclicTerminationCompleteness as ATC
open import Agda.Core.Metatheory.PublicVerifierCompleteness

------------------------------------------------------------------------
-- 1. Structural whole-signature evidence (replacing C01's operational fields)

-- Helper: extract the scoped `Signature` canonically from `RawSignatureScoped rs`.
@0 scopedSigOf : ∀ {rs : RawSignature} → RawSignatureScoped rs → Signature {{SC.buildGlobals rs}}
scopedSigOf {rs = rs} h = fst (scopeCheckSignature-complete rs h)

@0 scopedEqOf : ∀ {rs : RawSignature} (h : RawSignatureScoped rs) →
  SC.Scoped.scopeCheckSignature rs ≡ Right (scopedSigOf h)
scopedEqOf {rs = rs} h = snd (scopeCheckSignature-complete rs h)

-- Helper: extract the converged `PosRanks` canonically from `StructuralPositivity`.
@0 posRanksOf : ∀ {rs : RawSignature} (sig : Signature {{SC.buildGlobals rs}}) →
  PRC.StructuralPositivity rs sig → PosRanks
posRanksOf {rs = rs} sig sp = fst (PRC.computePosRanks-structural-val rs sig sp)

-- Main structural whole-signature record: ZERO operational `scopeCheckSignature`,
-- `computePosRanks`, `checkWfDefRank`, or `checkWfTermination` fields!
record StructuralSignature (rs : RawSignature) : Set where
  constructor structuralSignature
  field
    ssScoped     : RawSignatureScoped rs
    ssPositivity : PRC.StructuralPositivity rs (scopedSigOf ssScoped)
    ssDatas      : ∀ (d : Globals.NameData (SC.buildGlobals rs)) →
                   CoveredDatatype {{SC.buildGlobals rs}} {{scopedSigOf ssScoped}} (sing (scopedSigOf ssScoped)) d
    ssDefRanks   : ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                   StructurallyBoundedDef {{SC.buildGlobals rs}} {{scopedSigOf ssScoped}}
                     (posRanksOf (scopedSigOf ssScoped) ssPositivity) f
    ssCons       : ∀ (d : Globals.NameData (SC.buildGlobals rs))
                     (c : Globals.NameDataCon (SC.buildGlobals rs) d) →
                   CoveredDataConstructor {{SC.buildGlobals rs}} {{scopedSigOf ssScoped}} (sing (scopedSigOf ssScoped))
                     (posRanksOf (scopedSigOf ssScoped) ssPositivity) d c
    ssRecs       : ∀ (r : Globals.NameRec (SC.buildGlobals rs)) →
                   CoveredRecord {{SC.buildGlobals rs}} {{scopedSigOf ssScoped}} (sing (scopedSigOf ssScoped))
                     (posRanksOf (scopedSigOf ssScoped) ssPositivity) r
    ssDefs       : ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                   CoveredDef {{SC.buildGlobals rs}} {{scopedSigOf ssScoped}} (sing (scopedSigOf ssScoped)) f
    ssTerm       : ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                   ATC.EdgeFreeDef rs (scopedSigOf ssScoped) f

open StructuralSignature public

------------------------------------------------------------------------
-- 2. Bridge: `StructuralSignature rs → SupportedRawSignature rs`

@0 structural-to-supported :
  ∀ {rs : RawSignature} →
  StructuralSignature rs →
  SupportedRawSignature rs
structural-to-supported {rs = rs} ss =
  let sig    = scopedSigOf (ssScoped ss)
      eqS    = scopedEqOf (ssScoped ss)
      pr     = posRanksOf sig (ssPositivity ss)
      prOk   = fst (snd (PRC.computePosRanks-structural-val rs sig (ssPositivity ss)))
      defR   = λ f → structurallyBounded-to-coveredDefRank {{SC.buildGlobals rs}} {{sig}}
                       {rs = sing sig} pr f (ssDefRanks ss f)
      termOk = ATC.checkWfTermination-edgeFree-complete rs sig (ssTerm ss)
  in supportedRawSignature
       sig eqS pr prOk
       (ssDatas ss) defR (ssCons ss) (ssRecs ss) (ssDefs ss) termOk

------------------------------------------------------------------------
-- 3. Streamlined builder for definition-only signatures (`rawDatas = []`, `rawRecs = []`)

opaque
  unfolding ScopeThings SC.listToScope

  @0 noDataInEmpty : ∀ {ds} → Globals.NameData (SC.buildGlobals (MkRawSignature ds [] [])) → ⊥
  noDataInEmpty (⟨ _ ⟩ (_ ⟨ () ⟩))

  @0 noRecInEmpty : ∀ {ds} → Globals.NameRec (SC.buildGlobals (MkRawSignature ds [] [])) → ⊥
  noRecInEmpty (⟨ _ ⟩ (_ ⟨ () ⟩))

-- Automatically discharges datatypes, constructors, records, AND positivity-rank
-- convergence (`computePosRanks-defOnly-val`)!
record StructuralDefOnlySignature (ds : List RawDefEntry) : Set where
  constructor structuralDefOnlySignature
  field
    sdoScoped   : RawSignatureScoped (MkRawSignature ds [] [])
    sdoDefRanks : let rs  = MkRawSignature ds [] []
                      sig = scopedSigOf sdoScoped
                      pr  = fst (PRC.computePosRanks-defOnly-val rs sig (noDataInEmpty {ds = ds}) (noRecInEmpty {ds = ds}))
                  in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                     StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f
    sdoDefs     : let rs  = MkRawSignature ds [] []
                      sig = scopedSigOf sdoScoped
                  in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                     CoveredDef {{SC.buildGlobals rs}} {{sig}} (sing sig) f
    sdoTerm     : let rs  = MkRawSignature ds [] []
                      sig = scopedSigOf sdoScoped
                  in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                     ATC.EdgeFreeDef rs sig f

open StructuralDefOnlySignature public

@0 structuralDefOnly-to-supported :
  ∀ {ds : List RawDefEntry} →
  StructuralDefOnlySignature ds →
  SupportedRawSignature (MkRawSignature ds [] [])
structuralDefOnly-to-supported {ds = ds} sdo =
  let rs     = MkRawSignature ds [] []
      sig    = scopedSigOf (sdoScoped sdo)
      eqS    = scopedEqOf (sdoScoped sdo)
      (pr , prOk) = PRC.computePosRanks-defOnly-val rs sig (noDataInEmpty {ds = ds}) (noRecInEmpty {ds = ds})
      defR   = λ f → structurallyBounded-to-coveredDefRank {{SC.buildGlobals rs}} {{sig}}
                       {rs = sing sig} pr f (sdoDefRanks sdo f)
      termOk = ATC.checkWfTermination-edgeFree-complete rs sig (sdoTerm sdo)
  in defOnlyRawSignature-supported ds sig eqS pr prOk defR (sdoDefs sdo) termOk

------------------------------------------------------------------------
-- 4. Whole-program completeness & public verifier completeness from `StructuralSignature`

@0 structural-signature-complete :
  ∀ {rs : RawSignature} →
  StructuralSignature rs →
  EventuallyEither (SC.Scoped.checkRawSignature rs)
structural-signature-complete ss =
  checkRawSignature-complete (structural-to-supported ss)

@0 structural-signature-complete-nat :
  ∀ {rs : RawSignature} →
  StructuralSignature rs →
  EventuallyNat (SC.Scoped.checkRawSignature rs)
structural-signature-complete-nat ss =
  checkRawSignature-complete-nat (structural-to-supported ss)

@0 structural-checkCore-complete :
  ∀ {rs : RawSignature} →
  StructuralSignature rs →
  EventuallyEither (checkCore rs)
structural-checkCore-complete ss =
  checkCore-complete (structural-to-supported ss)

@0 structural-verify-complete :
  ∀ {rs : RawSignature} →
  StructuralSignature rs →
  EventuallyDep (verify rs)
structural-verify-complete ss =
  verify-complete (structural-to-supported ss)

@0 structural-verify-complete-nat :
  ∀ {rs : RawSignature} →
  StructuralSignature rs →
  EventuallyDepNat (verify rs)
structural-verify-complete-nat ss =
  verify-complete-nat (structural-to-supported ss)

@0 structural-recheck-complete :
  ∀ (base : RawSignature) (pass : RawTerm → RawTerm)
    (n : Name) {q} (a : RawType) (body : RawTerm) →
  let entry = MkRawDefEntry n q a (RFunctionDef body) in
  StructuralSignature (extendWith base entry) →
  StructuralSignature (extendWith base (rewriteBody pass entry)) →
  EventuallyDep (λ fl → recheck base fl pass entry)
structural-recheck-complete base pass n {q} a body ssPre ssPost =
  recheck-complete-supported base pass n {q} a body
    (structural-to-supported ssPre) (structural-to-supported ssPost)

@0 structural-defOnly-complete :
  ∀ {ds : List RawDefEntry} →
  StructuralDefOnlySignature ds →
  EventuallyEither (SC.Scoped.checkRawSignature (MkRawSignature ds [] []))
structural-defOnly-complete sdo =
  checkRawSignature-complete (structuralDefOnly-to-supported sdo)

@0 structural-defOnly-verify-complete :
  ∀ {ds : List RawDefEntry} →
  StructuralDefOnlySignature ds →
  EventuallyDep (verify (MkRawSignature ds [] []))
structural-defOnly-verify-complete sdo =
  verify-complete (structuralDefOnly-to-supported sdo)

------------------------------------------------------------------------
-- 5. Explicit fuel budgets & sufficiency proofs (C02 Section 15)

@0 signatureBudget : ∀ {rs : RawSignature} → StructuralSignature rs → Fuel
signatureBudget ss = fst (structural-signature-complete ss)

@0 signatureBudgetNat : ∀ {rs : RawSignature} → StructuralSignature rs → Nat
signatureBudgetNat ss = fuelToNat (signatureBudget ss)

@0 signatureBudget-sufficient :
  ∀ {rs : RawSignature} (ss : StructuralSignature rs) (fl : Fuel) →
  signatureBudget ss ≤Fuel fl →
  SucceedsAt (SC.Scoped.checkRawSignature rs) fl
signatureBudget-sufficient ss fl le = snd (structural-signature-complete ss) fl le

@0 signatureBudget-verify-sufficient :
  ∀ {rs : RawSignature} (ss : StructuralSignature rs) (fl : Fuel) →
  signatureBudget ss ≤Fuel fl →
  Σ[ a ∈ Accepted rs fl ] (verify rs fl ≡ Right a)
signatureBudget-verify-sufficient ss fl le =
  snd (structural-verify-complete ss) fl le

------------------------------------------------------------------------
-- Definition-only witnesses also inhabit the full structural fragment.
-- The two rank computations agree by observing the same worker at a
-- common budget. No uniqueness of proofs or monotonicity is required.
import Agda.Core.Metatheory.PositivityGraph as PG
open import Agda.Core.Metatheory.PositivityRelaxation using (allNil)

private
  @0 impossible-slot : ∀ {A : Set} → ⊥ → A
  impossible-slot ()

  @0 same-eventual-value : ∀ {A : Set} {m : Fuel → Either String A} {x y} →
    EventuallyValue m x → EventuallyValue m y → x ≡ y
  same-eventual-value {A} (i , a) (j , b) =
    inject (trans (sym (a (maxF i j) (fl-maxL i j))) (b (maxF i j) (fl-maxR i j)))
    where
      inject : ∀ {x y : A} → _≡_ {A = Either String A} (Right x) (Right y) → x ≡ y
      inject refl = refl

opaque
  unfolding ScopeThings RScope SC.listToScope SC.listToRScope
            SC.singListScope SC.singListRScope SC.Scoped.ScopeCheckThings
            PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  @0 defOnly-to-structural : ∀ {ds} → StructuralDefOnlySignature ds →
    StructuralSignature (MkRawSignature ds [] [])
  defOnly-to-structural {ds} h =
    let rs = MkRawSignature ds [] []
        sig = scopedSigOf (sdoScoped h)
        nd = noDataInEmpty {ds = ds}
        nr = noRecInEmpty {ds = ds}
        deps = PG.collectAllDefPosEdges-val rs sig (SC.Scoped.singDefScope rs) id [] allNil allNil
        sp = PRC.structuralPositivity-nonStrict rs sig
          (λ d _ → impossible-slot (nd d)) (λ r → impossible-slot (nr r)) (snd (snd (snd deps)))
        eq = same-eventual-value {m = SC.Scoped.computePosRanks rs sig}
          (snd (PRC.computePosRanks-defOnly-val rs sig nd nr))
          (fst (snd (PRC.computePosRanks-structural-val rs sig sp)))
    in structuralSignature (sdoScoped h) sp (λ d → impossible-slot (nd d))
         (λ f → subst0 (λ pr → StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f)
                        eq (sdoDefRanks h f))
         (λ d _ → impossible-slot (nd d)) (λ r → impossible-slot (nr r)) (sdoDefs h) (sdoTerm h)
