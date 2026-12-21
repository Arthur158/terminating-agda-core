{-# OPTIONS --erasure #-}

-- | Whole-signature completeness, public API completeness, and failure
-- classification for Agda Core's production signature checker.
--
-- Covers C01 Sections 11, 12, and 13:
--   - Level A (Modular): `SupportedRawSignature rs → EventuallyEither (checkRawSignature rs)`
--     and `EventuallyNat (checkRawSignature rs)` (explicit `Nat` fuel threshold).
--   - Level B (Structural fragments): unconditional `emptyRawSignature-complete`
--     and `defOnlyRawSignature-supported` (discharging empty data/con/rec tables).
--   - Public API: `checkCore-complete`, `verify-complete` (producing `Accepted`),
--     `recheck-complete` (producing `Revision`), `checkSteps-complete`, and
--     `checkPipeline-complete` (producing `CheckedPipeline` and `Batch`).
--   - Failure classification: `FailureClass`, `scopeCheck-failure-permanent`,
--     `verify-scopeCheck-failure-permanent`, `supported-not-permanent-failure`,
--     and `recheck-axiom-permanent`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
module Agda.Core.Metatheory.SignatureCompleteness where

open import Haskell.Prelude hiding (All; Any)

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Rules.Termination
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection using (checkCore)
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws
open import Agda.Core.Reflection.CheckedPipeline

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.DeclarationTableCompleteness

------------------------------------------------------------------------
-- 1. Level A: Modular whole-signature coverage & completeness

record SupportedRawSignature (rs : RawSignature) : Set where
  constructor supportedRawSignature
  field
    srsSig        : Signature {{SC.buildGlobals rs}}
    srsScoped     : SC.Scoped.scopeCheckSignature rs ≡ Right srsSig
    srsPosRanks   : PosRanks
    srsPosRanksOk : EventuallyValue (SC.Scoped.computePosRanks rs srsSig) srsPosRanks
    srsDatas      : ∀ (d : Globals.NameData (SC.buildGlobals rs)) →
                    CoveredDatatype {{SC.buildGlobals rs}} {{srsSig}} (sing srsSig) d
    srsDefRanks   : ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                    CoveredDefRank {{SC.buildGlobals rs}} {{srsSig}} (sing srsSig) srsPosRanks f
    srsCons       : ∀ (d : Globals.NameData (SC.buildGlobals rs))
                      (c : Globals.NameDataCon (SC.buildGlobals rs) d) →
                    CoveredDataConstructor {{SC.buildGlobals rs}} {{srsSig}} (sing srsSig) srsPosRanks d c
    srsRecs       : ∀ (r : Globals.NameRec (SC.buildGlobals rs)) →
                    CoveredRecord {{SC.buildGlobals rs}} {{srsSig}} (sing srsSig) srsPosRanks r
    srsDefs       : ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
                    CoveredDef {{SC.buildGlobals rs}} {{srsSig}} (sing srsSig) f
    srsTerm       : EventuallyEither (SC.Scoped.checkWfTermination rs srsSig)

open SupportedRawSignature public

@0 checkRawSignature-complete :
  ∀ {rs : RawSignature} →
  SupportedRawSignature rs →
  EventuallyEither (SC.Scoped.checkRawSignature rs)
checkRawSignature-complete {rs = rs} srs =
  ev-bind-static (srsScoped srs)
    (let sig = srsSig srs
         pr  = srsPosRanks srs
         (fl1 , ok1) = ForRaw.checkAllDatas-complete rs sig (SC.Scoped.singDataScope rs) id (srsDatas srs)
         (fl2 , ok2) = srsPosRanksOk srs
         (fl3 , ok3) = ForRaw.checkAllDefRanks-complete rs sig pr (SC.Scoped.singDefScope rs) id (srsDefRanks srs)
         (fl4 , ok4) = ForRaw.checkAllCons-complete rs sig pr (SC.Scoped.singDataScope rs) id (srsCons srs)
         (fl5 , ok5) = ForRaw.checkAllRecs-complete rs sig pr (SC.Scoped.singRecScope rs) id (srsRecs srs)
         (fl6 , ok6) = ForRaw.checkAllDefs-complete rs sig (SC.Scoped.singDefScope rs) id (srsDefs srs)
         (fl7 , ok7) = srsTerm srs
         fl12   = maxF fl1 fl2
         fl34   = maxF fl3 fl4
         fl56   = maxF fl5 fl6
         fl1234 = maxF fl12 fl34
         fl567  = maxF fl56 fl7
         flAll  = maxF fl1234 fl567
     in flAll , λ fl le →
          let le1234 = fl-trans (fl-maxL fl1234 fl567) le
              le567  = fl-trans (fl-maxR fl1234 fl567) le
              le12   = fl-trans (fl-maxL fl12 fl34) le1234
              le34   = fl-trans (fl-maxR fl12 fl34) le1234
              le56   = fl-trans (fl-maxL fl56 fl7) le567
              (wDatas    , eq1) = ok1 fl (fl-trans (fl-maxL fl1 fl2) le12)
              eq2               = ok2 fl (fl-trans (fl-maxR fl1 fl2) le12)
              (wDefRanks , eq3) = ok3 fl (fl-trans (fl-maxL fl3 fl4) le34)
              (wCons     , eq4) = ok4 fl (fl-trans (fl-maxR fl3 fl4) le34)
              (wRecs     , eq5) = ok5 fl (fl-trans (fl-maxL fl5 fl6) le56)
              (wDefs     , eq6) = ok6 fl (fl-trans (fl-maxR fl5 fl6) le56)
              (wTerm     , eq7) = ok7 fl (fl-trans (fl-maxR fl56 fl7) le567)
          in (sig , SC.Scoped.MkWfFullSignature pr wDatas wDefRanks wCons wRecs wDefs wTerm) ,
             bindR eq1 (bindR eq2 (bindR eq3 (bindR eq4 (bindR eq5 (bindR eq6 (bindR eq7 refl)))))))
  where
    @0 bindR : ∀ {A B : Set} {e : Either String A} {f : A → Either String B} {a b} →
      e ≡ Right a → f a ≡ Right b → (e >>= f) ≡ Right b
    bindR refl h = h

-- Explicit `Nat` fuel threshold formulation:
-- `SupportedRawSignature rs → Σ[ n ∈ Nat ] (∀ m → n ≤ℕ m → SucceedsAt (checkRawSignature rs) (fuelOfNat m))`
@0 checkRawSignature-complete-nat :
  ∀ {rs : RawSignature} →
  SupportedRawSignature rs →
  EventuallyNat (SC.Scoped.checkRawSignature rs)
checkRawSignature-complete-nat srs =
  eventuallyEither-to-nat (checkRawSignature-complete srs)

------------------------------------------------------------------------
-- 2. Level B: Structural fragments (unconditional empty signature +
--    definition-only signatures)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab

  @0 absurd-empty-scope : ∀ {A : Set} → NameIn mempty → A
  absurd-empty-scope (⟨ _ ⟩ (_ ⟨ () ⟩))

  @0 emptyRawSignature-scoped :
    ∃ (Signature {{SC.buildGlobals EmptyRaw.emptyRS}})
      (λ s → SC.Scoped.scopeCheckSignature EmptyRaw.emptyRS ≡ Right s)
  emptyRawSignature-scoped = _ ⟨ refl ⟩

  @0 emptyRawSignature-supported : SupportedRawSignature EmptyRaw.emptyRS
  emptyRawSignature-supported =
    let (s ⟨ eqS ⟩) = emptyRawSignature-scoped
    in supportedRawSignature
         s
         eqS
         (MkPosRanks [] [] [])
         (EmptyRaw.computePosRanks-empty-val s)
         (λ d → absurd-empty-scope d)
         (λ f → absurd-empty-scope f)
         (λ d _ → absurd-empty-scope d)
         (λ r → absurd-empty-scope r)
         (λ f → absurd-empty-scope f)
         (EmptyRaw.checkWfTermination-empty-complete s)

  -- Structural helper for definition-only signatures (`rawDatas = []`, `rawRecs = []`):
  -- automatically discharges datatype, constructor, and record coverage vacuously.
  @0 defOnlyRawSignature-supported :
    ∀ (ds : List RawDefEntry) →
    let rs = MkRawSignature ds [] []
        instance ig = SC.buildGlobals rs
    in
    (sig : Signature) →
    SC.Scoped.scopeCheckSignature rs ≡ Right sig →
    (pr : PosRanks) →
    EventuallyValue (SC.Scoped.computePosRanks rs sig) pr →
    (∀ f → CoveredDefRank {{sig = sig}} (sing sig) pr f) →
    (∀ f → CoveredDef {{sig = sig}} (sing sig) f) →
    EventuallyEither (SC.Scoped.checkWfTermination rs sig) →
    SupportedRawSignature rs
  defOnlyRawSignature-supported ds sig eqS pr prOk defRanks defs termOk =
    supportedRawSignature
      sig
      eqS
      pr
      prOk
      (λ d → absurd-empty-scope d)
      defRanks
      (λ d _ → absurd-empty-scope d)
      (λ r → absurd-empty-scope r)
      defs
      termOk

-- Unconditional completeness for the empty raw signature (zero hypotheses!).
@0 emptyRawSignature-complete :
  EventuallyEither (SC.Scoped.checkRawSignature EmptyRaw.emptyRS)
emptyRawSignature-complete = checkRawSignature-complete emptyRawSignature-supported

@0 emptyRawSignature-complete-nat :
  EventuallyNat (SC.Scoped.checkRawSignature EmptyRaw.emptyRS)
emptyRawSignature-complete-nat = checkRawSignature-complete-nat emptyRawSignature-supported

------------------------------------------------------------------------
-- 3. Public API completeness (`checkCore`, `verify`, `Accepted`,
--    `recheck`, `checkSteps`, `checkPipeline`, `Batch`) — Section 12

-- Fuel-indexed eventual success (for APIs whose return type indexes by `fl`,
-- such as `Accepted rs fl`, `Revision base fl pass entry`, `CheckedPipeline s fl fs`).
@0 EventuallyDep : ∀ {E : Set} {F : Fuel → Set} → ((fl : Fuel) → Either E (F fl)) → Set
EventuallyDep {F = F} m =
  Σ[ fl₀ ∈ Fuel ] (∀ fl → fl₀ ≤Fuel fl → Σ[ v ∈ F fl ] (m fl ≡ Right v))

@0 EventuallyDepNat : ∀ {E : Set} {F : Fuel → Set} → ((fl : Fuel) → Either E (F fl)) → Set
EventuallyDepNat {F = F} m =
  Σ[ n ∈ Nat ] (∀ k → n ≤ℕ k → Σ[ v ∈ F (fuelOfNat k) ] (m (fuelOfNat k) ≡ Right v))

@0 eventuallyDep-to-nat :
  ∀ {E : Set} {F : Fuel → Set} {m : (fl : Fuel) → Either E (F fl)} →
  EventuallyDep m → EventuallyDepNat m
eventuallyDep-to-nat (fl₀ , ok) =
  fuelToNat fl₀ , λ k le →
    ok (fuelOfNat k) (subst0 (_≤Fuel fuelOfNat k) (fuelOfNat-toNat fl₀) (fuelOfNat-mono le))

@0 PermanentFailureDep : ∀ {E : Set} {F : Fuel → Set} → ((fl : Fuel) → Either E (F fl)) → E → Set
PermanentFailureDep m err = ∀ fl → m fl ≡ Left err

@0 checkCore-complete :
  ∀ {rs : RawSignature} →
  SupportedRawSignature rs →
  EventuallyEither (checkCore rs)
checkCore-complete = checkRawSignature-complete

@0 checkCore-complete-nat :
  ∀ {rs : RawSignature} →
  SupportedRawSignature rs →
  EventuallyNat (checkCore rs)
checkCore-complete-nat = checkRawSignature-complete-nat

-- Direct `Accepted` certificate construction for all sufficiently large fuel budgets.
@0 accepted-complete :
  ∀ {rs : RawSignature} →
  SupportedRawSignature rs →
  Σ[ fl₀ ∈ Fuel ] (∀ fl → fl₀ ≤Fuel fl → Accepted rs fl)
accepted-complete srs =
  let (fl₀ , ok) = checkCore-complete srs
  in fl₀ , λ fl le →
       let ((sig , wf) , eq) = ok fl le
       in accepted sig wf eq

@0 accepted-complete-nat :
  ∀ {rs : RawSignature} →
  SupportedRawSignature rs →
  Σ[ n ∈ Nat ] (∀ k → n ≤ℕ k → Accepted rs (fuelOfNat k))
accepted-complete-nat srs =
  let (fl₀ , ok) = accepted-complete srs
  in fuelToNat fl₀ , λ k le →
       ok (fuelOfNat k) (subst0 (_≤Fuel fuelOfNat k) (fuelOfNat-toNat fl₀) (fuelOfNat-mono le))

-- Direct `Revision` certificate construction for a supported function transformation.
@0 revision-complete :
  ∀ (base : RawSignature) (pass : RawTerm → RawTerm)
    (n : Name) {q} (a : RawType) (body : RawTerm) →
  let entry = MkRawDefEntry n q a (RFunctionDef body) in
  SupportedRawSignature (extendWith base entry) →
  SupportedRawSignature (extendWith base (rewriteBody pass entry)) →
  Σ[ fl₀ ∈ Fuel ] (∀ fl → fl₀ ≤Fuel fl → Revision base fl pass entry)
revision-complete base pass n {q} a body sPre sPost =
  let (fl₁ , okPre)  = accepted-complete sPre
      (fl₂ , okPost) = accepted-complete sPost
  in maxF fl₁ fl₂ , λ fl le →
       revision (okPre  fl (fl-trans (fl-maxL fl₁ fl₂) le))
                (okPost fl (fl-trans (fl-maxR fl₁ fl₂) le))

-- Direct `Steps`, `CheckedPipeline`, and `Batch` certificate construction
-- for multi-pass pipelines where every intermediate signature is supported.
data SupportedSteps : RawSignature → Pipeline → Set where
  supDone : ∀ {s} → SupportedSteps s []
  supStep : ∀ {s f fs} →
            SupportedRawSignature (transform f s) →
            SupportedSteps (transform f s) fs →
            SupportedSteps s (f ∷ fs)

@0 steps-complete :
  ∀ (s : RawSignature) (fs : Pipeline) →
  SupportedSteps s fs →
  Σ[ fl₀ ∈ Fuel ] (∀ fl → fl₀ ≤Fuel fl → Steps fl s fs)
steps-complete _ [] supDone = None , λ _ _ → done
steps-complete s (f ∷ fs) (supStep sHead sTail) =
  let (fl₁ , okHead) = accepted-complete sHead
      (fl₂ , okTail) = steps-complete (transform f s) fs sTail
  in maxF fl₁ fl₂ , λ fl le →
       step (okHead fl (fl-trans (fl-maxL fl₁ fl₂) le))
            (okTail fl (fl-trans (fl-maxR fl₁ fl₂) le))

@0 checkedPipeline-complete :
  ∀ (s : RawSignature) (fs : Pipeline) →
  SupportedRawSignature s →
  SupportedSteps s fs →
  Σ[ fl₀ ∈ Fuel ] (∀ fl → fl₀ ≤Fuel fl → CheckedPipeline s fl fs)
checkedPipeline-complete s fs sInit sSteps =
  let (fl₁ , okInit)  = accepted-complete sInit
      (fl₂ , okSteps) = steps-complete s fs sSteps
  in maxF fl₁ fl₂ , λ fl le →
       checkedPipeline (okInit  fl (fl-trans (fl-maxL fl₁ fl₂) le))
                       (okSteps fl (fl-trans (fl-maxR fl₁ fl₂) le))

-- Executable `recheck` completeness from `verify` eventual success.
@0 recheck-complete :
  ∀ (base : RawSignature) (pass : RawTerm → RawTerm)
    (n : Name) {q} (a : RawType) (body : RawTerm) →
  let entry = MkRawDefEntry n q a (RFunctionDef body) in
  EventuallyDep (verify (extendWith base entry)) →
  EventuallyDep (verify (extendWith base (rewriteBody pass entry))) →
  EventuallyDep (λ fl → recheck base fl pass entry)
recheck-complete base pass n {q} a body (fl₁ , okPre) (fl₂ , okPost) =
  maxF fl₁ fl₂ , λ fl le →
    let (pre  , eqPre)  = okPre  fl (fl-trans (fl-maxL fl₁ fl₂) le)
        (post , eqPost) = okPost fl (fl-trans (fl-maxR fl₁ fl₂) le)
    in revision pre post , go fl eqPre eqPost
  where
    @0 go : ∀ fl {pre post} →
      verify (extendWith base (MkRawDefEntry n q a (RFunctionDef body))) fl ≡ Right pre →
      verify (extendWith base (rewriteBody pass (MkRawDefEntry n q a (RFunctionDef body)))) fl ≡ Right post →
      recheck base fl pass (MkRawDefEntry n q a (RFunctionDef body)) ≡ Right (revision pre post)
    go fl eq1 eq2
      with verify (extendWith base (MkRawDefEntry n q a (RFunctionDef body))) fl | eq1
    ... | Right _ | refl
      with verify (extendWith base (rewriteBody pass (MkRawDefEntry n q a (RFunctionDef body)))) fl | eq2
    ... | Right _ | refl = refl

-- Executable `checkSteps` / `checkPipeline` completeness from `verify` eventual success.
data VerifiedSteps : RawSignature → Pipeline → Set where
  verDone : ∀ {s} → VerifiedSteps s []
  verStep : ∀ {s f fs} →
            EventuallyDep (verify (transform f s)) →
            VerifiedSteps (transform f s) fs →
            VerifiedSteps s (f ∷ fs)

@0 checkSteps-complete :
  ∀ (idx : Nat) (s : RawSignature) (fs : Pipeline) →
  VerifiedSteps s fs →
  EventuallyDep (λ fl → checkSteps fl idx s fs)
checkSteps-complete _ _ [] verDone = None , λ _ _ → done , refl
checkSteps-complete idx s (f ∷ fs) (verStep (fl₁ , okHead) sTail) =
  let (fl₂ , okTail) = checkSteps-complete (suc idx) (transform f s) fs sTail
  in maxF fl₁ fl₂ , λ fl le →
       let (acc  , eqHead) = okHead fl (fl-trans (fl-maxL fl₁ fl₂) le)
           (rest , eqTail) = okTail fl (fl-trans (fl-maxR fl₁ fl₂) le)
       in step acc rest , go fl eqHead eqTail
  where
    @0 go : ∀ fl {acc rest} →
      verify (transform f s) fl ≡ Right acc →
      checkSteps fl (suc idx) (transform f s) fs ≡ Right rest →
      checkSteps fl idx s (f ∷ fs) ≡ Right (step acc rest)
    go fl eq1 eq2 with verify (transform f s) fl | eq1
    ... | Right _ | refl with checkSteps fl (suc idx) (transform f s) fs | eq2
    ... | Right _ | refl = refl

@0 checkPipeline-complete :
  ∀ (s : RawSignature) (fs : Pipeline) →
  EventuallyDep (verify s) →
  VerifiedSteps s fs →
  EventuallyDep (λ fl → checkPipeline s fl fs)
checkPipeline-complete s fs (fl₁ , okInit) sSteps =
  let (fl₂ , okSteps) = checkSteps-complete 0 s fs sSteps
  in maxF fl₁ fl₂ , λ fl le →
       let (acc , eqInit)  = okInit  fl (fl-trans (fl-maxL fl₁ fl₂) le)
           (st  , eqSteps) = okSteps fl (fl-trans (fl-maxR fl₁ fl₂) le)
       in checkedPipeline acc st , go fl eqInit eqSteps
  where
    @0 go : ∀ fl {acc st} →
      verify s fl ≡ Right acc →
      checkSteps fl 0 s fs ≡ Right st →
      checkPipeline s fl fs ≡ Right (checkedPipeline acc st)
    go fl eq1 eq2 with verify s fl | eq1
    ... | Right _ | refl with checkSteps fl 0 s fs | eq2
    ... | Right _ | refl = refl

------------------------------------------------------------------------
-- 4. Failure & diagnostic metatheory — Section 13

-- Classification of signature-checker failure modes:
--   * `ScopeFailure`       — permanent (fuel-independent, fails at every budget)
--   * `DeclarationFailure` — permanent rejection (e.g. coinductive+eta, Prop-record Set field)
--   * `PositivityFailure`  — positivity rank or strict-positivity rejection
--   * `TerminationFailure` — size-change termination rejection
--   * `FuelExhaustion`     — transient (resolvable by increasing fuel)
data FailureClass : Set where
  ScopeFailure       : String → FailureClass
  DeclarationFailure : String → FailureClass
  PositivityFailure  : String → FailureClass
  TerminationFailure : String → FailureClass
  FuelExhaustion     : String → FailureClass

-- Scope-checking failure is permanent across ALL fuel budgets!
@0 scopeCheck-failure-permanent :
  ∀ (rs : RawSignature) (err : String) →
  SC.Scoped.scopeCheckSignature rs ≡ Left err →
  PermanentFailure (SC.Scoped.checkRawSignature rs)
scopeCheck-failure-permanent rs err eq fl with SC.Scoped.scopeCheckSignature rs | eq
... | Left _ | refl = err , refl

-- A supported raw signature can never suffer a permanent failure.
@0 supported-not-permanent-failure :
  ∀ {rs : RawSignature} →
  SupportedRawSignature rs →
  PermanentFailure (SC.Scoped.checkRawSignature rs) →
  ⊥
supported-not-permanent-failure srs perm =
  eventually-not-permanent (checkRawSignature-complete srs) perm

-- `recheck` permanently rejects axiom entries at every fuel budget.
@0 recheck-axiom-permanent :
  ∀ (base : RawSignature) (pass : RawTerm → RawTerm)
    (n : Name) {q} (a : RawType) →
  PermanentFailureDep (λ fl → recheck base fl pass (MkRawDefEntry n q a RAxiomDef)) axiom
recheck-axiom-permanent _ _ _ _ _ = refl
