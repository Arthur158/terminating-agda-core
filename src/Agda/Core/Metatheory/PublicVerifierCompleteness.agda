{-# OPTIONS --erasure #-}

-- | General public-verifier completeness (`verify`, `recheck`, `checkSteps`,
-- `checkPipeline`) from `SupportedRawSignature` (C02 Section 12).
--
-- Eliminates C01's operational `EventuallyDep (verify ...)` hypotheses by
-- proving `verify-complete : SupportedRawSignature rs → EventuallyDep (verify rs)`
-- directly from `checkCore-complete` and `Checked.verifyFrom`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
module Agda.Core.Metatheory.PublicVerifierCompleteness where

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection using (checkCore)
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws
open import Agda.Core.Reflection.CheckedPipeline

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.SignatureCompleteness

------------------------------------------------------------------------
-- 1. General `verify` completeness (`SupportedRawSignature → EventuallyDep (verify rs)`)

@0 verify-complete :
  ∀ {rs : RawSignature} →
  SupportedRawSignature rs →
  EventuallyDep (verify rs)
verify-complete {rs = rs} srs =
  let (fl₀ , ok) = checkCore-complete srs
  in fl₀ , λ fl le →
       let ((sig , wf) , eq) = ok fl le
       in go fl sig wf (checkCore rs fl) refl eq
  where
    @0 go : ∀ fl (sig : Signature {{SC.buildGlobals rs}})
              (wf : SC.Scoped.WfFullSignature rs sig)
              (res : Either String (Σ[ s ∈ Signature {{SC.buildGlobals rs}} ] SC.Scoped.WfFullSignature rs s))
              (@0 eqR : checkCore rs fl ≡ res) →
              res ≡ Right (sig , wf) →
              Σ[ a ∈ Accepted rs fl ] (verifyFrom rs fl res eqR ≡ Right a)
    go _ sig wf (Right (.sig , .wf)) eqR refl = accepted sig wf eqR , refl

@0 verify-complete-nat :
  ∀ {rs : RawSignature} →
  SupportedRawSignature rs →
  EventuallyDepNat (verify rs)
verify-complete-nat srs = eventuallyDep-to-nat (verify-complete srs)

------------------------------------------------------------------------
-- 2. General `recheck`, `checkSteps`, and `checkPipeline` completeness
--    directly from `SupportedRawSignature` (no operational `verify` assumptions!)

@0 recheck-complete-supported :
  ∀ (base : RawSignature) (pass : RawTerm → RawTerm)
    (n : Name) {q} (a : RawType) (body : RawTerm) →
  let entry = MkRawDefEntry n q a (RFunctionDef body) in
  SupportedRawSignature (extendWith base entry) →
  SupportedRawSignature (extendWith base (rewriteBody pass entry)) →
  EventuallyDep (λ fl → recheck base fl pass entry)
recheck-complete-supported base pass n {q} a body sPre sPost =
  recheck-complete base pass n {q} a body (verify-complete sPre) (verify-complete sPost)

@0 supportedSteps-to-verifiedSteps :
  ∀ {s : RawSignature} {fs : Pipeline} →
  SupportedSteps s fs →
  VerifiedSteps s fs
supportedSteps-to-verifiedSteps supDone = verDone
supportedSteps-to-verifiedSteps (supStep sHead sTail) =
  verStep (verify-complete sHead) (supportedSteps-to-verifiedSteps sTail)

@0 checkSteps-complete-supported :
  ∀ (idx : Nat) (s : RawSignature) (fs : Pipeline) →
  SupportedSteps s fs →
  EventuallyDep (λ fl → checkSteps fl idx s fs)
checkSteps-complete-supported idx s fs steps =
  checkSteps-complete idx s fs (supportedSteps-to-verifiedSteps steps)

@0 checkPipeline-complete-supported :
  ∀ (s : RawSignature) (fs : Pipeline) →
  SupportedRawSignature s →
  SupportedSteps s fs →
  EventuallyDep (λ fl → checkPipeline s fl fs)
checkPipeline-complete-supported s fs sInit sSteps =
  checkPipeline-complete s fs (verify-complete sInit) (supportedSteps-to-verifiedSteps sSteps)

@0 checkPipeline-complete-supported-nat :
  ∀ (s : RawSignature) (fs : Pipeline) →
  SupportedRawSignature s →
  SupportedSteps s fs →
  EventuallyDepNat (λ fl → checkPipeline s fl fs)
checkPipeline-complete-supported-nat s fs sInit sSteps =
  eventuallyDep-to-nat (checkPipeline-complete-supported s fs sInit sSteps)
