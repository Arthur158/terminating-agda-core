{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Syntax
open import Agda.Core.Syntax.CoreHaskell using (HSig; HGlobal; nameInIdx)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.ObservableCorrectness using (ObsVal; EvalCObs)
open import Agda.Core.Metatheory.CoreHaskellCorrectness using (EvalHObs; lowerObs; eTerm-to-core-haskell-preserves-obs)
import Agda.Core.Metatheory.Conservative as Base
import Agda.Core.Metatheory.IntrinsicReduction as SR
import Agda.Core.Metatheory.ProductionCorrectness as PC
import Agda.Core.Metatheory.TotalCompiler as Total
open import Agda.Core.Reflection.Checked using (Accepted)

module Agda.Core.Reflection.Evidence {rs fl} (checked : Accepted rs fl) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
    sig : Signature
    sig = Accepted.signature checked
  open module @0 G = Globals ig
  open SC.Scoped rs
  open PC.WithRawSig rs using (wfFullSig-defs)
  module T = Total rs
  wf = Accepted.derivation checked

-- Compute the conservative target directly from the accepted signature.
output : HSig
output = T.fullTarget sig

@0 agrees : T.compileFull fl ≡ Right output
agrees = cong (λ res → T.fullTarget ∘ fst <$> res) (Accepted.success checked)

@0 preserves : (f : NameIn defScope) {ov : ObsVal} → EvalCObs (TDef f) ov →
  EvalHObs output [] (HGlobal (nameInIdx f)) (lowerObs ov)
preserves f obs = eTerm-to-core-haskell-preserves-obs singDefScope (Base.preserves obs)

-- The extra validator is partial. A successful lookup carries its link
-- to the raw slot, the original signature, and the precise evaluation.
record Entry (i : Nat) : Set where
  constructor certified
  field
    slot : NameIn defScope
    @0 located : scopeCheckNatIn i singDefScope ≡ Right slot
    @0 proofs : SR.AllDefinitions (wfFullSig-defs wf) × SR.Preserved (TDef slot) (getType sig slot)

  open module @0 Proof = SR.Preserved (snd proofs) public using
    (intrinsic-source; intrinsic-reduction; subject-reduction; regular-reduction; formation; runs; valueC; typed-value)

  @0 validated : T.ValidatedEntry fl slot
  validated = T.validated sig wf (Accepted.success checked) proofs

@0 validate : Fuel → (i : Nat) → Either String (Entry i)
validate budget i with scopeCheckNatIn i singDefScope in eq
... | Left err = Left err
... | Right f = (λ p → certified f eq p) <$>
  runTCM (SR.validate-def singDefScope (wfFullSig-defs wf) budget f)
    (MkTCEnv (sing sig) budget)
