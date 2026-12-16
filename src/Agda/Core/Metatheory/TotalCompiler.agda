{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Syntax.RuntimeIR using (lowerToR; lowerSig)
open import Agda.Core.Syntax.CoreHaskell using (HSig; HExpr; HGlobal; nameInIdx; lowerToH; lowerSigToH)
open import Agda.Core.Reduce
open import Agda.Core.Checkers.OptimizeErased
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.ErasureCertificate
open import Agda.Core.Metatheory.CoreHaskellCorrectness
  using ( EvalHObs; lowerObs; eTerm-to-core-haskell-preserves-obs )
open import Agda.Core.Metatheory.ObservableCorrectness using (ObsVal; EvalCObs; maskObsVal)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (defMaskOf)
import Agda.Core.Metatheory.IntrinsicReduction as SR
open import Agda.Core.Rules.Typing using (TyDef)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
import Agda.Core.Metatheory.Conservative as Base
import Agda.Core.Metatheory.ProductionCorrectness as PC

-- Each entry gets either its certified optimized program or a full-arity
-- program. Selection never inspects the observation or the source evaluation.
module Agda.Core.Metatheory.TotalCompiler (rs : RawSignature) where

open SC.Scoped rs
open PC.WithRawSig rs
private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

module Checked (fl : Fuel) (sig : Signature) (wf : WfFullSignature sig)
               (ok : checkRawSignature fl ≡ Right (sig , wf)) where
  private instance
    @0 active : Signature
    active = sig

  data Plan (f : NameIn defScope) : Set where
    full : Plan f
    optimized : (t : ErasedDefTab sig defScope id)
      → eraseSignatureFromWf sig fl wf ≡ Right t
      → Certificate (lookupErasedTab t)
      → getDefQty sig f ≡ QOmega
      → defMaskOf (prodDefMasks sig fl t) f ≡ []
      → Plan f

  @0 choose : (f : NameIn defScope) → Plan f
  choose f with decQty (getDefQty sig f) QOmega
  ... | False ⟨ _ ⟩ = full
  ... | True ⟨ q ⟩ with eraseSignatureFromWf sig fl wf in er
  ...   | Left _ = full
  ...   | Right t with deriveTable t
  ...     | Nothing = full
  ...     | Just cert with defMaskOf (prodDefMasks sig fl t) f in mask
  ...       | _ ∷ _ = full
  ...       | [] = optimized t er (structural cert) q mask

  @0 target : ∀ {f} → Plan f → HSig
  target full = lowerSigToH singDefScope (lowerSig Base.table)
  target (optimized t _ _ _ _) =
    lowerSigToH singDefScope (lowerSig (λ g →
      lookupOptList (optimizeErasedSignature sig fl t) (value (proj₂ g))))

  @0 layout : ∀ {f} → Plan f → ObsVal → ObsVal
  layout full ov = ov
  layout (optimized t _ _ _ _) ov =
    let ms = prodFinalFieldMasks sig fl t in maskObsVal (fst ms) (snd ms) ov

  @0 sound : ∀ {f} (p : Plan f) {ov} → EvalCObs (TDef f) ov
    → EvalHObs (target p) [] (HGlobal (nameInIdx f)) (lowerObs (layout p ov))
  sound full obs = eTerm-to-core-haskell-preserves-obs singDefScope (Base.preserves obs)
  sound {f} (optimized t er h q mask) obs =
    production-from-wf-to-core-haskell fl ok er f h q mask obs

  @0 compile : NameIn defScope → HSig
  compile f = target (choose f)

  @0 correct : (f : NameIn defScope) {ov : ObsVal} → EvalCObs (TDef f) ov
    → EvalHObs (compile f) [] (HGlobal (nameInIdx f)) (lowerObs (layout (choose f) ov))
  correct f = sound (choose f)

-- A computational entry point without proof arguments, suitable even when
-- erasure uses proof-only information unavailable at run time.
fullTarget : Signature → HSig
fullTarget sig = lowerSigToH singDefScope
  (lowerSig (λ f → Base.keep {{sig = sig}} <$> getBody sig f))

compileFull : Fuel → Either String HSig
compileFull fl = fullTarget ∘ fst <$> checkRawSignature fl

@0 compileFull-correct : ∀ {fl sig wf}
  → checkRawSignature fl ≡ Right (sig , wf)
  → Σ[ out ∈ HSig ] ((compileFull fl ≡ Right out) ×
    ((f : NameIn defScope) {ov : ObsVal {{sig = sig}}}
      → EvalCObs {{sig = sig}} (TDef f) ov
      → EvalHObs {{sig = sig}} out [] (HGlobal (nameInIdx f)) (lowerObs {{sig = sig}} ov)))
compileFull-correct {fl} {sig} ok =
  fullTarget sig , (cong (λ res → fullTarget ∘ fst <$> res) ok ,
    λ f obs → eTerm-to-core-haskell-preserves-obs {{sig = sig}} singDefScope
      (Base.preserves {{sig = sig}} obs))

-- Optional stronger check for a closed entry. Inconclusive validation
-- never blocks compileFull. A successful result ties both proofs to the
-- same signature, source entry, declared type and compiled output.
record ValidatedEntry (fl : Fuel) (f : NameIn defScope) : Set where
  constructor validated
  field
    signature : Signature
    wf : WfFullSignature signature
    checked : checkRawSignature fl ≡ Right (signature , wf)
    certificates : SR.AllDefinitions {{sig = signature}} (wfFullSig-defs wf) × SR.Preserved {{sig = signature}} (TDef f) (getType signature f)

  module @0 Compiler = Checked fl signature wf checked

  @0 output : HSig
  output = Compiler.compile f

  @0 compiled : ∀ {ov : ObsVal {{sig = signature}}} → EvalCObs {{sig = signature}} (TDef f) ov
    → EvalHObs {{sig = signature}} output [] (HGlobal (nameInIdx f))
        (lowerObs {{sig = signature}} (Compiler.layout (Compiler.choose f) ov))
  compiled = Compiler.correct f

  @0 evidence : SR.Preserved {{sig = signature}} (TDef f) (getType signature f)
  evidence = snd certificates

  open module @0 Proof = SR.Preserved {{sig = signature}} evidence public using (intrinsic-source; intrinsic-reduction; subject-reduction; regular-reduction; formation; runs; valueC; typed-value)

@0 validateEntry : (fl budget : Fuel) (f : NameIn defScope) → Either String (ValidatedEntry fl f)
validateEntry fl budget f with checkRawSignature fl in ok
... | Left err = Left err
... | Right (sig , wf) = validated sig wf ok <$>
  runTCM {{sig = sig}} (SR.validate-def {{sig = sig}} singDefScope (wfFullSig-defs wf) budget f)
    (MkTCEnv {{sig = sig}} (sing sig) budget)
