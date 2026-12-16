{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.ErasureCertificate
open import Agda.Core.Metatheory.StableConversion
open import Agda.Core.Metatheory.CheckedReduction using (certify-types; certify-terms)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.ErasureCorrectness
  using (QDefErased-just; QEBox)
import Agda.Core.Metatheory.TotalCompiler as TC

-- A proof constructor is legitimately erased, yet the structural and
-- usage policies both exclude it. The total compiler must still succeed.
module Agda.Core.Metatheory.ProofObservationAudit where

rs : RawSignature
rs = MkRawSignature
  (MkRawDefEntry "proof" QOmega (REl (RSProp RLZero) (RData 0 [] []))
    (RFunctionDef (RDataCon 0 0 [])) ∷ [])
  (MkRawDataEntry "UnitP" (RSProp RLZero) [] []
    (MkRawConEntry "unit" [] [] ∷ []) ∷ []) []
open SC.Scoped rs
module T = TC rs
import Agda.Core.Metatheory.ProductionCorrectness as PC
open PC.WithRawSig rs using (deriveTable)
private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig
fuelN : Nat → Fuel
fuelN 0       = None
fuelN (suc n) = More {{fuelN n}}

fuel10 : Fuel
fuel10 = fuelN 10

isRight : ∀ {A B : Set} → Either A B → Set
isRight (Left _)  = ⊥
isRight (Right _) = ⊤

getRight : ∀ {A B : Set} (e : Either A B) → isRight e → B
getRight (Right b) _ = b

opaque
  unfolding ScopeThings RScope ScopeCheckThings deriveTable
  sig : Signature
  sig = getRight scopeCheckSignature tt
  checked : WfFullSignature sig
  checked = snd (getRight (checkRawSignature fuel10) tt)
  tab : ErasedDefTab sig defScope id
  tab = getRight (eraseSignatureFromWf sig fuel10 checked) tt

  @0 f : NameIn defScope
  f = ⟨ "proof" ⟩ (Zero ⟨ IsZero refl ⟩)
  @0 d : NameData
  d = ⟨ "UnitP" ⟩ (Zero ⟨ IsZero refl ⟩)
  @0 c : NameDataCon d
  c = ⟨ "unit" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 no-certificate : Certificate {{sig = sig}} (lookupErasedTab tab) → ⊥
  no-certificate (structural h) with QDefErased-just {{sig = sig}} (h f) refl refl
  ... | _ , refl , QEBox ()
  no-certificate (byUsage h) with QDefErased-just {{sig = sig}} (h f) refl refl
  ... | _ , refl , QEBox ()

  ok : checkRawSignature fuel10 ≡ Right (sig , checked)
  ok = refl
  module C = T.Checked fuel10 sig checked ok
  @0 fallback : C.choose f ≡ C.full
  fallback = refl

  @0 proofTy : Type mempty
  proofTy = El (SProp TLZero) (TData d TSNil TSNil)

  @0 unit : Term mempty
  unit = TDataCon {d = d} c TSNil

  @0 accepts-inhabitants : isRight
    (runTCM {{sig = sig}} (compare-terms {{sig = sig}} CtxEmpty proofTy (TDef f) unit) (MkTCEnv {{sig = sig}} (sing sig) fuel10))
  accepts-inhabitants = tt

  @0 rejects-level : isRight
    (runTCM {{sig = sig}} (compare-terms {{sig = sig}} CtxEmpty proofTy (TDef f) TLZero) (MkTCEnv {{sig = sig}} (sing sig) fuel10)) → ⊥
  rejects-level ()

  -- Non-reflexive typed conversion, via reduction of the annotation.
  @0 accepts-reduction : isRight
    (runTCM {{sig = sig}} (compare-types {{sig = sig}} CtxEmpty levelSort
      (TAnn TLevel (sortType levelSort)) TLevel) (MkTCEnv {{sig = sig}} (sing sig) fuel10))
  accepts-reduction = tt

  @0 certifies-inhabitants : isRight
    (runTCM {{sig = sig}} (certify-terms {{sig = sig}} CtxEmpty proofTy (TDef f) unit) (MkTCEnv {{sig = sig}} (sing sig) fuel10))
  certifies-inhabitants = tt

  @0 rejects-level-certificate : isRight
    (runTCM {{sig = sig}} (certify-terms {{sig = sig}} CtxEmpty proofTy (TDef f) TLZero) (MkTCEnv {{sig = sig}} (sing sig) fuel10)) → ⊥
  rejects-level-certificate ()

  -- Non-reflexive typed conversion, via reduction of the annotation.
  @0 certifies-reduction : isRight
    (runTCM {{sig = sig}} (certify-types {{sig = sig}} CtxEmpty levelSort
      (TAnn TLevel (sortType levelSort)) TLevel) (MkTCEnv {{sig = sig}} (sing sig) fuel10))
  certifies-reduction = tt
