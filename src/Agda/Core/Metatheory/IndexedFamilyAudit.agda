{-# OPTIONS --erasure #-}

-- | Part IX (Group B) of C05: Multi-Index & Dependent-Index Family Audit.
--
-- Companion to `IndexedProgramAudit.agda` (`Fin`, `Vec`, `Eq`).
-- Verifies **2 additional indexed datatype families** through the COMPLETE
-- `DependentStructuralSignature → checkRawSignature → verify` pipeline:
--
--   4. Multi-index `Le : Nat → Nat → Set₀` (`leZero`, `leSuc`) (P40–P42)
--   5. Dependent-index `DepIx (A : Set₀) : (n : Nat) → Vec A n → Set₀`
--      (`depNil : DepIx A zero vnil`) (P43–P45)
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Rules.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Positivity
open import Agda.Core.Checkers.Termination
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked

open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.DefinitionRankCompleteness
open import Agda.Core.Metatheory.StructuralPositivity
open import Agda.Core.Metatheory.ConstructorIndexCompleteness
import Agda.Core.Metatheory.GraphStructuralCoverage as GSC
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.PublicVerifierCompleteness
open import Agda.Core.Metatheory.DependentTelescopeCompleteness
open import Agda.Core.Metatheory.ParameterizedPositivityCompleteness
open import Agda.Core.Metatheory.IndexedDatatypeCompleteness
open import Agda.Core.Metatheory.DependentConstructorCompleteness
open import Agda.Core.Metatheory.DependentSignatureCompleteness
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC
open import Agda.Core.Metatheory.ParameterizedProgramAudit
open import Agda.Core.Metatheory.IndexedRawBuilders

module Agda.Core.Metatheory.IndexedFamilyAudit where

------------------------------------------------------------------------
-- 4. Multi-index `Le : Nat → Nat → Set₀` (`leZero`, `leSuc`) (P40–P42)

rs-Le : RawSignature
rs-Le = MkRawSignature [] (dataNatRaw ∷ dataLeRaw ∷ []) []

@0 sc-Le : RawSignatureScoped rs-Le
sc-Le = fromJust-ok (recognizeRawSignatureScoped rs-Le) refl

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn

  @0 pos40-dss-Le : DependentStructuralSignature rs-Le
  pos40-dss-Le = go (scopedSigOf sc-Le) (scopedEqOf sc-Le)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Le}}) →
              SC.Scoped.scopeCheckSignature rs-Le ≡ Right sig →
              DependentStructuralSignature rs-Le
      go sig refl =
        let pe : PosRankEvidence rs-Le sig
            pe = preValue (MkPosRanks (0 ∷ 0 ∷ []) [] [])
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
        in dss-transport sc-Le sig (scopedSig-eq sc-Le sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Le}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-Le}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Le}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-Le}} {{sig}})
                      (stData0 refl (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}) (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig})
                        (stData0 refl (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}) (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}) stEmpty))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Le}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Le}} {{sig}}
                      (stbData0 refl (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}) (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty) ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Le}} {{sig}}
                      (stbData0 refl (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}) (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      (two-conIndices-covered {{SC.buildGlobals rs-Le}} {{sig}}
                        (checkDataCon-same {{SC.buildGlobals rs-Le}} {{sig}} refl refl
                          (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig})
                          (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}))
                        (chkVarFast {{SC.buildGlobals rs-Le}} {{sig}} (⟨ _ ⟩ inHere) refl refl))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Le}} {{sig}}
                      (stbData0 refl (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}) (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig})
                        (stbData0 refl (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}) (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig})
                          (stbData0 refl (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig})
                            (ConC.cons {{SC.buildGlobals rs-Le}} {{sig}}
                              (chkVarFast {{SC.buildGlobals rs-Le}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                              (ConC.cons {{SC.buildGlobals rs-Le}} {{sig}}
                                (chkVarFast {{SC.buildGlobals rs-Le}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                                (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}))) stbEmpty)))
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil))
                        (nspstExtend (nspsBase (spsData refl nosNil nosNil))
                          (nspstExtend (nspsBase (spsData refl nosNil (nosCons noVar (nosCons noVar nosNil)))) nspstEmpty)))
                      (two-conIndices-covered {{SC.buildGlobals rs-Le}} {{sig}}
                        (checkDataCon-same {{SC.buildGlobals rs-Le}} {{sig}} refl refl
                          (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig})
                          (ConC.cons {{SC.buildGlobals rs-Le}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-Le}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig})))
                        (checkDataCon-same {{SC.buildGlobals rs-Le}} {{sig}} refl refl
                          (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig})
                          (ConC.cons {{SC.buildGlobals rs-Le}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-Le}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-Le}} {{sig}} {rs = sing sig}))))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-Le sig id) refl))

@0 pos41-Le-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Le)
pos41-Le-checkRaw = dependent-signature-complete pos40-dss-Le

@0 pos42-Le-verify : EventuallyDep (verify rs-Le)
pos42-Le-verify = dependent-verify-complete pos40-dss-Le

------------------------------------------------------------------------
-- 5. Dependent-index `DepIx (A : Set₀) : (n : Nat) → Vec A n → Set₀` (P43–P45)

rs-DepIx : RawSignature
rs-DepIx = MkRawSignature [] (dataNatRaw ∷ dataVecRaw 1 ∷ dataDepIxRaw ∷ []) []

@0 sc-DepIx : RawSignatureScoped rs-DepIx
sc-DepIx = fromJust-ok (recognizeRawSignatureScoped rs-DepIx) refl

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn

  @0 pos43-dss-DepIx : DependentStructuralSignature rs-DepIx
  pos43-dss-DepIx = go (scopedSigOf sc-DepIx) (scopedEqOf sc-DepIx)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-DepIx}}) →
              SC.Scoped.scopeCheckSignature rs-DepIx ≡ Right sig →
              DependentStructuralSignature rs-DepIx
      go sig refl =
        let pe : PosRankEvidence rs-DepIx sig
            pe = preValue (MkPosRanks (0 ∷ 0 ∷ 0 ∷ []) [] [])
                   (fuelOfNat 6 , λ { (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore (flMore _)))))) → refl })
        in dss-transport sc-DepIx sig (scopedSig-eq sc-DepIx sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-DepIx}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-DepIx}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-DepIx}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-DepIx}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-DepIx}} {{sig}})
                      (stData0 refl (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig}) (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig}) stEmpty)
                ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-DepIx}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-DepIx}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-DepIx}} {{sig}})
                      (stData0 refl (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig}) (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig})
                        (stData0 refl
                          (ConC.cons {{SC.buildGlobals rs-DepIx}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-DepIx}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig}))
                          (ConC.cons {{SC.buildGlobals rs-DepIx}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-DepIx}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig})) stEmpty))
                ; (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-DepIx}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-DepIx}} {{sig}}
                      (stbData0 refl (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig}) (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty) ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-DepIx}} {{sig}}
                      stbEmpty nspstEmpty
                      (single-conIndex-covered {{SC.buildGlobals rs-DepIx}} {{sig}}
                        (checkDataCon-same {{SC.buildGlobals rs-DepIx}} {{sig}} refl refl
                          (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig})
                          (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig})))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-DepIx}} {{sig}}
                      (stbData0 refl (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig}) (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig})
                        (stbVarSet0 (⟨ _ ⟩ (inThere inHere)) refl
                          (stbData0 refl
                            (ConC.cons {{SC.buildGlobals rs-DepIx}} {{sig}}
                              (chkVarFast {{SC.buildGlobals rs-DepIx}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                              (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig}))
                            (ConC.cons {{SC.buildGlobals rs-DepIx}} {{sig}}
                              (chkVarFast {{SC.buildGlobals rs-DepIx}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                              (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig})) stbEmpty)))
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil))
                        (nspstExtend (nspsBase (spsNoOcc noVar))
                          (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) (nosCons noVar nosNil))) nspstEmpty)))
                      (single-conIndex-covered {{SC.buildGlobals rs-DepIx}} {{sig}}
                        (checkDataCon-same {{SC.buildGlobals rs-DepIx}} {{sig}} refl refl
                          (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig})
                          (ConC.cons {{SC.buildGlobals rs-DepIx}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-DepIx}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig}))))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-DepIx}} {{sig}}
                      stbEmpty nspstEmpty
                      (two-conIndices-covered {{SC.buildGlobals rs-DepIx}} {{sig}}
                        (checkDataCon-same {{SC.buildGlobals rs-DepIx}} {{sig}} refl refl
                          (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig})
                          (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig}))
                        (checkDataCon-same {{SC.buildGlobals rs-DepIx}} {{sig}} refl refl
                          (ConC.cons {{SC.buildGlobals rs-DepIx}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-DepIx}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig}))
                          (ConC.nil {{SC.buildGlobals rs-DepIx}} {{sig}} {rs = sing sig})))
                ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) (⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩))
                ; (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-DepIx sig id) refl))

@0 pos44-DepIx-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-DepIx)
pos44-DepIx-checkRaw = dependent-signature-complete pos43-dss-DepIx

@0 pos45-DepIx-verify : EventuallyDep (verify rs-DepIx)
pos45-DepIx-verify = dependent-verify-complete pos43-dss-DepIx
