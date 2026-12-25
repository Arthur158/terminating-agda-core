{-# OPTIONS --erasure #-}

-- | Part IX & X of C06: FLAGSHIP Level 3 (`DependentRecursiveSignature`) →
-- Level 2 (`EventuallyDep (verify rs)`) Audit for `vlookup`.
--
-- **FLAGSHIP C06 DELIVERABLE**:
--   `vlookup : (A : Set₀) → (n : Nat) → Vec A n → Fin n → A`
--
-- Proves:
--   - `lvl3-VLookup : DependentRecursiveSignature rs-VLookup` (Level 3!)
--   - `lvl2-VLookup-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-VLookup)`
--   - `lvl2-VLookup-verify : EventuallyDep (verify rs-VLookup)` (Level 2!)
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
import Agda.Core.Metatheory.SourceStructuralDescent as SSD
import Agda.Core.Metatheory.SourceRecursionCoverage as SRV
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
open import Agda.Core.Metatheory.IndexedProofFactorization
open import Agda.Core.Metatheory.IndexedVectorPrograms using (rs-VLookup; sc-VLookup)
open import Agda.Core.Metatheory.IndexedVLookupDef using (gVL; sigVL; sigVL-eq; vlookup-def)

module Agda.Core.Metatheory.IndexedVLookupAudit where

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
            SRV.recognizeSourceRecIn SSD.lookupDC SSD.extendDCR
            sigVL

  @0 lvl3-VLookup : Level3Recursive rs-VLookup
  lvl3-VLookup =
    let g   = gVL
        sig = sigVL
        pe : PosRankEvidence rs-VLookup sig
        pe = preValue (MkPosRanks (0 ∷ 0 ∷ 0 ∷ []) [] (0 ∷ []))
               (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                  (flMore (flMore (flMore (flMore (flMore _))))) → refl })
    in drs-transport sc-VLookup sig (scopedSig-eq sc-VLookup sig sigVL-eq)
         pe
         (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                structuralIndexedDatatype {{g}} {{sig}}
                  stEmpty (covSort0 {{g}} {{sig}}) stEmpty
            ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                structuralIndexedDatatype {{g}} {{sig}}
                  stEmpty (covSort0 {{g}} {{sig}})
                  (stData0 refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.nil {{g}} {{sig}} {rs = sing sig}) stEmpty)
            ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) →
                structuralIndexedDatatype {{g}} {{sig}}
                  (parTel-oneSet0 {{g}} {{sig}})
                  (covSort0 {{g}} {{sig}})
                  (stData0 refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.nil {{g}} {{sig}} {rs = sing sig}) stEmpty)
            ; (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩)) })
         (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                rankBoundedTerm-complete {{g}} {{sig}} body refl
            ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
         (λ { -- Nat: zero, suc
              (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                structuralIndexedCon {{g}} {{sig}} stbEmpty nspstEmpty ixEmpty
            ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                structuralIndexedCon {{g}} {{sig}}
                  (stbData0 refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.nil {{g}} {{sig}} {rs = sing sig}) stbEmpty)
                  (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                  ixEmpty
            ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
              -- Fin: fzero, fsuc
            ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                structuralIndexedCon {{g}} {{sig}}
                  (stbData0 refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.nil {{g}} {{sig}} {rs = sing sig}) stbEmpty)
                  (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                  (single-conIndex-covered {{g}} {{sig}}
                    (checkDataCon-same {{g}} {{sig}} refl refl
                      (ConC.nil {{g}} {{sig}} {rs = sing sig})
                      (ConC.cons {{g}} {{sig}}
                        (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                        (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
            ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                structuralIndexedCon {{g}} {{sig}}
                  (stbData0 refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (stbData0 refl
                      (ConC.nil {{g}} {{sig}} {rs = sing sig})
                      (ConC.cons {{g}} {{sig}}
                        (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                        (ConC.nil {{g}} {{sig}} {rs = sing sig})) stbEmpty))
                  (nspstExtend (nspsBase (spsData refl nosNil nosNil))
                    (nspstExtend (nspsBase (spsData refl nosNil (nosCons noVar nosNil))) nspstEmpty))
                  (single-conIndex-covered {{g}} {{sig}}
                    (checkDataCon-same {{g}} {{sig}} refl refl
                      (ConC.nil {{g}} {{sig}} {rs = sing sig})
                      (ConC.cons {{g}} {{sig}}
                        (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                        (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
            ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
              -- Vec: vnil, vcons
            ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                structuralIndexedCon {{g}} {{sig}}
                  stbEmpty nspstEmpty
                  (single-conIndex-covered {{g}} {{sig}}
                    (checkDataCon-same {{g}} {{sig}} refl refl
                      (ConC.nil {{g}} {{sig}} {rs = sing sig})
                      (ConC.nil {{g}} {{sig}} {rs = sing sig})))
            ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                structuralIndexedCon {{g}} {{sig}}
                  (stbData0 refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (stbVarSet0 (⟨ _ ⟩ (inThere inHere)) refl
                      (stbData0 refl
                        (ConC.cons {{g}} {{sig}}
                          (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                          (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                        (ConC.cons {{g}} {{sig}}
                          (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                          (ConC.nil {{g}} {{sig}} {rs = sing sig})) stbEmpty)))
                  (nspstExtend (nspsBase (spsData refl nosNil nosNil))
                    (nspstExtend (nspsBase (spsNoOcc noVar))
                      (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) (nosCons noVar nosNil))) nspstEmpty)))
                  (single-conIndex-covered {{g}} {{sig}}
                    (checkDataCon-same {{g}} {{sig}} refl refl
                      (ConC.nil {{g}} {{sig}} {rs = sing sig})
                      (ConC.cons {{g}} {{sig}}
                        (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                        (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
            ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
            ; (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩)) _ })
         (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
         vlookup-def
         (λ _ → 0) (λ _ → Suc (Suc Zero))
         (fromJust-ok (SRV.recognizeSourceRecDefs rs-VLookup sig (λ _ → 0) (λ _ → Suc (Suc Zero))) refl)

@0 lvl2-VLookup-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-VLookup)
lvl2-VLookup-checkRaw = dependent-signature-complete (dependentRecursive-to-dependent lvl3-VLookup)

@0 lvl2-VLookup-verify : Level2Eventual rs-VLookup
lvl2-VLookup-verify = dependentRecursive-verify-complete lvl3-VLookup
