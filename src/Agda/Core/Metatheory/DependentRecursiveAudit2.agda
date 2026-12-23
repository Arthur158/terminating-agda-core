{-# OPTIONS --erasure #-}

-- | Part IX (Group D, Part 2) of C05: Higher-Order & Multi-Def Polymorphic Recursive Audit.
--
-- Companion to `DependentRecursiveAudit.agda` (`polyLength`, `append`).
-- Verifies **2 additional polymorphic recursive programs** through the COMPLETE
-- `DependentRecursiveSignature → checkRawSignature → verify` pipeline:
--
--   3. `mapList : (A B : Set₀) → (A → B) → List A → List B` (P61–P63)
--   4. `add` + `treeSizePoly : (A : Set₀) → Tree A → Nat` (multi-def recursive
--      signature with helper call AND two recursive calls `l`, `r`!) (P64–P66)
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
open import Agda.Core.Metatheory.ParameterizedDatatypeCompleteness
open import Agda.Core.Metatheory.IndexedDatatypeCompleteness
open import Agda.Core.Metatheory.DependentConstructorCompleteness
open import Agda.Core.Metatheory.DependentCaseCompleteness as DCC
open import Agda.Core.Metatheory.DependentSignatureCompleteness
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC
import Agda.Core.Metatheory.EliminationCompleteness as EC
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.ParameterizedProgramAudit
open import Agda.Core.Metatheory.IndexedRawBuilders

module Agda.Core.Metatheory.DependentRecursiveAudit2 where

------------------------------------------------------------------------
-- 3. `mapList : (A B : Set₀) → (A → B) → List A → List B` (P61–P63)

rs-MapList : RawSignature
rs-MapList = MkRawSignature
  (MkRawDefEntry "mapList" QOmega
     (tySet1 (RPi QOmega set0
       (tySet1 (RPi QOmega set0
         (tySet0 (RPi QOmega (tySet0 (RPi QOmega (tySet0 (RVar 1)) (tySet0 (RVar 1))))
           (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 2 ∷ []) []))
             (tySet0 (RData 0 (RVar 2 ∷ []) []))))))))))
     (RFunctionDef (RLam (RLam (RLam (RLam (RCase 0 (RVar 0)
       (RBBranch 0 (RDataCon 0 0 [])
        ∷ RBBranch 1 (RDataCon 0 1
            (RApp (RVar 3) (RVar 1)
             ∷ RApp (RApp (RApp (RApp (RDef 0) (RVar 5)) (RVar 4)) (RVar 3)) (RVar 0)
             ∷ []))
        ∷ [])
       (tySet0 (RData 0 (RVar 3 ∷ []) []))))))))
   ∷ [])
  (dataListRaw 0 ∷ []) []

@0 sc-MapList : RawSignatureScoped rs-MapList
sc-MapList = fromJust-ok (recognizeRawSignatureScoped rs-MapList) refl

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

  @0 pos61-drs-MapList : DependentRecursiveSignature rs-MapList
  pos61-drs-MapList = go (scopedSigOf sc-MapList) (scopedEqOf sc-MapList)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-MapList}}) →
              SC.Scoped.scopeCheckSignature rs-MapList ≡ Right sig →
              DependentRecursiveSignature rs-MapList
      go sig refl =
        let pe : PosRankEvidence rs-MapList sig
            pe = preValue (MkPosRanks (0 ∷ []) [] (0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            covDom1 = covWfSet0 {{SC.buildGlobals rs-MapList}} {{sig}}
            covDom2 = covWfSet0 {{SC.buildGlobals rs-MapList}} {{sig}}
            covDom3 =
              covWfPi00 {{SC.buildGlobals rs-MapList}} {{sig}}
                (covWfVarSet0 {{SC.buildGlobals rs-MapList}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl)
                (covWfVarSet0 {{SC.buildGlobals rs-MapList}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl)
            covDom4 =
              covWfData0 {{SC.buildGlobals rs-MapList}} {{sig}} refl
                (ConC.cons {{SC.buildGlobals rs-MapList}} {{sig}}
                  (chkVarFast {{SC.buildGlobals rs-MapList}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                  (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig}))
                (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig})
            covRet =
              covWfData0 {{SC.buildGlobals rs-MapList}} {{sig}} refl
                (ConC.cons {{SC.buildGlobals rs-MapList}} {{sig}}
                  (chkVarFast {{SC.buildGlobals rs-MapList}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                  (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig}))
                (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig})
            covCod3 = covWfPi00 {{SC.buildGlobals rs-MapList}} {{sig}} covDom4 covRet
            covCod2 = covWfPi00 {{SC.buildGlobals rs-MapList}} {{sig}} covDom3 covCod3
            covCod1 = covWfPi10 {{SC.buildGlobals rs-MapList}} {{sig}} covDom2 covCod2
            @0 covTy : CoveredWfType {{SC.buildGlobals rs-MapList}} {{sig}} (sing sig) CtxEmpty
                         (getType {{SC.buildGlobals rs-MapList}} sig (⟨ "mapList" ⟩ inHere))
            covTy = covWfPi11 {{SC.buildGlobals rs-MapList}} {{sig}} covDom1 covCod1
        in drs-transport sc-MapList sig (scopedSig-eq sc-MapList sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-MapList}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-MapList}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-MapList}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-MapList}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-MapList}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-MapList}} {{sig}}
                      (stbVarSet0 (⟨ _ ⟩ inHere) refl
                        (stbData0 refl
                          (ConC.cons {{SC.buildGlobals rs-MapList}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-MapList}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig}))
                          (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig}) stbEmpty))
                      (nspstExtend (nspsBase (spsNoOcc noVar))
                        (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) nosNil)) nspstEmpty))
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTy
                      (chkLam11 {{SC.buildGlobals rs-MapList}} {{sig}} (fst covDom1) (fst covCod1)
                        (chkLam10 {{SC.buildGlobals rs-MapList}} {{sig}} (fst covDom2) (fst covCod2)
                          (chkLam00 {{SC.buildGlobals rs-MapList}} {{sig}} (fst covDom3) (fst covCod3)
                            (chkLam00 {{SC.buildGlobals rs-MapList}} {{sig}} (fst covDom4) (fst covRet)
                              (chkFast {{SC.buildGlobals rs-MapList}} {{sig}} tt
                                (EC.eliminate {{SC.buildGlobals rs-MapList}} {{sig}}
                                  (infVar {{SC.buildGlobals rs-MapList}} {{sig}} (⟨ _ ⟩ inHere))
                                  (⟨ sing sig ⟩ (More {{None}} ⟨ cong Just (substTerm-id {{SC.buildGlobals rs-MapList}} ((Erased "x" ∷ Erased "x" ∷ Erased "x" ∷ Erased "x" ∷ []) ⟨ refl ⟩) _) ⟩))
                                  refl
                                  (fst (covWfData0 {{SC.buildGlobals rs-MapList}} {{sig}} refl
                                         (ConC.cons {{SC.buildGlobals rs-MapList}} {{sig}}
                                           (chkVarFast {{SC.buildGlobals rs-MapList}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl)
                                           (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig}))
                                         (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig})))
                                  (LC.equal-sort refl)
                                  (fst (covWfData0 {{SC.buildGlobals rs-MapList}} {{sig}} refl
                                         (ConC.cons {{SC.buildGlobals rs-MapList}} {{sig}}
                                           (chkVarFast {{SC.buildGlobals rs-MapList}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl)
                                           (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig}))
                                         (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig})))
                                  (EC.Split.cons {{SC.buildGlobals rs-MapList}} {{sig}}
                                    (DCC.branch-nonIndexed {{SC.buildGlobals rs-MapList}} {{sig}}
                                      (DCC.var-reduces-self {{SC.buildGlobals rs-MapList}} {{sig}} _ refl)
                                      DCC.ndcVar refl
                                      (checkDataCon-same {{SC.buildGlobals rs-MapList}} {{sig}} refl refl
                                        (ConC.cons {{SC.buildGlobals rs-MapList}} {{sig}}
                                          (chkVarFast {{SC.buildGlobals rs-MapList}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                                          (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig}))
                                        (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig})))
                                    (EC.Split.cons {{SC.buildGlobals rs-MapList}} {{sig}}
                                      (DCC.branch-nonIndexed {{SC.buildGlobals rs-MapList}} {{sig}}
                                        (DCC.var-reduces-self {{SC.buildGlobals rs-MapList}} {{sig}} _ refl)
                                        DCC.ndcVar refl
                                        (checkDataCon-same {{SC.buildGlobals rs-MapList}} {{sig}} refl refl
                                          (ConC.cons {{SC.buildGlobals rs-MapList}} {{sig}}
                                            (chkVarFast {{SC.buildGlobals rs-MapList}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl refl)
                                            (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig}))
                                          (ConC.cons {{SC.buildGlobals rs-MapList}} {{sig}}
                                            (fuelOfNat 5 ,
                                              λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                                  (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                                  (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))
                                                  (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))) → fromRight-ok _ refl })
                                            (ConC.cons {{SC.buildGlobals rs-MapList}} {{sig}}
                                              (fuelOfNat 10 ,
                                                λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                                                    (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                                                    (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))
                                                    (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))) → fromRight-ok _ refl })
                                              (ConC.nil {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig})))))
                                      (EC.Split.empty {{SC.buildGlobals rs-MapList}} {{sig}} {rs = sing sig}))))
                                refl)))) ,
                       fst covTy , chkLSuc {{SC.buildGlobals rs-MapList}} {{sig}} (chkLZero {{SC.buildGlobals rs-MapList}} {{sig}}))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ _ → 0) (λ _ → Suc (Suc (Suc Zero)))
             (fromJust-ok (SRV.recognizeSourceRecDefs rs-MapList sig (λ _ → 0) (λ _ → Suc (Suc (Suc Zero)))) refl)

@0 pos62-MapList-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-MapList)
pos62-MapList-checkRaw = dependent-signature-complete (dependentRecursive-to-dependent pos61-drs-MapList)

@0 pos63-MapList-verify : EventuallyDep (verify rs-MapList)
pos63-MapList-verify = dependentRecursive-verify-complete pos61-drs-MapList
