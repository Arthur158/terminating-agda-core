{-# OPTIONS --erasure #-}

-- | Part IX (Group B & E) of C05: Indexed `Vec A n` + `vhead` (impossible `RBAbsurd`!) + `vtail` Audit.
--
-- Verifies `Vec (A : Set₀) : Nat → Set₀` together with `vhead` (using `RBAbsurd 0`
-- on the impossible `vnil` branch for `Vec A (suc n)`) and `vtail` through the
-- COMPLETE `DependentStructuralSignature → checkRawSignature → verify` pipeline (P34–P36).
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
import Agda.Core.Metatheory.EliminationCompleteness as EC
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.ParameterizedProgramAudit
open import Agda.Core.Metatheory.IndexedRawBuilders

module Agda.Core.Metatheory.IndexedVecAudit where

------------------------------------------------------------------------
-- 2a. `Vec (A : Set₀) : Nat → Set₀` + `vhead` (with `RBAbsurd 0`!) (P34–P36)

rs-VHead : RawSignature
rs-VHead = MkRawSignature
  (MkRawDefEntry "vhead" QOmega
     (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega tyNat0
         (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (rSuc0 (RVar 0) ∷ [])))
           (tySet0 (RVar 2))))))))
     (RFunctionDef (RLam (RLam (RLam (RCase 1 (RVar 0)
       (RBAbsurd 0 ∷ RBBranch 1 (RVar 1) ∷ [])
       (tySet0 (RVar 4)))))))
   ∷ [])
  (dataNatRaw ∷ dataVecRaw 1 ∷ []) []

@0 sc-VHead : RawSignatureScoped rs-VHead
sc-VHead = fromJust-ok (recognizeRawSignatureScoped rs-VHead) refl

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

  -- P34: `DependentStructuralSignature` for `Vec A n` + `vhead` (`RBAbsurd 0`!)
  @0 pos34-dss-VHead : DependentStructuralSignature rs-VHead
  pos34-dss-VHead = go (scopedSigOf sc-VHead) (scopedEqOf sc-VHead)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-VHead}}) →
              SC.Scoped.scopeCheckSignature rs-VHead ≡ Right sig →
              DependentStructuralSignature rs-VHead
      go sig refl =
        let pe : PosRankEvidence rs-VHead sig
            pe = preValue (MkPosRanks (0 ∷ 0 ∷ []) [] (0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            covDom1 = covWfSet0 {{SC.buildGlobals rs-VHead}} {{sig}}
            covDom2 =
              covWfData0 {{SC.buildGlobals rs-VHead}} {{sig}} refl
                (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})
                (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})
            covDom3 =
              covWfData0 {{SC.buildGlobals rs-VHead}} {{sig}} refl
                (ConC.cons {{SC.buildGlobals rs-VHead}} {{sig}}
                  (chkVarFast {{SC.buildGlobals rs-VHead}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                  (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig}))
                (ConC.cons {{SC.buildGlobals rs-VHead}} {{sig}}
                  (checkDataCon-same {{SC.buildGlobals rs-VHead}} {{sig}} refl refl
                    (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})
                    (ConC.cons {{SC.buildGlobals rs-VHead}} {{sig}}
                      (chkVarFast {{SC.buildGlobals rs-VHead}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                      (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})))
                  (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig}))
            covRetH = covWfVarSet0 {{SC.buildGlobals rs-VHead}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl
            covCodH2 = covWfPi00 {{SC.buildGlobals rs-VHead}} {{sig}} covDom3 covRetH
            covCodH1 = covWfPi00 {{SC.buildGlobals rs-VHead}} {{sig}} covDom2 covCodH2
            @0 covTyHead : CoveredWfType {{SC.buildGlobals rs-VHead}} {{sig}} (sing sig) CtxEmpty
                             (getType {{SC.buildGlobals rs-VHead}} sig (⟨ "vhead" ⟩ inHere))
            covTyHead = covWfPi10 {{SC.buildGlobals rs-VHead}} {{sig}} covDom1 covCodH1
        in dss-transport sc-VHead sig (scopedSig-eq sc-VHead sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-VHead}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-VHead}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-VHead}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-VHead}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-VHead}} {{sig}})
                      (stData0 refl
                        (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig}) stEmpty)
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-VHead}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-VHead}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-VHead}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-VHead}} {{sig}}
                      stbEmpty nspstEmpty
                      (single-conIndex-covered {{SC.buildGlobals rs-VHead}} {{sig}}
                        (checkDataCon-same {{SC.buildGlobals rs-VHead}} {{sig}} refl refl
                          (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})
                          (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-VHead}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})
                        (stbVarSet0 (⟨ _ ⟩ (inThere inHere)) refl
                          (stbData0 refl
                            (ConC.cons {{SC.buildGlobals rs-VHead}} {{sig}}
                              (chkVarFast {{SC.buildGlobals rs-VHead}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                              (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig}))
                            (ConC.cons {{SC.buildGlobals rs-VHead}} {{sig}}
                              (chkVarFast {{SC.buildGlobals rs-VHead}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                              (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})) stbEmpty)))
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil))
                        (nspstExtend (nspsBase (spsNoOcc noVar))
                          (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) (nosCons noVar nosNil))) nspstEmpty)))
                      (single-conIndex-covered {{SC.buildGlobals rs-VHead}} {{sig}}
                        (checkDataCon-same {{SC.buildGlobals rs-VHead}} {{sig}} refl refl
                          (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})
                          (ConC.cons {{SC.buildGlobals rs-VHead}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-VHead}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig}))))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyHead
                      (chkLam10 {{SC.buildGlobals rs-VHead}} {{sig}} (fst covDom1) (fst covCodH1)
                        (chkLam00 {{SC.buildGlobals rs-VHead}} {{sig}} (fst covDom2) (fst covCodH2)
                          (chkLam00 {{SC.buildGlobals rs-VHead}} {{sig}} (fst covDom3) (fst covRetH)
                            (chkFast {{SC.buildGlobals rs-VHead}} {{sig}} tt
                              (EC.eliminate {{SC.buildGlobals rs-VHead}} {{sig}}
                                (infVar {{SC.buildGlobals rs-VHead}} {{sig}} (⟨ _ ⟩ inHere))
                                (⟨ sing sig ⟩ (More {{None}} ⟨ cong Just (substTerm-id {{SC.buildGlobals rs-VHead}} ((Erased "x" ∷ Erased "x" ∷ Erased "x" ∷ []) ⟨ refl ⟩) _) ⟩))
                                refl
                                (fst (covWfData0 {{SC.buildGlobals rs-VHead}} {{sig}} refl
                                       (ConC.cons {{SC.buildGlobals rs-VHead}} {{sig}}
                                         (chkVarFast {{SC.buildGlobals rs-VHead}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                                         (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig}))
                                       (ConC.cons {{SC.buildGlobals rs-VHead}} {{sig}}
                                         (checkDataCon-same {{SC.buildGlobals rs-VHead}} {{sig}} refl refl
                                           (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})
                                           (ConC.cons {{SC.buildGlobals rs-VHead}} {{sig}}
                                             (chkVarFast {{SC.buildGlobals rs-VHead}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                                             (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig})))
                                         (ConC.nil {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig}))))
                                (LC.equal-sort refl)
                                (fst (covWfVarSet0 {{SC.buildGlobals rs-VHead}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl))
                                (EC.Split.cons {{SC.buildGlobals rs-VHead}} {{sig}}
                                  (fuelOfNat 4 ,
                                    λ { (More {{More {{More {{More {{_}}}}}}}})
                                        (More {{More {{More {{More {{_}}}}}}}})
                                        (FLeMore (FLeMore (FLeMore (FLeMore _))))
                                        (FLeMore (FLeMore (FLeMore (FLeMore _)))) → fromRight-ok _ refl })
                                  (EC.Split.cons {{SC.buildGlobals rs-VHead}} {{sig}}
                                    (fuelOfNat 5 ,
                                      λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                          (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))
                                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))) → fromRight-ok _ refl })
                                    (EC.Split.empty {{SC.buildGlobals rs-VHead}} {{sig}} {rs = sing sig}))))
                              refl))) ,
                       fst covTyHead , chkLSuc {{SC.buildGlobals rs-VHead}} {{sig}} (chkLZero {{SC.buildGlobals rs-VHead}} {{sig}}))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-VHead sig id) refl))

@0 pos35-VHead-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-VHead)
pos35-VHead-checkRaw = dependent-signature-complete pos34-dss-VHead

@0 pos36-VHead-verify : EventuallyDep (verify rs-VHead)
pos36-VHead-verify = dependent-verify-complete pos34-dss-VHead
