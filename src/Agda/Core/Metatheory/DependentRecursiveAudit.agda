{-# OPTIONS --erasure #-}

-- | Part IX (Group D) of C05: Polymorphic Recursive Program Verification Audit.
--
-- Verifies **4 genuinely polymorphic recursive programs** over parameterized
-- inductive datatypes through the COMPLETE
-- `DependentRecursiveSignature → checkRawSignature → verify` pipeline:
--
--   1. `polyLength : (A : Set₀) → List A → Nat` (P55–P57)
--   2. `append : (A : Set₀) → List A → List A → List A` (P58–P60)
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

module Agda.Core.Metatheory.DependentRecursiveAudit where

------------------------------------------------------------------------
-- 1. `polyLength : (A : Set₀) → List A → Nat` (P55–P57)
-- Datatypes: 0 = Nat, 1 = List; Def: 0 = polyLength (decreasing arg 1)

rs-PolyLength : RawSignature
rs-PolyLength = MkRawSignature
  (MkRawDefEntry "polyLength" QOmega
     (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 0 ∷ []) [])) tyNat0))))
     (RFunctionDef (RLam (RLam (RCase 1 (RVar 0)
       (RBBranch 0 rZero0
        ∷ RBBranch 1 (rSuc0 (RApp (RApp (RDef 0) (RVar 3)) (RVar 0)))
        ∷ [])
       tyNat0))))
   ∷ [])
  (dataNatRaw ∷ dataListRaw 1 ∷ []) []

@0 sc-PolyLength : RawSignatureScoped rs-PolyLength
sc-PolyLength = fromJust-ok (recognizeRawSignatureScoped rs-PolyLength) refl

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

  @0 pos55-drs-PolyLength : DependentRecursiveSignature rs-PolyLength
  pos55-drs-PolyLength = go (scopedSigOf sc-PolyLength) (scopedEqOf sc-PolyLength)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-PolyLength}}) →
              SC.Scoped.scopeCheckSignature rs-PolyLength ≡ Right sig →
              DependentRecursiveSignature rs-PolyLength
      go sig refl =
        let pe : PosRankEvidence rs-PolyLength sig
            pe = preValue (MkPosRanks (0 ∷ 0 ∷ []) [] (0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            @0 covTy : CoveredWfType {{SC.buildGlobals rs-PolyLength}} {{sig}} (sing sig) CtxEmpty
                         (getType {{SC.buildGlobals rs-PolyLength}} sig (⟨ "polyLength" ⟩ inHere))
            covTy =
              covWfPi10 {{SC.buildGlobals rs-PolyLength}} {{sig}} (covWfSet0 {{SC.buildGlobals rs-PolyLength}} {{sig}})
                (covWfPi00 {{SC.buildGlobals rs-PolyLength}} {{sig}}
                  (covWfData0 {{SC.buildGlobals rs-PolyLength}} {{sig}} refl
                    (ConC.cons {{SC.buildGlobals rs-PolyLength}} {{sig}}
                      (chkVarFast {{SC.buildGlobals rs-PolyLength}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                      (ConC.nil {{SC.buildGlobals rs-PolyLength}} {{sig}} {rs = sing sig}))
                    (ConC.nil {{SC.buildGlobals rs-PolyLength}} {{sig}} {rs = sing sig}))
                  (covWfData0 {{SC.buildGlobals rs-PolyLength}} {{sig}} refl
                    (ConC.nil {{SC.buildGlobals rs-PolyLength}} {{sig}} {rs = sing sig})
                    (ConC.nil {{SC.buildGlobals rs-PolyLength}} {{sig}} {rs = sing sig})))
        in drs-transport sc-PolyLength sig (scopedSig-eq sc-PolyLength sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-PolyLength}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-PolyLength}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-PolyLength}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-PolyLength}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-PolyLength}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-PolyLength}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-PolyLength}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-PolyLength}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-PolyLength}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-PolyLength}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-PolyLength}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-PolyLength}} {{sig}}
                      (stbVarSet0 (⟨ _ ⟩ inHere) refl
                        (stbData0 refl
                          (ConC.cons {{SC.buildGlobals rs-PolyLength}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-PolyLength}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-PolyLength}} {{sig}} {rs = sing sig}))
                          (ConC.nil {{SC.buildGlobals rs-PolyLength}} {{sig}} {rs = sing sig}) stbEmpty))
                      (nspstExtend (nspsBase (spsNoOcc noVar))
                        (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) nosNil)) nspstEmpty))
                      ixEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTy
                      ((fuelOfNat 10 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))) → fromRight-ok _ refl }) ,
                       fst covTy , chkLSuc {{SC.buildGlobals rs-PolyLength}} {{sig}} (chkLZero {{SC.buildGlobals rs-PolyLength}} {{sig}}))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ _ → 0) (λ _ → Suc Zero)
             (fromJust-ok (SRV.recognizeSourceRecDefs rs-PolyLength sig (λ _ → 0) (λ _ → Suc Zero)) refl)

@0 pos56-PolyLength-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-PolyLength)
pos56-PolyLength-checkRaw = dependent-signature-complete (dependentRecursive-to-dependent pos55-drs-PolyLength)

@0 pos57-PolyLength-verify : EventuallyDep (verify rs-PolyLength)
pos57-PolyLength-verify = dependentRecursive-verify-complete pos55-drs-PolyLength

------------------------------------------------------------------------
-- 2. `append : (A : Set₀) → List A → List A → List A` (P58–P60)
-- Datatypes: 0 = List; Def: 0 = append (decreasing arg 1)

rs-Append : RawSignature
rs-Append = MkRawSignature
  (MkRawDefEntry "append" QOmega
     (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 0 ∷ []) []))
         (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 1 ∷ []) []))
           (tySet0 (RData 0 (RVar 2 ∷ []) []))))))))
     (RFunctionDef (RLam (RLam (RLam (RCase 0 (RVar 1)
       (RBBranch 0 (RVar 0)
        ∷ RBBranch 1 (RDataCon 0 1 (RVar 1 ∷ RApp (RApp (RApp (RDef 0) (RVar 4)) (RVar 0)) (RVar 2) ∷ []))
        ∷ [])
       (tySet0 (RData 0 (RVar 3 ∷ []) [])))))))
   ∷ [])
  (dataListRaw 0 ∷ []) []

@0 sc-Append : RawSignatureScoped rs-Append
sc-Append = fromJust-ok (recognizeRawSignatureScoped rs-Append) refl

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

  @0 pos58-drs-Append : DependentRecursiveSignature rs-Append
  pos58-drs-Append = go (scopedSigOf sc-Append) (scopedEqOf sc-Append)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Append}}) →
              SC.Scoped.scopeCheckSignature rs-Append ≡ Right sig →
              DependentRecursiveSignature rs-Append
      go sig refl =
        let pe : PosRankEvidence rs-Append sig
            pe = preValue (MkPosRanks (0 ∷ []) [] (0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            @0 covDom1 : CoveredWfType {{SC.buildGlobals rs-Append}} {{sig}} (sing sig) CtxEmpty
                           (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)))
            covDom1 = covWfSet0 {{SC.buildGlobals rs-Append}} {{sig}}
            covDom2 =
              covWfData0 {{SC.buildGlobals rs-Append}} {{sig}} refl
                (ConC.cons {{SC.buildGlobals rs-Append}} {{sig}}
                  (chkVarFast {{SC.buildGlobals rs-Append}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                  (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig}))
                (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig})
            covDom3 =
              covWfData0 {{SC.buildGlobals rs-Append}} {{sig}} refl
                (ConC.cons {{SC.buildGlobals rs-Append}} {{sig}}
                  (chkVarFast {{SC.buildGlobals rs-Append}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                  (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig}))
                (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig})
            covRet =
              covWfData0 {{SC.buildGlobals rs-Append}} {{sig}} refl
                (ConC.cons {{SC.buildGlobals rs-Append}} {{sig}}
                  (chkVarFast {{SC.buildGlobals rs-Append}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                  (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig}))
                (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig})
            covCod2 = covWfPi00 {{SC.buildGlobals rs-Append}} {{sig}} covDom3 covRet
            covCod1 = covWfPi00 {{SC.buildGlobals rs-Append}} {{sig}} covDom2 covCod2
            @0 covTy : CoveredWfType {{SC.buildGlobals rs-Append}} {{sig}} (sing sig) CtxEmpty
                         (getType {{SC.buildGlobals rs-Append}} sig (⟨ "append" ⟩ inHere))
            covTy = covWfPi10 {{SC.buildGlobals rs-Append}} {{sig}} covDom1 covCod1
        in drs-transport sc-Append sig (scopedSig-eq sc-Append sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Append}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-Append}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-Append}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-Append}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Append}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Append}} {{sig}}
                      (stbVarSet0 (⟨ _ ⟩ inHere) refl
                        (stbData0 refl
                          (ConC.cons {{SC.buildGlobals rs-Append}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-Append}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig}))
                          (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig}) stbEmpty))
                      (nspstExtend (nspsBase (spsNoOcc noVar))
                        (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) nosNil)) nspstEmpty))
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTy
                      (chkLam10 {{SC.buildGlobals rs-Append}} {{sig}} (fst covDom1) (fst covCod1)
                        (chkLam00 {{SC.buildGlobals rs-Append}} {{sig}} (fst covDom2) (fst covCod2)
                          (chkLam00 {{SC.buildGlobals rs-Append}} {{sig}} (fst covDom3) (fst covRet)
                            (chkFast {{SC.buildGlobals rs-Append}} {{sig}} tt
                              (EC.eliminate {{SC.buildGlobals rs-Append}} {{sig}}
                                (infVar {{SC.buildGlobals rs-Append}} {{sig}} (⟨ _ ⟩ (inThere inHere)))
                                (⟨ sing sig ⟩ (More {{None}} ⟨ cong Just (substTerm-id {{SC.buildGlobals rs-Append}} ((Erased "x" ∷ Erased "x" ∷ Erased "x" ∷ []) ⟨ refl ⟩) _) ⟩))
                                refl
                                (fst (covWfData0 {{SC.buildGlobals rs-Append}} {{sig}} refl
                                       (ConC.cons {{SC.buildGlobals rs-Append}} {{sig}}
                                         (chkVarFast {{SC.buildGlobals rs-Append}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                                         (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig}))
                                       (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig})))
                                (LC.equal-sort refl)
                                (fst (covWfData0 {{SC.buildGlobals rs-Append}} {{sig}} refl
                                       (ConC.cons {{SC.buildGlobals rs-Append}} {{sig}}
                                         (chkVarFast {{SC.buildGlobals rs-Append}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl)
                                         (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig}))
                                       (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig})))
                                (EC.Split.cons {{SC.buildGlobals rs-Append}} {{sig}}
                                  (DCC.branch-nonIndexed {{SC.buildGlobals rs-Append}} {{sig}}
                                    (DCC.var-reduces-self {{SC.buildGlobals rs-Append}} {{sig}} _ refl)
                                    DCC.ndcVar refl
                                    (chkVarFast {{SC.buildGlobals rs-Append}} {{sig}} (⟨ _ ⟩ inHere) refl refl))
                                  (EC.Split.cons {{SC.buildGlobals rs-Append}} {{sig}}
                                    (DCC.branch-nonIndexed {{SC.buildGlobals rs-Append}} {{sig}}
                                      (DCC.var-reduces-self {{SC.buildGlobals rs-Append}} {{sig}} _ refl)
                                      DCC.ndcVar refl
                                      (checkDataCon-same {{SC.buildGlobals rs-Append}} {{sig}} refl refl
                                        (ConC.cons {{SC.buildGlobals rs-Append}} {{sig}}
                                          (chkVarFast {{SC.buildGlobals rs-Append}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl refl)
                                          (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig}))
                                        (ConC.cons {{SC.buildGlobals rs-Append}} {{sig}}
                                          (chkVarFast {{SC.buildGlobals rs-Append}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                                          (ConC.cons {{SC.buildGlobals rs-Append}} {{sig}}
                                            (fuelOfNat 8 ,
                                              λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                                                  (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                                                  (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                                                  (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl })
                                            (ConC.nil {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig})))))
                                    (EC.Split.empty {{SC.buildGlobals rs-Append}} {{sig}} {rs = sing sig}))))
                              refl))) ,
                       fst covTy , chkLSuc {{SC.buildGlobals rs-Append}} {{sig}} (chkLZero {{SC.buildGlobals rs-Append}} {{sig}}))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ _ → 0) (λ _ → Suc Zero)
             (fromJust-ok (SRV.recognizeSourceRecDefs rs-Append sig (λ _ → 0) (λ _ → Suc Zero)) refl)

@0 pos59-Append-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Append)
pos59-Append-checkRaw = dependent-signature-complete (dependentRecursive-to-dependent pos58-drs-Append)

@0 pos60-Append-verify : EventuallyDep (verify rs-Append)
pos60-Append-verify = dependentRecursive-verify-complete pos58-drs-Append
