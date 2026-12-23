{-# OPTIONS --erasure #-}

-- | Part IX (Group D, Part 3) of C05: Multi-Def Polymorphic Recursive Audit (`add` + `treeSizePoly`).
--
-- Companion to `DependentRecursiveAudit.agda` (`polyLength`, `append`) and
-- `DependentRecursiveAudit2.agda` (`mapList`).
-- Verifies `add` + `treeSizePoly : (A : Set₀) → Tree A → Nat` (multi-def recursive
-- signature with helper call AND two recursive calls `l`, `r`!) through the COMPLETE
-- `DependentRecursiveSignature → checkRawSignature → verify` pipeline (P64–P66).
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

module Agda.Core.Metatheory.DependentRecursiveAudit3 where

------------------------------------------------------------------------
-- 4. Multi-def recursive signature: `add` + `treeSizePoly : (A : Set₀) → Tree A → Nat` (P64–P66)

dataTreeAt : Nat → RawDataEntry
dataTreeAt dIdx = MkRawDataEntry "Tree" (RSTyp RLZero) ((QOmega , set0) ∷ []) []
  (MkRawConEntry "leaf" [] []
   ∷ MkRawConEntry "node"
       ((QOmega , rVar0)
        ∷ (QOmega , tySet0 (RData dIdx (RVar 1 ∷ []) []))
        ∷ (QOmega , tySet0 (RData dIdx (RVar 2 ∷ []) []))
        ∷ []) []
   ∷ [])

rs-TreeSizePoly : RawSignature
rs-TreeSizePoly = MkRawSignature
  (MkRawDefEntry "add" QOmega
     (tySet0 (RPi QOmega tyNat0 (tySet0 (RPi QOmega tyNat0 tyNat0))))
     (RFunctionDef (RLam (RLam (RCase 0 (RVar 1)
       (RBBranch 0 (RVar 0)
        ∷ RBBranch 1 (rSuc0 (RApp (RApp (RDef 0) (RVar 0)) (RVar 1)))
        ∷ [])
       tyNat0))))
   ∷ MkRawDefEntry "treeSizePoly" QOmega
     (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 0 ∷ []) [])) tyNat0))))
     (RFunctionDef (RLam (RLam (RCase 1 (RVar 0)
       (RBBranch 0 (rSuc0 rZero0)
        ∷ RBBranch 1
            (rSuc0 (RApp (RApp (RDef 0)
              (RApp (RApp (RDef 1) (RVar 4)) (RVar 1)))
              (RApp (RApp (RDef 1) (RVar 4)) (RVar 0))))
        ∷ [])
       tyNat0))))
   ∷ [])
  (dataNatRaw ∷ dataTreeAt 1 ∷ []) []

@0 sc-TreeSizePoly : RawSignatureScoped rs-TreeSizePoly
sc-TreeSizePoly = fromJust-ok (recognizeRawSignatureScoped rs-TreeSizePoly) refl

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

  @0 pos64-drs-TreeSizePoly : DependentRecursiveSignature rs-TreeSizePoly
  pos64-drs-TreeSizePoly = go (scopedSigOf sc-TreeSizePoly) (scopedEqOf sc-TreeSizePoly)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-TreeSizePoly}}) →
              SC.Scoped.scopeCheckSignature rs-TreeSizePoly ≡ Right sig →
              DependentRecursiveSignature rs-TreeSizePoly
      go sig refl =
        let pe : PosRankEvidence rs-TreeSizePoly sig
            pe = preValue (MkPosRanks (0 ∷ 0 ∷ []) [] (0 ∷ 0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            @0 covTyAdd : CoveredWfType {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} (sing sig) CtxEmpty
                            (getType {{SC.buildGlobals rs-TreeSizePoly}} sig (⟨ "add" ⟩ inHere))
            covTyAdd =
              covWfPi00 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                (covWfData0 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}))
                (covWfPi00 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                  (covWfData0 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} refl
                    (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
                    (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}))
                  (covWfData0 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} refl
                    (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
                    (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})))
            covDomS1 = covWfSet0 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
            covDomS2 =
              covWfData0 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} refl
                (ConC.cons {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                  (chkVarFast {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                  (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}))
                (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
            covRetS =
              covWfData0 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} refl
                (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
                (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
            covCodS1 = covWfPi00 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} covDomS2 covRetS
            @0 covTySize : CoveredWfType {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} (sing sig) CtxEmpty
                             (getType {{SC.buildGlobals rs-TreeSizePoly}} sig (⟨ "treeSizePoly" ⟩ (inThere inHere)))
            covTySize = covWfPi10 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} covDomS1 covCodS1
            ord : Nat → Nat
            ord = λ { zero → 0 ; (suc _) → 1 }
            dec : Nat → Index
            dec = λ { zero → Zero ; (suc _) → Suc Zero }
        in drs-transport sc-TreeSizePoly sig (scopedSig-eq sc-TreeSizePoly sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ _ })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                      (stbVarSet0 (⟨ _ ⟩ inHere) refl
                        (stbData0 refl
                          (ConC.cons {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}))
                          (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
                          (stbData0 refl
                            (ConC.cons {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                              (chkVarFast {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                              (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}))
                            (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}) stbEmpty)))
                      (nspstExtend (nspsBase (spsNoOcc noVar))
                        (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) nosNil))
                          (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) nosNil)) nspstEmpty)))
                      ixEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyAdd
                      ((fuelOfNat 9 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))) → fromRight-ok _ refl }) ,
                       fst covTyAdd , chkLZero {{SC.buildGlobals rs-TreeSizePoly}} {{sig}})
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covTySize
                      (chkLam10 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} (fst covDomS1) (fst covCodS1)
                        (chkLam00 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} (fst covDomS2) (fst covRetS)
                          (chkFast {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} tt
                            (EC.eliminate {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                              (infVar {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} (⟨ _ ⟩ inHere))
                              (⟨ sing sig ⟩ (More {{None}} ⟨ cong Just (substTerm-id {{SC.buildGlobals rs-TreeSizePoly}} ((Erased "x" ∷ Erased "x" ∷ []) ⟨ refl ⟩) _) ⟩))
                              refl
                              (fst (covWfData0 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} refl
                                     (ConC.cons {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                                       (chkVarFast {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                                       (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}))
                                     (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})))
                              (LC.equal-sort refl)
                              (fst (covWfData0 {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} refl
                                     (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
                                     (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})))
                              (EC.Split.cons {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                                (DCC.branch-nonIndexed {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                                  (DCC.var-reduces-self {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} _ refl)
                                  DCC.ndcVar refl
                                  (checkDataCon-same {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} refl refl
                                    (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
                                    (ConC.cons {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                                      (checkDataCon-same {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} refl refl
                                        (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
                                        (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}))
                                      (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}))))
                                (EC.Split.cons {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                                  (DCC.branch-nonIndexed {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                                    (DCC.var-reduces-self {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} _ refl)
                                    DCC.ndcVar refl
                                    (checkDataCon-same {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} refl refl
                                      (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig})
                                      (ConC.cons {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}
                                        (fuelOfNat 9 ,
                                          λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                                              (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                                              (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))
                                              (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))) → fromRight-ok _ refl })
                                        (ConC.nil {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}))))
                                  (EC.Split.empty {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} {rs = sing sig}))))
                            refl)) ,
                       fst covTySize , chkLSuc {{SC.buildGlobals rs-TreeSizePoly}} {{sig}} (chkLZero {{SC.buildGlobals rs-TreeSizePoly}} {{sig}}))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             ord dec
             (fromJust-ok (SRV.recognizeSourceRecDefs rs-TreeSizePoly sig ord dec) refl)

@0 pos65-TreeSizePoly-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-TreeSizePoly)
pos65-TreeSizePoly-checkRaw = dependent-signature-complete (dependentRecursive-to-dependent pos64-drs-TreeSizePoly)

@0 pos66-TreeSizePoly-verify : EventuallyDep (verify rs-TreeSizePoly)
pos66-TreeSizePoly-verify = dependentRecursive-verify-complete pos64-drs-TreeSizePoly
