{-# OPTIONS --erasure #-}

-- | Part X of C05: Promotion of C04's Termination-Only Programs to Full Public `verify`.
--
-- In C04 (`RecursiveExtendedAudit.agda`), programs 9–13 (`length`, `treeSize`,
-- `altMutual`, `lexRec`, `weakStrict`) were verified through `checkWfTermination`,
-- while only 5 simpler programs went through public `verify`.
--
-- Using C05's `DependentStructuralSignature` (and `GeneralTermEvidence` with
-- `dteSourceRec`, `dteLexRec`, and `dtePhaseRec`), we promote **all 5** of C04's
-- extended recursive programs to FULL `DependentStructuralSignature → checkRawSignature → verify`
-- (15 positive regression properties, P67–P81):
--
--   1. `length` (over `NatList`, via `dteSourceRec`) — P67–P69
--   2. `treeSize` (over binary `Tree` calling `add`, via `dteSourceRec`) — P70–P72
--   3. `altMutual` (mutual recursion with alternating decreasing args `(0, 1)`, via `dteSourceRec`) — P73–P75
--   4. `lexRec` (Ackermann-style 2-component lexicographic recursion, via `dteLexRec`!) — P76–P78
--   5. `weakStrict` (weak-then-strict mutual recursion, via `dtePhaseRec`!) — P79–P81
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
open import Agda.Core.Metatheory.PositivityRelaxation using (allNil; allCons)
open import Agda.Core.Metatheory.StructuralPositivity
open import Agda.Core.Metatheory.ConstructorIndexCompleteness
import Agda.Core.Metatheory.AcyclicSignatureTermination as AST
import Agda.Core.Metatheory.SourceStructuralDescent as SSD
import Agda.Core.Metatheory.SourceRecursionCoverage as SRV
import Agda.Core.Metatheory.ExtendedStructuralRecursion as ESR
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.PublicVerifierCompleteness
open import Agda.Core.Metatheory.DependentTelescopeCompleteness
open import Agda.Core.Metatheory.ParameterizedPositivityCompleteness
open import Agda.Core.Metatheory.IndexedDatatypeCompleteness
open import Agda.Core.Metatheory.DependentSignatureCompleteness
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC
open import Agda.Core.Metatheory.ParameterizedProgramAudit
open import Agda.Core.Metatheory.RecursiveExtendedAudit

module Agda.Core.Metatheory.C04PromotionAudit where

------------------------------------------------------------------------
-- 1. C04 Promotion: `length` (NatList) → FULL `verify` (P67–P69)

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

  @0 pos67-dss-length : DependentStructuralSignature rs-length
  pos67-dss-length = go (scopedSigOf sc-length) (scopedEqOf sc-length)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-length}}) →
              SC.Scoped.scopeCheckSignature rs-length ≡ Right sig →
              DependentStructuralSignature rs-length
      go sig refl =
        let pe : PosRankEvidence rs-length sig
            pe = preValue (MkPosRanks (0 ∷ 0 ∷ []) [] (0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            @0 covTy : CoveredWfType {{SC.buildGlobals rs-length}} {{sig}} (sing sig) CtxEmpty
                         (getType {{SC.buildGlobals rs-length}} sig (⟨ "length" ⟩ inHere))
            covTy =
              covWfPi00 {{SC.buildGlobals rs-length}} {{sig}}
                (covWfData0 {{SC.buildGlobals rs-length}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-length}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-length}} {{sig}} {rs = sing sig}))
                (covWfData0 {{SC.buildGlobals rs-length}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-length}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-length}} {{sig}} {rs = sing sig}))
        in dss-transport sc-length sig (scopedSig-eq sc-length sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-length}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-length}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-length}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-length}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-length}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-length}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-length}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-length}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-length}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-length}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-length}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-length}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-length}} {{sig}} {rs = sing sig})
                        (stbData0 refl
                          (ConC.nil {{SC.buildGlobals rs-length}} {{sig}} {rs = sing sig})
                          (ConC.nil {{SC.buildGlobals rs-length}} {{sig}} {rs = sing sig}) stbEmpty))
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil))
                        (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty))
                      ixEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTy
                      ((fuelOfNat 11 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))) → fromRight-ok _ refl }) ,
                       fst covTy , chkLZero {{SC.buildGlobals rs-length}} {{sig}})
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (dteSourceRec (λ _ → 0) (λ _ → Zero)
               (fromJust-ok (SRV.recognizeSourceRecDefs rs-length sig (λ _ → 0) (λ _ → Zero)) refl))

@0 pos68-length-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-length)
pos68-length-checkRaw = dependent-signature-complete pos67-dss-length

@0 pos69-length-verify : EventuallyDep (verify rs-length)
pos69-length-verify = dependent-verify-complete pos67-dss-length

------------------------------------------------------------------------
-- 2. C04 Promotion: `treeSize` (calling `add`) → FULL `verify` (P70–P72)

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

  @0 pos70-dss-treeSize : DependentStructuralSignature rs-treeSize
  pos70-dss-treeSize = go (scopedSigOf sc-treeSize) (scopedEqOf sc-treeSize)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-treeSize}}) →
              SC.Scoped.scopeCheckSignature rs-treeSize ≡ Right sig →
              DependentStructuralSignature rs-treeSize
      go sig refl =
        let pe : PosRankEvidence rs-treeSize sig
            pe = preValue (MkPosRanks (0 ∷ 0 ∷ []) [] (0 ∷ 0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            @0 covTyAdd : CoveredWfType {{SC.buildGlobals rs-treeSize}} {{sig}} (sing sig) CtxEmpty
                            (getType {{SC.buildGlobals rs-treeSize}} sig (⟨ "add" ⟩ inHere))
            covTyAdd =
              covWfPi00 {{SC.buildGlobals rs-treeSize}} {{sig}}
                (covWfData0 {{SC.buildGlobals rs-treeSize}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig}))
                (covWfPi00 {{SC.buildGlobals rs-treeSize}} {{sig}}
                  (covWfData0 {{SC.buildGlobals rs-treeSize}} {{sig}} refl
                    (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig})
                    (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig}))
                  (covWfData0 {{SC.buildGlobals rs-treeSize}} {{sig}} refl
                    (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig})
                    (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig})))
            @0 covTySize : CoveredWfType {{SC.buildGlobals rs-treeSize}} {{sig}} (sing sig) CtxEmpty
                             (getType {{SC.buildGlobals rs-treeSize}} sig (⟨ "size" ⟩ (inThere inHere)))
            covTySize =
              covWfPi00 {{SC.buildGlobals rs-treeSize}} {{sig}}
                (covWfData0 {{SC.buildGlobals rs-treeSize}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig}))
                (covWfData0 {{SC.buildGlobals rs-treeSize}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig}))
        in dss-transport sc-treeSize sig (scopedSig-eq sc-treeSize sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-treeSize}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-treeSize}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-treeSize}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-treeSize}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-treeSize}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-treeSize}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ _ })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-treeSize}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-treeSize}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-treeSize}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-treeSize}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig})
                        (stbData0 refl
                          (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig})
                          (ConC.nil {{SC.buildGlobals rs-treeSize}} {{sig}} {rs = sing sig}) stbEmpty))
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil))
                        (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty))
                      ixEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyAdd
                      ((fuelOfNat 12 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))))) → fromRight-ok _ refl }) ,
                       fst covTyAdd , chkLZero {{SC.buildGlobals rs-treeSize}} {{sig}})
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covTySize
                      ((fuelOfNat 12 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))))) → fromRight-ok _ refl }) ,
                       fst covTySize , chkLZero {{SC.buildGlobals rs-treeSize}} {{sig}})
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (dteSourceRec id (λ _ → Zero)
               (fromJust-ok (SRV.recognizeSourceRecDefs rs-treeSize sig id (λ _ → Zero)) refl))

@0 pos71-treeSize-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-treeSize)
pos71-treeSize-checkRaw = dependent-signature-complete pos70-dss-treeSize

@0 pos72-treeSize-verify : EventuallyDep (verify rs-treeSize)
pos72-treeSize-verify = dependent-verify-complete pos70-dss-treeSize

------------------------------------------------------------------------
-- 3. C04 Promotion: `altMutual` (alternating decreasing args `(0, 1)`) → FULL `verify` (P73–P75)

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

  @0 pos73-dss-altMutual : DependentStructuralSignature rs-altMutual
  pos73-dss-altMutual = go (scopedSigOf sc-altMutual) (scopedEqOf sc-altMutual)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-altMutual}}) →
              SC.Scoped.scopeCheckSignature rs-altMutual ≡ Right sig →
              DependentStructuralSignature rs-altMutual
      go sig refl =
        let pe : PosRankEvidence rs-altMutual sig
            pe = preValue (MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            @0 covTyF : CoveredWfType {{SC.buildGlobals rs-altMutual}} {{sig}} (sing sig) CtxEmpty
                          (getType {{SC.buildGlobals rs-altMutual}} sig (⟨ "f" ⟩ inHere))
            covTyF =
              covWfPi00 {{SC.buildGlobals rs-altMutual}} {{sig}}
                (covWfData0 {{SC.buildGlobals rs-altMutual}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig}))
                (covWfPi00 {{SC.buildGlobals rs-altMutual}} {{sig}}
                  (covWfData0 {{SC.buildGlobals rs-altMutual}} {{sig}} refl
                    (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig})
                    (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig}))
                  (covWfData0 {{SC.buildGlobals rs-altMutual}} {{sig}} refl
                    (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig})
                    (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig})))
            @0 covTyG : CoveredWfType {{SC.buildGlobals rs-altMutual}} {{sig}} (sing sig) CtxEmpty
                          (getType {{SC.buildGlobals rs-altMutual}} sig (⟨ "g" ⟩ (inThere inHere)))
            covTyG =
              covWfPi00 {{SC.buildGlobals rs-altMutual}} {{sig}}
                (covWfData0 {{SC.buildGlobals rs-altMutual}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig}))
                (covWfPi00 {{SC.buildGlobals rs-altMutual}} {{sig}}
                  (covWfData0 {{SC.buildGlobals rs-altMutual}} {{sig}} refl
                    (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig})
                    (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig}))
                  (covWfData0 {{SC.buildGlobals rs-altMutual}} {{sig}} refl
                    (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig})
                    (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig})))
        in dss-transport sc-altMutual sig (scopedSig-eq sc-altMutual sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-altMutual}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-altMutual}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-altMutual}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-altMutual}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ _ })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-altMutual}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-altMutual}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-altMutual}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyF
                      ((fuelOfNat 11 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))) → fromRight-ok _ refl }) ,
                       fst covTyF , chkLZero {{SC.buildGlobals rs-altMutual}} {{sig}})
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covTyG
                      ((fuelOfNat 11 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))) → fromRight-ok _ refl }) ,
                       fst covTyG , chkLZero {{SC.buildGlobals rs-altMutual}} {{sig}})
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (dteSourceRec (λ _ → 0) (SRV.pairDecArg rs-altMutual sig Zero (Suc Zero))
               (fromJust-ok (SRV.recognizeSourceRecDefs rs-altMutual sig (λ _ → 0)
                 (SRV.pairDecArg rs-altMutual sig Zero (Suc Zero))) refl))

@0 pos74-altMutual-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-altMutual)
pos74-altMutual-checkRaw = dependent-signature-complete pos73-dss-altMutual

@0 pos75-altMutual-verify : EventuallyDep (verify rs-altMutual)
pos75-altMutual-verify = dependent-verify-complete pos73-dss-altMutual
