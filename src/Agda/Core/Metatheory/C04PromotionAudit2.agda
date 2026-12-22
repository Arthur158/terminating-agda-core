{-# OPTIONS --erasure #-}

-- | Part X (Part 2) of C05: Promotion of C04's Lexicographic (`lexRec`) and
-- Phase-Stratified (`weakStrict`) Programs to Full Public `verify`.
--
-- Companion to `C04PromotionAudit.agda` (`length`, `treeSize`, `altMutual`).
-- Promotes C04's two advanced termination programs to FULL
-- `DependentStructuralSignature → checkRawSignature → verify`:
--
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

module Agda.Core.Metatheory.C04PromotionAudit2 where

------------------------------------------------------------------------
-- 4. C04 Promotion: `lexRec` (Ackermann lexicographic recursion, via `dteLexRec`!) → FULL `verify` (P76–P78)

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

  @0 pos76-dss-lexRec : DependentStructuralSignature rs-lexRec
  pos76-dss-lexRec with scopedSigOf sc-lexRec | scopedEqOf sc-lexRec | pos29-lexRec-extracted
  ... | sig | refl | eqG =
        let pe : PosRankEvidence rs-lexRec sig
            pe = preValue (MkPosRanks (0 ∷ []) [] (0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            @0 covTy : CoveredWfType {{SC.buildGlobals rs-lexRec}} {{sig}} (sing sig) CtxEmpty
                         (getType {{SC.buildGlobals rs-lexRec}} sig (⟨ "lex" ⟩ inHere))
            covTy =
              covWfPi00 {{SC.buildGlobals rs-lexRec}} {{sig}}
                (covWfData0 {{SC.buildGlobals rs-lexRec}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-lexRec}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-lexRec}} {{sig}} {rs = sing sig}))
                (covWfPi00 {{SC.buildGlobals rs-lexRec}} {{sig}}
                  (covWfData0 {{SC.buildGlobals rs-lexRec}} {{sig}} refl
                    (ConC.nil {{SC.buildGlobals rs-lexRec}} {{sig}} {rs = sing sig})
                    (ConC.nil {{SC.buildGlobals rs-lexRec}} {{sig}} {rs = sing sig}))
                  (covWfData0 {{SC.buildGlobals rs-lexRec}} {{sig}} refl
                    (ConC.nil {{SC.buildGlobals rs-lexRec}} {{sig}} {rs = sing sig})
                    (ConC.nil {{SC.buildGlobals rs-lexRec}} {{sig}} {rs = sing sig})))
            @0 lexG : ESR.LexStructRecGraph rs-lexRec sig (λ _ → 0) (λ _ → Zero) (λ _ → Suc Zero)
                        (AST.extractedCallGraph rs-lexRec sig)
            lexG = transport (λ g → ESR.LexStructRecGraph rs-lexRec sig (λ _ → 0) (λ _ → Zero) (λ _ → Suc Zero) g)
                     (sym eqG)
                     (allCons (ESR.lsreSecondary refl SSD.niLe refl)
                       (allCons (ESR.lsrePrimary refl refl) allNil))
        in dss-transport sc-lexRec sig (scopedSig-eq sc-lexRec sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-lexRec}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-lexRec}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-lexRec}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-lexRec}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-lexRec}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-lexRec}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-lexRec}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTy
                      ((fuelOfNat 10 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))) → fromRight-ok _ refl }) ,
                       fst covTy , chkLZero {{SC.buildGlobals rs-lexRec}} {{sig}})
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (dteLexRec (λ _ → 0) (λ _ → Zero) (λ _ → Suc Zero) lexG)

@0 pos77-lexRec-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-lexRec)
pos77-lexRec-checkRaw = dependent-signature-complete pos76-dss-lexRec

@0 pos78-lexRec-verify : EventuallyDep (verify rs-lexRec)
pos78-lexRec-verify = dependent-verify-complete pos76-dss-lexRec

------------------------------------------------------------------------
-- 5. C04 Promotion: `weakStrict` (phase-stratified mutual recursion, via `dtePhaseRec`!) → FULL `verify` (P79–P81)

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

  @0 pos79-dss-weakStrict : DependentStructuralSignature rs-weakStrict
  pos79-dss-weakStrict with scopedSigOf sc-weakStrict | scopedEqOf sc-weakStrict | pos31-weakStrict-extracted
  ... | sig | refl | eqG =
        let phase : Nat → Nat
            phase = λ { zero → 1 ; (suc _) → 0 }
            pe : PosRankEvidence rs-weakStrict sig
            pe = preValue (MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            @0 covTyF : CoveredWfType {{SC.buildGlobals rs-weakStrict}} {{sig}} (sing sig) CtxEmpty
                          (getType {{SC.buildGlobals rs-weakStrict}} sig (⟨ "f" ⟩ inHere))
            covTyF =
              covWfPi00 {{SC.buildGlobals rs-weakStrict}} {{sig}}
                (covWfData0 {{SC.buildGlobals rs-weakStrict}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-weakStrict}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-weakStrict}} {{sig}} {rs = sing sig}))
                (covWfData0 {{SC.buildGlobals rs-weakStrict}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-weakStrict}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-weakStrict}} {{sig}} {rs = sing sig}))
            @0 covTyG : CoveredWfType {{SC.buildGlobals rs-weakStrict}} {{sig}} (sing sig) CtxEmpty
                          (getType {{SC.buildGlobals rs-weakStrict}} sig (⟨ "g" ⟩ (inThere inHere)))
            covTyG =
              covWfPi00 {{SC.buildGlobals rs-weakStrict}} {{sig}}
                (covWfData0 {{SC.buildGlobals rs-weakStrict}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-weakStrict}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-weakStrict}} {{sig}} {rs = sing sig}))
                (covWfData0 {{SC.buildGlobals rs-weakStrict}} {{sig}} refl
                  (ConC.nil {{SC.buildGlobals rs-weakStrict}} {{sig}} {rs = sing sig})
                  (ConC.nil {{SC.buildGlobals rs-weakStrict}} {{sig}} {rs = sing sig}))
            @0 phG : ESR.PhaseRecGraph rs-weakStrict sig (λ _ → 0) phase (λ _ → Zero)
                       (AST.extractedCallGraph rs-weakStrict sig)
            phG = transport (λ g → ESR.PhaseRecGraph rs-weakStrict sig (λ _ → 0) phase (λ _ → Zero) g)
                    (sym eqG)
                    (allCons (ESR.preStrict refl refl)
                      (allCons (ESR.preWeakPhase refl refl SSD.niLe) allNil))
        in dss-transport sc-weakStrict sig (scopedSig-eq sc-weakStrict sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-weakStrict}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-weakStrict}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-weakStrict}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-weakStrict}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ _ })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-weakStrict}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-weakStrict}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-weakStrict}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-weakStrict}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyF
                      ((fuelOfNat 9 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))) → fromRight-ok _ refl }) ,
                       fst covTyF , chkLZero {{SC.buildGlobals rs-weakStrict}} {{sig}})
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covTyG
                      ((fuelOfNat 9 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))) → fromRight-ok _ refl }) ,
                       fst covTyG , chkLZero {{SC.buildGlobals rs-weakStrict}} {{sig}})
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (dtePhaseRec (λ _ → 0) phase (λ _ → Zero) phG)

@0 pos80-weakStrict-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-weakStrict)
pos80-weakStrict-checkRaw = dependent-signature-complete pos79-dss-weakStrict

@0 pos81-weakStrict-verify : EventuallyDep (verify rs-weakStrict)
pos81-weakStrict-verify = dependent-verify-complete pos79-dss-weakStrict
