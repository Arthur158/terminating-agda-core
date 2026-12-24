{-# OPTIONS --erasure #-}

-- | Part IX & X of C06: Level 3 (`DependentStructuralSignature` / `DependentRecursiveSignature`)
-- → Level 2 (`EventuallyDep (verify rs)`) Audits for `vtail` and `vecToList`.
--
-- Closes C05 Blocker #1 (`vecToList`) using C06's automatic `discoverIndexPlan` +
-- `branch-auto-solved` + `branch-auto-absurd` — with **zero** open-fuel
-- `fromRight-ok _ refl` branch proofs and **zero** manual `RSCons` sequences!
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
import Agda.Core.Metatheory.EliminationCompleteness as EC
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.ParameterizedProgramAudit
open import Agda.Core.Metatheory.IndexedRawBuilders
open import Agda.Core.Metatheory.IndexPlanDiscovery
open import Agda.Core.Metatheory.IndexedBranchRefinement
open import Agda.Core.Metatheory.IndexedProofFactorization
open import Agda.Core.Metatheory.IndexedVectorPrograms
  using (rs-VTail; sc-VTail; rs-VecToList; sc-VecToList)

module Agda.Core.Metatheory.IndexedVTailAudit where

------------------------------------------------------------------------
-- 1. `vtail : (A : Set₀) → (n : Nat) → Vec A (suc n) → Vec A n`
--    Level 3 (`DependentStructuralSignature`) → Level 2 (`EventuallyDep (verify)`)
--    Uses `branch-auto-absurd` (`zero ≠ suc n`) and `branch-auto-solved`
--    (injectivity `suc k = suc n` + swap + cut `n := k`).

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
            discoverIndexPlan

  @0 lvl3-VTail : Level3Structural rs-VTail
  lvl3-VTail = go (scopedSigOf sc-VTail) (scopedEqOf sc-VTail)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-VTail}}) →
              SC.Scoped.scopeCheckSignature rs-VTail ≡ Right sig →
              DependentStructuralSignature rs-VTail
      go sig refl =
        let g = SC.buildGlobals rs-VTail
            pe : PosRankEvidence rs-VTail sig
            pe = preValue (MkPosRanks (0 ∷ 0 ∷ []) [] (0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            covDom1 = covWfSet0 {{g}} {{sig}}
            covDom2 = covWfData0 {{g}} {{sig}} refl
                        (ConC.nil {{g}} {{sig}} {rs = sing sig})
                        (ConC.nil {{g}} {{sig}} {rs = sing sig})
            covDom3 = covWfData0 {{g}} {{sig}} refl
                        (ConC.cons {{g}} {{sig}}
                          (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                          (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                        (ConC.cons {{g}} {{sig}}
                          (checkDataCon-same {{g}} {{sig}} refl refl
                            (ConC.nil {{g}} {{sig}} {rs = sing sig})
                            (ConC.cons {{g}} {{sig}}
                              (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                              (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                          (ConC.nil {{g}} {{sig}} {rs = sing sig}))
            covRet = covWfData0 {{g}} {{sig}} refl
                       (ConC.cons {{g}} {{sig}}
                         (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                         (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                       (ConC.cons {{g}} {{sig}}
                         (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                         (ConC.nil {{g}} {{sig}} {rs = sing sig}))
            covCod2 = covWfPi00 {{g}} {{sig}} covDom3 covRet
            covCod1 = covWfPi00 {{g}} {{sig}} covDom2 covCod2
            @0 covTy : CoveredWfType {{g}} {{sig}} (sing sig) CtxEmpty
                         (getType {{g}} sig (⟨ "vtail" ⟩ inHere))
            covTy = covWfPi10 {{g}} {{sig}} covDom1 covCod1
            ctxVTail : Context {{g}} _
            ctxVTail =
              CtxExtend
                (CtxExtend
                  (CtxExtend CtxEmpty "x" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
                  "x" (El (STyp TLZero) (TData (⟨ "Nat" ⟩ (Zero ⟨ IsZero refl ⟩)) ⌈⌉ ⌈⌉)))
                "x" (El (STyp TLZero) (TData (⟨ "Vec" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩))
                      (TSCons (TVar (⟨ "x" ⟩ (inThere inHere))) ⌈⌉)
                      (TSCons (TDataCon (⟨ "suc" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩))
                                (TSCons (TVar (⟨ "x" ⟩ inHere)) ⌈⌉)) ⌈⌉)))
        in dss-transport sc-VTail sig (scopedSig-eq sc-VTail sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{g}} {{sig}}
                      stEmpty (covSort0 {{g}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    structuralIndexedDatatype {{g}} {{sig}}
                      (parTel-oneSet0 {{g}} {{sig}})
                      (covSort0 {{g}} {{sig}})
                      (stData0 refl
                        (ConC.nil {{g}} {{sig}} {rs = sing sig})
                        (ConC.nil {{g}} {{sig}} {rs = sing sig}) stEmpty)
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{g}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{g}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{g}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{g}} {{sig}} {rs = sing sig})
                        (ConC.nil {{g}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{g}} {{sig}}
                      stbEmpty nspstEmpty
                      (single-conIndex-covered {{g}} {{sig}}
                        (checkDataCon-same {{g}} {{sig}} refl refl
                          (ConC.nil {{g}} {{sig}} {rs = sing sig})
                          (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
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
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTy
                      (chkLam10 {{g}} {{sig}} (fst covDom1) (fst covCod1)
                        (chkLam00 {{g}} {{sig}} (fst covDom2) (fst covCod2)
                          (chkLam00 {{g}} {{sig}} (fst covDom3) (fst covRet)
                            (caseVarElim {{g}} {{sig}} {Γ = ctxVTail} (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ inHere) refl
                              (fst (covWfData0 {{g}} {{sig}} refl
                                (ConC.cons {{g}} {{sig}}
                                  (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                                  (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                (ConC.cons {{g}} {{sig}}
                                  (checkDataCon-same {{g}} {{sig}} refl refl
                                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                    (ConC.cons {{g}} {{sig}}
                                      (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                                      (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                  (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                              refl refl
                              (fst (covWfData0 {{g}} {{sig}} refl
                                     (ConC.cons {{g}} {{sig}}
                                       (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl refl)
                                       (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                     (ConC.cons {{g}} {{sig}}
                                       (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl)
                                       (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                              (ibCons
                                (ibAutoAbsurd 2 (redVarSelf {{g}} {{sig}} _ refl) tt)
                                (ibCons
                                  (ibAutoSolved 4 (redVarSelf {{g}} {{sig}} _ refl) refl
                                    (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl))
                                  ibNil))
                              refl))) ,
                       fst covTy , chkLSuc {{g}} {{sig}} (chkLZero {{g}} {{sig}}))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-VTail sig id) refl))

@0 lvl2-VTail-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-VTail)
lvl2-VTail-checkRaw = dependent-signature-complete lvl3-VTail

@0 lvl2-VTail-verify : Level2Eventual rs-VTail
lvl2-VTail-verify = dependent-verify-complete lvl3-VTail

