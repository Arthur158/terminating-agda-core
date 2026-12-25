{-# OPTIONS --erasure #-}

-- | Part IX & X of C06: Level 3 (`DependentRecursiveSignature`) → Level 2
-- (`EventuallyDep (verify rs)`) Audit for `weakenFin : (n : Nat) → Fin n → Fin (suc n)`.
--
-- Demonstrates automatic context reordering + constructor-indexed return type
-- `Fin (suc n)` with `discoverIndexPlan` (`ibAutoSolved 3`) and `checksAtCtx`.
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
open import Agda.Core.Metatheory.IndexPlanDiscovery
open import Agda.Core.Metatheory.IndexedBranchRefinement
open import Agda.Core.Metatheory.IndexedProofFactorization
open import Agda.Core.Metatheory.AuditSupport using (ok; extract)
open import Agda.Core.Metatheory.IndexedVectorPrograms using (rs-WeakenFin; sc-WeakenFin)

module Agda.Core.Metatheory.IndexedWeakenFinAudit where

@0 gWF : Globals
gWF = SC.buildGlobals rs-WeakenFin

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

  @0 sigWF-ok : ok (SC.Scoped.scopeCheckSignature rs-WeakenFin)
  sigWF-ok = tt

  @0 sigWF : Signature {{gWF}}
  sigWF = extract (SC.Scoped.scopeCheckSignature rs-WeakenFin) sigWF-ok

  @0 sigWF-eq : SC.Scoped.scopeCheckSignature rs-WeakenFin ≡ Right sigWF
  sigWF-eq = refl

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
            sigWF discoverIndexPlan

  @0 lvl3-WeakenFin : Level3Recursive rs-WeakenFin
  lvl3-WeakenFin =
    let g    = gWF
        sig  = sigWF
        dNat = ⟨ "Nat" ⟩ (Zero ⟨ IsZero refl ⟩)
        dFin = ⟨ "Fin" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
        cSuc = ⟨ "suc" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
        pe : PosRankEvidence rs-WeakenFin sig
        pe = preValue (MkPosRanks (0 ∷ 0 ∷ []) [] (0 ∷ []))
               (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                  (flMore (flMore (flMore (flMore (flMore _))))) → refl })
        -- Type: (n : Nat) → (i : Fin n) → Fin (suc n)
        covDom1 = covWfData0 {{g}} {{sig}} refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
        covDom2 = covWfData0 {{g}} {{sig}} refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.cons {{g}} {{sig}}
                      (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                      (ConC.nil {{g}} {{sig}} {rs = sing sig}))
        covRet  = covWfData0 {{g}} {{sig}} refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.cons {{g}} {{sig}}
                      (checkDataCon-same {{g}} {{sig}} refl refl
                        (ConC.nil {{g}} {{sig}} {rs = sing sig})
                        (ConC.cons {{g}} {{sig}}
                          (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                          (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                      (ConC.nil {{g}} {{sig}} {rs = sing sig}))
        covCod1 = covWfPi00 {{g}} {{sig}} covDom2 covRet
        @0 covTy : CoveredWfType {{g}} {{sig}} (sing sig) CtxEmpty
                     (getType {{g}} sig (⟨ "weakenFin" ⟩ inHere))
        covTy = covWfPi00 {{g}} {{sig}} covDom1 covCod1
        ctxWF : Context {{g}} _
        ctxWF =
          CtxExtend
            (CtxExtend CtxEmpty "x" (El (STyp TLZero) (TData dNat ⌈⌉ ⌈⌉)))
            "x" (El (STyp TLZero) (TData dFin ⌈⌉ (TSCons (TVar (⟨ "x" ⟩ inHere)) ⌈⌉)))
        -- Clean refined ctx after `fzero`: 1=m, 0=i : Fin (suc m)
        Θ0clean : Context {{g}} _
        Θ0clean =
          CtxExtend
            (CtxExtend CtxEmpty "f" (El (STyp TLZero) (TData dNat ⌈⌉ ⌈⌉)))
            "x" (El (STyp TLZero) (TData dFin ⌈⌉
                  (TSCons (TDataCon cSuc (TSCons (TVar (⟨ "f" ⟩ inHere)) ⌈⌉)) ⌈⌉)))
        -- Clean refined ctx after `fsuc`: 2=m, 1=i : Fin (suc m), 0=i' : Fin m
        Θ1clean : Context {{g}} _
        Θ1clean =
          CtxExtend Θ0clean "f" (El (STyp TLZero) (TData dFin ⌈⌉ (TSCons (TVar (⟨ "f" ⟩ (inThere inHere))) ⌈⌉)))
    in drs-transport sc-WeakenFin sig (scopedSig-eq sc-WeakenFin sig sigWF-eq)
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
            ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
         (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
         (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                coveredDef covTy
                  (chkLam00 {{g}} {{sig}} (fst covDom1) (fst covCod1)
                    (chkLam00 {{g}} {{sig}} (fst covDom2) (fst covRet)
                      (caseVarElim {{g}} {{sig}} {Γ = ctxWF} dFin (⟨ _ ⟩ inHere) refl
                        (fst (covWfData0 {{g}} {{sig}} refl
                          (ConC.nil {{g}} {{sig}} {rs = sing sig})
                          (ConC.cons {{g}} {{sig}}
                            (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                            (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                        refl refl
                        (fst (covWfData0 {{g}} {{sig}} refl
                          (ConC.nil {{g}} {{sig}} {rs = sing sig})
                          (ConC.cons {{g}} {{sig}}
                            (checkDataCon-same {{g}} {{sig}} refl refl
                              (ConC.nil {{g}} {{sig}} {rs = sing sig})
                              (ConC.cons {{g}} {{sig}}
                                (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                                (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                            (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                        (ibCons
                          (ibAutoSolved 3 (redVarSelf {{g}} {{sig}} _ refl) refl
                            (checksAtCtx {{g}} {{sig}} {Γ₂ = Θ0clean} refl
                              (checkDataCon-same {{g}} {{sig}} refl refl
                                (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                (ConC.cons {{g}} {{sig}}
                                  (checkDataCon-same {{g}} {{sig}} refl refl
                                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                    (ConC.cons {{g}} {{sig}}
                                      (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                                      (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                  (ConC.nil {{g}} {{sig}} {rs = sing sig})))))
                          (ibCons
                            (ibAutoSolved 3 (redVarSelf {{g}} {{sig}} _ refl) refl
                              (checksAtCtx {{g}} {{sig}} {Γ₂ = Θ1clean} refl
                                (checkDataCon-same {{g}} {{sig}} refl refl
                                  (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                  (ConC.cons {{g}} {{sig}}
                                    (checkDataCon-same {{g}} {{sig}} refl refl
                                      (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                      (ConC.cons {{g}} {{sig}}
                                        (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                                        (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                    (ConC.cons {{g}} {{sig}}
                                      (chkFast {{g}} {{sig}} tt
                                        (infAppStep {{g}} {{sig}}
                                          (infAppStep {{g}} {{sig}}
                                            (infDef {{g}} {{sig}} (⟨ _ ⟩ inHere))
                                            (fst (covWfPi00 {{g}} {{sig}}
                                              (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                              (covWfPi00 {{g}} {{sig}}
                                                (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                                  (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                                (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                                  (ConC.cons {{g}} {{sig}}
                                                    (checkDataCon-same {{g}} {{sig}} refl refl
                                                      (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                                      (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                                    (ConC.nil {{g}} {{sig}} {rs = sing sig}))))))
                                            (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl))
                                          (fst (covWfPi00 {{g}} {{sig}}
                                            (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                              (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                            (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                              (ConC.cons {{g}} {{sig}}
                                                (checkDataCon-same {{g}} {{sig}} refl refl
                                                  (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                                  (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                                (ConC.nil {{g}} {{sig}} {rs = sing sig})))))
                                          (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl))
                                        refl)
                                      (ConC.nil {{g}} {{sig}} {rs = sing sig}))))))
                            ibNil))
                        refl)) ,
                   fst covTy , chkLZero {{g}} {{sig}})
            ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
         (λ _ → 0) (λ _ → Suc Zero)
         (fromJust-ok (SRV.recognizeSourceRecDefs rs-WeakenFin sig (λ _ → 0) (λ _ → Suc Zero)) refl)

@0 lvl2-WeakenFin-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-WeakenFin)
lvl2-WeakenFin-checkRaw = dependent-signature-complete (dependentRecursive-to-dependent lvl3-WeakenFin)

@0 lvl2-WeakenFin-verify : Level2Eventual rs-WeakenFin
lvl2-WeakenFin-verify = dependentRecursive-verify-complete lvl3-WeakenFin
