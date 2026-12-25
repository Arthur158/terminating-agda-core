{-# OPTIONS --erasure #-}

-- | Part IX & X of C06: Factored Definition Typing & Automatic Indexed Branch
-- Coverage for `vecToList`.
--
-- Uses top-level `opaque` `sigVTL` (avoiding `go sig refl` expansion of the
-- `RawSignature` AST into every metavariable!) + `discoverIndexPlan` (`ibAutoSolved`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.DependentTelescopeCompleteness
open import Agda.Core.Metatheory.DependentConstructorCompleteness
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC
open import Agda.Core.Metatheory.ParameterizedProgramAudit
open import Agda.Core.Metatheory.IndexedRawBuilders
open import Agda.Core.Metatheory.IndexPlanDiscovery
open import Agda.Core.Metatheory.IndexedBranchRefinement
open import Agda.Core.Metatheory.IndexedProofFactorization
open import Agda.Core.Metatheory.AuditSupport using (ok; extract)
open import Agda.Core.Metatheory.IndexedVectorPrograms using (rs-VecToList; sc-VecToList)

module Agda.Core.Metatheory.IndexedVecToListDef where

@0 gVTL : Globals
gVTL = SC.buildGlobals rs-VecToList

-- Keep `sigVTL` as a 1-node opaque constant (the `IndexSwapAudit` pattern!)
-- so `MkRawSignature` is never substituted into metavariables!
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

  @0 sigVTL-ok : ok (SC.Scoped.scopeCheckSignature rs-VecToList)
  sigVTL-ok = tt

  @0 sigVTL : Signature {{gVTL}}
  sigVTL = extract (SC.Scoped.scopeCheckSignature rs-VecToList) sigVTL-ok

  @0 sigVTL-eq : SC.Scoped.scopeCheckSignature rs-VecToList ≡ Right sigVTL
  sigVTL-eq = refl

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
            sigVTL discoverIndexPlan

  @0 vtl-def : (f : NameIn (Globals.defScope gVTL)) →
               CoveredDef {{gVTL}} {{sigVTL}} (sing sigVTL) f
  vtl-def (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    let g   = gVTL
        sig = sigVTL
        covDom1 = covWfSet0 {{g}} {{sig}}
        covDom2 = covWfData0 {{g}} {{sig}} refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
        covDom3 = covWfData0 {{g}} {{sig}} refl
                    (ConC.cons {{g}} {{sig}}
                      (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                      (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                    (ConC.cons {{g}} {{sig}}
                      (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                      (ConC.nil {{g}} {{sig}} {rs = sing sig}))
        covRet = covWfData0 {{g}} {{sig}} refl
                   (ConC.cons {{g}} {{sig}}
                     (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                     (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                   (ConC.nil {{g}} {{sig}} {rs = sing sig})
        covCod2 = covWfPi00 {{g}} {{sig}} covDom3 covRet
        covCod1 = covWfPi00 {{g}} {{sig}} covDom2 covCod2
        @0 covTy : CoveredWfType {{g}} {{sig}} (sing sig) CtxEmpty
                     (getType {{g}} sig (⟨ "vecToList" ⟩ inHere))
        covTy = covWfPi10 {{g}} {{sig}} covDom1 covCod1
        ctxVTL : Context {{g}} _
        ctxVTL =
          CtxExtend
            (CtxExtend
              (CtxExtend CtxEmpty "x" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
              "x" (El (STyp TLZero) (TData (⟨ "Nat" ⟩ (Zero ⟨ IsZero refl ⟩)) ⌈⌉ ⌈⌉)))
            "x" (El (STyp TLZero) (TData (⟨ "Vec" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩))
                  (TSCons (TVar (⟨ "x" ⟩ (inThere inHere))) ⌈⌉)
                  (TSCons (TVar (⟨ "x" ⟩ inHere)) ⌈⌉)))
    in coveredDef covTy
         (chkLam10 {{g}} {{sig}} (fst covDom1) (fst covCod1)
           (chkLam00 {{g}} {{sig}} (fst covDom2) (fst covCod2)
             (chkLam00 {{g}} {{sig}} (fst covDom3) (fst covRet)
               (caseVarElim {{g}} {{sig}} {Γ = ctxVTL} (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) (⟨ _ ⟩ inHere) refl
                 (fst (covWfData0 {{g}} {{sig}} refl
                   (ConC.cons {{g}} {{sig}}
                     (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                     (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                   (ConC.cons {{g}} {{sig}}
                     (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                     (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                 refl refl
                 (fst (covWfData0 {{g}} {{sig}} refl
                        (ConC.cons {{g}} {{sig}}
                          (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl refl)
                          (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                        (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                 (ibCons
                   (ibAutoSolved 2 (redVarSelf {{g}} {{sig}} _ refl) refl
                     (checkDataCon-same {{g}} {{sig}} refl refl
                       (ConC.cons {{g}} {{sig}}
                         (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                         (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                       (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                   (ibCons
                     (ibAutoSolved 3 (redVarSelf {{g}} {{sig}} _ refl) refl
                       (checkDataCon-same {{g}} {{sig}} refl refl
                         (ConC.cons {{g}} {{sig}}
                           (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl refl)
                           (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                         (ConC.cons {{g}} {{sig}}
                           (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                           (ConC.cons {{g}} {{sig}}
                             (chkFast {{g}} {{sig}} tt
                               (infAppStep {{g}} {{sig}}
                                 (infAppStep {{g}} {{sig}}
                                   (infAppStep {{g}} {{sig}}
                                     (infDef {{g}} {{sig}} (⟨ _ ⟩ inHere))
                                     (fst (covWfPi10 {{g}} {{sig}} (covWfSet0 {{g}} {{sig}})
                                       (covWfPi00 {{g}} {{sig}}
                                         (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                         (covWfPi00 {{g}} {{sig}}
                                           (covWfData0 {{g}} {{sig}} refl
                                             (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                             (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                           (covWfData0 {{g}} {{sig}} refl
                                             (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                             (ConC.nil {{g}} {{sig}} {rs = sing sig}))))))
                                     (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl refl))
                                   (fst (covWfPi00 {{g}} {{sig}}
                                     (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                     (covWfPi00 {{g}} {{sig}}
                                       (covWfData0 {{g}} {{sig}} refl
                                         (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere inHere)))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                         (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                       (covWfData0 {{g}} {{sig}} refl
                                         (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                         (ConC.nil {{g}} {{sig}} {rs = sing sig})))))
                                   (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl))
                                 (fst (covWfPi00 {{g}} {{sig}}
                                   (covWfData0 {{g}} {{sig}} refl
                                     (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                     (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                   (covWfData0 {{g}} {{sig}} refl
                                     (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere inHere)))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                     (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                                 (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl))
                               refl)
                             (ConC.nil {{g}} {{sig}} {rs = sing sig})))))
                     ibNil))
                 refl))) ,
          fst covTy , chkLSuc {{g}} {{sig}} (chkLZero {{g}} {{sig}}))
  vtl-def (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))
