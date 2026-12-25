{-# OPTIONS --erasure #-}

-- | Part IX & X of C06: Factored Definition Typing & Automatic Indexed Branch
-- Coverage for `vmap : (A B : Set₀) → (A → B) → (n : Nat) → Vec A n → Vec B n`.
--
-- **Closes C05 Blocker #2 (`vmap`)** using C06's `opaque` `sigVMap` pattern +
-- automatic `discoverIndexPlan` (`ibAutoSolved 2` on `vnil`, `ibAutoSolved 3`
-- on `vcons` with automatic 2-step context reordering `k` past `xs` & `n` + cut `n := suc k`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.CheckerCompleteness
import Agda.Core.Metatheory.DependentCompleteness as DC
import Agda.Core.Metatheory.ConversionFragment as CF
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
open import Agda.Core.Metatheory.IndexedVectorPrograms using (rs-VMap; sc-VMap)

module Agda.Core.Metatheory.IndexedVMapDef where

@0 gVMap : Globals
gVMap = SC.buildGlobals rs-VMap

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

  @0 sigVMap-ok : ok (SC.Scoped.scopeCheckSignature rs-VMap)
  sigVMap-ok = tt

  @0 sigVMap : Signature {{gVMap}}
  sigVMap = extract (SC.Scoped.scopeCheckSignature rs-VMap) sigVMap-ok

  @0 sigVMap-eq : SC.Scoped.scopeCheckSignature rs-VMap ≡ Right sigVMap
  sigVMap-eq = refl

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
            sigVMap discoverIndexPlan

  @0 vmap-def : (f : NameIn (Globals.defScope gVMap)) →
                CoveredDef {{gVMap}} {{sigVMap}} (sing sigVMap) f
  vmap-def (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    let g   = gVMap
        sig = sigVMap
        -- Type: (A : Set₀) → (B : Set₀) → (f : A → B) → (n : Nat) → (xs : Vec A n) → Vec B n
        covDom1 = covWfSet0 {{g}} {{sig}}
        covDom2 = covWfSet0 {{g}} {{sig}}
        covDom3 = covWfPi00 {{g}} {{sig}}
                    (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl)
                    (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl)
        covDom4 = covWfData0 {{g}} {{sig}} refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
        covDom5 = covWfData0 {{g}} {{sig}} refl
                    (ConC.cons {{g}} {{sig}}
                      (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl)
                      (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                    (ConC.cons {{g}} {{sig}}
                      (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                      (ConC.nil {{g}} {{sig}} {rs = sing sig}))
        covRet  = covWfData0 {{g}} {{sig}} refl
                    (ConC.cons {{g}} {{sig}}
                      (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl)
                      (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                    (ConC.cons {{g}} {{sig}}
                      (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                      (ConC.nil {{g}} {{sig}} {rs = sing sig}))
        covCod4 = covWfPi00 {{g}} {{sig}} covDom5 covRet
        covCod3 = covWfPi00 {{g}} {{sig}} covDom4 covCod4
        covCod2 = covWfPi00 {{g}} {{sig}} covDom3 covCod3
        covCod1 = covWfPi10 {{g}} {{sig}} covDom2 covCod2
        @0 covTy : CoveredWfType {{g}} {{sig}} (sing sig) CtxEmpty
                     (getType {{g}} sig (⟨ "vmap" ⟩ inHere))
        covTy = covWfPi11 {{g}} {{sig}} covDom1 covCod1
        ctxVMap : Context {{g}} _
        ctxVMap =
          CtxExtend
            (CtxExtend
              (CtxExtend
                (CtxExtend
                  (CtxExtend CtxEmpty "x" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
                  "x" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
                "x" (El (STyp TLZero) (TPi QOmega "x"
                      (El (STyp TLZero) (TVar (⟨ "x" ⟩ (inThere inHere))))
                      (El (STyp TLZero) (TVar (⟨ "x" ⟩ (inThere inHere)))))))
              "x" (El (STyp TLZero) (TData (⟨ "Nat" ⟩ (Zero ⟨ IsZero refl ⟩)) ⌈⌉ ⌈⌉)))
            "x" (El (STyp TLZero) (TData (⟨ "Vec" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩))
                  (TSCons (TVar (⟨ "x" ⟩ (inThere (inThere (inThere inHere))))) ⌈⌉)
                  (TSCons (TVar (⟨ "x" ⟩ inHere)) ⌈⌉)))
        -- Helper: formation of `vmap` type inside the 7-var refined `vcons` context
        -- Refined `vcons` ctx Θ (7 vars): 6=A, 5=B, 4=f, 3=k, 2=xs, 1=x, 0=xs'
        -- Clean 7-var refined context Θclean (6=A, 5=B, 4=f, 3=k, 2=xs, 1=x, 0=xs')
        -- Transporting `Checks` across `eq : Θ ≡ Θclean` (`refl`) via `checksAtCtx`
        -- avoids re-reducing `shrinkContext (swapPosSubst ...)` inside every `chkVarFast` / `infAppStep`!
        dNat = ⟨ "Nat" ⟩ (Zero ⟨ IsZero refl ⟩)
        dVec = ⟨ "Vec" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
        cSuc = ⟨ "suc" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
        Θclean : Context {{g}} _
        Θclean =
          CtxExtend
            (CtxExtend
              (CtxExtend
                (CtxExtend
                  (CtxExtend
                    (CtxExtend
                      (CtxExtend CtxEmpty "x" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
                      "x" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
                    "x" (El (STyp TLZero) (TPi QOmega "x"
                          (El (STyp TLZero) (TVar (⟨ "x" ⟩ (inThere inHere))))
                          (El (STyp TLZero) (TVar (⟨ "x" ⟩ (inThere inHere)))))))
                  "f" (El (STyp TLZero) (TData dNat ⌈⌉ ⌈⌉)))
                "x" (El (STyp TLZero) (TData dVec
                      (TSCons (TVar (⟨ "x" ⟩ (inThere (inThere (inThere inHere))))) ⌈⌉)
                      (TSCons (TDataCon cSuc (TSCons (TVar (⟨ "f" ⟩ inHere)) ⌈⌉)) ⌈⌉))))
              "f" (El (STyp TLZero) (TVar (⟨ "x" ⟩ (inThere (inThere (inThere (inThere inHere))))))))
            "f" (El (STyp TLZero) (TData dVec
                  (TSCons (TVar (⟨ "x" ⟩ (inThere (inThere (inThere (inThere (inThere inHere))))))) ⌈⌉)
                  (TSCons (TVar (⟨ "f" ⟩ (inThere (inThere inHere)))) ⌈⌉)))
        covVMapTy7 =
          fst (covWfPi11 {{g}} {{sig}} (covWfSet0 {{g}} {{sig}})
            (covWfPi10 {{g}} {{sig}} (covWfSet0 {{g}} {{sig}})
              (covWfPi00 {{g}} {{sig}}
                (covWfPi00 {{g}} {{sig}}
                  (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl)
                  (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl))
                (covWfPi00 {{g}} {{sig}}
                  (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                  (covWfPi00 {{g}} {{sig}}
                    (covWfData0 {{g}} {{sig}} refl
                      (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                      (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                    (covWfData0 {{g}} {{sig}} refl
                      (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                      (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))))))))
    in coveredDef covTy
         (chkLam11 {{g}} {{sig}} (fst covDom1) (fst covCod1)
           (chkLam10 {{g}} {{sig}} (fst covDom2) (fst covCod2)
             (chkLam00 {{g}} {{sig}} (fst covDom3) (fst covCod3)
               (chkLam00 {{g}} {{sig}} (fst covDom4) (fst covCod4)
                 (chkLam00 {{g}} {{sig}} (fst covDom5) (fst covRet)
                   (caseVarElim {{g}} {{sig}} {Γ = ctxVMap} (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ inHere) refl
                     (fst (covWfData0 {{g}} {{sig}} refl
                       (ConC.cons {{g}} {{sig}}
                         (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl refl)
                         (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                       (ConC.cons {{g}} {{sig}}
                         (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                         (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                     refl refl
                     (fst (covWfData0 {{g}} {{sig}} refl
                            (ConC.cons {{g}} {{sig}}
                              (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere inHere)))))) refl refl)
                              (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                            (ConC.cons {{g}} {{sig}}
                              (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                              (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                     (ibCons
                       (ibAutoSolved 2 (redVarSelf {{g}} {{sig}} _ refl) refl
                         (checkDataCon-same {{g}} {{sig}} refl refl
                           (ConC.cons {{g}} {{sig}}
                             (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                             (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                           (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                       (ibCons
                         (ibAutoSolved 3 (redVarSelf {{g}} {{sig}} _ refl) refl
                           (checksAtCtx {{g}} {{sig}} {Γ₂ = Θclean} refl
                             (checkDataCon-same {{g}} {{sig}} refl refl
                             (ConC.cons {{g}} {{sig}}
                               (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere inHere)))))) refl refl)
                               (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                             (ConC.cons {{g}} {{sig}}
                               (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl)
                               (ConC.cons {{g}} {{sig}}
                                 (chkFast {{g}} {{sig}} tt
                                   (infAppStep {{g}} {{sig}}
                                     (infVar {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))))
                                     (fst (covWfPi00 {{g}} {{sig}}
                                       (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl)
                                       (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl)))
                                     (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl))
                                   refl)
                                 (ConC.cons {{g}} {{sig}}
                                   (chkFast {{g}} {{sig}} tt
                                     (infAppStep {{g}} {{sig}}
                                       (infAppStep {{g}} {{sig}}
                                         (infAppStep {{g}} {{sig}}
                                           (infAppStep {{g}} {{sig}}
                                             (infAppStep {{g}} {{sig}}
                                               (infDef {{g}} {{sig}} (⟨ _ ⟩ inHere))
                                               covVMapTy7
                                               (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl refl))
                                             (fst (covWfPi10 {{g}} {{sig}} (covWfSet0 {{g}} {{sig}})
                                               (covWfPi00 {{g}} {{sig}}
                                                 (covWfPi00 {{g}} {{sig}}
                                                   (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere (inThere inHere)))))))) refl)
                                                   (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl))
                                                 (covWfPi00 {{g}} {{sig}}
                                                   (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                                   (covWfPi00 {{g}} {{sig}}
                                                     (covWfData0 {{g}} {{sig}} refl
                                                       (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere (inThere (inThere (inThere inHere)))))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                                       (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                                     (covWfData0 {{g}} {{sig}} refl
                                                       (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                                       (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))))))))
                                             (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere inHere)))))) refl refl))
                                           (fst (covWfPi00 {{g}} {{sig}}
                                             (covWfPi00 {{g}} {{sig}}
                                               (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl)
                                               (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl))
                                             (covWfPi00 {{g}} {{sig}}
                                               (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                               (covWfPi00 {{g}} {{sig}}
                                                 (covWfData0 {{g}} {{sig}} refl
                                                   (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                                   (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                                 (covWfData0 {{g}} {{sig}} refl
                                                   (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                                   (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))))))
                                           (DC.check-at {{g}} {{sig}} tt
                                             (infVar {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))))
                                             (CF.pi-types {{g}} {{sig}} refl (redPiSelf {{g}} {{sig}}) (redPiSelf {{g}} {{sig}})
                                               (CF.same {{g}} {{sig}} refl) (CF.same {{g}} {{sig}} refl))))
                                         (fst (covWfPi00 {{g}} {{sig}}
                                           (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                           (covWfPi00 {{g}} {{sig}}
                                             (covWfData0 {{g}} {{sig}} refl
                                               (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere (inThere inHere)))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                               (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                             (covWfData0 {{g}} {{sig}} refl
                                               (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere (inThere inHere)))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                               (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))))))
                                         (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl))
                                       (fst (covWfPi00 {{g}} {{sig}}
                                         (covWfData0 {{g}} {{sig}} refl
                                           (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                           (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                         (covWfData0 {{g}} {{sig}} refl
                                           (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                           (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))))
                                       (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl))
                                     refl)
                                   (ConC.nil {{g}} {{sig}} {rs = sing sig})))))))
                         ibNil))
                     refl))))) ,
          fst covTy , chkLSuc {{g}} {{sig}} (chkLZero {{g}} {{sig}}))
  vmap-def (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))
