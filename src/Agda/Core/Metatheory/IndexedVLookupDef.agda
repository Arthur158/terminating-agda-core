{-# OPTIONS --erasure #-}

-- | Part IX & X of C06: FLAGSHIP Factored Definition Typing & Automatic Nested
-- Indexed Branch Coverage for `vlookup : (A : Set₀) → (n : Nat) → Vec A n → Fin n → A`.
--
-- **Closes C05 Blocker #3 (FLAGSHIP `vlookup`)** using:
--   - Opaque `sigVL` (avoiding `MkRawSignature` expansion)
--   - Automatic `discoverIndexPlan` (`ibAutoSolved` / `ibAutoAbsurd`) on ALL 4 branches:
--       1. `vnil` + `fzero` (`RBAbsurd 0`: `suc m = zero` clash)
--       2. `vnil` + `fsuc`  (`RBAbsurd 1`: `suc m = zero` clash)
--       3. `vcons` (3-step context reordering `k` past `i`, `xs`, `n` + cut `n := suc k`)
--          + `fzero` (cancel `suc j = suc k` + cut `j := k` → return `x`)
--       4. `vcons` + `fsuc` (cancel `suc j = suc k` + cut `j := k` → recursive `vlookup A k xs' i'`)
--   - `checksAtCtx` transport to clean normalized contexts `Θ0clean`, `Θ1clean`, `Θ11clean`!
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
open import Agda.Core.Metatheory.IndexedVectorPrograms using (rs-VLookup; sc-VLookup)

module Agda.Core.Metatheory.IndexedVLookupDef where

@0 gVL : Globals
gVL = SC.buildGlobals rs-VLookup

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

  @0 sigVL-ok : ok (SC.Scoped.scopeCheckSignature rs-VLookup)
  sigVL-ok = tt

  @0 sigVL : Signature {{gVL}}
  sigVL = extract (SC.Scoped.scopeCheckSignature rs-VLookup) sigVL-ok

  @0 sigVL-eq : SC.Scoped.scopeCheckSignature rs-VLookup ≡ Right sigVL
  sigVL-eq = refl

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
            sigVL discoverIndexPlan

  @0 vlookup-def : (f : NameIn (Globals.defScope gVL)) →
                   CoveredDef {{gVL}} {{sigVL}} (sing sigVL) f
  vlookup-def (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    let g    = gVL
        sig  = sigVL
        dNat = ⟨ "Nat" ⟩ (Zero ⟨ IsZero refl ⟩)
        dFin = ⟨ "Fin" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
        dVec = ⟨ "Vec" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)
        cZero = ⟨ "zero" ⟩ (Zero ⟨ IsZeroR refl ⟩)
        cSuc  = ⟨ "suc" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
        -- Type: (A : Set₀) → (n : Nat) → (xs : Vec A n) → (i : Fin n) → A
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
        covDom4 = covWfData0 {{g}} {{sig}} refl
                    (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.cons {{g}} {{sig}}
                      (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                      (ConC.nil {{g}} {{sig}} {rs = sing sig}))
        covRet  = covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl
        covCod3 = covWfPi00 {{g}} {{sig}} covDom4 covRet
        covCod2 = covWfPi00 {{g}} {{sig}} covDom3 covCod3
        covCod1 = covWfPi00 {{g}} {{sig}} covDom2 covCod2
        @0 covTy : CoveredWfType {{g}} {{sig}} (sing sig) CtxEmpty
                     (getType {{g}} sig (⟨ "vlookup" ⟩ inHere))
        covTy = covWfPi10 {{g}} {{sig}} covDom1 covCod1
        -- Outer context (4 vars): 3=A, 2=n, 1=xs : Vec A n, 0=i : Fin n
        ctxVL : Context {{g}} _
        ctxVL =
          CtxExtend
            (CtxExtend
              (CtxExtend
                (CtxExtend CtxEmpty "x" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
                "x" (El (STyp TLZero) (TData dNat ⌈⌉ ⌈⌉)))
              "x" (El (STyp TLZero) (TData dVec
                    (TSCons (TVar (⟨ "x" ⟩ (inThere inHere))) ⌈⌉)
                    (TSCons (TVar (⟨ "x" ⟩ inHere)) ⌈⌉))))
            "x" (El (STyp TLZero) (TData dFin ⌈⌉
                  (TSCons (TVar (⟨ "x" ⟩ (inThere inHere))) ⌈⌉)))
        -- Clean refined context after `vnil` (3 vars): 2=A, 1=xs : Vec A zero, 0=i : Fin zero
        Θ0clean : Context {{g}} _
        Θ0clean =
          CtxExtend
            (CtxExtend
              (CtxExtend CtxEmpty "x" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
              "x" (El (STyp TLZero) (TData dVec
                    (TSCons (TVar (⟨ "x" ⟩ inHere)) ⌈⌉)
                    (TSCons (TDataCon cZero ⌈⌉) ⌈⌉))))
            "x" (El (STyp TLZero) (TData dFin ⌈⌉
                  (TSCons (TDataCon cZero ⌈⌉) ⌈⌉)))
        -- Clean refined context after `vcons` (6 vars): 5=A, 4=k, 3=xs : Vec A (suc k), 2=i : Fin (suc k), 1=x : A, 0=xs' : Vec A k
        Θ1clean : Context {{g}} _
        Θ1clean =
          CtxExtend
            (CtxExtend
              (CtxExtend
                (CtxExtend
                  (CtxExtend
                    (CtxExtend CtxEmpty "x" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
                    "f" (El (STyp TLZero) (TData dNat ⌈⌉ ⌈⌉)))
                  "x" (El (STyp TLZero) (TData dVec
                        (TSCons (TVar (⟨ "x" ⟩ (inThere inHere))) ⌈⌉)
                        (TSCons (TDataCon cSuc (TSCons (TVar (⟨ "f" ⟩ inHere)) ⌈⌉)) ⌈⌉))))
                "x" (El (STyp TLZero) (TData dFin ⌈⌉
                      (TSCons (TDataCon cSuc (TSCons (TVar (⟨ "f" ⟩ (inThere inHere))) ⌈⌉)) ⌈⌉))))
              "f" (El (STyp TLZero) (TVar (⟨ "x" ⟩ (inThere (inThere (inThere inHere)))))))
            "f" (El (STyp TLZero) (TData dVec
                  (TSCons (TVar (⟨ "x" ⟩ (inThere (inThere (inThere (inThere inHere)))))) ⌈⌉)
                  (TSCons (TVar (⟨ "f" ⟩ (inThere (inThere (inThere inHere))))) ⌈⌉)))
        -- Clean refined context after `vcons` + `fsuc` (7 vars): 6=A, 5=k, 4=xs, 3=i, 2=x, 1=xs', 0=i' : Fin k
        Θ11clean : Context {{g}} _
        Θ11clean =
          CtxExtend Θ1clean
            "f" (El (STyp TLZero) (TData dFin ⌈⌉
                  (TSCons (TVar (⟨ "f" ⟩ (inThere (inThere (inThere (inThere inHere)))))) ⌈⌉)))
        -- Formation of `vlookup` type in `Θ11clean` (7 vars)
        covVLTy7 =
          fst (covWfPi10 {{g}} {{sig}} (covWfSet0 {{g}} {{sig}})
            (covWfPi00 {{g}} {{sig}}
              (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
              (covWfPi00 {{g}} {{sig}}
                (covWfData0 {{g}} {{sig}} refl
                  (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                  (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                (covWfPi00 {{g}} {{sig}}
                  (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                  (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl)))))
    in coveredDef covTy
         (chkLam10 {{g}} {{sig}} (fst covDom1) (fst covCod1)
           (chkLam00 {{g}} {{sig}} (fst covDom2) (fst covCod2)
             (chkLam00 {{g}} {{sig}} (fst covDom3) (fst covCod3)
               (chkLam00 {{g}} {{sig}} (fst covDom4) (fst covRet)
                 (caseVarElim {{g}} {{sig}} {Γ = ctxVL} dVec (⟨ _ ⟩ (inThere inHere)) refl
                   (fst (covWfData0 {{g}} {{sig}} refl
                     (ConC.cons {{g}} {{sig}}
                       (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl)
                       (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                     (ConC.cons {{g}} {{sig}}
                       (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                       (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                   refl refl
                   (fst (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere inHere)))))) refl))
                   (ibCons
                     -- Outer Branch 0 (`vnil`): `n := zero`, inner `case i` on `Fin zero` with TWO `RBAbsurd`s!
                     (ibAutoSolved 2 (redVarSelf {{g}} {{sig}} _ refl) refl
                       (checksAtCtx {{g}} {{sig}} {Γ₂ = Θ0clean} refl
                         (caseVarElim {{g}} {{sig}} {Γ = Θ0clean} dFin (⟨ _ ⟩ inHere) refl
                           (fst (covWfData0 {{g}} {{sig}} refl
                             (ConC.nil {{g}} {{sig}} {rs = sing sig})
                             (ConC.cons {{g}} {{sig}}
                               (checkDataCon-same {{g}} {{sig}} refl refl
                                 (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                 (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                               (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                           refl refl
                           (fst (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl))
                           (ibCons
                             (ibAutoAbsurd 2 (redVarSelf {{g}} {{sig}} _ refl) tt)
                             (ibCons
                               (ibAutoAbsurd 2 (redVarSelf {{g}} {{sig}} _ refl) tt)
                               ibNil))
                           refl)))
                     (ibCons
                       -- Outer Branch 1 (`vcons`): 3-step swap + `n := suc k`, inner `case i` on `Fin (suc k)`!
                       (ibAutoSolved 3 (redVarSelf {{g}} {{sig}} _ refl) refl
                         (checksAtCtx {{g}} {{sig}} {Γ₂ = Θ1clean} refl
                           (caseVarElim {{g}} {{sig}} {Γ = Θ1clean} dFin (⟨ _ ⟩ (inThere (inThere inHere))) refl
                             (fst (covWfData0 {{g}} {{sig}} refl
                               (ConC.nil {{g}} {{sig}} {rs = sing sig})
                               (ConC.cons {{g}} {{sig}}
                                 (checkDataCon-same {{g}} {{sig}} refl refl
                                   (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                   (ConC.cons {{g}} {{sig}}
                                     (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl refl)
                                     (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                 (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                             refl refl
                             (fst (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere (inThere inHere)))))))) refl))
                             (ibCons
                               -- Inner Branch 0 (`fzero`): `suc j = suc k` → cancel + cut `j := k`, return `x`!
                               (ibAutoSolved 3 (redVarSelf {{g}} {{sig}} _ refl) refl
                                 (checksAtCtx {{g}} {{sig}} {Γ₂ = Θ1clean} refl
                                   (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)))
                               (ibCons
                                 -- Inner Branch 1 (`fsuc`): `suc j = suc k` → cancel + cut `j := k`, return `vlookup A k xs' i'`!
                                 (ibAutoSolved 3 (redVarSelf {{g}} {{sig}} _ refl) refl
                                   (checksAtCtx {{g}} {{sig}} {Γ₂ = Θ11clean} refl
                                     (chkFast {{g}} {{sig}} tt
                                       (infAppStep {{g}} {{sig}}
                                         (infAppStep {{g}} {{sig}}
                                           (infAppStep {{g}} {{sig}}
                                             (infAppStep {{g}} {{sig}}
                                               (infDef {{g}} {{sig}} (⟨ _ ⟩ inHere))
                                               covVLTy7
                                               (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl refl))
                                             (fst (covWfPi00 {{g}} {{sig}}
                                               (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                               (covWfPi00 {{g}} {{sig}}
                                                 (covWfData0 {{g}} {{sig}} refl
                                                   (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere (inThere inHere)))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                                   (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                                 (covWfPi00 {{g}} {{sig}}
                                                   (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                                     (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                                   (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere (inThere (inThere (inThere inHere)))))))))) refl)))))
                                             (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere inHere)))))) refl refl))
                                           (fst (covWfPi00 {{g}} {{sig}}
                                             (covWfData0 {{g}} {{sig}} refl
                                               (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                               (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere inHere)))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                             (covWfPi00 {{g}} {{sig}}
                                               (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                                 (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                               (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))))) refl))))
                                           (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl))
                                         (fst (covWfPi00 {{g}} {{sig}}
                                           (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig})
                                             (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere inHere)))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                           (covWfVarSet0 {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere (inThere inHere)))))))) refl)))
                                         (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl))
                                       refl)))
                                 ibNil))
                             refl)))
                       ibNil))
                   refl)))) ,
          fst covTy , chkLSuc {{g}} {{sig}} (chkLZero {{g}} {{sig}}))
  vlookup-def (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))
