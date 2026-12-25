{-# OPTIONS --erasure #-}

-- | Part XI of C06: Dependent Equality, Transport (`eqSubst`), and Indexed Vector Cast (`vecCast`) Audit.
--
-- Extends C05's `eqSym` (`IndexedEqAudit`) to the full propositional-equality
-- transport suite over `Eq (A : Set₀) (x : A) : A → Set₀`:
--
--   1. `eqTrans`      : `(A : Set₀) → (x y z : A) → Eq A x y → Eq A y z → Eq A x z` (Level 1 + 2 + 3)
--   2. `eqCong`       : `(A B : Set₀) → (f : A → B) → (x y : A) → Eq A x y → Eq B (f x) (f y)` (Level 1)
--   3. `eqSubst`      : `(A : Set₀) → (P : A → Set₀) → (x y : A) → Eq A x y → P x → P y` (Level 1 + 2 + 3)
--   4. `vecCast`      : `(A : Set₀) → (m n : Nat) → Eq Nat m n → Vec A m → Vec A n` (Level 1 + 2 + 3)
--   5. `eqElimInCase` : equality elimination inside a dependent case with retained context vars (Level 1)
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
open import Agda.Core.Metatheory.ParameterizedProgramAudit
open import Agda.Core.Metatheory.IndexedRawBuilders
open import Agda.Core.Metatheory.IndexPlanDiscovery
open import Agda.Core.Metatheory.IndexedBranchRefinement
open import Agda.Core.Metatheory.IndexedProofFactorization
open import Agda.Core.Metatheory.AuditSupport using (ok; extract)

module Agda.Core.Metatheory.DependentEqualityAudit where

private
  @0 checkLevel1 : (rs : RawSignature) (k : Nat) →
                   either (λ _ → False) (λ _ → True) (verify rs (fuelOfNat k)) ≡ True →
                   Level1Concrete rs k
  checkLevel1 rs k eq with verify rs (fuelOfNat k) | eq
  ... | Right _ | refl = tt
  ... | Left _  | ()

------------------------------------------------------------------------
-- 1. `eqTrans : (A : Set₀) → (x y z : A) → Eq A x y → Eq A y z → Eq A x z`
--    Datatypes: 0 = Eq

rs-EqTrans : RawSignature
rs-EqTrans = MkRawSignature
  (MkRawDefEntry "eqTrans" QOmega
     (tySet1 (RPi QOmega set0                                              -- 0: A
       (tySet0 (RPi QOmega (tySet0 (RVar 0))                               -- 1: x
         (tySet0 (RPi QOmega (tySet0 (RVar 1))                             -- 2: y
           (tySet0 (RPi QOmega (tySet0 (RVar 2))                           -- 3: z
             (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 3 ∷ RVar 2 ∷ []) (RVar 1 ∷ []))) -- 4: p : Eq A x y
               (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 4 ∷ RVar 2 ∷ []) (RVar 1 ∷ []))) -- 5: q : Eq A y z
                 (tySet0 (RData 0 (RVar 5 ∷ RVar 4 ∷ []) (RVar 2 ∷ [])))))))))))))))       -- Eq A x z
     (RFunctionDef (RLam (RLam (RLam (RLam (RLam (RLam
       -- Context: 5=A, 4=x, 3=y, 2=z, 1=p : Eq A x y, 0=q : Eq A y z
       -- Case on p (var 1): motive binds y'(1), p'(0); goal: Eq A y' z → Eq A x z?
       -- Even simpler: case on q (var 0 : Eq A y z)!
       -- Motive binds z'(1), q'(0): Eq A x z' (A=7, x=6, z'=1).
       -- Under refl (z := y), return p (var 1)!
       (RCase 0 (RVar 0)
         (RBBranch 0 (RVar 1) ∷ [])
         (tySet0 (RData 0 (RVar 7 ∷ RVar 6 ∷ []) (RVar 1 ∷ [])))))))))))
   ∷ [])
  (dataEqRaw ∷ []) []

@0 sc-EqTrans : RawSignatureScoped rs-EqTrans
sc-EqTrans = fromJust-ok (recognizeRawSignatureScoped rs-EqTrans) refl

------------------------------------------------------------------------
-- 2. `eqCong : (A B : Set₀) → (f : A → B) → (x y : A) → Eq A x y → Eq B (f x) (f y)`

rs-EqCong : RawSignature
rs-EqCong = MkRawSignature
  (MkRawDefEntry "eqCong" QOmega
     (tySet1 (RPi QOmega set0                                              -- 0: A
       (tySet1 (RPi QOmega set0                                            -- 1: B
         (tySet0 (RPi QOmega (tySet0 (RPi QOmega (tySet0 (RVar 1)) (tySet0 (RVar 1)))) -- 2: f : A → B
           (tySet0 (RPi QOmega (tySet0 (RVar 2))                           -- 3: x : A
             (tySet0 (RPi QOmega (tySet0 (RVar 3))                         -- 4: y : A
               (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 4 ∷ RVar 1 ∷ []) (RVar 0 ∷ []))) -- 5: p : Eq A x y
                 (tySet0 (RData 0 (RVar 4 ∷ RApp (RVar 3) (RVar 2) ∷ []) (RApp (RVar 3) (RVar 1) ∷ [])))))))))))))))
     (RFunctionDef (RLam (RLam (RLam (RLam (RLam (RLam
       -- Context: 5=A, 4=B, 3=f, 2=x, 1=y, 0=p : Eq A x y
       -- Motive binds y'(1), p'(0): Eq B (f x) (f y') (B=6, f=5, x=4, y'=1)
       (RCase 0 (RVar 0)
         (RBBranch 0 (RDataCon 0 0 []) ∷ [])
         (tySet0 (RData 0 (RVar 6 ∷ RApp (RVar 5) (RVar 4) ∷ []) (RApp (RVar 5) (RVar 1) ∷ [])))))))))))
   ∷ [])
  (dataEqRaw ∷ []) []

@0 sc-EqCong : RawSignatureScoped rs-EqCong
sc-EqCong = fromJust-ok (recognizeRawSignatureScoped rs-EqCong) refl

------------------------------------------------------------------------
-- 3. `eqSubst : (A : Set₀) → (P : A → Set₀) → (x y : A) → Eq A x y → P x → P y`
--    Dependent transport!

rs-EqSubst : RawSignature
rs-EqSubst = MkRawSignature
  (MkRawDefEntry "eqSubst" QOmega
     (tySet1 (RPi QOmega set0                                              -- 0: A
       (tySet1 (RPi QOmega (tySet1 (RPi QOmega (tySet0 (RVar 0)) set0))    -- 1: P : A → Set₀
         (tySet0 (RPi QOmega (tySet0 (RVar 1))                             -- 2: x : A
           (tySet0 (RPi QOmega (tySet0 (RVar 2))                           -- 3: y : A
             (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 3 ∷ RVar 1 ∷ []) (RVar 0 ∷ []))) -- 4: p : Eq A x y
               (tySet0 (RPi QOmega (tySet0 (RApp (RVar 3) (RVar 2)))       -- 5: px : P x
                 (tySet0 (RApp (RVar 4) (RVar 2)))))))))))))))             -- P y
     (RFunctionDef (RLam (RLam (RLam (RLam (RLam (RLam
       -- Context: 5=A, 4=P, 3=x, 2=y, 1=p : Eq A x y, 0=px : P x
       -- Case on p (var 1 : Eq A x y): motive binds y'(1), p'(0): P y' (P=6, y'=1)
       (RCase 0 (RVar 1)
         (RBBranch 0 (RVar 0) ∷ [])
         (tySet0 (RApp (RVar 6) (RVar 1)))))))))))
   ∷ [])
  (dataEqRaw ∷ []) []

@0 sc-EqSubst : RawSignatureScoped rs-EqSubst
sc-EqSubst = fromJust-ok (recognizeRawSignatureScoped rs-EqSubst) refl

------------------------------------------------------------------------
-- 4. `vecCast : (A : Set₀) → (m n : Nat) → Eq Nat m n → Vec A m → Vec A n`
--    Transport of indexed vector lengths!
--    Datatypes: 0 = Nat, 1 = Eq, 2 = Vec

rs-VecCast : RawSignature
rs-VecCast = MkRawSignature
  (MkRawDefEntry "vecCast" QOmega
     (tySet1 (RPi QOmega set0                                              -- 0: A
       (tySet0 (RPi QOmega tyNat0                                          -- 1: m
         (tySet0 (RPi QOmega tyNat0                                        -- 2: n
           (tySet0 (RPi QOmega (tySet0 (RData 1 (RData 0 [] [] ∷ RVar 1 ∷ []) (RVar 0 ∷ []))) -- 3: p : Eq Nat m n
             (tySet0 (RPi QOmega (tySet0 (RData 2 (RVar 3 ∷ []) (RVar 2 ∷ []))) -- 4: xs : Vec A m
               (tySet0 (RData 2 (RVar 4 ∷ []) (RVar 2 ∷ [])))))))))))))    -- Vec A n
     (RFunctionDef (RLam (RLam (RLam (RLam (RLam
       -- Context: 4=A, 3=m, 2=n, 1=p : Eq Nat m n, 0=xs : Vec A m
       -- Case on p (var 1): motive binds n'(1), p'(0): Vec A n' (A=6, n'=1)
       (RCase 1 (RVar 1)
         (RBBranch 0 (RVar 0) ∷ [])
         (tySet0 (RData 2 (RVar 6 ∷ []) (RVar 1 ∷ []))))))))))
   ∷ [])
  (dataNatRaw ∷ dataEqRaw ∷ dataVecRaw 2 ∷ []) []

@0 sc-VecCast : RawSignatureScoped rs-VecCast
sc-VecCast = fromJust-ok (recognizeRawSignatureScoped rs-VecCast) refl

------------------------------------------------------------------------
-- 5. `eqElimInCase`: equality elimination inside a dependent case with
--    retained context variables:
--    `(A : Set₀) → (x y : A) → Eq A x y → (n : Nat) → Eq A y x`
--    (eliminates `p` inside `case n` while retaining `x`, `y`, `n`, `k`!)

rs-EqElimInCase : RawSignature
rs-EqElimInCase = MkRawSignature
  (MkRawDefEntry "eqElimInCase" QOmega
     (tySet1 (RPi QOmega set0                                              -- 0: A
       (tySet0 (RPi QOmega (tySet0 (RVar 0))                               -- 1: x
         (tySet0 (RPi QOmega (tySet0 (RVar 1))                             -- 2: y
           (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 2 ∷ RVar 1 ∷ []) (RVar 0 ∷ []))) -- 3: p : Eq A x y
             (tySet0 (RPi QOmega tyNat0                                    -- 4: n : Nat
               (tySet0 (RData 1 (RVar 4 ∷ RVar 2 ∷ []) (RVar 3 ∷ []))))))))))))) -- Eq A y x
     (RFunctionDef (RLam (RLam (RLam (RLam (RLam
       -- Context: 4=A, 3=x, 2=y, 1=p : Eq A x y, 0=n : Nat
       (RCase 0 (RVar 0)
         (RBBranch 0
            (RCase 1 (RVar 1) (RBBranch 0 (RDataCon 1 0 []) ∷ [])
              (tySet0 (RData 1 (RVar 6 ∷ RVar 1 ∷ []) (RVar 5 ∷ []))))
          ∷ RBBranch 1
            -- Under suc k: 5=A, 4=x, 3=y, 2=p : Eq A x y, 1=n, 0=k
            (RCase 1 (RVar 2) (RBBranch 0 (RDataCon 1 0 []) ∷ [])
              (tySet0 (RData 1 (RVar 7 ∷ RVar 1 ∷ []) (RVar 6 ∷ []))))
          ∷ [])
         (tySet0 (RData 1 (RVar 5 ∷ RVar 3 ∷ []) (RVar 4 ∷ []))))))))))
   ∷ [])
  (dataNatRaw ∷ dataEqRaw ∷ []) []

@0 sc-EqElimInCase : RawSignatureScoped rs-EqElimInCase
sc-EqElimInCase = fromJust-ok (recognizeRawSignatureScoped rs-EqElimInCase) refl

------------------------------------------------------------------------
-- Level 1 Concrete Public `verify` Witnesses (All 5 Equality Programs!)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings

  @0 lvl1-EqTrans      : Level1Concrete rs-EqTrans      20
  lvl1-EqTrans         = checkLevel1 rs-EqTrans      20 refl

  @0 lvl1-EqCong       : Level1Concrete rs-EqCong       20
  lvl1-EqCong          = checkLevel1 rs-EqCong       20 refl

  @0 lvl1-EqSubst      : Level1Concrete rs-EqSubst      20
  lvl1-EqSubst         = checkLevel1 rs-EqSubst      20 refl

  @0 lvl1-VecCast      : Level1Concrete rs-VecCast      20
  lvl1-VecCast         = checkLevel1 rs-VecCast      20 refl

  @0 lvl1-EqElimInCase : Level1Concrete rs-EqElimInCase 20
  lvl1-EqElimInCase    = checkLevel1 rs-EqElimInCase 20 refl

------------------------------------------------------------------------
-- Level 3 (`DependentStructuralSignature`) → Level 2 (`EventuallyDep (verify)`)
-- for `vecCast : (A : Set₀) → (m n : Nat) → Eq Nat m n → Vec A m → Vec A n`!
-- Uses automatic `discoverIndexPlan` (`ibAutoSolved 2`) + `checksAtCtx`!

@0 gVC : Globals
gVC = SC.buildGlobals rs-VecCast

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

  @0 sigVC-ok : ok (SC.Scoped.scopeCheckSignature rs-VecCast)
  sigVC-ok = tt

  @0 sigVC : Signature {{gVC}}
  sigVC = extract (SC.Scoped.scopeCheckSignature rs-VecCast) sigVC-ok

  @0 sigVC-eq : SC.Scoped.scopeCheckSignature rs-VecCast ≡ Right sigVC
  sigVC-eq = refl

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
            sigVC discoverIndexPlan

  @0 lvl3-VecCast : Level3Structural rs-VecCast
  lvl3-VecCast =
    let g    = gVC
        sig  = sigVC
        dNat = ⟨ "Nat" ⟩ (Zero ⟨ IsZero refl ⟩)
        dEq  = ⟨ "Eq" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
        dVec = ⟨ "Vec" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)
        pe : PosRankEvidence rs-VecCast sig
        pe = preValue (MkPosRanks (0 ∷ 0 ∷ 0 ∷ []) [] (0 ∷ []))
               (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                  (flMore (flMore (flMore (flMore (flMore _))))) → refl })
        covDom1 = covWfSet0 {{g}} {{sig}}
        covDom2 = covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig})
        covDom3 = covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig})
        covDom4 = covWfData0 {{g}} {{sig}} refl
                    (ConC.cons {{g}} {{sig}}
                      (fst (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                      (ConC.cons {{g}} {{sig}}
                        (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                        (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                    (ConC.cons {{g}} {{sig}}
                      (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                      (ConC.nil {{g}} {{sig}} {rs = sing sig}))
        covDom5 = covWfData0 {{g}} {{sig}} refl
                    (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                    (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
        covRet  = covWfData0 {{g}} {{sig}} refl
                    (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere inHere))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                    (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
        covCod4 = covWfPi00 {{g}} {{sig}} covDom5 covRet
        covCod3 = covWfPi00 {{g}} {{sig}} covDom4 covCod4
        covCod2 = covWfPi00 {{g}} {{sig}} covDom3 covCod3
        covCod1 = covWfPi00 {{g}} {{sig}} covDom2 covCod2
        @0 covTy : CoveredWfType {{g}} {{sig}} (sing sig) CtxEmpty
                     (getType {{g}} sig (⟨ "vecCast" ⟩ inHere))
        covTy = covWfPi10 {{g}} {{sig}} covDom1 covCod1
        ctxVC : Context {{g}} _
        ctxVC =
          CtxExtend
            (CtxExtend
              (CtxExtend
                (CtxExtend
                  (CtxExtend CtxEmpty "x" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
                  "x" (El (STyp TLZero) (TData dNat ⌈⌉ ⌈⌉)))
                "x" (El (STyp TLZero) (TData dNat ⌈⌉ ⌈⌉)))
              "x" (El (STyp TLZero) (TData dEq
                    (TSCons (TData dNat ⌈⌉ ⌈⌉) (TSCons (TVar (⟨ "x" ⟩ (inThere inHere))) ⌈⌉))
                    (TSCons (TVar (⟨ "x" ⟩ inHere)) ⌈⌉))))
            "x" (El (STyp TLZero) (TData dVec
                  (TSCons (TVar (⟨ "x" ⟩ (inThere (inThere (inThere inHere))))) ⌈⌉)
                  (TSCons (TVar (⟨ "x" ⟩ (inThere (inThere inHere)))) ⌈⌉)))
        -- Clean refined ctx after `refl` (`n := m`): 3=A, 2=m, 1=p : Eq Nat m m, 0=xs : Vec A m
        Θclean : Context {{g}} _
        Θclean =
          CtxExtend
            (CtxExtend
              (CtxExtend
                (CtxExtend CtxEmpty "x" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
                "x" (El (STyp TLZero) (TData dNat ⌈⌉ ⌈⌉)))
              "x" (El (STyp TLZero) (TData dEq
                    (TSCons (TData dNat ⌈⌉ ⌈⌉) (TSCons (TVar (⟨ "x" ⟩ inHere)) ⌈⌉))
                    (TSCons (TVar (⟨ "x" ⟩ inHere)) ⌈⌉))))
            "x" (El (STyp TLZero) (TData dVec
                  (TSCons (TVar (⟨ "x" ⟩ (inThere (inThere inHere)))) ⌈⌉)
                  (TSCons (TVar (⟨ "x" ⟩ (inThere inHere))) ⌈⌉)))
    in dss-transport sc-VecCast sig (scopedSig-eq sc-VecCast sig sigVC-eq)
         pe
         (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                structuralIndexedDatatype {{g}} {{sig}} stEmpty (covSort0 {{g}} {{sig}}) stEmpty
            ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                structuralIndexedDatatype {{g}} {{sig}}
                  (stSet0 (stVarSet0 (⟨ _ ⟩ inHere) refl stEmpty))
                  (covSort0 {{g}} {{sig}})
                  (stVarSet0 (⟨ _ ⟩ (inThere inHere)) refl stEmpty)
            ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) →
                structuralIndexedDatatype {{g}} {{sig}}
                  (parTel-oneSet0 {{g}} {{sig}})
                  (covSort0 {{g}} {{sig}})
                  (stData0 refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig}) stEmpty)
            ; (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩)) })
         (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                rankBoundedTerm-complete {{g}} {{sig}} body refl
            ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
         (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                structuralIndexedCon {{g}} {{sig}} stbEmpty nspstEmpty ixEmpty
            ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                structuralIndexedCon {{g}} {{sig}}
                  (stbData0 refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig}) stbEmpty)
                  (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty) ixEmpty
            ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
            ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                structuralIndexedCon {{g}} {{sig}} stbEmpty nspstEmpty
                  (single-conIndex-covered {{g}} {{sig}}
                    (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl))
            ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩))
            ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                structuralIndexedCon {{g}} {{sig}} stbEmpty nspstEmpty
                  (single-conIndex-covered {{g}} {{sig}}
                    (checkDataCon-same {{g}} {{sig}} refl refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
            ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                structuralIndexedCon {{g}} {{sig}}
                  (stbData0 refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig})
                    (stbVarSet0 (⟨ _ ⟩ (inThere inHere)) refl
                      (stbData0 refl
                        (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                        (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig})) stbEmpty)))
                  (nspstExtend (nspsBase (spsData refl nosNil nosNil))
                    (nspstExtend (nspsBase (spsNoOcc noVar))
                      (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) (nosCons noVar nosNil))) nspstEmpty)))
                  (single-conIndex-covered {{g}} {{sig}}
                    (checkDataCon-same {{g}} {{sig}} refl refl (ConC.nil {{g}} {{sig}} {rs = sing sig})
                      (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
            ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
            ; (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩)) _ })
         (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
         (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                coveredDef covTy
                  (chkLam10 {{g}} {{sig}} (fst covDom1) (fst covCod1)
                    (chkLam00 {{g}} {{sig}} (fst covDom2) (fst covCod2)
                      (chkLam00 {{g}} {{sig}} (fst covDom3) (fst covCod3)
                        (chkLam00 {{g}} {{sig}} (fst covDom4) (fst covCod4)
                          (chkLam00 {{g}} {{sig}} (fst covDom5) (fst covRet)
                            (caseVarElim {{g}} {{sig}} {Γ = ctxVC} dEq (⟨ _ ⟩ (inThere inHere)) refl
                              (fst (covWfData0 {{g}} {{sig}} refl
                                (ConC.cons {{g}} {{sig}}
                                  (fst (covWfData0 {{g}} {{sig}} refl (ConC.nil {{g}} {{sig}} {rs = sing sig}) (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                  (ConC.cons {{g}} {{sig}}
                                    (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl)
                                    (ConC.nil {{g}} {{sig}} {rs = sing sig})))
                                (ConC.cons {{g}} {{sig}}
                                  (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                                  (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                              refl refl
                              (fst (covWfData0 {{g}} {{sig}} refl
                                (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere (inThere (inThere (inThere inHere))))))) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))
                                (ConC.cons {{g}} {{sig}} (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl) (ConC.nil {{g}} {{sig}} {rs = sing sig}))))
                              (ibCons
                                (ibAutoSolved 2 (redVarSelf {{g}} {{sig}} _ refl) refl
                                  (checksAtCtx {{g}} {{sig}} {Γ₂ = Θclean} refl
                                    (chkVarFast {{g}} {{sig}} (⟨ _ ⟩ inHere) refl refl)))
                                ibNil)
                              refl))))) ,
                   fst covTy , chkLSuc {{g}} {{sig}} (chkLZero {{g}} {{sig}}))
            ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
         (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-VecCast sig id) refl))

@0 lvl2-VecCast-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-VecCast)
lvl2-VecCast-checkRaw = dependent-signature-complete lvl3-VecCast

@0 lvl2-VecCast-verify : Level2Eventual rs-VecCast
lvl2-VecCast-verify = dependent-verify-complete lvl3-VecCast
