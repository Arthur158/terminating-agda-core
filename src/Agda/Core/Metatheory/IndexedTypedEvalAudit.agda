{-# OPTIONS --erasure #-}

-- | Part XIV (Stretch Goal) of C06: Intrinsically Typed Expression Language & Evaluator.
--
-- Verifies an intrinsically typed expression language and tagless evaluator
-- through the actual production `verify` checker (Level 1 + `RawSignatureScoped`):
--
--   data Nat  : Set₀ where zero : Nat ; suc : Nat → Nat
--   data Bool : Set₀ where true : Bool ; false : Bool
--   data Ty   : Set₀ where tyNat : Ty ; tyBool : Ty
--   data Expr : Ty → Set₀ where
--     natLit  : Nat → Expr tyNat
--     boolLit : Bool → Expr tyBool
--     plus    : Expr tyNat → Expr tyNat → Expr tyNat
--     ifThen  : (t : Ty) → Expr tyBool → Expr t → Expr t → Expr t
--
--   add    : Nat → Nat → Nat
--   El     : Ty → Set₀
--   ifBool : (A : Set₀) → Bool → A → A → A
--   eval   : (t : Ty) → Expr t → El t
--
-- Exercises type-level computation (`El tyNat ≡ Nat`, `El tyBool ≡ Bool`),
-- indexed constructors (`natLit`, `boolLit`, `plus`, `ifThen`), dependent
-- elimination with computed return type `El t`, and structural recursion on
-- `Expr t` with nested recursive calls!
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked
open import Agda.Core.Metatheory.SignatureEventual using (fuelOfNat)
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped; recognizeRawSignatureScoped)
open import Agda.Core.Metatheory.ParameterizedProgramAudit using (dataNatRaw; tySet0; tySet1; set0; fromJust-ok)
open import Agda.Core.Metatheory.IndexedRawBuilders using (tyNat0)
open import Agda.Core.Metatheory.IndexedVectorPrograms using (defAddRaw)
open import Agda.Core.Metatheory.IndexedProofFactorization using (Level1Concrete)

module Agda.Core.Metatheory.IndexedTypedEvalAudit where

private
  @0 checkLevel1 : (rs : RawSignature) (k : Nat) →
                   either (λ _ → False) (λ _ → True) (verify rs (fuelOfNat k)) ≡ True →
                   Level1Concrete rs k
  checkLevel1 rs k eq with verify rs (fuelOfNat k) | eq
  ... | Right _ | refl = tt
  ... | Left _  | ()

-- Datatypes:
--   0 = Nat   (zero=0, suc=1)
--   1 = Bool  (true=0, false=1)
--   2 = Ty    (tyNat=0, tyBool=1)
--   3 = Expr  : Ty → Set₀ (natLit=0, boolLit=1, plus=2, ifThen=3)

dataBoolRaw : RawDataEntry
dataBoolRaw = MkRawDataEntry "Bool" (RSTyp RLZero) [] []
  (MkRawConEntry "true"  [] [] ∷
   MkRawConEntry "false" [] [] ∷ [])

dataTyRaw : RawDataEntry
dataTyRaw = MkRawDataEntry "Ty" (RSTyp RLZero) [] []
  (MkRawConEntry "tyNat"  [] [] ∷
   MkRawConEntry "tyBool" [] [] ∷ [])

tyBool0 : RawType
tyBool0 = tySet0 (RData 1 [] [])

tyTy0 : RawType
tyTy0 = tySet0 (RData 2 [] [])

rTyNat : RawTerm
rTyNat = RDataCon 2 0 []

rTyBool : RawTerm
rTyBool = RDataCon 2 1 []

dataExprRaw : RawDataEntry
dataExprRaw = MkRawDataEntry "Expr" (RSTyp RLZero) [] ((QOmega , tyTy0) ∷ [])
  (MkRawConEntry "natLit"  ((QOmega , tyNat0) ∷ []) (rTyNat ∷ []) ∷
   MkRawConEntry "boolLit" ((QOmega , tyBool0) ∷ []) (rTyBool ∷ []) ∷
   MkRawConEntry "plus"
     ((QOmega , tySet0 (RData 3 [] (rTyNat ∷ []))) ∷
      (QOmega , tySet0 (RData 3 [] (rTyNat ∷ []))) ∷ [])
     (rTyNat ∷ []) ∷
   MkRawConEntry "ifThen"
     ((QOmega , tyTy0) ∷                                      -- 0: t
      (QOmega , tySet0 (RData 3 [] (rTyBool ∷ []))) ∷         -- 1: c : Expr tyBool
      (QOmega , tySet0 (RData 3 [] (RVar 1 ∷ []))) ∷          -- 2: a : Expr t
      (QOmega , tySet0 (RData 3 [] (RVar 2 ∷ []))) ∷ [])      -- 3: b : Expr t
     (RVar 3 ∷ []) ∷ [])

-- Definitions:
--   0 = add    : Nat → Nat → Nat
--   1 = El     : Ty → Set₀
--   2 = ifBool : (A : Set₀) → Bool → A → A → A
--   3 = eval   : (t : Ty) → Expr t → El t

defElRaw : RawDefEntry
defElRaw = MkRawDefEntry "El" QOmega
  (tySet1 (RPi QOmega tyTy0 set0))
  (RFunctionDef (RLam
    (RCase 2 (RVar 0)
      (RBBranch 0 (RData 0 [] []) ∷
       RBBranch 1 (RData 1 [] []) ∷ [])
      set0)))

defIfBoolRaw : RawDefEntry
defIfBoolRaw = MkRawDefEntry "ifBool" QOmega
  (tySet1 (RPi QOmega set0                                    -- 0: A
    (tySet0 (RPi QOmega tyBool0                               -- 1: b
      (tySet0 (RPi QOmega (tySet0 (RVar 1))                   -- 2: t
        (tySet0 (RPi QOmega (tySet0 (RVar 2))                 -- 3: f
          (tySet0 (RVar 3))))))))))
  (RFunctionDef (RLam (RLam (RLam (RLam
    -- Context: 3=A, 2=b, 1=t, 0=f; motive binds b'(0): A (index 4)
    (RCase 1 (RVar 2)
      (RBBranch 0 (RVar 1) ∷
       RBBranch 1 (RVar 0) ∷ [])
      (tySet0 (RVar 4))))))))

defEvalRaw : RawDefEntry
defEvalRaw = MkRawDefEntry "eval" QOmega
  (tySet0 (RPi QOmega tyTy0                                   -- 0: t
    (tySet0 (RPi QOmega (tySet0 (RData 3 [] (RVar 0 ∷ [])))   -- 1: e : Expr t
      (tySet0 (RApp (RDef 1) (RVar 1)))))))                   -- El t
  (RFunctionDef (RLam (RLam
    -- Context: 1=t, 0=e : Expr t
    -- Motive binds t'(1), e'(0): El t' (RApp (RDef 1) (RVar 1))
    (RCase 3 (RVar 0)
      (RBBranch 0 (RVar 0)                                    -- natLit n: 2=t, 1=e, 0=n → n
       ∷ RBBranch 1 (RVar 0)                                  -- boolLit b: 2=t, 1=e, 0=b → b
       ∷ RBBranch 2                                           -- plus e1 e2: 3=t, 2=e, 1=e1, 0=e2
           (RApp (RApp (RDef 0) (RApp (RApp (RDef 3) rTyNat) (RVar 1)))
                 (RApp (RApp (RDef 3) rTyNat) (RVar 0)))
       ∷ RBBranch 3                                           -- ifThen t' c a b: 5=t, 4=e, 3=t', 2=c, 1=a, 0=b
           (RApp (RApp (RApp (RApp (RDef 2) (RApp (RDef 1) (RVar 3)))
                             (RApp (RApp (RDef 3) rTyBool) (RVar 2)))
                       (RApp (RApp (RDef 3) (RVar 3)) (RVar 1)))
                 (RApp (RApp (RDef 3) (RVar 3)) (RVar 0)))
       ∷ [])
      (tySet0 (RApp (RDef 1) (RVar 1)))))))

rs-TypedEval : RawSignature
rs-TypedEval = MkRawSignature
  (defAddRaw ∷ defElRaw ∷ defIfBoolRaw ∷ defEvalRaw ∷ [])
  (dataNatRaw ∷ dataBoolRaw ∷ dataTyRaw ∷ dataExprRaw ∷ [])
  []

@0 sc-TypedEval : RawSignatureScoped rs-TypedEval
sc-TypedEval = fromJust-ok (recognizeRawSignatureScoped rs-TypedEval) refl

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings

  @0 lvl1-TypedEval : Level1Concrete rs-TypedEval 30
  lvl1-TypedEval = checkLevel1 rs-TypedEval 30 refl
