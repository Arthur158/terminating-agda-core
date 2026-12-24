{-# OPTIONS --erasure #-}

-- | Part IX & X of C06: All 10 Priority Indexed Vector & Finite-Index Programs.
--
-- Defines the actual `RawSignature` declarations and establishes **Level 1**
-- (concrete public `verify` acceptance) + `RawSignatureScoped` + `SourceRecDefs`
-- recognition for all 10 priority indexed programs:
--
--   1. `vtail`     : `(A : Set₀) → (n : Nat) → Vec A (suc n) → Vec A n` (with `RBAbsurd 0`)
--   2. `vecToList` : `(A : Set₀) → (n : Nat) → Vec A n → List A`
--   3. `vmap`      : `(A B : Set₀) → (A → B) → (n : Nat) → Vec A n → Vec B n`
--   4. `replicate` : `(A : Set₀) → (n : Nat) → A → Vec A n`
--   5. `vappend`   : `(A : Set₀) → (n m : Nat) → Vec A n → Vec A m → Vec A (add n m)`
--   6. `weakenFin` : `(n : Nat) → Fin n → Fin (suc n)`
--   7. `finCase`   : dependent eliminator for `Fin`
--   8. `vzip`      : `(A B : Set₀) → (n : Nat) → Vec A n → Vec B n → Vec (Pair A B) n` (nested indexed `RCase` + `RBAbsurd`)
--   9. `update`    : `(A : Set₀) → (n : Nat) → Vec A n → Fin n → A → Vec A n` (nested indexed `RCase` + 2 `RBAbsurd`)
--  10. `vlookup`   : **FLAGSHIP** `(A : Set₀) → (n : Nat) → Vec A n → Fin n → A` (nested indexed `RCase` + 2 `RBAbsurd`)
--
-- Companion Level 3 (`DependentStructuralSignature` / `DependentRecursiveSignature`)
-- → Level 2 (`EventuallyDep (verify rs)`) audits are built in separate modules
-- using `IndexPlanDiscovery` and `IndexedBranchRefinement`.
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
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.ParameterizedProgramAudit using (dataNatRaw; dataListRaw; dataPairRaw; tySet0; tySet1; set0; fromJust-ok)
open import Agda.Core.Metatheory.IndexedRawBuilders using (dataFinRaw; dataVecRaw; tyNat0)
open import Agda.Core.Metatheory.IndexedProofFactorization using (Level1Concrete)

module Agda.Core.Metatheory.IndexedVectorPrograms where

private
  @0 checkLevel1 : (rs : RawSignature) (k : Nat) →
                   either (λ _ → False) (λ _ → True) (verify rs (fuelOfNat k)) ≡ True →
                   Level1Concrete rs k
  checkLevel1 rs k eq with verify rs (fuelOfNat k) | eq
  ... | Right _ | refl = tt
  ... | Left _  | ()

------------------------------------------------------------------------
-- 1. `vtail : (A : Set₀) → (n : Nat) → Vec A (suc n) → Vec A n`

rs-VTail : RawSignature
rs-VTail = MkRawSignature
  (MkRawDefEntry "vtail" QOmega
     (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega tyNat0
         (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 1 ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ [])))
           (tySet0 (RData 1 (RVar 2 ∷ []) (RVar 1 ∷ [])))))))))
     (RFunctionDef (RLam (RLam (RLam
       (RCase 1 (RVar 0)
         (RBAbsurd 0
          ∷ RBBranch 1 (RVar 0)
          ∷ [])
         (tySet0 (RData 1 (RVar 4 ∷ []) (RVar 3 ∷ []))))))))
   ∷ [])
  (dataNatRaw ∷ dataVecRaw 1 ∷ []) []

@0 sc-VTail : RawSignatureScoped rs-VTail
sc-VTail = fromJust-ok (recognizeRawSignatureScoped rs-VTail) refl

------------------------------------------------------------------------
-- 2. `vecToList : (A : Set₀) → (n : Nat) → Vec A n → List A`

rs-VecToList : RawSignature
rs-VecToList = MkRawSignature
  (MkRawDefEntry "vecToList" QOmega
     (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega tyNat0
         (tySet0 (RPi QOmega (tySet0 (RData 2 (RVar 1 ∷ []) (RVar 0 ∷ [])))
           (tySet0 (RData 1 (RVar 2 ∷ []) []))))))))
     (RFunctionDef (RLam (RLam (RLam
       (RCase 2 (RVar 0)
         (RBBranch 0 (RDataCon 1 0 [])
          ∷ RBBranch 1
              (RDataCon 1 1
                (RVar 1
                 ∷ RApp (RApp (RApp (RDef 0) (RVar 5)) (RVar 2)) (RVar 0)
                 ∷ []))
          ∷ [])
         (tySet0 (RData 1 (RVar 4 ∷ []) [])))))))
   ∷ [])
  (dataNatRaw ∷ dataListRaw 1 ∷ dataVecRaw 2 ∷ []) []

@0 sc-VecToList : RawSignatureScoped rs-VecToList
sc-VecToList = fromJust-ok (recognizeRawSignatureScoped rs-VecToList) refl

------------------------------------------------------------------------
-- 3. `vmap : (A B : Set₀) → (A → B) → (n : Nat) → Vec A n → Vec B n`

rs-VMap : RawSignature
rs-VMap = MkRawSignature
  (MkRawDefEntry "vmap" QOmega
     (tySet1 (RPi QOmega set0
       (tySet1 (RPi QOmega set0
         (tySet0 (RPi QOmega (tySet0 (RPi QOmega (tySet0 (RVar 1)) (tySet0 (RVar 1))))
           (tySet0 (RPi QOmega tyNat0
             (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 3 ∷ []) (RVar 0 ∷ [])))
               (tySet0 (RData 1 (RVar 3 ∷ []) (RVar 1 ∷ [])))))))))))))
     (RFunctionDef (RLam (RLam (RLam (RLam (RLam
       (RCase 1 (RVar 0)
         (RBBranch 0 (RDataCon 1 0 [])
          ∷ RBBranch 1
              (RDataCon 1 1
                (RVar 2
                 ∷ RApp (RVar 5) (RVar 1)
                 ∷ RApp (RApp (RApp (RApp (RApp (RDef 0) (RVar 7)) (RVar 6)) (RVar 5)) (RVar 2)) (RVar 0)
                 ∷ []))
          ∷ [])
         (tySet0 (RData 1 (RVar 5 ∷ []) (RVar 1 ∷ []))))))))))
   ∷ [])
  (dataNatRaw ∷ dataVecRaw 1 ∷ []) []

@0 sc-VMap : RawSignatureScoped rs-VMap
sc-VMap = fromJust-ok (recognizeRawSignatureScoped rs-VMap) refl

------------------------------------------------------------------------
-- 4. `replicate : (A : Set₀) → (n : Nat) → A → Vec A n`

rs-Replicate : RawSignature
rs-Replicate = MkRawSignature
  (MkRawDefEntry "replicate" QOmega
     (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega tyNat0
         (tySet0 (RPi QOmega (tySet0 (RVar 1))
           (tySet0 (RData 1 (RVar 2 ∷ []) (RVar 1 ∷ [])))))))))
     (RFunctionDef (RLam (RLam (RLam
       (RCase 0 (RVar 1)
         (RBBranch 0 (RDataCon 1 0 [])
          ∷ RBBranch 1
              (RDataCon 1 1
                (RVar 0
                 ∷ RVar 1
                 ∷ RApp (RApp (RApp (RDef 0) (RVar 3)) (RVar 0)) (RVar 1)
                 ∷ []))
          ∷ [])
         (tySet0 (RData 1 (RVar 3 ∷ []) (RVar 0 ∷ []))))))))
   ∷ [])
  (dataNatRaw ∷ dataVecRaw 1 ∷ []) []

@0 sc-Replicate : RawSignatureScoped rs-Replicate
sc-Replicate = fromJust-ok (recognizeRawSignatureScoped rs-Replicate) refl

------------------------------------------------------------------------
-- 5. `vappend : (A : Set₀) → (n m : Nat) → Vec A n → Vec A m → Vec A (add n m)`

defAddRaw : RawDefEntry
defAddRaw = MkRawDefEntry "add" QOmega
  (tySet0 (RPi QOmega tyNat0 (tySet0 (RPi QOmega tyNat0 tyNat0))))
  (RFunctionDef (RLam (RLam
    (RCase 0 (RVar 1)
      (RBBranch 0 (RVar 0)
       ∷ RBBranch 1 (RDataCon 0 1 (RApp (RApp (RDef 0) (RVar 0)) (RVar 1) ∷ []))
       ∷ [])
      tyNat0))))

rs-VAppend : RawSignature
rs-VAppend = MkRawSignature
  (defAddRaw
   ∷ MkRawDefEntry "vappend" QOmega
       (tySet1 (RPi QOmega set0
         (tySet0 (RPi QOmega tyNat0
           (tySet0 (RPi QOmega tyNat0
             (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 2 ∷ []) (RVar 1 ∷ [])))
               (tySet0 (RPi QOmega (tySet0 (RData 1 (RVar 3 ∷ []) (RVar 1 ∷ [])))
                 (tySet0 (RData 1 (RVar 4 ∷ []) (RApp (RApp (RDef 0) (RVar 3)) (RVar 2) ∷ [])))))))))))))
       (RFunctionDef (RLam (RLam (RLam (RLam (RLam
         (RCase 1 (RVar 1)
           (RBBranch 0 (RVar 0)
            ∷ RBBranch 1
                (RDataCon 1 1
                  (RApp (RApp (RDef 0) (RVar 2)) (RVar 5)
                   ∷ RVar 1
                   ∷ RApp (RApp (RApp (RApp (RApp (RDef 1) (RVar 7)) (RVar 2)) (RVar 5)) (RVar 0)) (RVar 3)
                   ∷ []))
            ∷ [])
           (tySet0 (RData 1 (RVar 6 ∷ []) (RApp (RApp (RDef 0) (RVar 1)) (RVar 4) ∷ []))))))))))
   ∷ [])
  (dataNatRaw ∷ dataVecRaw 1 ∷ []) []

@0 sc-VAppend : RawSignatureScoped rs-VAppend
sc-VAppend = fromJust-ok (recognizeRawSignatureScoped rs-VAppend) refl

------------------------------------------------------------------------
-- 6. `weakenFin : (n : Nat) → Fin n → Fin (suc n)`

rs-WeakenFin : RawSignature
rs-WeakenFin = MkRawSignature
  (MkRawDefEntry "weakenFin" QOmega
     (tySet0 (RPi QOmega tyNat0
       (tySet0 (RPi QOmega (tySet0 (RData 1 [] (RVar 0 ∷ [])))
         (tySet0 (RData 1 [] (RDataCon 0 1 (RVar 1 ∷ []) ∷ [])))))))
     (RFunctionDef (RLam (RLam
       (RCase 1 (RVar 0)
         (RBBranch 0 (RDataCon 1 0 (RDataCon 0 1 (RVar 0 ∷ []) ∷ []))
          ∷ RBBranch 1
              (RDataCon 1 1
                (RDataCon 0 1 (RVar 1 ∷ [])
                 ∷ RApp (RApp (RDef 0) (RVar 1)) (RVar 0)
                 ∷ []))
          ∷ [])
         (tySet0 (RData 1 [] (RDataCon 0 1 (RVar 1 ∷ []) ∷ [])))))))
   ∷ [])
  (dataNatRaw ∷ dataFinRaw 1 ∷ []) []

@0 sc-WeakenFin : RawSignatureScoped rs-WeakenFin
sc-WeakenFin = fromJust-ok (recognizeRawSignatureScoped rs-WeakenFin) refl

------------------------------------------------------------------------
-- 7. `finCase`: Dependent Finite-Index Eliminator

rs-FinCase : RawSignature
rs-FinCase = MkRawSignature
  (MkRawDefEntry "finCase" QOmega
     (tySet1 (RPi QOmega
       (tySet1 (RPi QOmega tyNat0
         (tySet1 (RPi QOmega (tySet0 (RData 1 [] (RVar 0 ∷ []))) set0))))
       (tySet0 (RPi QOmega
         (tySet0 (RPi QOmega tyNat0
           (tySet0 (RApp (RApp (RVar 1) (RDataCon 0 1 (RVar 0 ∷ [])))
                         (RDataCon 1 0 (RVar 0 ∷ []))))))
         (tySet0 (RPi QOmega
           (tySet0 (RPi QOmega tyNat0
             (tySet0 (RPi QOmega (tySet0 (RData 1 [] (RVar 0 ∷ [])))
               (tySet0 (RApp (RApp (RVar 3) (RDataCon 0 1 (RVar 1 ∷ [])))
                             (RDataCon 1 1 (RVar 1 ∷ RVar 0 ∷ []))))))))
           (tySet0 (RPi QOmega tyNat0
             (tySet0 (RPi QOmega (tySet0 (RData 1 [] (RVar 0 ∷ [])))
               (tySet0 (RApp (RApp (RVar 4) (RVar 1)) (RVar 0)))))))))))))
     (RFunctionDef (RLam (RLam (RLam (RLam (RLam
       (RCase 1 (RVar 0)
         (RBBranch 0 (RApp (RVar 4) (RVar 0))
          ∷ RBBranch 1 (RApp (RApp (RVar 4) (RVar 1)) (RVar 0))
          ∷ [])
         (tySet0 (RApp (RApp (RVar 6) (RVar 1)) (RVar 0))))))))))
   ∷ [])
  (dataNatRaw ∷ dataFinRaw 1 ∷ []) []

@0 sc-FinCase : RawSignatureScoped rs-FinCase
sc-FinCase = fromJust-ok (recognizeRawSignatureScoped rs-FinCase) refl

------------------------------------------------------------------------
-- 8. `vzip : (A B : Set₀) → (n : Nat) → Vec A n → Vec B n → Vec (Pair A B) n`

rs-VZip : RawSignature
rs-VZip = MkRawSignature
  (MkRawDefEntry "vzip" QOmega
     (tySet1 (RPi QOmega set0
       (tySet1 (RPi QOmega set0
         (tySet0 (RPi QOmega tyNat0
           (tySet0 (RPi QOmega (tySet0 (RData 2 (RVar 2 ∷ []) (RVar 0 ∷ [])))
             (tySet0 (RPi QOmega (tySet0 (RData 2 (RVar 2 ∷ []) (RVar 1 ∷ [])))
               (tySet0 (RData 2 (RData 1 (RVar 4 ∷ RVar 3 ∷ []) [] ∷ []) (RVar 2 ∷ [])))))))))))))
     (RFunctionDef (RLam (RLam (RLam (RLam
       (RCase 2 (RVar 0)
         (RBBranch 0
            (RLam (RCase 2 (RVar 0)
              (RBBranch 0 (RDataCon 2 0 [])
               ∷ RBAbsurd 1
               ∷ [])
              (tySet0 (RData 2 (RData 1 (RVar 6 ∷ RVar 5 ∷ []) [] ∷ []) (RVar 1 ∷ [])))))
          ∷ RBBranch 1
            (RLam (RCase 2 (RVar 0)
              (RBAbsurd 0
               ∷ RBBranch 1
                   (RDataCon 2 1
                     (RVar 2
                      ∷ RDataCon 1 0 (RVar 5 ∷ RVar 1 ∷ [])
                      ∷ RApp (RApp (RApp (RApp (RApp (RDef 0) (RVar 10)) (RVar 9)) (RVar 2)) (RVar 4)) (RVar 0)
                      ∷ []))
               ∷ [])
              (tySet0 (RData 2 (RData 1 (RVar 9 ∷ RVar 8 ∷ []) [] ∷ []) (RVar 1 ∷ [])))))
          ∷ [])
         (tySet0 (RPi QOmega (tySet0 (RData 2 (RVar 4 ∷ []) (RVar 1 ∷ [])))
           (tySet0 (RData 2 (RData 1 (RVar 6 ∷ RVar 5 ∷ []) [] ∷ []) (RVar 2 ∷ [])))))))))))
   ∷ [])
  (dataNatRaw ∷ dataPairRaw ∷ dataVecRaw 2 ∷ []) []

@0 sc-VZip : RawSignatureScoped rs-VZip
sc-VZip = fromJust-ok (recognizeRawSignatureScoped rs-VZip) refl

------------------------------------------------------------------------
-- 9. `update : (A : Set₀) → (n : Nat) → Vec A n → Fin n → A → Vec A n`

rs-Update : RawSignature
rs-Update = MkRawSignature
  (MkRawDefEntry "update" QOmega
     (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega tyNat0
         (tySet0 (RPi QOmega (tySet0 (RData 2 (RVar 1 ∷ []) (RVar 0 ∷ [])))
           (tySet0 (RPi QOmega (tySet0 (RData 1 [] (RVar 1 ∷ [])))
             (tySet0 (RPi QOmega (tySet0 (RVar 3))
               (tySet0 (RData 2 (RVar 4 ∷ []) (RVar 3 ∷ [])))))))))))))
     (RFunctionDef (RLam (RLam (RLam (RLam (RLam
       (RCase 2 (RVar 2)
         (RBBranch 0
            (RCase 1 (RVar 1) (RBAbsurd 0 ∷ RBAbsurd 1 ∷ [])
              (tySet0 (RData 2 (RVar 6 ∷ []) (RVar 1 ∷ []))))
          ∷ RBBranch 1
            (RCase 1 (RVar 4)
              (RBBranch 0
                 (RDataCon 2 1 (RVar 0 ∷ RVar 4 ∷ RVar 1 ∷ []))
               ∷ RBBranch 1
                 (RDataCon 2 1
                   (RVar 1
                    ∷ RVar 3
                    ∷ RApp (RApp (RApp (RApp (RApp (RDef 0) (RVar 9)) (RVar 1)) (RVar 2)) (RVar 0)) (RVar 5)
                    ∷ []))
               ∷ [])
              (tySet0 (RData 2 (RVar 9 ∷ []) (RVar 1 ∷ []))))
          ∷ [])
         (tySet0 (RData 2 (RVar 6 ∷ []) (RVar 1 ∷ []))))))))))
   ∷ [])
  (dataNatRaw ∷ dataFinRaw 1 ∷ dataVecRaw 2 ∷ []) []

@0 sc-Update : RawSignatureScoped rs-Update
sc-Update = fromJust-ok (recognizeRawSignatureScoped rs-Update) refl

------------------------------------------------------------------------
-- 10. FLAGSHIP: `vlookup : (A : Set₀) → (n : Nat) → Vec A n → Fin n → A`

rs-VLookup : RawSignature
rs-VLookup = MkRawSignature
  (MkRawDefEntry "vlookup" QOmega
     (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega tyNat0
         (tySet0 (RPi QOmega (tySet0 (RData 2 (RVar 1 ∷ []) (RVar 0 ∷ [])))
           (tySet0 (RPi QOmega (tySet0 (RData 1 [] (RVar 1 ∷ [])))
             (tySet0 (RVar 3))))))))))
     (RFunctionDef (RLam (RLam (RLam (RLam
       (RCase 2 (RVar 1)
         (RBBranch 0
            (RCase 1 (RVar 0) (RBAbsurd 0 ∷ RBAbsurd 1 ∷ []) (tySet0 (RVar 5)))
          ∷ RBBranch 1
            (RCase 1 (RVar 3)
              (RBBranch 0 (RVar 2)
               ∷ RBBranch 1 (RApp (RApp (RApp (RApp (RDef 0) (RVar 8)) (RVar 4)) (RVar 2)) (RVar 0))
               ∷ [])
              (tySet0 (RVar 8)))
          ∷ [])
         (tySet0 (RVar 5))))))))
   ∷ [])
  (dataNatRaw ∷ dataFinRaw 1 ∷ dataVecRaw 2 ∷ []) []

@0 sc-VLookup : RawSignatureScoped rs-VLookup
sc-VLookup = fromJust-ok (recognizeRawSignatureScoped rs-VLookup) refl

------------------------------------------------------------------------
-- Level 1 Concrete Public `verify` Witnesses (All 10 Programs!)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings

  @0 lvl1-VTail     : Level1Concrete rs-VTail     20
  lvl1-VTail        = checkLevel1 rs-VTail     20 refl

  @0 lvl1-VecToList : Level1Concrete rs-VecToList 20
  lvl1-VecToList    = checkLevel1 rs-VecToList 20 refl

  @0 lvl1-VMap      : Level1Concrete rs-VMap      20
  lvl1-VMap         = checkLevel1 rs-VMap      20 refl

  @0 lvl1-Replicate : Level1Concrete rs-Replicate 20
  lvl1-Replicate    = checkLevel1 rs-Replicate 20 refl

  @0 lvl1-VAppend   : Level1Concrete rs-VAppend   30
  lvl1-VAppend      = checkLevel1 rs-VAppend   30 refl

  @0 lvl1-WeakenFin : Level1Concrete rs-WeakenFin 20
  lvl1-WeakenFin    = checkLevel1 rs-WeakenFin 20 refl

  @0 lvl1-FinCase   : Level1Concrete rs-FinCase   20
  lvl1-FinCase      = checkLevel1 rs-FinCase   20 refl

  @0 lvl1-VZip      : Level1Concrete rs-VZip      30
  lvl1-VZip         = checkLevel1 rs-VZip      30 refl

  @0 lvl1-Update    : Level1Concrete rs-Update    30
  lvl1-Update       = checkLevel1 rs-Update    30 refl

  @0 lvl1-VLookup   : Level1Concrete rs-VLookup   30
  lvl1-VLookup      = checkLevel1 rs-VLookup   30 refl
