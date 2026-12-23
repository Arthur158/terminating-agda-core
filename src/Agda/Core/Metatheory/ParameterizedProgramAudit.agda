{-# OPTIONS --erasure #-}

-- | Part IX (Group A & C) of C05: Parameterized Datatypes & Polymorphic Functions Audit.
--
-- Verifies **6 genuinely parameterized datatypes** (including nested strictly
-- positive `Rose A = node A (List (Rose A))`) and **5 polymorphic functions**
-- through the COMPLETE `DependentStructuralSignature → checkRawSignature → verify`
-- pipeline using ZERO manual `cspGeneral` positivity assumptions:
--
--   1. `Maybe (A : Set₀) : Set₀` + `maybeElim : (A : Set₀) → A → Maybe A → A` (P01–P03)
--   2. `Either (A B : Set₀) : Set₀` (P04–P06)
--   3. `Pair (A B : Set₀) : Set₀` + `pairFst` + `pairSnd` (P07–P09)
--   4. `List (A : Set₀) : Set₀` + `polyId` + `singletonList` (P10–P12)
--   5. `Tree (A : Set₀) : Set₀` (two recursive fields `Tree A`!) (P13–P15)
--   6. `Rose (A : Set₀) : Set₀` (`List` + `Rose A = node A (List (Rose A))`
--      via `nspsDataNested`!) (P16–P18)
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Positivity
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked

open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.DefinitionRankCompleteness
import Agda.Core.Metatheory.PositivityGraph as PG
import Agda.Core.Metatheory.GeneralPositivityRank as GPR
open import Agda.Core.Metatheory.StructuralPositivity
open import Agda.Core.Metatheory.ConstructorIndexCompleteness
import Agda.Core.Metatheory.GraphStructuralCoverage as GSC
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.PublicVerifierCompleteness
open import Agda.Core.Metatheory.DependentTelescopeCompleteness
open import Agda.Core.Metatheory.ParameterizedPositivityCompleteness
open import Agda.Core.Metatheory.IndexedDatatypeCompleteness
open import Agda.Core.Metatheory.DependentRecordCompleteness
open import Agda.Core.Metatheory.DependentSignatureCompleteness
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC
import Agda.Core.Metatheory.DependentCompleteness as DC

module Agda.Core.Metatheory.ParameterizedProgramAudit where

------------------------------------------------------------------------
-- Shared Raw Syntax Builders (re-exported for downstream C05 audits)

set0 : RawType
set0 = REl (RSTyp (RLSuc RLZero)) (RSort (RSTyp RLZero))

tySet0 : RawTerm → RawType
tySet0 t = REl (RSTyp RLZero) t

tySet1 : RawTerm → RawType
tySet1 t = REl (RSTyp (RLSuc RLZero)) t

rVar0 : RawType
rVar0 = tySet0 (RVar 0)

rVar1 : RawType
rVar1 = tySet0 (RVar 1)

-- Shared `data Nat : Set₀ where zero; suc : Nat → Nat`
dataNatRaw : RawDataEntry
dataNatRaw = MkRawDataEntry "Nat" (RSTyp RLZero) [] []
  (MkRawConEntry "zero" [] []
   ∷ MkRawConEntry "suc" ((QOmega , tySet0 (RData 0 [] [])) ∷ []) []
   ∷ [])

-- Shared `data Maybe (A : Set₀) : Set₀ where nothing; just : A → Maybe A`
dataMaybeRaw : RawDataEntry
dataMaybeRaw = MkRawDataEntry "Maybe" (RSTyp RLZero) ((QOmega , set0) ∷ []) []
  (MkRawConEntry "nothing" [] []
   ∷ MkRawConEntry "just" ((QOmega , rVar0) ∷ []) []
   ∷ [])

-- Shared `data Either (A B : Set₀) : Set₀ where inl : A → Either A B; inr : B → Either A B`
dataEitherRaw : RawDataEntry
dataEitherRaw = MkRawDataEntry "Either" (RSTyp RLZero) ((QOmega , set0) ∷ (QOmega , set0) ∷ []) []
  (MkRawConEntry "inl" ((QOmega , rVar1) ∷ []) []
   ∷ MkRawConEntry "inr" ((QOmega , rVar0) ∷ []) []
   ∷ [])

-- Shared `data Pair (A B : Set₀) : Set₀ where mkPair : A → B → Pair A B`
dataPairRaw : RawDataEntry
dataPairRaw = MkRawDataEntry "Pair" (RSTyp RLZero) ((QOmega , set0) ∷ (QOmega , set0) ∷ []) []
  (MkRawConEntry "mkPair" ((QOmega , rVar1) ∷ (QOmega , rVar1) ∷ []) [] ∷ [])

-- Shared `data List (A : Set₀) : Set₀ where nil; cons : A → List A → List A`
dataListRaw : Nat → RawDataEntry
dataListRaw dIdx = MkRawDataEntry "List" (RSTyp RLZero) ((QOmega , set0) ∷ []) []
  (MkRawConEntry "nil" [] []
   ∷ MkRawConEntry "cons" ((QOmega , rVar0) ∷ (QOmega , tySet0 (RData dIdx (RVar 1 ∷ []) [])) ∷ []) []
   ∷ [])

-- Shared `data Tree (A : Set₀) : Set₀ where leaf; node : A → Tree A → Tree A → Tree A`
dataTreeRaw : RawDataEntry
dataTreeRaw = MkRawDataEntry "Tree" (RSTyp RLZero) ((QOmega , set0) ∷ []) []
  (MkRawConEntry "leaf" [] []
   ∷ MkRawConEntry "node"
       ((QOmega , rVar0)
        ∷ (QOmega , tySet0 (RData 0 (RVar 1 ∷ []) []))
        ∷ (QOmega , tySet0 (RData 0 (RVar 2 ∷ []) []))
        ∷ []) []
   ∷ [])

-- Shared `data Rose (A : Set₀) : Set₀ where rose : A → List (Rose A) → Rose A` (data 0 = List, data 1 = Rose)
dataRoseRaw : RawDataEntry
dataRoseRaw = MkRawDataEntry "Rose" (RSTyp RLZero) ((QOmega , set0) ∷ []) []
  (MkRawConEntry "rose"
    ((QOmega , rVar0)
     ∷ (QOmega , tySet0 (RData 0 (RData 1 (RVar 1 ∷ []) [] ∷ []) []))
     ∷ []) []
   ∷ [])

------------------------------------------------------------------------
-- Shared Proof Helpers

isJust : ∀ {A : Set} → Maybe A → Bool
isJust (Just _) = True
isJust Nothing  = False

@0 fromJust-ok : ∀ {A : Set} (m : Maybe A) → isJust m ≡ True → A
fromJust-ok (Just x) refl = x

isRight : ∀ {A B : Set} → Either A B → Bool
isRight (Right _) = True
isRight (Left _)  = False

@0 fromRight-ok : ∀ {A B : Set} (e : Either A B) → isRight e ≡ True → Σ[ b ∈ B ] (e ≡ Right b)
fromRight-ok (Right b) refl = b , refl

@0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
right-inj refl = refl

@0 scopedSig-eq : ∀ {rs : RawSignature} (h : RawSignatureScoped rs)
  (sig : Signature {{SC.buildGlobals rs}}) →
  SC.Scoped.scopeCheckSignature rs ≡ Right sig →
  scopedSigOf h ≡ sig
scopedSig-eq h sig eq = right-inj (trans (sym (scopedEqOf h)) eq)

@0 posRanks-eq-concrete : ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}}
  {pr exp : PosRanks} (fl1 : Fuel) →
  EventuallyValue (SC.Scoped.computePosRanks rs sig) pr →
  (∀ fl → fl1 ≤Fuel fl → SC.Scoped.computePosRanks rs sig fl ≡ Right exp) →
  pr ≡ exp
posRanks-eq-concrete fl1 (fl0 , h) hExp =
  right-inj (trans (sym (h (maxF fl0 fl1) (fl-maxL fl0 fl1)))
                   (hExp (maxF fl0 fl1) (fl-maxR fl0 fl1)))

@0 dss-transport : ∀ {rs} (sc : RawSignatureScoped rs)
  (sig : Signature {{SC.buildGlobals rs}}) →
  scopedSigOf sc ≡ sig →
  (pe : PosRankEvidence rs sig) →
  (∀ d → StructuralIndexedDatatype {{SC.buildGlobals rs}} {{sig}} (sing sig) d) →
  (let pr = posRankOf pe
   in ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f) →
  (let pr = posRankOf pe
   in ∀ d c → StructuralIndexedCon {{SC.buildGlobals rs}} {{sig}} pr d c) →
  (let pr = posRankOf pe
   in ∀ rn → StructuralRecord {{SC.buildGlobals rs}} {{sig}} pr rn) →
  (∀ f → CoveredDef {{SC.buildGlobals rs}} {{sig}} (sing sig) f) →
  GeneralTermEvidence rs sig →
  DependentStructuralSignature rs
dss-transport sc .(scopedSigOf sc) refl pe dt dr cs rc df tm =
  dependentStructuralSignature sc pe dt dr cs rc df tm

------------------------------------------------------------------------
-- 1. `Maybe (A : Set₀) : Set₀` + `maybeElim : (A : Set₀) → A → Maybe A → A` (P01–P03)

rs-Maybe : RawSignature
rs-Maybe = MkRawSignature
  (MkRawDefEntry "maybeElim" QOmega
    (tySet1 (RPi QOmega set0
      (tySet0 (RPi QOmega (tySet0 (RVar 0))
        (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 1 ∷ []) [])) (tySet0 (RVar 2))))))))
    (RFunctionDef (RLam (RLam (RLam (RCase 0 (RVar 0)
      (RBBranch 0 (RVar 1) ∷ RBBranch 1 (RVar 0) ∷ [])
      (tySet0 (RVar 3)))))))
   ∷ [])
  (dataMaybeRaw ∷ []) []

@0 sc-Maybe : RawSignatureScoped rs-Maybe
sc-Maybe = fromJust-ok (recognizeRawSignatureScoped rs-Maybe) refl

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
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P01: `DependentStructuralSignature` for `Maybe` + `maybeElim` (ZERO `cspGeneral`!)
  @0 pos01-dss-Maybe : DependentStructuralSignature rs-Maybe
  pos01-dss-Maybe = go (scopedSigOf sc-Maybe) (scopedEqOf sc-Maybe)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Maybe}}) →
              SC.Scoped.scopeCheckSignature rs-Maybe ≡ Right sig →
              DependentStructuralSignature rs-Maybe
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Maybe sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                           PG.ssptExtend (PG.sspAtom PG.anoVar) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] (0 ∷ []))
                    (fromJust-ok (GSC.recognizeValidRanks rs-Maybe sig _ (MkPosRanks (0 ∷ []) [] (0 ∷ []))) refl)
            prEq : fst (GPR.computePosRanks-general-val rs-Maybe sig gsp) ≡ MkPosRanks (0 ∷ []) [] (0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-Maybe} {sig = sig} (fuelOfNat 2)
                     (fst (snd (GPR.computePosRanks-general-val rs-Maybe sig gsp)))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
            @0 covTy : CoveredWfType {{SC.buildGlobals rs-Maybe}} {{sig}} (sing sig) CtxEmpty
                         (getType {{SC.buildGlobals rs-Maybe}} sig (⟨ "maybeElim" ⟩ inHere))
            covTy =
              covWfPi10 {{SC.buildGlobals rs-Maybe}} {{sig}}
                (covWfSet0 {{SC.buildGlobals rs-Maybe}} {{sig}})
                (covWfPi00 {{SC.buildGlobals rs-Maybe}} {{sig}}
                  (covWfVarSet0 {{SC.buildGlobals rs-Maybe}} {{sig}} (⟨ _ ⟩ inHere) refl)
                  (covWfPi00 {{SC.buildGlobals rs-Maybe}} {{sig}}
                    (covWfData0 {{SC.buildGlobals rs-Maybe}} {{sig}} refl
                      (ConC.cons {{SC.buildGlobals rs-Maybe}} {{sig}}
                        (chkVarFast {{SC.buildGlobals rs-Maybe}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                        (ConC.nil {{SC.buildGlobals rs-Maybe}} {{sig}} {rs = sing sig}))
                      (ConC.nil {{SC.buildGlobals rs-Maybe}} {{sig}} {rs = sing sig}))
                    (covWfVarSet0 {{SC.buildGlobals rs-Maybe}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl)))
        in dss-transport sc-Maybe sig (scopedSig-eq sc-Maybe sig refl)
             (preGeneral gsp)
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Maybe}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-Maybe}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-Maybe}} {{sig}})
                      stEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-Maybe}} {{sig}} pr f) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-Maybe}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) }))
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Maybe}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Maybe}} {{sig}}
                      (stbVarSet0 (⟨ _ ⟩ inHere) refl stbEmpty)
                      (nspstExtend (nspsBase (spsNoOcc noVar)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTy
                      ((fuelOfNat 9 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))) → fromRight-ok _ refl }) ,
                       fst covTy ,
                       chkLSuc {{SC.buildGlobals rs-Maybe}} {{sig}} (chkLZero {{SC.buildGlobals rs-Maybe}} {{sig}}))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-Maybe sig id) refl))

-- P02–P03: `checkRawSignature` & FULL public `verify` for `Maybe` + `maybeElim`!
@0 pos02-Maybe-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Maybe)
pos02-Maybe-checkRaw = dependent-signature-complete pos01-dss-Maybe

@0 pos03-Maybe-verify : EventuallyDep (verify rs-Maybe)
pos03-Maybe-verify = dependent-verify-complete pos01-dss-Maybe

------------------------------------------------------------------------
-- 2. `Either (A B : Set₀) : Set₀` (P04–P06)

rs-Either : RawSignature
rs-Either = MkRawSignature [] (dataEitherRaw ∷ []) []

@0 sc-Either : RawSignatureScoped rs-Either
sc-Either = fromJust-ok (recognizeRawSignatureScoped rs-Either) refl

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
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P04: `DependentStructuralSignature` for `Either (A B : Set₀)`!
  @0 pos04-dss-Either : DependentStructuralSignature rs-Either
  pos04-dss-Either = go (scopedSigOf sc-Either) (scopedEqOf sc-Either)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Either}}) →
              SC.Scoped.scopeCheckSignature rs-Either ≡ Right sig →
              DependentStructuralSignature rs-Either
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Either sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                           PG.ssptExtend (PG.sspAtom PG.anoVar) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                           PG.ssptExtend (PG.sspAtom PG.anoVar) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] [])
                    (fromJust-ok (GSC.recognizeValidRanks rs-Either sig _ (MkPosRanks (0 ∷ []) [] [])) refl)
        in dss-transport sc-Either sig (scopedSig-eq sc-Either sig refl)
             (preGeneral gsp)
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Either}} {{sig}}
                      (parTel-twoSet0 {{SC.buildGlobals rs-Either}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-Either}} {{sig}})
                      stEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Either}} {{sig}}
                      (stbVarSet0 (⟨ _ ⟩ (inThere inHere)) refl stbEmpty)
                      (nspstExtend (nspsBase (spsNoOcc noVar)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Either}} {{sig}}
                      (stbVarSet0 (⟨ _ ⟩ inHere) refl stbEmpty)
                      (nspstExtend (nspsBase (spsNoOcc noVar)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-Either sig id) refl))

@0 pos05-Either-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Either)
pos05-Either-checkRaw = dependent-signature-complete pos04-dss-Either

@0 pos06-Either-verify : EventuallyDep (verify rs-Either)
pos06-Either-verify = dependent-verify-complete pos04-dss-Either

------------------------------------------------------------------------
-- 3. `Pair (A B : Set₀) : Set₀` + `pairFst` + `pairSnd` (P07–P09)

rs-Pair : RawSignature
rs-Pair = MkRawSignature
  (MkRawDefEntry "pairFst" QOmega
     (tySet1 (RPi QOmega set0 (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 1 ∷ RVar 0 ∷ []) [])) (tySet0 (RVar 2))))))))
     (RFunctionDef (RLam (RLam (RLam (RCase 0 (RVar 0)
       (RBBranch 0 (RVar 1) ∷ []) (tySet0 (RVar 3)))))))
   ∷ MkRawDefEntry "pairSnd" QOmega
     (tySet1 (RPi QOmega set0 (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 1 ∷ RVar 0 ∷ []) [])) (tySet0 (RVar 1))))))))
     (RFunctionDef (RLam (RLam (RLam (RCase 0 (RVar 0)
       (RBBranch 0 (RVar 0) ∷ []) (tySet0 (RVar 2)))))))
   ∷ [])
  (dataPairRaw ∷ []) []

@0 sc-Pair : RawSignatureScoped rs-Pair
sc-Pair = fromJust-ok (recognizeRawSignatureScoped rs-Pair) refl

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
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P07: `DependentStructuralSignature` for `Pair` + `pairFst` + `pairSnd`!
  @0 pos07-dss-Pair : DependentStructuralSignature rs-Pair
  pos07-dss-Pair = go (scopedSigOf sc-Pair) (scopedEqOf sc-Pair)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Pair}}) →
              SC.Scoped.scopeCheckSignature rs-Pair ≡ Right sig →
              DependentStructuralSignature rs-Pair
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Pair sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                           PG.ssptExtend (PG.sspAtom PG.anoVar) (PG.ssptExtend (PG.sspAtom PG.anoVar) PG.ssptEmpty)
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ []))
                    (fromJust-ok (GSC.recognizeValidRanks rs-Pair sig _ (MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ []))) refl)
            prEq : fst (GPR.computePosRanks-general-val rs-Pair sig gsp) ≡ MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-Pair} {sig = sig} (fuelOfNat 2)
                     (fst (snd (GPR.computePosRanks-general-val rs-Pair sig gsp)))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
            @0 covTyFst : CoveredWfType {{SC.buildGlobals rs-Pair}} {{sig}} (sing sig) CtxEmpty
                            (getType {{SC.buildGlobals rs-Pair}} sig (⟨ "pairFst" ⟩ inHere))
            covTyFst =
              covWfPi11 {{SC.buildGlobals rs-Pair}} {{sig}} (covWfSet0 {{SC.buildGlobals rs-Pair}} {{sig}})
                (covWfPi10 {{SC.buildGlobals rs-Pair}} {{sig}} (covWfSet0 {{SC.buildGlobals rs-Pair}} {{sig}})
                  (covWfPi00 {{SC.buildGlobals rs-Pair}} {{sig}}
                    (covWfData0 {{SC.buildGlobals rs-Pair}} {{sig}} refl
                      (ConC.cons {{SC.buildGlobals rs-Pair}} {{sig}}
                        (chkVarFast {{SC.buildGlobals rs-Pair}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                        (ConC.cons {{SC.buildGlobals rs-Pair}} {{sig}}
                          (chkVarFast {{SC.buildGlobals rs-Pair}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                          (ConC.nil {{SC.buildGlobals rs-Pair}} {{sig}} {rs = sing sig})))
                      (ConC.nil {{SC.buildGlobals rs-Pair}} {{sig}} {rs = sing sig}))
                    (covWfVarSet0 {{SC.buildGlobals rs-Pair}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl)))
            @0 covTySnd : CoveredWfType {{SC.buildGlobals rs-Pair}} {{sig}} (sing sig) CtxEmpty
                            (getType {{SC.buildGlobals rs-Pair}} sig (⟨ "pairSnd" ⟩ (inThere inHere)))
            covTySnd =
              covWfPi11 {{SC.buildGlobals rs-Pair}} {{sig}} (covWfSet0 {{SC.buildGlobals rs-Pair}} {{sig}})
                (covWfPi10 {{SC.buildGlobals rs-Pair}} {{sig}} (covWfSet0 {{SC.buildGlobals rs-Pair}} {{sig}})
                  (covWfPi00 {{SC.buildGlobals rs-Pair}} {{sig}}
                    (covWfData0 {{SC.buildGlobals rs-Pair}} {{sig}} refl
                      (ConC.cons {{SC.buildGlobals rs-Pair}} {{sig}}
                        (chkVarFast {{SC.buildGlobals rs-Pair}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                        (ConC.cons {{SC.buildGlobals rs-Pair}} {{sig}}
                          (chkVarFast {{SC.buildGlobals rs-Pair}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                          (ConC.nil {{SC.buildGlobals rs-Pair}} {{sig}} {rs = sing sig})))
                      (ConC.nil {{SC.buildGlobals rs-Pair}} {{sig}} {rs = sing sig}))
                    (covWfVarSet0 {{SC.buildGlobals rs-Pair}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl)))
        in dss-transport sc-Pair sig (scopedSig-eq sc-Pair sig refl)
             (preGeneral gsp)
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Pair}} {{sig}}
                      (parTel-twoSet0 {{SC.buildGlobals rs-Pair}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-Pair}} {{sig}})
                      stEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-Pair}} {{sig}} pr f) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-Pair}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-Pair}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) }))
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Pair}} {{sig}}
                      (stbVarSet0 (⟨ _ ⟩ (inThere inHere)) refl
                        (stbVarSet0 (⟨ _ ⟩ (inThere inHere)) refl stbEmpty))
                      (nspstExtend (nspsBase (spsNoOcc noVar))
                        (nspstExtend (nspsBase (spsNoOcc noVar)) nspstEmpty))
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyFst
                      ((fuelOfNat 9 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))) → fromRight-ok _ refl }) ,
                       fst covTyFst , chkLSuc {{SC.buildGlobals rs-Pair}} {{sig}} (chkLZero {{SC.buildGlobals rs-Pair}} {{sig}}))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covTySnd
                      ((fuelOfNat 9 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))) → fromRight-ok _ refl }) ,
                       fst covTySnd , chkLSuc {{SC.buildGlobals rs-Pair}} {{sig}} (chkLZero {{SC.buildGlobals rs-Pair}} {{sig}}))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-Pair sig id) refl))

@0 pos08-Pair-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Pair)
pos08-Pair-checkRaw = dependent-signature-complete pos07-dss-Pair

@0 pos09-Pair-verify : EventuallyDep (verify rs-Pair)
pos09-Pair-verify = dependent-verify-complete pos07-dss-Pair

------------------------------------------------------------------------
-- 4. `List (A : Set₀) : Set₀` + `polyId` + `singletonList` (P10–P12)

rs-List : RawSignature
rs-List = MkRawSignature
  (MkRawDefEntry "polyId" QOmega
     (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega (tySet0 (RVar 0)) (tySet0 (RVar 1))))))
     (RFunctionDef (RLam (RLam (RVar 0))))
   ∷ MkRawDefEntry "singletonList" QOmega
     (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega (tySet0 (RVar 0))
       (tySet0 (RData 0 (RVar 1 ∷ []) []))))))
     (RFunctionDef (RLam (RLam (RDataCon 0 1 (RVar 0 ∷ RDataCon 0 0 [] ∷ [])))))
   ∷ [])
  (dataListRaw 0 ∷ []) []

@0 sc-List : RawSignatureScoped rs-List
sc-List = fromJust-ok (recognizeRawSignatureScoped rs-List) refl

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
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P10: `DependentStructuralSignature` for `List A` + `polyId` + `singletonList`!
  @0 pos10-dss-List : DependentStructuralSignature rs-List
  pos10-dss-List = go (scopedSigOf sc-List) (scopedEqOf sc-List)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-List}}) →
              SC.Scoped.scopeCheckSignature rs-List ≡ Right sig →
              DependentStructuralSignature rs-List
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-List sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                           PG.ssptExtend (PG.sspAtom PG.anoVar)
                             (PG.ssptExtend (PG.sspData (PG.anosCons PG.anoVar PG.anosNil) PG.anosNil) PG.ssptEmpty)
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ []))
                    (fromJust-ok (GSC.recognizeValidRanks rs-List sig _ (MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ []))) refl)
            prEq : fst (GPR.computePosRanks-general-val rs-List sig gsp) ≡ MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-List} {sig = sig} (fuelOfNat 2)
                     (fst (snd (GPR.computePosRanks-general-val rs-List sig gsp)))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
            @0 covTyId : CoveredWfType {{SC.buildGlobals rs-List}} {{sig}} (sing sig) CtxEmpty
                           (getType {{SC.buildGlobals rs-List}} sig (⟨ "polyId" ⟩ inHere))
            covTyId =
              covWfPi10 {{SC.buildGlobals rs-List}} {{sig}} (covWfSet0 {{SC.buildGlobals rs-List}} {{sig}})
                (covWfPi00 {{SC.buildGlobals rs-List}} {{sig}}
                  (covWfVarSet0 {{SC.buildGlobals rs-List}} {{sig}} (⟨ _ ⟩ inHere) refl)
                  (covWfVarSet0 {{SC.buildGlobals rs-List}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl))
            @0 covTySing : CoveredWfType {{SC.buildGlobals rs-List}} {{sig}} (sing sig) CtxEmpty
                             (getType {{SC.buildGlobals rs-List}} sig (⟨ "singletonList" ⟩ (inThere inHere)))
            covTySing =
              covWfPi10 {{SC.buildGlobals rs-List}} {{sig}} (covWfSet0 {{SC.buildGlobals rs-List}} {{sig}})
                (covWfPi00 {{SC.buildGlobals rs-List}} {{sig}}
                  (covWfVarSet0 {{SC.buildGlobals rs-List}} {{sig}} (⟨ _ ⟩ inHere) refl)
                  (covWfData0 {{SC.buildGlobals rs-List}} {{sig}} refl
                    (ConC.cons {{SC.buildGlobals rs-List}} {{sig}}
                      (chkVarFast {{SC.buildGlobals rs-List}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                      (ConC.nil {{SC.buildGlobals rs-List}} {{sig}} {rs = sing sig}))
                    (ConC.nil {{SC.buildGlobals rs-List}} {{sig}} {rs = sing sig})))
        in dss-transport sc-List sig (scopedSig-eq sc-List sig refl)
             (preGeneral gsp)
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-List}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-List}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-List}} {{sig}})
                      stEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-List}} {{sig}} pr f) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-List}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-List}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) }))
             (transport (λ pr → ∀ d c → StructuralIndexedCon {{SC.buildGlobals rs-List}} {{sig}} pr d c) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                      structuralIndexedCon {{SC.buildGlobals rs-List}} {{sig}} stbEmpty nspstEmpty ixEmpty
                  ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                      structuralIndexedCon {{SC.buildGlobals rs-List}} {{sig}}
                        (stbVarSet0 (⟨ _ ⟩ inHere) refl
                          (stbData0 refl
                            (ConC.cons {{SC.buildGlobals rs-List}} {{sig}}
                              (chkVarFast {{SC.buildGlobals rs-List}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                              (ConC.nil {{SC.buildGlobals rs-List}} {{sig}} {rs = sing sig}))
                            (ConC.nil {{SC.buildGlobals rs-List}} {{sig}} {rs = sing sig}) stbEmpty))
                        (nspstExtend (nspsBase (spsNoOcc noVar))
                          (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) nosNil)) nspstEmpty))
                        ixEmpty
                  ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                  ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ }))
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyId
                      ((fuelOfNat 8 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl }) ,
                       fst covTyId , chkLSuc {{SC.buildGlobals rs-List}} {{sig}} (chkLZero {{SC.buildGlobals rs-List}} {{sig}}))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covTySing
                      ((fuelOfNat 9 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))) → fromRight-ok _ refl }) ,
                       fst covTySing , chkLSuc {{SC.buildGlobals rs-List}} {{sig}} (chkLZero {{SC.buildGlobals rs-List}} {{sig}}))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-List sig id) refl))

@0 pos11-List-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-List)
pos11-List-checkRaw = dependent-signature-complete pos10-dss-List

@0 pos12-List-verify : EventuallyDep (verify rs-List)
pos12-List-verify = dependent-verify-complete pos10-dss-List

------------------------------------------------------------------------
-- 5. `Tree (A : Set₀) : Set₀` (two recursive fields!) (P13–P15)

rs-Tree : RawSignature
rs-Tree = MkRawSignature [] (dataTreeRaw ∷ []) []

@0 sc-Tree : RawSignatureScoped rs-Tree
sc-Tree = fromJust-ok (recognizeRawSignatureScoped rs-Tree) refl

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
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P13: `DependentStructuralSignature` for `Tree A`!
  @0 pos13-dss-Tree : DependentStructuralSignature rs-Tree
  pos13-dss-Tree = go (scopedSigOf sc-Tree) (scopedEqOf sc-Tree)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Tree}}) →
              SC.Scoped.scopeCheckSignature rs-Tree ≡ Right sig →
              DependentStructuralSignature rs-Tree
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Tree sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                           PG.ssptExtend (PG.sspAtom PG.anoVar)
                             (PG.ssptExtend (PG.sspData (PG.anosCons PG.anoVar PG.anosNil) PG.anosNil)
                               (PG.ssptExtend (PG.sspData (PG.anosCons PG.anoVar PG.anosNil) PG.anosNil) PG.ssptEmpty))
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] [])
                    (fromJust-ok (GSC.recognizeValidRanks rs-Tree sig _ (MkPosRanks (0 ∷ []) [] [])) refl)
            prEq : fst (GPR.computePosRanks-general-val rs-Tree sig gsp) ≡ MkPosRanks (0 ∷ []) [] []
            prEq = posRanks-eq-concrete {rs = rs-Tree} {sig = sig} (fuelOfNat 2)
                     (fst (snd (GPR.computePosRanks-general-val rs-Tree sig gsp)))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
        in dss-transport sc-Tree sig (scopedSig-eq sc-Tree sig refl)
             (preGeneral gsp)
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Tree}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-Tree}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-Tree}} {{sig}})
                      stEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (transport (λ pr → ∀ d c → StructuralIndexedCon {{SC.buildGlobals rs-Tree}} {{sig}} pr d c) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                      structuralIndexedCon {{SC.buildGlobals rs-Tree}} {{sig}} stbEmpty nspstEmpty ixEmpty
                  ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                      structuralIndexedCon {{SC.buildGlobals rs-Tree}} {{sig}}
                        (stbVarSet0 (⟨ _ ⟩ inHere) refl
                          (stbData0 refl
                            (ConC.cons {{SC.buildGlobals rs-Tree}} {{sig}}
                              (chkVarFast {{SC.buildGlobals rs-Tree}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                              (ConC.nil {{SC.buildGlobals rs-Tree}} {{sig}} {rs = sing sig}))
                            (ConC.nil {{SC.buildGlobals rs-Tree}} {{sig}} {rs = sing sig})
                            (stbData0 refl
                              (ConC.cons {{SC.buildGlobals rs-Tree}} {{sig}}
                                (chkVarFast {{SC.buildGlobals rs-Tree}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                                (ConC.nil {{SC.buildGlobals rs-Tree}} {{sig}} {rs = sing sig}))
                              (ConC.nil {{SC.buildGlobals rs-Tree}} {{sig}} {rs = sing sig}) stbEmpty)))
                        (nspstExtend (nspsBase (spsNoOcc noVar))
                          (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) nosNil))
                            (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) nosNil)) nspstEmpty)))
                        ixEmpty
                  ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                  ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ }))
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-Tree sig id) refl))

@0 pos14-Tree-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Tree)
pos14-Tree-checkRaw = dependent-signature-complete pos13-dss-Tree

@0 pos15-Tree-verify : EventuallyDep (verify rs-Tree)
pos15-Tree-verify = dependent-verify-complete pos13-dss-Tree

------------------------------------------------------------------------
-- 6. Nested Strictly Positive `Rose (A : Set₀) : Set₀` (`List` + `Rose A = rose A (List (Rose A))`) (P16–P18)

rs-Rose : RawSignature
rs-Rose = MkRawSignature [] (dataListRaw 0 ∷ dataRoseRaw ∷ []) []

@0 sc-Rose : RawSignatureScoped rs-Rose
sc-Rose = fromJust-ok (recognizeRawSignatureScoped rs-Rose) refl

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
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P16: `DependentStructuralSignature` for NESTED strictly positive `Rose A = rose A (List (Rose A))`!
  -- Uses `nspsDataNested` (List has rank 0 < Rose rank 1, polarity mask `True ∷ []`)!
  @0 pos16-dss-Rose : DependentStructuralSignature rs-Rose
  pos16-dss-Rose = go (scopedSigOf sc-Rose) (scopedEqOf sc-Rose)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Rose}}) →
              SC.Scoped.scopeCheckSignature rs-Rose ≡ Right sig →
              DependentStructuralSignature rs-Rose
      go sig refl =
        let pe : PosRankEvidence rs-Rose sig
            pe = preValue (MkPosRanks (0 ∷ 1 ∷ []) [] [])
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
        in dss-transport sc-Rose sig (scopedSig-eq sc-Rose sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Rose}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-Rose}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-Rose}} {{sig}})
                      stEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Rose}} {{sig}}
                      (parTel-oneSet0 {{SC.buildGlobals rs-Rose}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-Rose}} {{sig}})
                      stEmpty
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Rose}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Rose}} {{sig}}
                      (stbVarSet0 (⟨ _ ⟩ inHere) refl
                        (stbData0 refl
                          (ConC.cons {{SC.buildGlobals rs-Rose}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-Rose}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-Rose}} {{sig}} {rs = sing sig}))
                          (ConC.nil {{SC.buildGlobals rs-Rose}} {{sig}} {rs = sing sig}) stbEmpty))
                      (nspstExtend (nspsBase (spsNoOcc noVar))
                        (nspstExtend (nspsBase (spsData refl (nosCons noVar nosNil) nosNil)) nspstEmpty))
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Rose}} {{sig}}
                      (stbVarSet0 (⟨ _ ⟩ inHere) refl
                        (stbData0 refl
                          (ConC.cons {{SC.buildGlobals rs-Rose}} {{sig}}
                            (fst (covWfData0 {{SC.buildGlobals rs-Rose}} {{sig}} refl
                                   (ConC.cons {{SC.buildGlobals rs-Rose}} {{sig}}
                                     (chkVarFast {{SC.buildGlobals rs-Rose}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                                     (ConC.nil {{SC.buildGlobals rs-Rose}} {{sig}} {rs = sing sig}))
                                   (ConC.nil {{SC.buildGlobals rs-Rose}} {{sig}} {rs = sing sig})))
                            (ConC.nil {{SC.buildGlobals rs-Rose}} {{sig}} {rs = sing sig}))
                          (ConC.nil {{SC.buildGlobals rs-Rose}} {{sig}} {rs = sing sig}) stbEmpty))
                      (nspstExtend (nspsBase (spsNoOcc noVar))
                        (nspstExtend (nspsDataNested refl refl
                          (nspParSP (nspsBase (spsData refl (nosCons noVar nosNil) nosNil)) nspParNil)
                          nosNil) nspstEmpty))
                      ixEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-Rose sig id) refl))

@0 pos17-Rose-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Rose)
pos17-Rose-checkRaw = dependent-signature-complete pos16-dss-Rose

@0 pos18-Rose-verify : EventuallyDep (verify rs-Rose)
pos18-Rose-verify = dependent-verify-complete pos16-dss-Rose
