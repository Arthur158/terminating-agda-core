{-# OPTIONS --erasure #-}

-- | Part VII & IX (Group E) of C05: Parameterized & Dependent Record Audit.
--
-- Verifies **4 parameterized & dependent records** and **5 record functions**
-- (including dependent `Sigma A B` constructor and dependent second projection
-- `sigSnd : (A : Set₀) → (B : A → Set₀) → (p : Sigma A B) → B (fst p)`)
-- through the COMPLETE `DependentStructuralSignature → checkRawSignature → verify`
-- pipeline using `StructuralRecord` and ZERO manual `cspGeneral`:
--
--   1. `Wrap (A : Set₀) : Set₀` (`val : A`) + `mkWrap` + `unWrap` (P19–P21)
--   2. `Product (A B : Set₀) : Set₀` (`fst : A`, `snd : B`) (P22–P24)
--   3. `Sigma (A : Set₀) (B : A → Set₀) : Set₀` (`fst : A`, `snd : B fst`)
--      + `mkSigma` + `sigFst` + `sigSnd` (P25–P27)
--   4. `Endo (A : Set₀) : Set₀` (function-valued field `run : A → A`) (P28–P30)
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
import Agda.Core.Metatheory.GraphStructuralCoverage as GSC
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.PublicVerifierCompleteness
open import Agda.Core.Metatheory.DependentTelescopeCompleteness
open import Agda.Core.Metatheory.ParameterizedPositivityCompleteness
open import Agda.Core.Metatheory.DependentRecordCompleteness
open import Agda.Core.Metatheory.DependentSignatureCompleteness
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC
open import Agda.Core.Metatheory.ParameterizedProgramAudit

module Agda.Core.Metatheory.DependentRecordAudit where

------------------------------------------------------------------------
-- 1. `Wrap (A : Set₀) : Set₀` (`val : A`) + `mkWrap` + `unWrap` (P19–P21)

recWrapRaw : RawRecEntry
recWrapRaw = MkRawRecEntry "Wrap" (RSTyp RLZero) True False
  ((QOmega , set0) ∷ [])
  ((QOmega , rVar0) ∷ [])

rs-WrapPar : RawSignature
rs-WrapPar = MkRawSignature
  (MkRawDefEntry "mkWrap" QOmega
     (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega (tySet0 (RVar 0))
       (tySet0 (RRec 0 (RVar 1 ∷ [])))))))
     (RFunctionDef (RLam (RLam (RRecCon 0 (RVar 0 ∷ [])))))
   ∷ MkRawDefEntry "unWrap" QOmega
     (tySet1 (RPi QOmega set0 (tySet0 (RPi QOmega (tySet0 (RRec 0 (RVar 0 ∷ [])))
       (tySet0 (RVar 1))))))
     (RFunctionDef (RLam (RLam (RProj 0 (RVar 0) 0))))
   ∷ [])
  []
  (recWrapRaw ∷ [])

@0 sc-WrapPar : RawSignatureScoped rs-WrapPar
sc-WrapPar = fromJust-ok (recognizeRawSignatureScoped rs-WrapPar) refl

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

  @0 pos19-dss-WrapPar : DependentStructuralSignature rs-WrapPar
  pos19-dss-WrapPar = go (scopedSigOf sc-WrapPar) (scopedEqOf sc-WrapPar)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-WrapPar}}) →
              SC.Scoped.scopeCheckSignature rs-WrapPar ≡ Right sig →
              DependentStructuralSignature rs-WrapPar
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-WrapPar sig
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) → PG.ssptExtend (PG.sspAtom PG.anoVar) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
                    (MkPosRanks [] (0 ∷ []) (0 ∷ 0 ∷ []))
                    (fromJust-ok (GSC.recognizeValidRanks rs-WrapPar sig _ (MkPosRanks [] (0 ∷ []) (0 ∷ 0 ∷ []))) refl)
            prEq : fst (GPR.computePosRanks-general-val rs-WrapPar sig gsp) ≡ MkPosRanks [] (0 ∷ []) (0 ∷ 0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-WrapPar} {sig = sig} (fuelOfNat 2)
                     (fst (snd (GPR.computePosRanks-general-val rs-WrapPar sig gsp)))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
            @0 covTyMk : CoveredWfType {{SC.buildGlobals rs-WrapPar}} {{sig}} (sing sig) CtxEmpty
                           (getType {{SC.buildGlobals rs-WrapPar}} sig (⟨ "mkWrap" ⟩ inHere))
            covTyMk =
              covWfPi10 {{SC.buildGlobals rs-WrapPar}} {{sig}} (covWfSet0 {{SC.buildGlobals rs-WrapPar}} {{sig}})
                (covWfPi00 {{SC.buildGlobals rs-WrapPar}} {{sig}}
                  (covWfVarSet0 {{SC.buildGlobals rs-WrapPar}} {{sig}} (⟨ _ ⟩ inHere) refl)
                  (covWfRec0 {{SC.buildGlobals rs-WrapPar}} {{sig}} refl
                    (ConC.cons {{SC.buildGlobals rs-WrapPar}} {{sig}}
                      (chkVarFast {{SC.buildGlobals rs-WrapPar}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                      (ConC.nil {{SC.buildGlobals rs-WrapPar}} {{sig}} {rs = sing sig}))))
            @0 covTyUn : CoveredWfType {{SC.buildGlobals rs-WrapPar}} {{sig}} (sing sig) CtxEmpty
                           (getType {{SC.buildGlobals rs-WrapPar}} sig (⟨ "unWrap" ⟩ (inThere inHere)))
            covTyUn =
              covWfPi10 {{SC.buildGlobals rs-WrapPar}} {{sig}} (covWfSet0 {{SC.buildGlobals rs-WrapPar}} {{sig}})
                (covWfPi00 {{SC.buildGlobals rs-WrapPar}} {{sig}}
                  (covWfRec0 {{SC.buildGlobals rs-WrapPar}} {{sig}} refl
                    (ConC.cons {{SC.buildGlobals rs-WrapPar}} {{sig}}
                      (chkVarFast {{SC.buildGlobals rs-WrapPar}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                      (ConC.nil {{SC.buildGlobals rs-WrapPar}} {{sig}} {rs = sing sig})))
                  (covWfVarSet0 {{SC.buildGlobals rs-WrapPar}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl))
        in dss-transport sc-WrapPar sig (scopedSig-eq sc-WrapPar sig refl)
             (preGeneral gsp)
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-WrapPar}} {{sig}} pr f) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-WrapPar}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-WrapPar}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) }))
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) _ })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralRecord {{SC.buildGlobals rs-WrapPar}} {{sig}}
                      refl
                      (parTel-oneSet0 {{SC.buildGlobals rs-WrapPar}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-WrapPar}} {{sig}})
                      (stbVarSet0 (⟨ _ ⟩ inHere) refl stbEmpty)
                      (nspstExtend (nspsBase (spsNoOcc noVar)) nspstEmpty)
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyMk
                      ((fuelOfNat 8 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl }) ,
                       fst covTyMk , chkLSuc {{SC.buildGlobals rs-WrapPar}} {{sig}} (chkLZero {{SC.buildGlobals rs-WrapPar}} {{sig}}))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covTyUn
                      ((fuelOfNat 8 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl }) ,
                       fst covTyUn , chkLSuc {{SC.buildGlobals rs-WrapPar}} {{sig}} (chkLZero {{SC.buildGlobals rs-WrapPar}} {{sig}}))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-WrapPar sig id) refl))

@0 pos20-WrapPar-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-WrapPar)
pos20-WrapPar-checkRaw = dependent-signature-complete pos19-dss-WrapPar

@0 pos21-WrapPar-verify : EventuallyDep (verify rs-WrapPar)
pos21-WrapPar-verify = dependent-verify-complete pos19-dss-WrapPar

------------------------------------------------------------------------
-- 2. `Product (A B : Set₀) : Set₀` (`fst : A`, `snd : B`) (P22–P24)

recProductRaw : RawRecEntry
recProductRaw = MkRawRecEntry "Product" (RSTyp RLZero) True False
  ((QOmega , set0) ∷ (QOmega , set0) ∷ [])
  ((QOmega , rVar1) ∷ (QOmega , rVar1) ∷ [])

rs-Product : RawSignature
rs-Product = MkRawSignature [] [] (recProductRaw ∷ [])

@0 sc-Product : RawSignatureScoped rs-Product
sc-Product = fromJust-ok (recognizeRawSignatureScoped rs-Product) refl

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

  @0 pos22-dss-Product : DependentStructuralSignature rs-Product
  pos22-dss-Product = go (scopedSigOf sc-Product) (scopedEqOf sc-Product)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Product}}) →
              SC.Scoped.scopeCheckSignature rs-Product ≡ Right sig →
              DependentStructuralSignature rs-Product
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Product sig
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                           PG.ssptExtend (PG.sspAtom PG.anoVar) (PG.ssptExtend (PG.sspAtom PG.anoVar) PG.ssptEmpty)
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
                    (MkPosRanks [] (0 ∷ []) [])
                    (fromJust-ok (GSC.recognizeValidRanks rs-Product sig _ (MkPosRanks [] (0 ∷ []) [])) refl)
        in dss-transport sc-Product sig (scopedSig-eq sc-Product sig refl)
             (preGeneral gsp)
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) _ })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralRecord {{SC.buildGlobals rs-Product}} {{sig}}
                      refl
                      (parTel-twoSet0 {{SC.buildGlobals rs-Product}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-Product}} {{sig}})
                      (stbVarSet0 (⟨ _ ⟩ (inThere inHere)) refl
                        (stbVarSet0 (⟨ _ ⟩ (inThere inHere)) refl stbEmpty))
                      (nspstExtend (nspsBase (spsNoOcc noVar))
                        (nspstExtend (nspsBase (spsNoOcc noVar)) nspstEmpty))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-Product sig id) refl))

@0 pos23-Product-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Product)
pos23-Product-checkRaw = dependent-signature-complete pos22-dss-Product

@0 pos24-Product-verify : EventuallyDep (verify rs-Product)
pos24-Product-verify = dependent-verify-complete pos22-dss-Product

------------------------------------------------------------------------
-- 3. Dependent Pair `Sigma (A : Set₀) (B : A → Set₀) : Set₀` + `mkSigma` + `sigFst` + `sigSnd` (P25–P27)

recSigmaRaw : RawRecEntry
recSigmaRaw = MkRawRecEntry "Sigma" (RSTyp RLZero) True False
  ((QOmega , set0)
   ∷ (QOmega , tySet1 (RPi QOmega (tySet0 (RVar 0)) set0))
   ∷ [])
  ((QOmega , rVar1)
   ∷ (QOmega , tySet0 (RApp (RVar 1) (RVar 0)))
   ∷ [])

rs-Sigma : RawSignature
rs-Sigma = MkRawSignature
  (MkRawDefEntry "mkSigma" QOmega
     (tySet1 (RPi QOmega set0
       (tySet1 (RPi QOmega (tySet1 (RPi QOmega (tySet0 (RVar 0)) set0))
         (tySet0 (RPi QOmega (tySet0 (RVar 1))
           (tySet0 (RPi QOmega (tySet0 (RApp (RVar 1) (RVar 0)))
             (tySet0 (RRec 0 (RVar 3 ∷ RVar 2 ∷ [])))))))))))
     (RFunctionDef (RLam (RLam (RLam (RLam (RRecCon 0 (RVar 1 ∷ RVar 0 ∷ [])))))))
   ∷ MkRawDefEntry "sigFst" QOmega
     (tySet1 (RPi QOmega set0
       (tySet1 (RPi QOmega (tySet1 (RPi QOmega (tySet0 (RVar 0)) set0))
         (tySet0 (RPi QOmega (tySet0 (RRec 0 (RVar 1 ∷ RVar 0 ∷ [])))
           (tySet0 (RVar 2))))))))
     (RFunctionDef (RLam (RLam (RLam (RProj 0 (RVar 0) 0)))))
   ∷ MkRawDefEntry "sigSnd" QOmega
     (tySet1 (RPi QOmega set0
       (tySet1 (RPi QOmega (tySet1 (RPi QOmega (tySet0 (RVar 0)) set0))
         (tySet0 (RPi QOmega (tySet0 (RRec 0 (RVar 1 ∷ RVar 0 ∷ [])))
           (tySet0 (RApp (RVar 1) (RProj 0 (RVar 0) 0)))))))))
     (RFunctionDef (RLam (RLam (RLam (RProj 0 (RVar 0) 1)))))
   ∷ [])
  []
  (recSigmaRaw ∷ [])

@0 sc-Sigma : RawSignatureScoped rs-Sigma
sc-Sigma = fromJust-ok (recognizeRawSignatureScoped rs-Sigma) refl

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

  -- P25: `DependentStructuralSignature` for `Sigma A B` + `mkSigma` + `sigFst` + `sigSnd`!
  @0 pos25-dss-Sigma : DependentStructuralSignature rs-Sigma
  pos25-dss-Sigma = go (scopedSigOf sc-Sigma) (scopedEqOf sc-Sigma)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Sigma}}) →
              SC.Scoped.scopeCheckSignature rs-Sigma ≡ Right sig →
              DependentStructuralSignature rs-Sigma
      go sig refl =
        let pe : PosRankEvidence rs-Sigma sig
            pe = preValue (MkPosRanks [] (0 ∷ []) (0 ∷ 0 ∷ 0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            @0 covTyMk : CoveredWfType {{SC.buildGlobals rs-Sigma}} {{sig}} (sing sig) CtxEmpty
                           (getType {{SC.buildGlobals rs-Sigma}} sig (⟨ "mkSigma" ⟩ inHere))
            covTyMk =
              (fuelOfNat 10 , λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                                  (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                                  (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))
                                  (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))) → fromRight-ok _ refl }) ,
              chkSortTypForm {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLZero {{SC.buildGlobals rs-Sigma}} {{sig}})) refl ,
              chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLZero {{SC.buildGlobals rs-Sigma}} {{sig}}))
            @0 covTyFst : CoveredWfType {{SC.buildGlobals rs-Sigma}} {{sig}} (sing sig) CtxEmpty
                            (getType {{SC.buildGlobals rs-Sigma}} sig (⟨ "sigFst" ⟩ (inThere inHere)))
            covTyFst =
              (fuelOfNat 10 , λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                                  (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                                  (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))
                                  (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))) → fromRight-ok _ refl }) ,
              chkSortTypForm {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLZero {{SC.buildGlobals rs-Sigma}} {{sig}})) refl ,
              chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLZero {{SC.buildGlobals rs-Sigma}} {{sig}}))
            @0 covTySnd : CoveredWfType {{SC.buildGlobals rs-Sigma}} {{sig}} (sing sig) CtxEmpty
                            (getType {{SC.buildGlobals rs-Sigma}} sig (⟨ "sigSnd" ⟩ (inThere (inThere inHere))))
            covTySnd =
              (fuelOfNat 10 , λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                                  (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                                  (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))
                                  (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))) → fromRight-ok _ refl }) ,
              chkSortTypForm {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLZero {{SC.buildGlobals rs-Sigma}} {{sig}})) refl ,
              chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLZero {{SC.buildGlobals rs-Sigma}} {{sig}}))
        in dss-transport sc-Sigma sig (scopedSig-eq sc-Sigma sig refl)
             pe
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-Sigma}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-Sigma}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-Sigma}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) _ })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralRecord {{SC.buildGlobals rs-Sigma}} {{sig}}
                      refl
                      (parTel-set0AndFamily {{SC.buildGlobals rs-Sigma}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-Sigma}} {{sig}})
                      (stbVarSet0 (⟨ _ ⟩ (inThere inHere)) refl
                        (stbExtend refl
                          ((fuelOfNat 9 , λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                                              (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                                              (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))
                                              (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))) → fromRight-ok _ refl }) ,
                           chkSortTypForm {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLZero {{SC.buildGlobals rs-Sigma}} {{sig}}) refl ,
                           chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLZero {{SC.buildGlobals rs-Sigma}} {{sig}}))
                          (sortLeq-zero {{SC.buildGlobals rs-Sigma}} {{sig}}) stbEmpty))
                      (nspstExtend (nspsBase (spsNoOcc noVar))
                        (nspstExtend (nspsBase (spsNoOcc (noApp noVar noVar))) nspstEmpty))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyMk
                      ((fuelOfNat 11 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))) → fromRight-ok _ refl }) ,
                       fst covTyMk , chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLZero {{SC.buildGlobals rs-Sigma}} {{sig}}))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covTyFst
                      ((fuelOfNat 10 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))) → fromRight-ok _ refl }) ,
                       fst covTyFst , chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLZero {{SC.buildGlobals rs-Sigma}} {{sig}}))
                ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) →
                    coveredDef covTySnd
                      ((fuelOfNat 11 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))) → fromRight-ok _ refl }) ,
                       fst covTySnd , chkLSuc {{SC.buildGlobals rs-Sigma}} {{sig}} (chkLZero {{SC.buildGlobals rs-Sigma}} {{sig}}))
                ; (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-Sigma sig id) refl))

@0 pos26-Sigma-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Sigma)
pos26-Sigma-checkRaw = dependent-signature-complete pos25-dss-Sigma

@0 pos27-Sigma-verify : EventuallyDep (verify rs-Sigma)
pos27-Sigma-verify = dependent-verify-complete pos25-dss-Sigma

------------------------------------------------------------------------
-- 4. Function-valued field record `Endo (A : Set₀) : Set₀` (`run : A → A`) (P28–P30)

recEndoRaw : RawRecEntry
recEndoRaw = MkRawRecEntry "Endo" (RSTyp RLZero) True False
  ((QOmega , set0) ∷ [])
  ((QOmega , tySet0 (RPi QOmega (tySet0 (RVar 0)) (tySet0 (RVar 1)))) ∷ [])

rs-Endo : RawSignature
rs-Endo = MkRawSignature [] [] (recEndoRaw ∷ [])

@0 sc-Endo : RawSignatureScoped rs-Endo
sc-Endo = fromJust-ok (recognizeRawSignatureScoped rs-Endo) refl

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

  @0 pos28-dss-Endo : DependentStructuralSignature rs-Endo
  pos28-dss-Endo = go (scopedSigOf sc-Endo) (scopedEqOf sc-Endo)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Endo}}) →
              SC.Scoped.scopeCheckSignature rs-Endo ≡ Right sig →
              DependentStructuralSignature rs-Endo
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Endo sig
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                           PG.ssptExtend (PG.sspPi PG.anoVar (PG.sspAtom PG.anoVar)) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
                    (MkPosRanks [] (0 ∷ []) [])
                    (fromJust-ok (GSC.recognizeValidRanks rs-Endo sig _ (MkPosRanks [] (0 ∷ []) [])) refl)
        in dss-transport sc-Endo sig (scopedSig-eq sc-Endo sig refl)
             (preGeneral gsp)
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) _ })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralRecord {{SC.buildGlobals rs-Endo}} {{sig}}
                      refl
                      (parTel-oneSet0 {{SC.buildGlobals rs-Endo}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-Endo}} {{sig}})
                      (stbPi00 (covWfVarSet0 {{SC.buildGlobals rs-Endo}} {{sig}} (⟨ _ ⟩ inHere) refl)
                               (covWfVarSet0 {{SC.buildGlobals rs-Endo}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl)
                               stbEmpty)
                      (nspstExtend (nspsBase (spsNoOcc (noPi noVar noVar))) nspstEmpty)
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-Endo sig id) refl))

@0 pos29-Endo-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Endo)
pos29-Endo-checkRaw = dependent-signature-complete pos28-dss-Endo

@0 pos30-Endo-verify : EventuallyDep (verify rs-Endo)
pos30-Endo-verify = dependent-verify-complete pos28-dss-Endo
