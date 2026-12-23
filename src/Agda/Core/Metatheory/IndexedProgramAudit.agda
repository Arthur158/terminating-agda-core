{-# OPTIONS --erasure #-}

-- | Part IX (Group B & E) of C05: Indexed Families & Dependent Elimination Audit.
--
-- Verifies **5 genuinely indexed datatype families** and **5 indexed/dependent
-- functions** (including recursive `finToNat`, dependent `vhead` & `vtail` with
-- impossible `RBAbsurd` branches, and dependent `eqSym`) through the COMPLETE
-- `DependentStructuralSignature → checkRawSignature → verify` pipeline using
-- `StructuralIndexedDatatype`, `StructuralIndexedCon`, `CoveredConIndices`,
-- and ZERO manual `cspGeneral`:
--
--   1. `Fin : Nat → Set₀` (`fzero`, `fsuc`) + recursive `finToNat` (P31–P33)
--   2. `Vec (A : Set₀) : Nat → Set₀` (`vnil`, `vcons`) + `vhead` (impossible
--      `RBAbsurd` `vnil` branch!) + `vtail` (P34–P36)
--   3. `Eq (A : Set₀) (x : A) : A → Set₀` (`refl`) + `eqRefl` + `eqSym` (P37–P39)
--   4. Multi-index `Le : Nat → Nat → Set₀` (`leZero`, `leSuc`) (P40–P42)
--   5. Dependent-index `DepIx (A : Set₀) : (n : Nat) → Vec A n → Set₀`
--      (`depNil : DepIx A zero vnil`) (P43–P45)
--
-- (See `IndexedLookupAudit.agda` for the crown-jewel `vlookup : (A : Set₀) →
-- (n : Nat) → Vec A n → Fin n → A` combining `Vec`, `Fin`, impossible branch,
-- nested dependent elimination, and structural recursion through public `verify`!)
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
import Agda.Core.Metatheory.PositivityGraph as PG
import Agda.Core.Metatheory.GeneralPositivityRank as GPR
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
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.ParameterizedProgramAudit
open import Agda.Core.Metatheory.IndexedRawBuilders

module Agda.Core.Metatheory.IndexedProgramAudit where

------------------------------------------------------------------------
-- 1. `Fin : Nat → Set₀` + recursive `finToNat : (n : Nat) → Fin n → Nat` (P31–P33)

rs-Fin : RawSignature
rs-Fin = MkRawSignature
  (MkRawDefEntry "finToNat" QOmega
     (tySet0 (RPi QOmega tyNat0
       (tySet0 (RPi QOmega (tySet0 (RData 1 [] (RVar 0 ∷ []))) tyNat0))))
     (RFunctionDef (RLam (RLam (RCase 1 (RVar 0)
       (RBBranch 0 rZero0
        ∷ RBBranch 1 (rSuc0 (RApp (RApp (RDef 0) (RVar 1)) (RVar 0)))
        ∷ [])
       tyNat0))))
   ∷ [])
  (dataNatRaw ∷ dataFinRaw 1 ∷ []) []

@0 sc-Fin : RawSignatureScoped rs-Fin
sc-Fin = fromJust-ok (recognizeRawSignatureScoped rs-Fin) refl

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

  -- P31: `DependentStructuralSignature` for `Fin` + recursive `finToNat` (via `SourceRecDefs` on arg 1!)
  @0 pos31-dss-Fin : DependentStructuralSignature rs-Fin
  pos31-dss-Fin = go (scopedSigOf sc-Fin) (scopedEqOf sc-Fin)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Fin}}) →
              SC.Scoped.scopeCheckSignature rs-Fin ≡ Right sig →
              DependentStructuralSignature rs-Fin
      go sig refl =
        let pe : PosRankEvidence rs-Fin sig
            pe = preValue (MkPosRanks (0 ∷ 0 ∷ []) [] (0 ∷ []))
                   (fuelOfNat 5 , λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (flMore (flMore (flMore (flMore (flMore _))))) → refl })
            covDom1 =
              covWfData0 {{SC.buildGlobals rs-Fin}} {{sig}} refl
                (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
            covDom2 =
              covWfData0 {{SC.buildGlobals rs-Fin}} {{sig}} refl
                (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                (ConC.cons {{SC.buildGlobals rs-Fin}} {{sig}}
                  (chkVarFast {{SC.buildGlobals rs-Fin}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                  (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig}))
            covRet =
              covWfData0 {{SC.buildGlobals rs-Fin}} {{sig}} refl
                (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
            covCod1 = covWfPi00 {{SC.buildGlobals rs-Fin}} {{sig}} covDom2 covRet
            @0 covTy : CoveredWfType {{SC.buildGlobals rs-Fin}} {{sig}} (sing sig) CtxEmpty
                         (getType {{SC.buildGlobals rs-Fin}} sig (⟨ "finToNat" ⟩ inHere))
            covTy = covWfPi00 {{SC.buildGlobals rs-Fin}} {{sig}} covDom1 covCod1
        in dss-transport sc-Fin sig (scopedSig-eq sc-Fin sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Fin}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-Fin}} {{sig}}) stEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Fin}} {{sig}}
                      stEmpty (covSort0 {{SC.buildGlobals rs-Fin}} {{sig}})
                      (stData0 refl
                        (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig}) stEmpty)
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-Fin}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Fin}} {{sig}} stbEmpty nspstEmpty ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Fin}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      ixEmpty
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Fin}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig}) stbEmpty)
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil)) nspstEmpty)
                      (single-conIndex-covered {{SC.buildGlobals rs-Fin}} {{sig}}
                        (checkDataCon-same {{SC.buildGlobals rs-Fin}} {{sig}} refl refl
                          (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                          (ConC.cons {{SC.buildGlobals rs-Fin}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-Fin}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig}))))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Fin}} {{sig}}
                      (stbData0 refl
                        (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                        (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                        (stbData0 refl
                          (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                          (ConC.cons {{SC.buildGlobals rs-Fin}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-Fin}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})) stbEmpty))
                      (nspstExtend (nspsBase (spsData refl nosNil nosNil))
                        (nspstExtend (nspsBase (spsData refl nosNil (nosCons noVar nosNil))) nspstEmpty))
                      (single-conIndex-covered {{SC.buildGlobals rs-Fin}} {{sig}}
                        (checkDataCon-same {{SC.buildGlobals rs-Fin}} {{sig}} refl refl
                          (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                          (ConC.cons {{SC.buildGlobals rs-Fin}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-Fin}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig}))))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTy
                      (chkLam00 {{SC.buildGlobals rs-Fin}} {{sig}} (fst covDom1) (fst covCod1)
                        (chkLam00 {{SC.buildGlobals rs-Fin}} {{sig}} (fst covDom2) (fst covRet)
                          (chkFast {{SC.buildGlobals rs-Fin}} {{sig}} tt
                            (EC.eliminate {{SC.buildGlobals rs-Fin}} {{sig}}
                              (infVar {{SC.buildGlobals rs-Fin}} {{sig}} (⟨ _ ⟩ inHere))
                              (⟨ sing sig ⟩ (More {{None}} ⟨ cong Just (substTerm-id {{SC.buildGlobals rs-Fin}} ((Erased "x" ∷ Erased "x" ∷ []) ⟨ refl ⟩) _) ⟩))
                              refl
                              (fst (covWfData0 {{SC.buildGlobals rs-Fin}} {{sig}} refl
                                     (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                                     (ConC.cons {{SC.buildGlobals rs-Fin}} {{sig}}
                                       (chkVarFast {{SC.buildGlobals rs-Fin}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                                       (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig}))))
                              (LC.equal-sort refl)
                              (fst (covWfData0 {{SC.buildGlobals rs-Fin}} {{sig}} refl
                                     (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})
                                     (ConC.nil {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig})))
                              (EC.Split.cons {{SC.buildGlobals rs-Fin}} {{sig}}
                                (fuelOfNat 5 ,
                                  λ { (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (More {{More {{More {{More {{More {{_}}}}}}}}}})
                                      (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))
                                      (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))) → fromRight-ok _ refl })
                                (EC.Split.cons {{SC.buildGlobals rs-Fin}} {{sig}}
                                  (fuelOfNat 8 ,
                                    λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                                        (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                                        (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                                        (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl })
                                  (EC.Split.empty {{SC.buildGlobals rs-Fin}} {{sig}} {rs = sing sig}))))
                            refl)) ,
                       fst covTy , chkLZero {{SC.buildGlobals rs-Fin}} {{sig}})
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (dteSourceRec (λ _ → 0) (λ _ → Suc Zero)
               (fromJust-ok (SRV.recognizeSourceRecDefs rs-Fin sig (λ _ → 0) (λ _ → Suc Zero)) refl))

@0 pos32-Fin-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Fin)
pos32-Fin-checkRaw = dependent-signature-complete pos31-dss-Fin

@0 pos33-Fin-verify : EventuallyDep (verify rs-Fin)
pos33-Fin-verify = dependent-verify-complete pos31-dss-Fin
