{-# OPTIONS --erasure #-}

-- | Part IX (Group B & E) of C05: Propositional Equality `Eq A x y` + `eqRefl` + `eqSym` Audit.
--
-- Verifies `Eq (A : Set₀) (x : A) : A → Set₀` (`refl : Eq A x x`) together with
-- `eqRefl` and dependent elimination `eqSym : (A : Set₀) (x y : A) → Eq A x y → Eq A y x`
-- through the COMPLETE `DependentStructuralSignature → checkRawSignature → verify` pipeline (P37–P39).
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
open import Agda.Core.Metatheory.DependentSignatureCompleteness
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC
open import Agda.Core.Metatheory.ParameterizedProgramAudit
open import Agda.Core.Metatheory.IndexedRawBuilders

module Agda.Core.Metatheory.IndexedEqAudit where

------------------------------------------------------------------------
-- 3. Propositional Equality `Eq (A : Set₀) (x : A) : A → Set₀` + `eqRefl` + `eqSym` (P37–P39)

rs-Eq : RawSignature
rs-Eq = MkRawSignature
  (MkRawDefEntry "eqRefl" QOmega
     (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega (tySet0 (RVar 0))
         (tySet0 (RData 0 (RVar 1 ∷ RVar 0 ∷ []) (RVar 0 ∷ [])))))))
     (RFunctionDef (RLam (RLam (RDataCon 0 0 []))))
   ∷ MkRawDefEntry "eqSym" QOmega
     (tySet1 (RPi QOmega set0
       (tySet0 (RPi QOmega (tySet0 (RVar 0))
         (tySet0 (RPi QOmega (tySet0 (RVar 1))
           (tySet0 (RPi QOmega (tySet0 (RData 0 (RVar 2 ∷ RVar 1 ∷ []) (RVar 0 ∷ [])))
             (tySet0 (RData 0 (RVar 3 ∷ RVar 1 ∷ []) (RVar 2 ∷ [])))))))))))
     (RFunctionDef (RLam (RLam (RLam (RLam (RCase 0 (RVar 0)
       (RBBranch 0 (RDataCon 0 0 []) ∷ [])
       (tySet0 (RData 0 (RVar 5 ∷ RVar 1 ∷ []) (RVar 4 ∷ [])))))))))
   ∷ [])
  (dataEqRaw ∷ []) []

@0 sc-Eq : RawSignatureScoped rs-Eq
sc-Eq = fromJust-ok (recognizeRawSignatureScoped rs-Eq) refl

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

  -- P37: `DependentStructuralSignature` for `Eq` + `eqRefl` + dependent `eqSym`!
  @0 pos37-dss-Eq : DependentStructuralSignature rs-Eq
  pos37-dss-Eq = go (scopedSigOf sc-Eq) (scopedEqOf sc-Eq)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Eq}}) →
              SC.Scoped.scopeCheckSignature rs-Eq ≡ Right sig →
              DependentStructuralSignature rs-Eq
      go sig refl =
        let pe : PosRankEvidence rs-Eq sig
            pe = preValue (MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ []))
                   (fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}})
                                      (flMore (flMore (flMore (flMore _)))) → refl })
            @0 covTyRefl : CoveredWfType {{SC.buildGlobals rs-Eq}} {{sig}} (sing sig) CtxEmpty
                             (getType {{SC.buildGlobals rs-Eq}} sig (⟨ "eqRefl" ⟩ inHere))
            covTyRefl =
              covWfPi10 {{SC.buildGlobals rs-Eq}} {{sig}} (covWfSet0 {{SC.buildGlobals rs-Eq}} {{sig}})
                (covWfPi00 {{SC.buildGlobals rs-Eq}} {{sig}}
                  (covWfVarSet0 {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ inHere) refl)
                  (covWfData0 {{SC.buildGlobals rs-Eq}} {{sig}} refl
                    (ConC.cons {{SC.buildGlobals rs-Eq}} {{sig}}
                      (chkVarFast {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                      (ConC.cons {{SC.buildGlobals rs-Eq}} {{sig}}
                        (chkVarFast {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                        (ConC.nil {{SC.buildGlobals rs-Eq}} {{sig}} {rs = sing sig})))
                    (ConC.cons {{SC.buildGlobals rs-Eq}} {{sig}}
                      (chkVarFast {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                      (ConC.nil {{SC.buildGlobals rs-Eq}} {{sig}} {rs = sing sig}))))
            @0 covTySym : CoveredWfType {{SC.buildGlobals rs-Eq}} {{sig}} (sing sig) CtxEmpty
                            (getType {{SC.buildGlobals rs-Eq}} sig (⟨ "eqSym" ⟩ (inThere inHere)))
            covTySym =
              covWfPi10 {{SC.buildGlobals rs-Eq}} {{sig}} (covWfSet0 {{SC.buildGlobals rs-Eq}} {{sig}})
                (covWfPi00 {{SC.buildGlobals rs-Eq}} {{sig}}
                  (covWfVarSet0 {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ inHere) refl)
                  (covWfPi00 {{SC.buildGlobals rs-Eq}} {{sig}}
                    (covWfVarSet0 {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl)
                    (covWfPi00 {{SC.buildGlobals rs-Eq}} {{sig}}
                      (covWfData0 {{SC.buildGlobals rs-Eq}} {{sig}} refl
                        (ConC.cons {{SC.buildGlobals rs-Eq}} {{sig}}
                          (chkVarFast {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                          (ConC.cons {{SC.buildGlobals rs-Eq}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-Eq}} {{sig}} {rs = sing sig})))
                        (ConC.cons {{SC.buildGlobals rs-Eq}} {{sig}}
                          (chkVarFast {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ inHere) refl refl)
                          (ConC.nil {{SC.buildGlobals rs-Eq}} {{sig}} {rs = sing sig})))
                      (covWfData0 {{SC.buildGlobals rs-Eq}} {{sig}} refl
                        (ConC.cons {{SC.buildGlobals rs-Eq}} {{sig}}
                          (chkVarFast {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ (inThere (inThere (inThere inHere)))) refl refl)
                          (ConC.cons {{SC.buildGlobals rs-Eq}} {{sig}}
                            (chkVarFast {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ (inThere inHere)) refl refl)
                            (ConC.nil {{SC.buildGlobals rs-Eq}} {{sig}} {rs = sing sig})))
                        (ConC.cons {{SC.buildGlobals rs-Eq}} {{sig}}
                          (chkVarFast {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ (inThere (inThere inHere))) refl refl)
                          (ConC.nil {{SC.buildGlobals rs-Eq}} {{sig}} {rs = sing sig}))))))
        in dss-transport sc-Eq sig (scopedSig-eq sc-Eq sig refl)
             pe
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    structuralIndexedDatatype {{SC.buildGlobals rs-Eq}} {{sig}}
                      (parTel-set0AndEl {{SC.buildGlobals rs-Eq}} {{sig}})
                      (covSort0 {{SC.buildGlobals rs-Eq}} {{sig}})
                      (stVarSet0 (⟨ _ ⟩ (inThere inHere)) refl stEmpty)
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-Eq}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) body refl →
                    rankBoundedTerm-complete {{SC.buildGlobals rs-Eq}} {{sig}} body refl
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    structuralIndexedCon {{SC.buildGlobals rs-Eq}} {{sig}}
                      stbEmpty nspstEmpty
                      (single-conIndex-covered {{SC.buildGlobals rs-Eq}} {{sig}}
                        (chkVarFast {{SC.buildGlobals rs-Eq}} {{sig}} (⟨ _ ⟩ inHere) refl refl))
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyRefl
                      ((fuelOfNat 8 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl }) ,
                       fst covTyRefl , chkLSuc {{SC.buildGlobals rs-Eq}} {{sig}} (chkLZero {{SC.buildGlobals rs-Eq}} {{sig}}))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covTySym
                      ((fuelOfNat 10 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))) → fromRight-ok _ refl }) ,
                       fst covTySym , chkLSuc {{SC.buildGlobals rs-Eq}} {{sig}} (chkLZero {{SC.buildGlobals rs-Eq}} {{sig}}))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (dteAcyclic id (fromJust-ok (GSC.recognizeAcyclicDefinitions rs-Eq sig id) refl))

@0 pos38-Eq-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Eq)
pos38-Eq-checkRaw = dependent-signature-complete pos37-dss-Eq

@0 pos39-Eq-verify : EventuallyDep (verify rs-Eq)
pos39-Eq-verify = dependent-verify-complete pos37-dss-Eq
