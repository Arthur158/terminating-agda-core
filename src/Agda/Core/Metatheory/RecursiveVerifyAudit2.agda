{-# OPTIONS --erasure #-}

-- | Part VI/VII of C04: End-to-End `SourceRecursiveSignature → verify` Audit (Part 2: `even`/`odd` & `mul`).
--
-- Companion to `RecursiveVerifyAudit.agda` (`countdown`, `add`, `addRight`, P37–P45).
-- Proves full `SourceRecursiveSignature → checkRawSignature → verify` for:
--   4. Mutual `even` / `odd` (`Nat → Bool`, P46–P48)
--   5. Multi-stratum `add` + `mul` (`Nat → Nat → Nat`, P49–P51)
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
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.SignatureCoverage
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.DefinitionRankCompleteness
import Agda.Core.Metatheory.PositivityGraph as PG
import Agda.Core.Metatheory.GeneralPositivityRank as GPR
open import Agda.Core.Metatheory.ConstructorIndexCompleteness
import Agda.Core.Metatheory.DefinitionDependencies as DD
import Agda.Core.Metatheory.GraphStructuralCoverage as GSC
import Agda.Core.Metatheory.SourceStructuralDescent as SSD
import Agda.Core.Metatheory.SourceStructuralRecursion as SSR
import Agda.Core.Metatheory.SourceRecursionCoverage as SRV
open import Agda.Core.Metatheory.SourceRecursiveSignature
open import Agda.Core.Metatheory.StructuralSignature
import Agda.Core.Metatheory.DependentCompleteness as DC
open import Agda.Core.Metatheory.RecursiveProgramAudit

module Agda.Core.Metatheory.RecursiveVerifyAudit2 where

private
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

  @0 belowZero : ∀ {{@0 g : Globals}} {{@0 s : Signature}} {@0 α} {Γ : Context α} →
                 LC.Below Γ TLZero Zero TLZero
  belowZero {{g}} {{s}} =
    LC.bottom (⟨ sing s ⟩ (More {{None}} ⟨ refl ⟩)) (LC.at-zero (⟨ sing s ⟩ (More {{None}} ⟨ refl ⟩)))

  @0 covSort0 : ∀ {{@0 g : Globals}} {{@0 s : Signature}} {@0 α} {Γ : Context α} →
                CoveredSort (sing s) Γ (STyp TLZero)
  covSort0 {{g}} {{s}} =
    let chkZ : ∀ {@0 α} {Γ : Context α} → DC.Checks (sing s) Γ TLZero levelType
        chkZ = More {{None}} , λ { _ (More {{_}}) _ (FLeMore _) → fromRight-ok _ refl }
        formL : ∀ {@0 α} {Γ : Context α} → DC.Forms (sing s) Γ levelType
        formL = More {{None}} , λ { _ (More {{_}}) _ (FLeMore _) → fromRight-ok _ refl }
    in chkZ , formL , chkZ

  @0 covW64Wf : ∀ {{@0 g : Globals}} {{@0 s : Signature}} →
                CoveredWfType (sing s) CtxEmpty (El (STyp TLZero) (TPrimTy PTWord64))
  covW64Wf {{g}} {{s}} =
    fromJust-ok (InSigCov.recognizeSimpleWfType {{g}} {{s}} CtxEmpty (El (STyp TLZero) (TPrimTy PTWord64))) refl

  @0 chkZero : ∀ {{@0 g : Globals}} {{@0 s : Signature}} →
               DC.Checks (sing s) CtxEmpty TLZero levelType
  chkZero {{g}} {{s}} = More {{None}} , λ { _ (More {{_}}) _ (FLeMore _) → fromRight-ok _ refl }

  @0 srs-transport : ∀ {rs} (sc : RawSignatureScoped rs)
    (sig : Signature {{SC.buildGlobals rs}}) →
    scopedSigOf sc ≡ sig →
    (gsp : GPR.GeneralStructuralPositivity rs sig) →
    (∀ d → CoveredDatatype {{SC.buildGlobals rs}} {{sig}} (sing sig) d) →
    (let pr = fst (GPR.computePosRanks-general-val rs sig gsp)
     in ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f) →
    (let pr = fst (GPR.computePosRanks-general-val rs sig gsp)
     in ∀ d c → CoveredDataConstructor {{SC.buildGlobals rs}} {{sig}} (sing sig) pr d c) →
    (let pr = fst (GPR.computePosRanks-general-val rs sig gsp)
     in ∀ rn → CoveredRecord {{SC.buildGlobals rs}} {{sig}} (sing sig) pr rn) →
    (∀ f → CoveredDef {{SC.buildGlobals rs}} {{sig}} (sing sig) f) →
    (ord : DD.DefOrder rs sig) →
    (decArg : Nat → Index) →
    SSR.SourceRecDefs rs sig ord decArg →
    SourceRecursiveSignature rs
  srs-transport sc .(scopedSigOf sc) refl gsp dt dr cs rc df ord decArg hRec =
    sourceRecursiveSignature sc gsp dt dr cs rc df ord decArg hRec

------------------------------------------------------------------------
-- 4. Mutual `even` / `odd` (`Nat → Bool`): P46–P48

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
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn
            SRV.recognizeSourceRecIn SSD.lookupDC SSD.extendDCR

  @0 pos46-srs-evenOdd : SourceRecursiveSignature rs-evenOdd
  pos46-srs-evenOdd = go (scopedSigOf sc-evenOdd) (scopedEqOf sc-evenOdd)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-evenOdd}}) →
              SC.Scoped.scopeCheckSignature rs-evenOdd ≡ Right sig →
              SourceRecursiveSignature rs-evenOdd
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-evenOdd sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                           PG.ssptExtend (PG.sspData PG.anosNil PG.anosNil) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ 0 ∷ []) [] (0 ∷ 0 ∷ []))
                    (fromJust-ok (GSC.recognizeValidRanks rs-evenOdd sig _ (MkPosRanks (0 ∷ 0 ∷ []) [] (0 ∷ 0 ∷ []))) refl)
            prEq : fst (GPR.computePosRanks-general-val rs-evenOdd sig gsp) ≡ MkPosRanks (0 ∷ 0 ∷ []) [] (0 ∷ 0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-evenOdd} {sig = sig} (fuelOfNat 2)
                     (fst (snd (GPR.computePosRanks-general-val rs-evenOdd sig gsp)))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
            @0 covTyEven : CoveredWfType {{SC.buildGlobals rs-evenOdd}} {{sig}} (sing sig) CtxEmpty
                             (getType {{SC.buildGlobals rs-evenOdd}} sig (⟨ "even" ⟩ inHere))
            covTyEven =
              (fuelOfNat 6 , λ { (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                                 (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                                 (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))
                                 (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) → fromRight-ok _ refl }) ,
              snd (covW64Wf {{SC.buildGlobals rs-evenOdd}} {{sig}})
        in srs-transport sc-evenOdd sig (scopedSig-eq sc-evenOdd sig refl)
             gsp
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDatatype {{SC.buildGlobals rs-evenOdd}} {{sig}}
                      covTelEmpty (covSort0 {{SC.buildGlobals rs-evenOdd}} {{sig}}) covTelEmpty
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDatatype {{SC.buildGlobals rs-evenOdd}} {{sig}}
                      covTelEmpty (covSort0 {{SC.buildGlobals rs-evenOdd}} {{sig}}) covTelEmpty
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-evenOdd}} {{sig}} pr f) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-evenOdd}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-evenOdd}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) }))
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-evenOdd}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-evenOdd}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-evenOdd}} {{sig}}
                      (covTelBExtend refl
                        ((fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (More {{More {{More {{More {{_}}}}}}}})
                                            (FLeMore (FLeMore (FLeMore (FLeMore _)))) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → fromRight-ok _ refl }) ,
                         snd (covW64Wf {{SC.buildGlobals rs-evenOdd}} {{sig}}))
                        (belowZero {{SC.buildGlobals rs-evenOdd}} {{sig}})
                        covTelBEmpty)
                      (cspTelExtend (cspGeneral (fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → fromRight-ok _ refl })) cspTelEmpty)
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-evenOdd}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-evenOdd}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-evenOdd}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-evenOdd}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-evenOdd}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyEven
                      ((fuelOfNat 8 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl }) ,
                       fst covTyEven , chkZero {{SC.buildGlobals rs-evenOdd}} {{sig}})
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covTyEven
                      ((fuelOfNat 8 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl }) ,
                       fst covTyEven , chkZero {{SC.buildGlobals rs-evenOdd}} {{sig}})
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (λ _ → 0) (λ _ → Zero)
             (fromJust-ok (SRV.recognizeSourceRecDefs rs-evenOdd sig (λ _ → 0) (λ _ → Zero)) refl)

@0 pos47-evenOdd-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-evenOdd)
pos47-evenOdd-checkRaw = sourceRecursive-signature-complete pos46-srs-evenOdd

@0 pos48-evenOdd-verify : EventuallyDep (verify rs-evenOdd)
pos48-evenOdd-verify = sourceRecursive-verify-complete pos46-srs-evenOdd

------------------------------------------------------------------------
-- 5. Multi-stratum `add` + `mul` (`Nat → Nat → Nat`): P49–P51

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
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn
            SRV.recognizeSourceRecIn SSD.lookupDC SSD.extendDCR

  @0 pos49-srs-mul : SourceRecursiveSignature rs-mul
  pos49-srs-mul = go (scopedSigOf sc-mul) (scopedEqOf sc-mul)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-mul}}) →
              SC.Scoped.scopeCheckSignature rs-mul ≡ Right sig →
              SourceRecursiveSignature rs-mul
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-mul sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                           PG.ssptExtend (PG.sspData PG.anosNil PG.anosNil) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ []))
                    (fromJust-ok (GSC.recognizeValidRanks rs-mul sig _ (MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ []))) refl)
            prEq : fst (GPR.computePosRanks-general-val rs-mul sig gsp) ≡ MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-mul} {sig = sig} (fuelOfNat 2)
                     (fst (snd (GPR.computePosRanks-general-val rs-mul sig gsp)))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
            @0 covTyAdd : CoveredWfType {{SC.buildGlobals rs-mul}} {{sig}} (sing sig) CtxEmpty
                            (getType {{SC.buildGlobals rs-mul}} sig (⟨ "add" ⟩ inHere))
            covTyAdd =
              (fuelOfNat 8 , λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                                 (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                                 (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                                 (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl }) ,
              snd (covW64Wf {{SC.buildGlobals rs-mul}} {{sig}})
        in srs-transport sc-mul sig (scopedSig-eq sc-mul sig refl)
             gsp
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDatatype {{SC.buildGlobals rs-mul}} {{sig}}
                      covTelEmpty (covSort0 {{SC.buildGlobals rs-mul}} {{sig}}) covTelEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-mul}} {{sig}} pr f) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-mul}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-mul}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) }))
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-mul}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-mul}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-mul}} {{sig}}
                      (covTelBExtend refl
                        ((fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (More {{More {{More {{More {{_}}}}}}}})
                                            (FLeMore (FLeMore (FLeMore (FLeMore _)))) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → fromRight-ok _ refl }) ,
                         snd (covW64Wf {{SC.buildGlobals rs-mul}} {{sig}}))
                        (belowZero {{SC.buildGlobals rs-mul}} {{sig}})
                        covTelBEmpty)
                      (cspTelExtend (cspGeneral (fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → fromRight-ok _ refl })) cspTelEmpty)
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-mul}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTyAdd
                      ((fuelOfNat 9 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))) → fromRight-ok _ refl }) ,
                       fst covTyAdd , chkZero {{SC.buildGlobals rs-mul}} {{sig}})
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covTyAdd
                      ((fuelOfNat 10 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))) → fromRight-ok _ refl }) ,
                       fst covTyAdd , chkZero {{SC.buildGlobals rs-mul}} {{sig}})
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             id (λ _ → Zero)
             (fromJust-ok (SRV.recognizeSourceRecDefs rs-mul sig id (λ _ → Zero)) refl)

@0 pos50-mul-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-mul)
pos50-mul-checkRaw = sourceRecursive-signature-complete pos49-srs-mul

@0 pos51-mul-verify : EventuallyDep (verify rs-mul)
pos51-mul-verify = sourceRecursive-verify-complete pos49-srs-mul
