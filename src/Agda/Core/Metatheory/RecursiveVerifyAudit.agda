{-# OPTIONS --erasure #-}

-- | Part VI/VII of C04: End-to-End `SourceRecursiveSignature → checkRawSignature → verify` Audit (Part 1).
--
-- Exercises the COMPLETE pipeline from raw recursive declarations through
-- independent scope checking, general Bellman-Ford positivity, structural
-- rank bounding, purely syntactic `SourceRecDefs` recognition, production
-- call extraction & termination checking, `checkRawSignature`, and the
-- public `verify` entrypoint for 3 recursive source programs (P37–P45;
-- see `RecursiveVerifyAudit2.agda` for `even`/`odd` & `mul`, P46–P51):
--
--   1. `countdown` (`Nat → Nat`, arg 0) — `srs`, `checkRawSignature`, `verify`
--   2. `add` (`Nat → Nat → Nat`, arg 0) — `srs`, `checkRawSignature`, `verify`
--   3. `addRight` (`Nat → Nat → Nat`, arg 1) — `srs`, `checkRawSignature`, `verify`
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

module Agda.Core.Metatheory.RecursiveVerifyAudit where

------------------------------------------------------------------------
-- Shared Helpers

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
        chkZ = More {{None}} , λ { _ (More {{_}}) _ (FLeMore _) → _ , refl }
        formL : ∀ {@0 α} {Γ : Context α} → DC.Forms (sing s) Γ levelType
        formL = More {{None}} , λ { _ (More {{_}}) _ (FLeMore _) → _ , refl }
    in chkZ , formL , chkZ

  @0 covW64Wf : ∀ {{@0 g : Globals}} {{@0 s : Signature}} →
                CoveredWfType (sing s) CtxEmpty (El (STyp TLZero) (TPrimTy PTWord64))
  covW64Wf {{g}} {{s}} =
    fromJust-ok (InSigCov.recognizeSimpleWfType {{g}} {{s}} CtxEmpty (El (STyp TLZero) (TPrimTy PTWord64))) refl

  @0 chkZero : ∀ {{@0 g : Globals}} {{@0 s : Signature}} →
               DC.Checks (sing s) CtxEmpty TLZero levelType
  chkZero {{g}} {{s}} = More {{None}} , λ { _ (More {{_}}) _ (FLeMore _) → _ , refl }

  -- Transport `SourceRecursiveSignature` along `scopedSigOf sc ≡ sig`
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
-- 1. `countdown` (`Nat → Nat`, arg 0): P37–P39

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

  -- P37: Full `SourceRecursiveSignature` for `countdown`!
  @0 pos37-srs-countdown : SourceRecursiveSignature rs-countdown
  pos37-srs-countdown = go (scopedSigOf sc-countdown) (scopedEqOf sc-countdown)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-countdown}}) →
              SC.Scoped.scopeCheckSignature rs-countdown ≡ Right sig →
              SourceRecursiveSignature rs-countdown
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-countdown sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                           PG.ssptExtend (PG.sspData PG.anosNil PG.anosNil) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] (0 ∷ []))
                    (fromJust-ok (GSC.recognizeValidRanks rs-countdown sig _ (MkPosRanks (0 ∷ []) [] (0 ∷ []))) refl)
            prEq : fst (GPR.computePosRanks-general-val rs-countdown sig gsp) ≡ MkPosRanks (0 ∷ []) [] (0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-countdown} {sig = sig} (fuelOfNat 2)
                     (fst (snd (GPR.computePosRanks-general-val rs-countdown sig gsp)))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
            @0 covTy : CoveredWfType {{SC.buildGlobals rs-countdown}} {{sig}} (sing sig) CtxEmpty
                         (getType {{SC.buildGlobals rs-countdown}} sig (⟨ "countdown" ⟩ inHere))
            covTy =
              (fuelOfNat 6 , λ { (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                                 (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                                 (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))
                                 (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) → fromRight-ok _ refl }) ,
              snd (covW64Wf {{SC.buildGlobals rs-countdown}} {{sig}})
        in srs-transport sc-countdown sig (scopedSig-eq sc-countdown sig refl)
             gsp
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDatatype {{SC.buildGlobals rs-countdown}} {{sig}}
                      covTelEmpty (covSort0 {{SC.buildGlobals rs-countdown}} {{sig}}) covTelEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-countdown}} {{sig}} pr f) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-countdown}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) }))
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-countdown}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-countdown}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-countdown}} {{sig}}
                      (covTelBExtend refl
                        ((fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (More {{More {{More {{More {{_}}}}}}}})
                                            (FLeMore (FLeMore (FLeMore (FLeMore _)))) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → fromRight-ok _ refl }) ,
                         snd (covW64Wf {{SC.buildGlobals rs-countdown}} {{sig}}))
                        (belowZero {{SC.buildGlobals rs-countdown}} {{sig}})
                        covTelBEmpty)
                      (cspTelExtend (cspGeneral (fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → fromRight-ok _ refl })) cspTelEmpty)
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-countdown}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covTy
                      ((fuelOfNat 8 ,
                        λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl }) ,
                       fst covTy , chkZero {{SC.buildGlobals rs-countdown}} {{sig}})
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ _ → 0) (λ _ → Zero)
             (fromJust-ok (SRV.recognizeSourceRecDefs rs-countdown sig (λ _ → 0) (λ _ → Zero)) refl)

-- P38–P39: `checkRawSignature` & FULL public `verify` for `countdown`!
@0 pos38-countdown-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-countdown)
pos38-countdown-checkRaw = sourceRecursive-signature-complete pos37-srs-countdown

@0 pos39-countdown-verify : EventuallyDep (verify rs-countdown)
pos39-countdown-verify = sourceRecursive-verify-complete pos37-srs-countdown

------------------------------------------------------------------------
-- 2. `add` (`Nat → Nat → Nat`, arg 0): P40–P42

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

  -- P40: Full `SourceRecursiveSignature` for `add`!
  @0 pos40-srs-add : SourceRecursiveSignature rs-add
  pos40-srs-add = go (scopedSigOf sc-add) (scopedEqOf sc-add)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-add}}) →
              SC.Scoped.scopeCheckSignature rs-add ≡ Right sig →
              SourceRecursiveSignature rs-add
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-add sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                           PG.ssptExtend (PG.sspData PG.anosNil PG.anosNil) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] (0 ∷ []))
                    (fromJust-ok (GSC.recognizeValidRanks rs-add sig _ (MkPosRanks (0 ∷ []) [] (0 ∷ []))) refl)
            prEq : fst (GPR.computePosRanks-general-val rs-add sig gsp) ≡ MkPosRanks (0 ∷ []) [] (0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-add} {sig = sig} (fuelOfNat 2)
                     (fst (snd (GPR.computePosRanks-general-val rs-add sig gsp)))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
            @0 covTy : CoveredWfType {{SC.buildGlobals rs-add}} {{sig}} (sing sig) CtxEmpty
                         (getType {{SC.buildGlobals rs-add}} sig (⟨ "add" ⟩ inHere))
            covTy =
              (fuelOfNat 8 , λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                                 (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                                 (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                                 (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl }) ,
              snd (covW64Wf {{SC.buildGlobals rs-add}} {{sig}})
        in srs-transport sc-add sig (scopedSig-eq sc-add sig refl)
             gsp
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDatatype {{SC.buildGlobals rs-add}} {{sig}}
                      covTelEmpty (covSort0 {{SC.buildGlobals rs-add}} {{sig}}) covTelEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-add}} {{sig}} pr f) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-add}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) }))
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-add}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-add}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-add}} {{sig}}
                      (covTelBExtend refl
                        ((fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (More {{More {{More {{More {{_}}}}}}}})
                                            (FLeMore (FLeMore (FLeMore (FLeMore _)))) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → fromRight-ok _ refl }) ,
                         snd (covW64Wf {{SC.buildGlobals rs-add}} {{sig}}))
                        (belowZero {{SC.buildGlobals rs-add}} {{sig}})
                        covTelBEmpty)
                      (cspTelExtend (cspGeneral (fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → fromRight-ok _ refl })) cspTelEmpty)
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-add}} {{sig}} {rs = sing sig} ixEmpty)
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
                       fst covTy , chkZero {{SC.buildGlobals rs-add}} {{sig}})
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ _ → 0) (λ _ → Zero)
             (fromJust-ok (SRV.recognizeSourceRecDefs rs-add sig (λ _ → 0) (λ _ → Zero)) refl)

-- P41–P42: `checkRawSignature` & FULL public `verify` for `add`!
@0 pos41-add-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-add)
pos41-add-checkRaw = sourceRecursive-signature-complete pos40-srs-add

@0 pos42-add-verify : EventuallyDep (verify rs-add)
pos42-add-verify = sourceRecursive-verify-complete pos40-srs-add

------------------------------------------------------------------------
-- 3. `addRight` (`Nat → Nat → Nat`, arg 1): P43–P45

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

  -- P43: Full `SourceRecursiveSignature` for `addRight` (decreasing on 2nd arg `Suc Zero`)!
  @0 pos43-srs-addRight : SourceRecursiveSignature rs-addRight
  pos43-srs-addRight = go (scopedSigOf sc-addRight) (scopedEqOf sc-addRight)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-addRight}}) →
              SC.Scoped.scopeCheckSignature rs-addRight ≡ Right sig →
              SourceRecursiveSignature rs-addRight
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-addRight sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                           PG.ssptExtend (PG.sspData PG.anosNil PG.anosNil) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] (0 ∷ []))
                    (fromJust-ok (GSC.recognizeValidRanks rs-addRight sig _ (MkPosRanks (0 ∷ []) [] (0 ∷ []))) refl)
            prEq : fst (GPR.computePosRanks-general-val rs-addRight sig gsp) ≡ MkPosRanks (0 ∷ []) [] (0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-addRight} {sig = sig} (fuelOfNat 2)
                     (fst (snd (GPR.computePosRanks-general-val rs-addRight sig gsp)))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
            @0 covTy : CoveredWfType {{SC.buildGlobals rs-addRight}} {{sig}} (sing sig) CtxEmpty
                         (getType {{SC.buildGlobals rs-addRight}} sig (⟨ "addRight" ⟩ inHere))
            covTy =
              (fuelOfNat 8 , λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                                 (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                                 (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                                 (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → fromRight-ok _ refl }) ,
              snd (covW64Wf {{SC.buildGlobals rs-addRight}} {{sig}})
        in srs-transport sc-addRight sig (scopedSig-eq sc-addRight sig refl)
             gsp
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDatatype {{SC.buildGlobals rs-addRight}} {{sig}}
                      covTelEmpty (covSort0 {{SC.buildGlobals rs-addRight}} {{sig}}) covTelEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-addRight}} {{sig}} pr f) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) body refl →
                      rankBoundedTerm-complete {{SC.buildGlobals rs-addRight}} {{sig}} body refl
                  ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) }))
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-addRight}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-addRight}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-addRight}} {{sig}}
                      (covTelBExtend refl
                        ((fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (More {{More {{More {{More {{_}}}}}}}})
                                            (FLeMore (FLeMore (FLeMore (FLeMore _)))) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → fromRight-ok _ refl }) ,
                         snd (covW64Wf {{SC.buildGlobals rs-addRight}} {{sig}}))
                        (belowZero {{SC.buildGlobals rs-addRight}} {{sig}})
                        covTelBEmpty)
                      (cspTelExtend (cspGeneral (fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → fromRight-ok _ refl })) cspTelEmpty)
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-addRight}} {{sig}} {rs = sing sig} ixEmpty)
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
                       fst covTy , chkZero {{SC.buildGlobals rs-addRight}} {{sig}})
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ _ → 0) (λ _ → Suc Zero)
             (fromJust-ok (SRV.recognizeSourceRecDefs rs-addRight sig (λ _ → 0) (λ _ → Suc Zero)) refl)

-- P44–P45: `checkRawSignature` & FULL public `verify` for `addRight`!
@0 pos44-addRight-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-addRight)
pos44-addRight-checkRaw = sourceRecursive-signature-complete pos43-srs-addRight

@0 pos45-addRight-verify : EventuallyDep (verify rs-addRight)
pos45-addRight-verify = sourceRecursive-verify-complete pos43-srs-addRight
