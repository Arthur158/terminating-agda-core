{-# OPTIONS --erasure #-}

-- | Mechanized audit for C02 structural whole-program completeness (Section 16).
--
-- Demonstrates non-vacuity and regression coverage across:
--   - 25 positive mechanized examples, INCLUDING 5 end-to-end structural
--     whole-program witnesses (4 NONEMPTY `StructuralDefOnlySignature` witnesses:
--     axiom, constant, identity, two-definition signature; plus full
--     `StructuralSignature` witness) flowing through:
--       `Structural*Signature` → `SupportedRawSignature` → `checkRawSignature-complete`
--       → `verify-complete` (`EventuallyDep (verify rs)`) + `recheck-complete-supported`
--       + `checkPipeline-complete-supported` + `signatureBudget-sufficient`,
--   - 12 negative mechanized examples (rank-exceeding definition, 1-/2-/3-node
--     strict positivity cycles, unsolvability of strict cycles, higher-rank
--     datatype/record positivity rejection, coinductive+eta record rejection,
--     recognizer rejections, axiom recheck permanent failure).
--
-- Combined with `RawScopeCompletenessAudit` (20 positive, 15 negative):
-- **45 positive** and **27 negative** mechanized examples!
--
-- Zero postulates, zero holes, zero unsafe pragmas.
module Agda.Core.Metatheory.StructuralSignatureAudit where

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Positivity
open import Agda.Core.Rules.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.Checkers.Positivity
open import Agda.Core.Checkers.WellFormed
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection using (checkCore)
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws
open import Agda.Core.Reflection.CheckedPipeline

open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.DependentCompleteness as DC
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.SignatureCoverage
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.DefinitionRankCompleteness
open import Agda.Core.Metatheory.PositivityRelaxation
import Agda.Core.Metatheory.PositivityGraph as PG
import Agda.Core.Metatheory.PositivityRankCompleteness as PRC
import Agda.Core.Metatheory.StructuralPositivity as SP
import Agda.Core.Metatheory.ConstructorIndexCompleteness as CIC
import Agda.Core.Metatheory.AcyclicTerminationCompleteness as ATC
open import Agda.Core.Metatheory.PublicVerifierCompleteness
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.StructuralSignatureCoverage

private
  set0 : RawType
  set0 = REl (RSTyp (RLSuc RLZero)) (RSort (RSTyp RLZero))

  tySet0 : RawTerm → RawType
  tySet0 t = REl (RSTyp RLZero) t

  tyW64 : RawType
  tyW64 = tySet0 (RPrimTy PTWord64)

  @0 scopedSig-eq : ∀ {rs : RawSignature} (h : RawSignatureScoped rs) (sig : Signature {{SC.buildGlobals rs}}) →
    SC.Scoped.scopeCheckSignature rs ≡ Right sig →
    scopedSigOf h ≡ sig
  scopedSig-eq h sig eq = right-inj (trans (sym (scopedEqOf h)) eq)
    where
      @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
      right-inj refl = refl

  @0 fromJust : ∀ {A : Set} (m : Maybe A) → Σ[ x ∈ A ] (m ≡ Just x) → A
  fromJust _ (x , _) = x

  @0 covSet0Wf : ∀ {{@0 g : Globals}} {{@0 s : Signature}} →
    CoveredWfType (sing s) CtxEmpty (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)))
  covSet0Wf {{g}} {{s}} =
    fromJust (InSigCov.recognizeSimpleWfType {{g}} {{s}} CtxEmpty (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)))) (_ , refl)

  @0 covW64Wf : ∀ {{@0 g : Globals}} {{@0 s : Signature}} →
    CoveredWfType (sing s) CtxEmpty (El (STyp TLZero) (TPrimTy PTWord64))
  covW64Wf {{g}} {{s}} =
    fromJust (InSigCov.recognizeSimpleWfType {{g}} {{s}} CtxEmpty (El (STyp TLZero) (TPrimTy PTWord64))) (_ , refl)

  @0 covW64PiWf : ∀ {{@0 g : Globals}} {{@0 s : Signature}} →
    CoveredWfType (sing s) CtxEmpty
      (El (STyp TLZero) (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64)) (El (STyp TLZero) (TPrimTy PTWord64))))
  covW64PiWf {{g}} {{s}} =
    let chkPi : DC.Checks (sing s) CtxEmpty
                  (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64)) (El (STyp TLZero) (TPrimTy PTWord64)))
                  (sortType (STyp TLZero))
        chkPi = fuelOfNat 6 , λ where
          (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}) (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) → _ , refl
        (_ , formS , levS) = covW64Wf {{g}} {{s}}
    in chkPi , formS , levS

  @0 covLitW64 : ∀ {{@0 g : Globals}} {{@0 s : Signature}} (n : Nat) →
    CoveredCheck (sing s) CtxEmpty (TLit (LWord64 n)) (El (STyp TLZero) (TPrimTy PTWord64))
  covLitW64 {{g}} {{s}} n =
    let chkL : DC.Checks (sing s) CtxEmpty (TLit (LWord64 n)) (El (STyp TLZero) (TPrimTy PTWord64))
        chkL = fuelOfNat 4 , λ where
          (More {{More {{More {{More {{_}}}}}}}}) (More {{More {{More {{More {{_}}}}}}}})
            (FLeMore (FLeMore (FLeMore (FLeMore _)))) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → _ , refl
        (formW , _ , _) = covW64Wf {{g}} {{s}}
        chkZ : DC.Checks (sing s) CtxEmpty TLZero levelType
        chkZ = More {{None}} , λ where
          _ (More {{_}}) _ (FLeMore _) → _ , refl
    in chkL , formW , chkZ

  opaque
    unfolding ScopeThings RScope

    @0 covIdW64 : ∀ {{@0 g : Globals}} {{@0 s : Signature}} →
      CoveredCheck (sing s) CtxEmpty (TLam "x" (TVar (⟨ "x" ⟩ inHere)))
        (El (STyp TLZero) (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64)) (El (STyp TLZero) (TPrimTy PTWord64))))
    covIdW64 {{g}} {{s}} =
      let chkId : DC.Checks (sing s) CtxEmpty (TLam "x" (TVar (⟨ "x" ⟩ inHere)))
                    (El (STyp TLZero) (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64)) (El (STyp TLZero) (TPrimTy PTWord64))))
          chkId = fuelOfNat 6 , λ where
            (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}) (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
              (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) → _ , refl
          (formPi , _ , _) = covW64PiWf {{g}} {{s}}
          chkZ : DC.Checks (sing s) CtxEmpty TLZero levelType
          chkZ = More {{None}} , λ where
            _ (More {{_}}) _ (FLeMore _) → _ , refl
      in chkId , formPi , chkZ

------------------------------------------------------------------------
-- PART A: NONEMPTY `StructuralDefOnlySignature` WITNESSES (P01–P08)

-- Helper: transport `StructuralDefOnlySignature` along `scopedSigOf sc ≡ sig`
@0 sdo-transport : ∀ {ds} (sc : RawSignatureScoped (MkRawSignature ds [] []))
  (sig : Signature {{SC.buildGlobals (MkRawSignature ds [] [])}}) →
  scopedSigOf sc ≡ sig →
  (let rs = MkRawSignature ds [] []
       pr = fst (PRC.computePosRanks-defOnly-val rs sig (noDataInEmpty {ds = ds}) (noRecInEmpty {ds = ds}))
   in ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f) →
  (∀ f → CoveredDef {{SC.buildGlobals (MkRawSignature ds [] [])}} {{sig}} (sing sig) f) →
  (∀ f → ATC.EdgeFreeDef (MkRawSignature ds [] []) sig f) →
  StructuralDefOnlySignature ds
sdo-transport sc .(scopedSigOf sc) refl dr df tm =
  structuralDefOnlySignature sc dr df tm

-- Witness 1 (NONEMPTY): Single axiom `A : Set₀`
ds-ax : List RawDefEntry
ds-ax = MkRawDefEntry "A" QOmega set0 RAxiomDef ∷ []

rs-ax : RawSignature
rs-ax = MkRawSignature ds-ax [] []

@0 scoped-ax : RawSignatureScoped rs-ax
scoped-ax = fromJust (recognizeRawSignatureScoped rs-ax) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab

  -- P01: Nonempty `StructuralDefOnlySignature` for single axiom!
  @0 sdo-ax : StructuralDefOnlySignature ds-ax
  sdo-ax = go (scopedSigOf scoped-ax) (scopedEqOf scoped-ax)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-ax}}) →
              SC.Scoped.scopeCheckSignature rs-ax ≡ Right sig →
              StructuralDefOnlySignature ds-ax
      go sig refl =
        sdo-transport scoped-ax sig (scopedSig-eq scoped-ax sig refl)
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ ()
             ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                 coveredDef (covSet0Wf {{SC.buildGlobals rs-ax}} {{sig}}) tt
             ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                 ATC.edgeFreeDef-axiom rs-ax sig (⟨ _ ⟩ inHere) refl (λ _ _ → refl) (λ _ → _ , refl)
             ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })

-- P02: End-to-end `checkRawSignature` completeness from `sdo-ax`
@0 pos02-ax-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-ax)
pos02-ax-checkRaw = structural-defOnly-complete sdo-ax

-- P03: End-to-end `verify` completeness from `sdo-ax` (ZERO operational `verify` assumptions!)
@0 pos03-ax-verify : EventuallyDep (verify rs-ax)
pos03-ax-verify = structural-defOnly-verify-complete sdo-ax

-- Witness 2 (NONEMPTY): Constant definition `c : Word64 = 42`
ds-c : List RawDefEntry
ds-c = MkRawDefEntry "c" QOmega tyW64 (RFunctionDef (RLit (LWord64 42))) ∷ []

rs-c : RawSignature
rs-c = MkRawSignature ds-c [] []

@0 scoped-c : RawSignatureScoped rs-c
scoped-c = fromJust (recognizeRawSignatureScoped rs-c) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab

  -- P04: Nonempty `StructuralDefOnlySignature` for constant definition!
  @0 sdo-c : StructuralDefOnlySignature ds-c
  sdo-c = go (scopedSigOf scoped-c) (scopedEqOf scoped-c)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-c}}) →
              SC.Scoped.scopeCheckSignature rs-c ≡ Right sig →
              StructuralDefOnlySignature ds-c
      go sig refl =
        sdo-transport scoped-c sig (scopedSig-eq scoped-c sig refl)
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ refl → rbtLit
             ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                 coveredDef (covW64Wf {{SC.buildGlobals rs-c}} {{sig}})
                            (covLitW64 {{SC.buildGlobals rs-c}} {{sig}} 42)
             ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                 ATC.edgeFreeDef-fun rs-c sig (⟨ _ ⟩ inHere) (TLit (LWord64 42)) refl
                   ATC.nfcLit (λ _ _ → refl) (λ _ → refl)
             ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })

-- P05: End-to-end `verify` completeness from `sdo-c`!
@0 pos05-c-verify : EventuallyDep (verify rs-c)
pos05-c-verify = structural-defOnly-verify-complete sdo-c

-- Witness 3 (NONEMPTY): Identity function `id : Word64 → Word64 = λ x → x`
ds-id : List RawDefEntry
ds-id = MkRawDefEntry "id" QOmega (tySet0 (RPi QOmega tyW64 tyW64)) (RFunctionDef (RLam (RVar 0))) ∷ []

rs-id : RawSignature
rs-id = MkRawSignature ds-id [] []

@0 scoped-id : RawSignatureScoped rs-id
scoped-id = fromJust (recognizeRawSignatureScoped rs-id) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab

  -- P06: Nonempty `StructuralDefOnlySignature` for identity function!
  @0 sdo-id : StructuralDefOnlySignature ds-id
  sdo-id = go (scopedSigOf scoped-id) (scopedEqOf scoped-id)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-id}}) →
              SC.Scoped.scopeCheckSignature rs-id ≡ Right sig →
              StructuralDefOnlySignature ds-id
      go sig refl =
        sdo-transport scoped-id sig (scopedSig-eq scoped-id sig refl)
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ refl → rbtLam rbtVar
             ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                 coveredDef (covW64PiWf {{SC.buildGlobals rs-id}} {{sig}})
                            (covIdW64 {{SC.buildGlobals rs-id}} {{sig}})
             ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                 ATC.edgeFreeDef-fun rs-id sig (⟨ _ ⟩ inHere)
                   (TLam "x" (TVar (⟨ "x" ⟩ inHere))) refl
                   (ATC.nfcLam ATC.nfcVar) (λ _ _ → refl) (λ _ → refl)
             ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })

-- P07: End-to-end `verify` completeness from `sdo-id`!
@0 pos07-id-verify : EventuallyDep (verify rs-id)
pos07-id-verify = structural-defOnly-verify-complete sdo-id

-- Witness 4 (NONEMPTY): Two-definition signature (`A : Set₀`, `c : Word64 = 7`)
ds-two : List RawDefEntry
ds-two = MkRawDefEntry "A" QOmega set0 RAxiomDef
       ∷ MkRawDefEntry "c" QOmega tyW64 (RFunctionDef (RLit (LWord64 7)))
       ∷ []

rs-two : RawSignature
rs-two = MkRawSignature ds-two [] []

@0 scoped-two : RawSignatureScoped rs-two
scoped-two = fromJust (recognizeRawSignatureScoped rs-two) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab

  -- P08: Nonempty 2-definition `StructuralDefOnlySignature` + `verify` completeness!
  @0 sdo-two : StructuralDefOnlySignature ds-two
  sdo-two = go (scopedSigOf scoped-two) (scopedEqOf scoped-two)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-two}}) →
              SC.Scoped.scopeCheckSignature rs-two ≡ Right sig →
              StructuralDefOnlySignature ds-two
      go sig refl =
        sdo-transport scoped-two sig (scopedSig-eq scoped-two sig refl)
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ ()
             ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) _ refl → rbtLit
             ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                 coveredDef (covSet0Wf {{SC.buildGlobals rs-two}} {{sig}}) tt
             ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                 coveredDef (covW64Wf {{SC.buildGlobals rs-two}} {{sig}})
                            (covLitW64 {{SC.buildGlobals rs-two}} {{sig}} 7)
             ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                 ATC.edgeFreeDef-axiom rs-two sig (⟨ _ ⟩ inHere) refl (λ _ _ → refl) (λ _ → _ , refl)
             ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                 ATC.edgeFreeDef-fun rs-two sig (⟨ _ ⟩ (inThere inHere)) (TLit (LWord64 7)) refl
                   ATC.nfcLit (λ _ _ → refl) (λ _ → refl)
             ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })

@0 pos08-two-verify : EventuallyDep (verify rs-two)
pos08-two-verify = structural-defOnly-verify-complete sdo-two

------------------------------------------------------------------------
-- PART B: FULL `StructuralSignature` & PUBLIC VERIFIER / PIPELINE TESTS (P09–P14)

rs-empty : RawSignature
rs-empty = MkRawSignature [] [] []

@0 scoped-empty : RawSignatureScoped rs-empty
scoped-empty = fromJust (recognizeRawSignatureScoped rs-empty) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab
            PG.collectAllDefPosEdges-val
            PG.collectAllDataPosEdges-syn
            PG.collectAllRecPosEdges-syn

  -- P09: Full `StructuralSignature` witness
  @0 ss-empty : StructuralSignature rs-empty
  ss-empty = structuralSignature
    scoped-empty
    (PRC.structuralPositivity-nonStrict rs-empty (scopedSigOf scoped-empty)
      (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) _ }) (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) }) allNil)
    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) _ })
    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })

-- P10: `signatureBudget-sufficient` on `ss-empty`
@0 pos10-budget-raw : SucceedsAt (SC.Scoped.checkRawSignature rs-empty) (signatureBudget ss-empty)
pos10-budget-raw = signatureBudget-sufficient ss-empty (signatureBudget ss-empty) (fl-refl (signatureBudget ss-empty))

-- P11: `signatureBudget-verify-sufficient` on `ss-empty`
@0 pos11-budget-verify : Σ[ a ∈ Accepted rs-empty (signatureBudget ss-empty) ] (verify rs-empty (signatureBudget ss-empty) ≡ Right a)
pos11-budget-verify = signatureBudget-verify-sufficient ss-empty (signatureBudget ss-empty) (fl-refl (signatureBudget ss-empty))

-- P12: `recheck-complete-supported` on `c : Word64 = 42` with identity pass
@0 pos12-recheck : EventuallyDep (λ fl → recheck rs-empty fl id (MkRawDefEntry "c" QOmega tyW64 (RFunctionDef (RLit (LWord64 42)))))
pos12-recheck = recheck-complete-supported rs-empty id "c" tyW64 (RLit (LWord64 42))
  (structuralDefOnly-to-supported sdo-c)
  (structuralDefOnly-to-supported sdo-c)

-- P13: `checkPipeline-complete-supported` on empty pipeline for `rs-id`
@0 pos13-pipeline-empty : EventuallyDep (λ fl → checkPipeline rs-id fl [])
pos13-pipeline-empty = checkPipeline-complete-supported rs-id [] (structuralDefOnly-to-supported sdo-id) supDone

-- P14: `checkPipeline-complete-supported-nat` on `rs-ax`
@0 pos14-pipeline-nat : EventuallyDepNat (λ fl → checkPipeline rs-ax fl [])
pos14-pipeline-nat = checkPipeline-complete-supported-nat rs-ax [] (structuralDefOnly-to-supported sdo-ax) supDone

------------------------------------------------------------------------
-- PART C: POSITIVITY RELAXATION, DEFINITION RANKS, SP, TERMINATION, COVERAGE (P15–P25)

private
  instance
    @0 igEmpty : Globals
    igEmpty = SC.buildGlobals rs-empty
    @0 sigEmpty : Signature
    sigEmpty = scopedSigOf scoped-empty

-- P15: `relaxPosRanks-converges-sum` on 1-step strict chain `D0 → D1` (strict)
@0 pos15-relax-chain1 :
  let edges = MkPosEdge (PNData 0) (PNData 1) True ∷ []
      init  = MkPosRanks (0 ∷ 0 ∷ []) [] []
      bound = MkPosRanks (1 ∷ 0 ∷ []) [] []
      fuel  = 0 ∷ 0 ∷ []
  in Σ[ pr' ∈ PosRanks ]
       (relaxPosRanks fuel edges init ≡ Right pr'
        × (ValidRanks edges pr' × RanksLe pr' bound))
pos15-relax-chain1 =
  relaxPosRanks-converges-sum (0 ∷ 0 ∷ []) (MkPosEdge (PNData 0) (PNData 1) True ∷ [])
    (MkPosRanks (0 ∷ 0 ∷ []) [] []) (MkPosRanks (1 ∷ 0 ∷ []) [] [])
    (allCons refl allNil) (allCons refl allNil) (refl , (refl , refl))
    (λ { (PNData 0) → refl ; (PNData 1) → refl ; (PNData (suc (suc _))) → refl ; (PNRec _) → refl ; (PNDef _) → refl })
    refl

-- P16: `relaxPosRanks-converges-sum` on 2-step strict chain `D0 → D1 → D2`
@0 pos16-relax-chain2 :
  let edges = MkPosEdge (PNData 0) (PNData 1) True ∷ MkPosEdge (PNData 1) (PNData 2) True ∷ []
      init  = MkPosRanks (0 ∷ 0 ∷ 0 ∷ []) [] []
      bound = MkPosRanks (2 ∷ 1 ∷ 0 ∷ []) [] []
      fuel  = 0 ∷ 0 ∷ 0 ∷ []
  in Σ[ pr' ∈ PosRanks ]
       (relaxPosRanks fuel edges init ≡ Right pr'
        × (ValidRanks edges pr' × RanksLe pr' bound))
pos16-relax-chain2 =
  relaxPosRanks-converges-sum (0 ∷ 0 ∷ 0 ∷ [])
    (MkPosEdge (PNData 0) (PNData 1) True ∷ MkPosEdge (PNData 1) (PNData 2) True ∷ [])
    (MkPosRanks (0 ∷ 0 ∷ 0 ∷ []) [] []) (MkPosRanks (2 ∷ 1 ∷ 0 ∷ []) [] [])
    (allCons refl (allCons refl allNil)) (allCons refl (allCons refl allNil)) (refl , (refl , refl))
    (λ { (PNData 0) → refl ; (PNData 1) → refl ; (PNData 2) → refl ; (PNData (suc (suc (suc _)))) → refl ; (PNRec _) → refl ; (PNDef _) → refl })
    refl

-- P17: `relaxPosRanks-converges-sum` on non-strict mutual cycle `D0 ↔ D1` (False edges converge to 0!)
@0 pos17-relax-nonstrict-cycle :
  let edges = MkPosEdge (PNData 0) (PNData 1) False ∷ MkPosEdge (PNData 1) (PNData 0) False ∷ []
      init  = MkPosRanks (0 ∷ 0 ∷ []) [] []
  in Σ[ pr' ∈ PosRanks ]
       (relaxPosRanks (0 ∷ 0 ∷ []) edges init ≡ Right pr'
        × (ValidRanks edges pr' × RanksLe pr' init))
pos17-relax-nonstrict-cycle =
  relaxPosRanks-converges-sum (0 ∷ 0 ∷ [])
    (MkPosEdge (PNData 0) (PNData 1) False ∷ MkPosEdge (PNData 1) (PNData 0) False ∷ [])
    (MkPosRanks (0 ∷ 0 ∷ []) [] []) (MkPosRanks (0 ∷ 0 ∷ []) [] [])
    (allCons refl (allCons refl allNil)) (allCons refl (allCons refl allNil)) (refl , (refl , refl))
    (ranksLe-refl (MkPosRanks (0 ∷ 0 ∷ []) [] [])) refl

-- P18: `relaxPosRanks-minimal` proves converged rank is ≤ any valid bound
@0 pos18-relax-minimal :
  let edges = MkPosEdge (PNData 0) (PNData 1) True ∷ []
      init  = MkPosRanks (0 ∷ 0 ∷ []) [] []
      hi    = MkPosRanks (5 ∷ 3 ∷ []) [] []
  in RanksLe (MkPosRanks (1 ∷ 0 ∷ []) [] []) hi
pos18-relax-minimal =
  relaxPosRanks-minimal (0 ∷ 0 ∷ []) (MkPosEdge (PNData 0) (PNData 1) True ∷ [])
    (MkPosRanks (0 ∷ 0 ∷ []) [] []) (MkPosRanks (1 ∷ 0 ∷ []) [] []) (MkPosRanks (5 ∷ 3 ∷ []) [] [])
    refl (allCons refl allNil)
    (λ { (PNData 0) → refl ; (PNData 1) → refl ; (PNData 2) → refl ; (PNData (suc (suc (suc _)))) → refl ; (PNRec _) → refl ; (PNDef _) → refl })

-- P19: `DefinitionRankCompleteness`: `rankBoundedTerm-sound`
@0 pos19-rankBounded-sound :
  termRankBounded (MkPosRanks [] [] []) 0 (TLam {α = mempty} "x" (TVar (⟨ "x" ⟩ inHere))) ≡ True
pos19-rankBounded-sound =
  rankBoundedTerm-sound {pr = MkPosRanks [] [] []} {r = 0}
    {t = TLam {α = mempty} "x" (TVar (⟨ "x" ⟩ inHere))}
    (rbtLam rbtVar)

-- P20: `DefinitionRankCompleteness`: `checkWfDefRank-fuel-independent` on `rs-c`
opaque
  unfolding ScopeThings SC.listToScope

  cName : NameIn (Globals.defScope (SC.buildGlobals rs-c))
  cName = ⟨ "c" ⟩ inHere

@0 pos20-defRank-fuel-indep :
  ∀ fl₁ fl₂ →
  runTCM {{SC.buildGlobals rs-c}} {{scopedSigOf scoped-c}}
         (checkWfDefRank {{SC.buildGlobals rs-c}} {{scopedSigOf scoped-c}} (MkPosRanks [] [] (0 ∷ [])) cName)
         (MkTCEnv (sing (scopedSigOf scoped-c)) fl₁)
  ≡ runTCM {{SC.buildGlobals rs-c}} {{scopedSigOf scoped-c}}
           (checkWfDefRank {{SC.buildGlobals rs-c}} {{scopedSigOf scoped-c}} (MkPosRanks [] [] (0 ∷ [])) cName)
           (MkTCEnv (sing (scopedSigOf scoped-c)) fl₂)
pos20-defRank-fuel-indep =
  checkWfDefRank-fuel-independent {{SC.buildGlobals rs-c}} {{scopedSigOf scoped-c}}
    {rs = sing (scopedSigOf scoped-c)}
    (MkPosRanks [] [] (0 ∷ [])) cName

-- P21: `StructuralPositivity`: `checkNoOccFast-sound` on `TPi` over `TPrimTy PTWord64`
@0 pos21-sp-noOcc-pi :
  Σ[ p ∈ NoOcc (MkPosRanks [] [] []) 0 CtxEmpty (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64)) (El (STyp TLZero) (TPrimTy PTWord64))) ]
    (checkNoOccFast (MkPosRanks [] [] []) 0 CtxEmpty (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64)) (El (STyp TLZero) (TPrimTy PTWord64))) ≡ Just p)
pos21-sp-noOcc-pi = SP.checkNoOccFast-sound (SP.noPi SP.noPrimTy SP.noPrimTy)

-- P22: `AcyclicTerminationCompleteness`: `acyclic-isTerminatingGraph` on 2-edge acyclic chain `2 → 1 → 0`
@0 pos22-acyclic-term :
  let e1 = MkCallEdge 2 (Suc Zero) 1 []
      e2 = MkCallEdge 1 (Suc Zero) 0 []
  in isTerminatingGraph (e1 ∷ e2 ∷ []) ≡ True
pos22-acyclic-term =
  ATC.acyclic-isTerminatingGraph rs-empty sigEmpty id
    (MkCallEdge 2 (Suc Zero) 1 [] ∷ MkCallEdge 1 (Suc Zero) 0 [] ∷ [])
    (allCons refl (allCons refl allNil))

-- P23: `AcyclicTerminationCompleteness`: `compEdge-preserves-acyclic`
@0 pos23-acyclic-comp :
  ATC.AcyclicEdge rs-empty sigEmpty id
    (compEdge (MkCallEdge 1 (Suc Zero) 0 []) (MkCallEdge 2 (Suc Zero) 1 []))
pos23-acyclic-comp =
  ATC.compEdge-preserves-acyclic rs-empty sigEmpty id
    (MkCallEdge 2 (Suc Zero) 1 []) (MkCallEdge 1 (Suc Zero) 0 []) refl refl refl

-- P24: `ConstructorIndexCompleteness`: `nonIndexed-conIndices-covered` → `Spine`
@0 pos24-con-indices :
  CIC.CoveredConIndices (sing sigEmpty) CtxEmpty TSNil EmptyTel
pos24-con-indices = CIC.nonIndexed-conIndices-covered

-- P25: `StructuralSignatureCoverage`: pure recognizer `recognizeNoFunCallsTerm` on `TLam "x" (TVar 0)`
@0 pos25-recognize-nfc :
  Σ[ h ∈ ATC.NoFunCallsTerm rs-empty sigEmpty (TLam {α = mempty} "x" (TVar (⟨ "x" ⟩ inHere))) ]
    (ForSig.recognizeNoFunCallsTerm rs-empty sigEmpty (TLam {α = mempty} "x" (TVar (⟨ "x" ⟩ inHere))) ≡ Just h)
pos25-recognize-nfc = _ , refl

------------------------------------------------------------------------
-- PART D: NEGATIVE REGRESSION EXAMPLES (N01–N12)

-- N01: 1-node strict self-cycle `D0 → D0` (True) has NO valid ranks
@0 neg01-self-cycle-unsolvable :
  ∀ pr → ValidRanks (MkPosEdge (PNData 0) (PNData 0) True ∷ []) pr → ⊥
neg01-self-cycle-unsolvable _ =
  strict-cycle-no-valid-ranks (ppStep elemHere ppNil)

-- N02: `relaxPosRanks` ALWAYS rejects 1-node strict self-cycle at any fuel
@0 neg02-relax-rejects-self-cycle :
  ∀ fuel pr → Σ[ err ∈ String ] (relaxPosRanks fuel (MkPosEdge (PNData 0) (PNData 0) True ∷ []) pr ≡ Left err)
neg02-relax-rejects-self-cycle =
  relaxPosRanks-rejects-strict-cycle (ppStep elemHere ppNil)

-- N03: `relaxPosRanks` ALWAYS rejects 2-node strict cycle `D0 → D1 → D0`
@0 neg03-relax-rejects-2cycle :
  let edges = MkPosEdge (PNData 0) (PNData 1) True ∷ MkPosEdge (PNData 1) (PNData 0) False ∷ []
  in ∀ fuel pr → Σ[ err ∈ String ] (relaxPosRanks fuel edges pr ≡ Left err)
neg03-relax-rejects-2cycle =
  relaxPosRanks-rejects-strict-cycle (ppStep elemHere (ppStep (elemThere elemHere) ppNil))

-- N04: `relaxPosRanks` ALWAYS rejects 3-node mixed strict cycle `D0 → D1 → D2 → D0`
@0 neg04-relax-rejects-3cycle :
  let edges = MkPosEdge (PNData 0) (PNData 1) False
            ∷ MkPosEdge (PNData 1) (PNData 2) True
            ∷ MkPosEdge (PNData 2) (PNData 0) False
            ∷ []
  in ∀ fuel pr → Σ[ err ∈ String ] (relaxPosRanks fuel edges pr ≡ Left err)
neg04-relax-rejects-3cycle =
  relaxPosRanks-rejects-strict-cycle
    (ppStep elemHere (ppStep (elemThere elemHere) (ppStep (elemThere (elemThere elemHere)) ppNil)))

-- N05: `checkWfDefRank-rejects-unbounded` permanently rejects definition exceeding its rank!
ds-unb : List RawDefEntry
ds-unb = MkRawDefEntry "a" QOmega tyW64 (RFunctionDef (RLit (LWord64 1)))
       ∷ MkRawDefEntry "b" QOmega tyW64 (RFunctionDef (RDef 0))
       ∷ []

rs-unb : RawSignature
rs-unb = MkRawSignature ds-unb [] []

@0 scoped-unb : RawSignatureScoped rs-unb
scoped-unb = fromJust (recognizeRawSignatureScoped rs-unb) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.lookupDefTab
            SC.Scoped.buildDataTab SC.Scoped.buildAllConTab SC.Scoped.buildRecTab

  bName-unb : NameIn (Globals.defScope (SC.buildGlobals rs-unb))
  bName-unb = ⟨ "b" ⟩ (inThere inHere)

  @0 neg05-defRank-rejects-unbounded :
    ∀ fl →
    runTCM {{SC.buildGlobals rs-unb}} {{scopedSigOf scoped-unb}}
           (checkWfDefRank {{SC.buildGlobals rs-unb}} {{scopedSigOf scoped-unb}}
             (MkPosRanks [] [] (2 ∷ 0 ∷ [])) bName-unb)
           (MkTCEnv (sing (scopedSigOf scoped-unb)) fl)
    ≡ Left "positivity rank check failed: function definition exceeds its assigned rank"
  neg05-defRank-rejects-unbounded fl with scopedSigOf scoped-unb | scopedEqOf scoped-unb
  ... | sig | refl =
    checkWfDefRank-rejects-unbounded {{SC.buildGlobals rs-unb}} {{sig}}
      {rs = sing sig}
      (MkPosRanks [] [] (2 ∷ 0 ∷ [])) bName-unb
      (TDef (⟨ "a" ⟩ inHere)) refl refl fl

-- N06: `checkSPTypeWhnf-rejects-data-rank` rejects higher-rank datatype in constructor!
rs-d1 : RawSignature
rs-d1 = MkRawSignature [] (MkRawDataEntry "D" (RSTyp RLZero) [] [] [] ∷ []) []

@0 scoped-d1 : RawSignatureScoped rs-d1
scoped-d1 = fromJust (recognizeRawSignatureScoped rs-d1) (_ , refl)

opaque
  unfolding ScopeThings RScope SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope

  dName-d1 : NameIn (Globals.dataScope (SC.buildGlobals rs-d1))
  dName-d1 = ⟨ "D" ⟩ inHere

opaque
  unfolding ScopeThings RScope SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR dName-d1

  dTerm-d1 : Term {{SC.buildGlobals rs-d1}} mempty
  dTerm-d1 = TData dName-d1 TSNil TSNil

  @0 neg06-sp-rejects-data-rank :
    ∀ fl →
    runTCM {{SC.buildGlobals rs-d1}} {{scopedSigOf scoped-d1}}
           (checkSPTypeWhnf {{SC.buildGlobals rs-d1}} {{scopedSigOf scoped-d1}} {{fl = fl}}
             (MkPosRanks (2 ∷ []) [] []) 0 CtxEmpty dTerm-d1)
           (MkTCEnv (sing (scopedSigOf scoped-d1)) fl)
    ≡ Left "negative or disallowed occurrence of datatype in its own constructor"
  neg06-sp-rejects-data-rank fl =
    SP.checkSPTypeWhnf-rejects-data-rank {{SC.buildGlobals rs-d1}} {{scopedSigOf scoped-d1}} {fl = fl}
      (MkPosRanks (2 ∷ []) [] []) 0 dName-d1 TSNil TSNil refl

-- N07: `checkSPTypeWhnf-rejects-rec-rank` rejects higher-rank record in positivity check!
rs-r1 : RawSignature
rs-r1 = MkRawSignature [] [] (MkRawRecEntry "R" (RSTyp RLZero) True False [] [] ∷ [])

@0 scoped-r1 : RawSignatureScoped rs-r1
scoped-r1 = fromJust (recognizeRawSignatureScoped rs-r1) (_ , refl)

opaque
  unfolding ScopeThings RScope SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope

  rName-r1 : NameIn (Globals.recScope (SC.buildGlobals rs-r1))
  rName-r1 = ⟨ "R" ⟩ inHere

opaque
  unfolding ScopeThings RScope SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR rName-r1

  rTerm-r1 : Term {{SC.buildGlobals rs-r1}} mempty
  rTerm-r1 = TRec rName-r1 TSNil

  @0 neg07-sp-rejects-rec-rank :
    ∀ fl →
    runTCM {{SC.buildGlobals rs-r1}} {{scopedSigOf scoped-r1}}
           (checkSPTypeWhnf {{SC.buildGlobals rs-r1}} {{scopedSigOf scoped-r1}} {{fl = fl}}
             (MkPosRanks [] (3 ∷ []) []) 1 CtxEmpty rTerm-r1)
           (MkTCEnv (sing (scopedSigOf scoped-r1)) fl)
    ≡ Left "negative or disallowed occurrence of record in positivity check"
  neg07-sp-rejects-rec-rank fl =
    SP.checkSPTypeWhnf-rejects-rec-rank {{SC.buildGlobals rs-r1}} {{scopedSigOf scoped-r1}} {fl = fl}
      (MkPosRanks [] (3 ∷ []) []) 1 rName-r1 TSNil refl

-- N08: `checkWfRecord-rejects-coinductive-eta` permanently rejects coinductive+eta record!
rs-coeta : RawSignature
rs-coeta = MkRawSignature [] [] (MkRawRecEntry "Bad" (RSTyp RLZero) True True [] [] ∷ [])

@0 scoped-coeta : RawSignatureScoped rs-coeta
scoped-coeta = fromJust (recognizeRawSignatureScoped rs-coeta) (_ , refl)

opaque
  unfolding ScopeThings RScope SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab SC.Scoped.buildAllConTab
            SC.Scoped.buildRecTab SC.Scoped.lookupRecTab

  badName-coeta : NameIn (Globals.recScope (SC.buildGlobals rs-coeta))
  badName-coeta = ⟨ "Bad" ⟩ inHere

  @0 neg08-rec-rejects-coeta :
    ∀ fl →
    runTCM {{SC.buildGlobals rs-coeta}} {{scopedSigOf scoped-coeta}}
           (checkWfRecord {{SC.buildGlobals rs-coeta}} {{scopedSigOf scoped-coeta}}
             (MkPosRanks [] (0 ∷ []) []) badName-coeta)
           (MkTCEnv (sing (scopedSigOf scoped-coeta)) fl)
    ≡ Left "coinductive record cannot have eta-equality"
  neg08-rec-rejects-coeta fl with scopedSigOf scoped-coeta | scopedEqOf scoped-coeta
  ... | sig | refl =
    checkWfRecord-rejects-coinductive-eta {{SC.buildGlobals rs-coeta}} {{sig}}
      (MkPosRanks [] (0 ∷ []) []) badName-coeta refl refl fl

-- N09: `recognizeNoFunCallsTerm` rejects `TApp`
@0 neg09-rec-nfc-app :
  ForSig.recognizeNoFunCallsTerm rs-empty sigEmpty (TApp {α = mempty} (TLit (LWord64 1)) (TLit (LWord64 2))) ≡ Nothing
neg09-rec-nfc-app = refl

-- N10: `recognizeNoOccStruct` rejects `TLam`
@0 neg10-rec-noocc-lam :
  ForSig.recognizeNoOccStruct rs-empty sigEmpty (MkPosRanks [] [] []) 0 CtxEmpty (TLam "x" (TVar (⟨ "x" ⟩ inHere))) ≡ Nothing
neg10-rec-noocc-lam = refl

-- N11: `recognizeNoOccStruct` rejects `TLet`
@0 neg11-rec-noocc-let :
  ForSig.recognizeNoOccStruct rs-empty sigEmpty (MkPosRanks [] [] []) 0 CtxEmpty (TLet "x" (TLit (LWord64 1)) (TVar (⟨ "x" ⟩ inHere))) ≡ Nothing
neg11-rec-noocc-let = refl

-- N12: `recheck` permanently rejects axiom entries with `Left axiom`
@0 neg12-recheck-axiom :
  ∀ fl → recheck rs-empty fl id (MkRawDefEntry "A" QOmega set0 RAxiomDef) ≡ Left axiom
neg12-recheck-axiom _ = refl

-- Exercise the full structural route with nonempty definition tables.
@0 ss-ax : StructuralSignature rs-ax
ss-ax = defOnly-to-structural sdo-ax

@0 ss-c : StructuralSignature rs-c
ss-c = defOnly-to-structural sdo-c

@0 ss-id : StructuralSignature rs-id
ss-id = defOnly-to-structural sdo-id

@0 ss-two : StructuralSignature rs-two
ss-two = defOnly-to-structural sdo-two

@0 two-supported : SupportedRawSignature rs-two
two-supported = structural-to-supported ss-two

@0 two-full-verify : EventuallyDep (verify rs-two)
two-full-verify = structural-verify-complete ss-two

@0 two-at-bound :
  Σ[ a ∈ Accepted rs-two (signatureBudget ss-two) ]
    (verify rs-two (signatureBudget ss-two) ≡ Right a)
two-at-bound = signatureBudget-verify-sufficient ss-two
  (signatureBudget ss-two) (fl-refl (signatureBudget ss-two))
