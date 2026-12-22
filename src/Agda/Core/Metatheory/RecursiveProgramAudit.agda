{-# OPTIONS --erasure #-}

-- | Part VI of C04: Core Recursive Source Programs Audit (Programs 1–8, P01–P20).
--
-- Companion modules:
--   - `RecursiveExtendedAudit.agda` (Programs 9–13 + `CertifiedTerminationBudget`, P21–P36)
--   - `RecursiveVerifyAudit.agda` (5 full `SourceRecursiveSignature → verify` witnesses, P37–P51)
--   - `RecursiveRejectionAudit.agda` (33 negative & adversarial examples, N01–N33)
--
-- Demonstrates **8 core recursive `RawSignature` programs** through purely
-- syntactic `SourceRecDefs`, automatic discovery, concrete extracted call
-- graphs, and `checkWfTermination` (20 positive regression properties, P01–P20):
--
--   1. `countdown` (`Nat → Nat`, arg 0) — + `discoverSingleRecArg`
--   2. `add` (`Nat → Nat → Nat`, arg 0) — + `discoverSingleRecArg`
--   3. `addRight` (`Nat → Nat → Nat`, arg 1 — 2nd argument!) — + `discoverSingleRecArg`
--   4. `even` / `odd` (mutual recursion over `Nat` & `Bool`) — + `discoverSharedRecArg`
--   5. `mul` (multi-stratum: `add` at stratum 0, `mul` at stratum 1 calling `add`)
--   6. `doubleRec` (two recursive calls in one branch on the same smaller arg)
--   7. `half` (nested pattern matching through two successive `RCase`s)
--   8. `addWithHelper` (recursive function calling nonrecursive helper `bump`)
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Termination
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.PositivityRelaxation
import Agda.Core.Metatheory.DefinitionDependencies as DD
import Agda.Core.Metatheory.CallExtractionCompleteness as CEC
import Agda.Core.Metatheory.AcyclicSignatureTermination as AST
import Agda.Core.Metatheory.SourceStructuralDescent as SSD
import Agda.Core.Metatheory.SourceStructuralRecursion as SSR
import Agda.Core.Metatheory.SourceTerminationCompleteness as STC
import Agda.Core.Metatheory.SourceRecursionCoverage as SRV
open import Agda.Core.Metatheory.StructuralSignature

module Agda.Core.Metatheory.RecursiveProgramAudit where

------------------------------------------------------------------------
-- Shared Raw Syntax Builders (re-exported for `RecursiveVerifyAudit`)

tySet0 : RawTerm → RawType
tySet0 t = REl (RSTyp RLZero) t

rNat : RawTerm
rNat = RData 0 [] []

tyNat : RawType
tyNat = tySet0 rNat

rZero : RawTerm
rZero = RDataCon 0 0 []

rSuc : RawTerm → RawTerm
rSuc t = RDataCon 0 1 (t ∷ [])

dataNat : RawDataEntry
dataNat = MkRawDataEntry "Nat" (RSTyp RLZero) [] []
            (MkRawConEntry "zero" [] []
             ∷ MkRawConEntry "suc" ((QOmega , tyNat) ∷ []) []
             ∷ [])

rBool1 : RawTerm
rBool1 = RData 1 [] []

tyBool1 : RawType
tyBool1 = tySet0 rBool1

rTrue1 : RawTerm
rTrue1 = RDataCon 1 0 []

rFalse1 : RawTerm
rFalse1 = RDataCon 1 1 []

dataBool : RawDataEntry
dataBool = MkRawDataEntry "Bool" (RSTyp RLZero) [] []
             (MkRawConEntry "true" [] [] ∷ MkRawConEntry "false" [] [] ∷ [])

tyNatToNat : RawType
tyNatToNat = tySet0 (RPi QOmega tyNat tyNat)

tyNat2ToNat : RawType
tyNat2ToNat = tySet0 (RPi QOmega tyNat (tySet0 (RPi QOmega tyNat tyNat)))

tyNatToBool1 : RawType
tyNatToBool1 = tySet0 (RPi QOmega tyNat tyBool1)

private
  isJust : ∀ {A : Set} → Maybe A → Bool
  isJust (Just _) = True
  isJust Nothing  = False

  @0 fromJust-ok : ∀ {A : Set} (m : Maybe A) → isJust m ≡ True → A
  fromJust-ok (Just x) refl = x

  @0 maybeFst : ∀ {A : Set} {B : @0 A → Set} → Maybe (Σ A B) → Maybe A
  maybeFst Nothing        = Nothing
  maybeFst (Just (a , _)) = Just a

  @0 maybeFst-just : ∀ {A : Set} {B : @0 A → Set} (m : Maybe (Σ A B)) {a : A} →
    maybeFst m ≡ Just a → Σ[ b ∈ B a ] (m ≡ Just (a , b))
  maybeFst-just (Just (_ , b)) refl = b , refl

  @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
  right-inj refl = refl

  @0 extractedGraph-eq-concrete : ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}}
    {exp : List (CallEdge {{SC.buildGlobals rs}} {{sig}})} (fl1 : Fuel) →
    (∀ fl → fl1 ≤Fuel fl → SC.Scoped.collectAllDefCalls rs sig fl (SC.Scoped.singDefScope rs) id [] ≡ Right exp) →
    AST.extractedCallGraph rs sig ≡ exp
  extractedGraph-eq-concrete {rs = rs} {sig = sig} fl1 hExp =
    let (fl0 , hEv) = fst (snd (CEC.collectAllDefCalls-complete rs sig (λ _ → 0)))
    in right-inj (trans (sym (hEv (maxF fl0 fl1) (fl-maxL fl0 fl1)))
                        (hExp (maxF fl0 fl1) (fl-maxR fl0 fl1)))

------------------------------------------------------------------------
-- Raw Signatures for all 13 Recursive Source Programs

-- 1. `countdown`
rs-countdown : RawSignature
rs-countdown = MkRawSignature
  (MkRawDefEntry "countdown" QOmega tyNatToNat
    (RFunctionDef (RLam (RCase 0 (RVar 0)
      (RBBranch 0 rZero ∷ RBBranch 1 (RApp (RDef 0) (RVar 0)) ∷ [])
      tyNat))) ∷ [])
  (dataNat ∷ []) []

@0 sc-countdown : RawSignatureScoped rs-countdown
sc-countdown = fromJust-ok (recognizeRawSignatureScoped rs-countdown) refl

-- 2. `add`
defAdd : RawDefEntry
defAdd = MkRawDefEntry "add" QOmega tyNat2ToNat
  (RFunctionDef (RLam (RLam (RCase 0 (RVar 1)
    (RBBranch 0 (RVar 0)
     ∷ RBBranch 1 (rSuc (RApp (RApp (RDef 0) (RVar 0)) (RVar 1)))
     ∷ [])
    tyNat))))

rs-add : RawSignature
rs-add = MkRawSignature (defAdd ∷ []) (dataNat ∷ []) []

@0 sc-add : RawSignatureScoped rs-add
sc-add = fromJust-ok (recognizeRawSignatureScoped rs-add) refl

-- 3. `addRight` (2nd argument!)
rs-addRight : RawSignature
rs-addRight = MkRawSignature
  (MkRawDefEntry "addRight" QOmega tyNat2ToNat
    (RFunctionDef (RLam (RLam (RCase 0 (RVar 0)
      (RBBranch 0 (RVar 1)
       ∷ RBBranch 1 (rSuc (RApp (RApp (RDef 0) (RVar 2)) (RVar 0)))
       ∷ [])
      tyNat)))) ∷ [])
  (dataNat ∷ []) []

@0 sc-addRight : RawSignatureScoped rs-addRight
sc-addRight = fromJust-ok (recognizeRawSignatureScoped rs-addRight) refl

-- 4. Mutual `even` / `odd`
rs-evenOdd : RawSignature
rs-evenOdd = MkRawSignature
  (MkRawDefEntry "even" QOmega tyNatToBool1
     (RFunctionDef (RLam (RCase 0 (RVar 0)
       (RBBranch 0 rTrue1 ∷ RBBranch 1 (RApp (RDef 1) (RVar 0)) ∷ []) tyBool1)))
   ∷ MkRawDefEntry "odd" QOmega tyNatToBool1
     (RFunctionDef (RLam (RCase 0 (RVar 0)
       (RBBranch 0 rFalse1 ∷ RBBranch 1 (RApp (RDef 0) (RVar 0)) ∷ []) tyBool1)))
   ∷ [])
  (dataNat ∷ dataBool ∷ []) []

@0 sc-evenOdd : RawSignatureScoped rs-evenOdd
sc-evenOdd = fromJust-ok (recognizeRawSignatureScoped rs-evenOdd) refl

-- 5. Multi-stratum `add` + `mul`
defMul : RawDefEntry
defMul = MkRawDefEntry "mul" QOmega tyNat2ToNat
  (RFunctionDef (RLam (RLam (RCase 0 (RVar 1)
    (RBBranch 0 rZero
     ∷ RBBranch 1 (RApp (RApp (RDef 0) (RVar 1)) (RApp (RApp (RDef 1) (RVar 0)) (RVar 1)))
     ∷ [])
    tyNat))))

rs-mul : RawSignature
rs-mul = MkRawSignature (defAdd ∷ defMul ∷ []) (dataNat ∷ []) []

@0 sc-mul : RawSignatureScoped rs-mul
sc-mul = fromJust-ok (recognizeRawSignatureScoped rs-mul) refl

-- 6. `doubleRec` (two recursive calls in one branch)
rs-doubleRec : RawSignature
rs-doubleRec = MkRawSignature
  (defAdd
   ∷ MkRawDefEntry "dup" QOmega tyNatToNat
       (RFunctionDef (RLam (RCase 0 (RVar 0)
         (RBBranch 0 rZero
          ∷ RBBranch 1 (RApp (RApp (RDef 0) (RApp (RDef 1) (RVar 0))) (RApp (RDef 1) (RVar 0)))
          ∷ [])
         tyNat)))
   ∷ [])
  (dataNat ∷ []) []

@0 sc-doubleRec : RawSignatureScoped rs-doubleRec
sc-doubleRec = fromJust-ok (recognizeRawSignatureScoped rs-doubleRec) refl

-- 7. `half` (nested pattern matching through two `RCase`s)
rs-half : RawSignature
rs-half = MkRawSignature
  (MkRawDefEntry "half" QOmega tyNatToNat
    (RFunctionDef (RLam (RCase 0 (RVar 0)
      (RBBranch 0 rZero
       ∷ RBBranch 1 (RCase 0 (RVar 0)
           (RBBranch 0 rZero
            ∷ RBBranch 1 (rSuc (RApp (RDef 0) (RVar 0)))
            ∷ [])
           tyNat)
       ∷ [])
      tyNat))) ∷ [])
  (dataNat ∷ []) []

@0 sc-half : RawSignatureScoped rs-half
sc-half = fromJust-ok (recognizeRawSignatureScoped rs-half) refl

-- 8. `addWithHelper` (recursive function calling nonrecursive helper `bump`)
rs-helperRec : RawSignature
rs-helperRec = MkRawSignature
  (MkRawDefEntry "bump" QOmega tyNatToNat (RFunctionDef (RLam (rSuc (RVar 0))))
   ∷ MkRawDefEntry "f" QOmega tyNatToNat
       (RFunctionDef (RLam (RCase 0 (RVar 0)
         (RBBranch 0 rZero
          ∷ RBBranch 1 (RApp (RDef 0) (RApp (RDef 1) (RVar 0)))
          ∷ [])
         tyNat)))
   ∷ [])
  (dataNat ∷ []) []

@0 sc-helperRec : RawSignatureScoped rs-helperRec
sc-helperRec = fromJust-ok (recognizeRawSignatureScoped rs-helperRec) refl

------------------------------------------------------------------------
-- MECHANIZED PROOFS FOR PROGRAMS 1–8 (P01–P20)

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
            lookupSizeEnv extendSizeEnvR rScopeVars SC.Scoped.collectAllDefCalls

  def0-countdown : NameIn (Globals.defScope (SC.buildGlobals rs-countdown))
  def0-countdown = ⟨ "countdown" ⟩ (Zero ⟨ IsZero refl ⟩)

  def0-add : NameIn (Globals.defScope (SC.buildGlobals rs-add))
  def0-add = ⟨ "add" ⟩ (Zero ⟨ IsZero refl ⟩)

  def0-addRight : NameIn (Globals.defScope (SC.buildGlobals rs-addRight))
  def0-addRight = ⟨ "addRight" ⟩ (Zero ⟨ IsZero refl ⟩)

  -- P01–P03: `countdown` discovery, concrete extracted edge with `OLt`, and `checkWfTermination`
  @0 pos01-countdown-discover :
    Σ[ h ∈ SSR.SourceRecDef rs-countdown (scopedSigOf sc-countdown) (λ _ → 0) (λ _ → Zero) def0-countdown ]
      (SRV.discoverSingleRecArg rs-countdown (scopedSigOf sc-countdown) (λ _ → 0) def0-countdown ≡ Just (Zero , h))
  pos01-countdown-discover with scopedSigOf sc-countdown | scopedEqOf sc-countdown
  ... | sig | refl = maybeFst-just (SRV.discoverSingleRecArg rs-countdown sig (λ _ → 0) def0-countdown) refl

  @0 pos02-countdown-extracted :
    AST.extractedCallGraph rs-countdown (scopedSigOf sc-countdown)
    ≡ (MkCallEdge 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []) ∷ [])
  pos02-countdown-extracted with scopedSigOf sc-countdown | scopedEqOf sc-countdown
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-countdown} {sig = sig} (fuelOfNat 6)
      (λ { (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore _)))))) → refl })

  @0 pos03-countdown-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-countdown (scopedSigOf sc-countdown))
  pos03-countdown-termination with scopedSigOf sc-countdown | scopedEqOf sc-countdown
  ... | sig | refl =
    STC.singleRec-termination-complete rs-countdown sig (λ _ → 0) Zero
      (fromJust-ok (SRV.recognizeSourceRecDefs rs-countdown sig (λ _ → 0) (λ _ → Zero)) refl)

  -- P04–P06: `add` discovery, concrete extracted edge with `OLt` at `(1, 1)`, and `checkWfTermination`
  @0 pos04-add-discover :
    Σ[ h ∈ SSR.SourceRecDef rs-add (scopedSigOf sc-add) (λ _ → 0) (λ _ → Zero) def0-add ]
      (SRV.discoverSingleRecArg rs-add (scopedSigOf sc-add) (λ _ → 0) def0-add ≡ Just (Zero , h))
  pos04-add-discover with scopedSigOf sc-add | scopedEqOf sc-add
  ... | sig | refl = maybeFst-just (SRV.discoverSingleRecArg rs-add sig (λ _ → 0) def0-add) refl

  @0 pos05-add-extracted :
    AST.extractedCallGraph rs-add (scopedSigOf sc-add)
    ≡ (MkCallEdge 0 (Suc (Suc (Suc Zero))) 0
         ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ []) ∷ [])
  pos05-add-extracted with scopedSigOf sc-add | scopedEqOf sc-add
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-add} {sig = sig} (fuelOfNat 7)
      (λ { (More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore (flMore _))))))) → refl })

  @0 pos06-add-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-add (scopedSigOf sc-add))
  pos06-add-termination with scopedSigOf sc-add | scopedEqOf sc-add
  ... | sig | refl =
    STC.singleRec-termination-complete rs-add sig (λ _ → 0) Zero
      (fromJust-ok (SRV.recognizeSourceRecDefs rs-add sig (λ _ → 0) (λ _ → Zero)) refl)

  -- P07–P09: `addRight` (2nd arg `Suc Zero`!) discovery, concrete extracted edge, and `checkWfTermination`
  @0 pos07-addRight-discover :
    Σ[ h ∈ SSR.SourceRecDef rs-addRight (scopedSigOf sc-addRight) (λ _ → 0) (λ _ → Suc Zero) def0-addRight ]
      (SRV.discoverSingleRecArg rs-addRight (scopedSigOf sc-addRight) (λ _ → 0) def0-addRight ≡ Just (Suc Zero , h))
  pos07-addRight-discover with scopedSigOf sc-addRight | scopedEqOf sc-addRight
  ... | sig | refl = maybeFst-just (SRV.discoverSingleRecArg rs-addRight sig (λ _ → 0) def0-addRight) refl

  @0 pos08-addRight-extracted :
    AST.extractedCallGraph rs-addRight (scopedSigOf sc-addRight)
    ≡ (MkCallEdge 0 (Suc (Suc (Suc Zero))) 0
         ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLt ∷ []) ∷ []) ∷ [])
  pos08-addRight-extracted with scopedSigOf sc-addRight | scopedEqOf sc-addRight
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-addRight} {sig = sig} (fuelOfNat 7)
      (λ { (More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore (flMore _))))))) → refl })

  @0 pos09-addRight-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-addRight (scopedSigOf sc-addRight))
  pos09-addRight-termination with scopedSigOf sc-addRight | scopedEqOf sc-addRight
  ... | sig | refl =
    STC.singleRec-termination-complete rs-addRight sig (λ _ → 0) (Suc Zero)
      (fromJust-ok (SRV.recognizeSourceRecDefs rs-addRight sig (λ _ → 0) (λ _ → Suc Zero)) refl)

  -- P10–P12: Mutual `even`/`odd` discovery, concrete extracted edges, and `checkWfTermination`
  @0 pos10-evenOdd-discover :
    Σ[ h ∈ SSR.SourceRecDefs rs-evenOdd (scopedSigOf sc-evenOdd) (λ _ → 0) (λ _ → Zero) ]
      (SRV.discoverSharedRecArg rs-evenOdd (scopedSigOf sc-evenOdd) (λ _ → 0) (Suc Zero) ≡ Just (Zero , h))
  pos10-evenOdd-discover with scopedSigOf sc-evenOdd | scopedEqOf sc-evenOdd
  ... | sig | refl = maybeFst-just (SRV.discoverSharedRecArg rs-evenOdd sig (λ _ → 0) (Suc Zero)) refl

  @0 pos11-evenOdd-extracted :
    AST.extractedCallGraph rs-evenOdd (scopedSigOf sc-evenOdd)
    ≡ (MkCallEdge 1 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
       ∷ MkCallEdge 0 (Suc (Suc Zero)) 1 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []) ∷ [])
  pos11-evenOdd-extracted with scopedSigOf sc-evenOdd | scopedEqOf sc-evenOdd
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-evenOdd} {sig = sig} (fuelOfNat 6)
      (λ { (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore _)))))) → refl })

  @0 pos12-evenOdd-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-evenOdd (scopedSigOf sc-evenOdd))
  pos12-evenOdd-termination with scopedSigOf sc-evenOdd | scopedEqOf sc-evenOdd
  ... | sig | refl =
    STC.mutualRec-termination-complete rs-evenOdd sig (λ _ → Zero)
      (fromJust-ok (SRV.recognizeSourceRecDefs rs-evenOdd sig (λ _ → 0) (λ _ → Zero)) refl)

  -- P13–P14: Multi-stratum `add` + `mul` concrete extracted edges and `checkWfTermination`
  @0 pos13-mul-extracted :
    AST.extractedCallGraph rs-mul (scopedSigOf sc-mul)
    ≡ (MkCallEdge 1 (Suc (Suc (Suc Zero))) 1
         ((OUn ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ [])
       ∷ MkCallEdge 1 (Suc (Suc (Suc Zero))) 0
           ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ (OUn ∷ OUn ∷ OUn ∷ []) ∷ [])
       ∷ MkCallEdge 0 (Suc (Suc (Suc Zero))) 0
           ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ []) ∷ [])
  pos13-mul-extracted with scopedSigOf sc-mul | scopedEqOf sc-mul
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-mul} {sig = sig} (fuelOfNat 8)
      (λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore _)))))))) → refl })

  @0 pos14-mul-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-mul (scopedSigOf sc-mul))
  pos14-mul-termination with scopedSigOf sc-mul | scopedEqOf sc-mul
  ... | sig | refl =
    STC.stratifiedRec-termination-complete rs-mul sig id (λ _ → Zero)
      (fromJust-ok (SRV.recognizeSourceRecDefs rs-mul sig id (λ _ → Zero)) refl)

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
            lookupSizeEnv extendSizeEnvR rScopeVars SC.Scoped.collectAllDefCalls

  -- P15–P16: `doubleRec` concrete extracted graph + `checkWfTermination`
  @0 pos15-doubleRec-extracted :
    AST.extractedCallGraph rs-doubleRec (scopedSigOf sc-doubleRec)
    ≡ (MkCallEdge 1 (Suc (Suc Zero)) 1 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
       ∷ MkCallEdge 1 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ [])
       ∷ MkCallEdge 0 (Suc (Suc (Suc Zero))) 0
           ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ []) ∷ [])
  pos15-doubleRec-extracted with scopedSigOf sc-doubleRec | scopedEqOf sc-doubleRec
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-doubleRec} {sig = sig} (fuelOfNat 8)
      (λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore _)))))))) → refl })

  @0 pos16-doubleRec-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-doubleRec (scopedSigOf sc-doubleRec))
  pos16-doubleRec-termination with scopedSigOf sc-doubleRec | scopedEqOf sc-doubleRec
  ... | sig | refl =
    STC.stratifiedRec-termination-complete rs-doubleRec sig id (λ _ → Zero)
      (fromJust-ok (SRV.recognizeSourceRecDefs rs-doubleRec sig id (λ _ → Zero)) refl)

  -- P17–P18: `half` (nested `RCase`) concrete extracted graph + `checkWfTermination`
  @0 pos17-half-extracted :
    AST.extractedCallGraph rs-half (scopedSigOf sc-half)
    ≡ (MkCallEdge 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []) ∷ [])
  pos17-half-extracted with scopedSigOf sc-half | scopedEqOf sc-half
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-half} {sig = sig} (fuelOfNat 8)
      (λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore _)))))))) → refl })

  @0 pos18-half-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-half (scopedSigOf sc-half))
  pos18-half-termination with scopedSigOf sc-half | scopedEqOf sc-half
  ... | sig | refl =
    STC.singleRec-termination-complete rs-half sig (λ _ → 0) Zero
      (fromJust-ok (SRV.recognizeSourceRecDefs rs-half sig (λ _ → 0) (λ _ → Zero)) refl)

  -- P19–P20: `addWithHelper` concrete extracted graph + `checkWfTermination`
  @0 pos19-helperRec-extracted :
    AST.extractedCallGraph rs-helperRec (scopedSigOf sc-helperRec)
    ≡ (MkCallEdge 1 (Suc (Suc Zero)) 1 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
       ∷ MkCallEdge 1 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ []) ∷ [])
  pos19-helperRec-extracted with scopedSigOf sc-helperRec | scopedEqOf sc-helperRec
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-helperRec} {sig = sig} (fuelOfNat 7)
      (λ { (More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore (flMore _))))))) → refl })

  @0 pos20-helperRec-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-helperRec (scopedSigOf sc-helperRec))
  pos20-helperRec-termination with scopedSigOf sc-helperRec | scopedEqOf sc-helperRec
  ... | sig | refl =
    STC.stratifiedRec-termination-complete rs-helperRec sig id (λ _ → Zero)
      (fromJust-ok (SRV.recognizeSourceRecDefs rs-helperRec sig id (λ _ → Zero)) refl)
