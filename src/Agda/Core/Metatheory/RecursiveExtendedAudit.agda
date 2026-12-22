{-# OPTIONS --erasure #-}

-- | Part VI/X/XI of C04: Extended Recursive Programs & Certified Termination Budget Audit.
--
-- Companion to `RecursiveProgramAudit.agda` (Programs 1–8, P01–P20) and
-- `RecursiveVerifyAudit.agda` (5 full `verify` witnesses, P37–P51).
-- Demonstrates **5 additional genuine recursive `RawSignature` programs**
-- (Programs 9–13) plus executable `CertifiedTerminationBudget` (16 positive
-- regression properties, P21–P36):
--
--   9. `length` (list length over `NatList`) — + `discoverSingleRecArg`
--  10. `treeSize` (binary tree size over `Tree` calling `add`)
--  11. `altMutual` (mutual recursion with DIFFERENT decreasing arg positions
--      `(Zero, Suc Zero)`, automatically discovered by `discoverPairRecArgs`)
--  12. `lexRec` (Ackermann-style 2-component lexicographic recursion via `LexStructRecGraph`)
--  13. `weakStrict` (weak-then-strict mutual recursion via `PhaseRecGraph`)
--  + `CertifiedTerminationBudget` for `countdown` (exact proved-sufficient budget `fuelOfNat 6`)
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
import Agda.Core.Metatheory.CallExtractionCompleteness as CEC
import Agda.Core.Metatheory.AcyclicSignatureTermination as AST
import Agda.Core.Metatheory.SourceStructuralDescent as SSD
import Agda.Core.Metatheory.SourceStructuralRecursion as SSR
import Agda.Core.Metatheory.SourceTerminationCompleteness as STC
import Agda.Core.Metatheory.SourceRecursionCoverage as SRV
import Agda.Core.Metatheory.ExtendedStructuralRecursion as ESR
import Agda.Core.Metatheory.TerminationFuelBound as TFB
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.RecursiveProgramAudit

module Agda.Core.Metatheory.RecursiveExtendedAudit where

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

  @0 maybeFst2 : ∀ {A B : Set} {C : @0 A → @0 B → Set} → Maybe (Σ A (λ a → Σ B (C a))) → Maybe (A × B)
  maybeFst2 Nothing              = Nothing
  maybeFst2 (Just (a , (b , _))) = Just (a , b)

  @0 maybeFst2-just : ∀ {A B : Set} {C : @0 A → @0 B → Set} (m : Maybe (Σ A (λ a → Σ B (C a)))) {a : A} {b : B} →
    maybeFst2 m ≡ Just (a , b) → Σ[ c ∈ C a b ] (m ≡ Just (a , (b , c)))
  maybeFst2-just (Just (_ , (_ , c))) refl = c , refl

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
-- Raw Signatures for Programs 9–13

-- 9. `length` (list length over `NatList`)
rNatList : RawTerm
rNatList = RData 1 [] []

tyNatList : RawType
tyNatList = tySet0 rNatList

dataNatList : RawDataEntry
dataNatList = MkRawDataEntry "NatList" (RSTyp RLZero) [] []
                (MkRawConEntry "nil" [] []
                 ∷ MkRawConEntry "cons" ((QOmega , tyNat) ∷ (QOmega , tyNatList) ∷ []) []
                 ∷ [])

rs-length : RawSignature
rs-length = MkRawSignature
  (MkRawDefEntry "length" QOmega (tySet0 (RPi QOmega tyNatList tyNat))
    (RFunctionDef (RLam (RCase 1 (RVar 0)
      (RBBranch 0 rZero
       ∷ RBBranch 1 (rSuc (RApp (RDef 0) (RVar 0)))
       ∷ [])
      tyNat))) ∷ [])
  (dataNat ∷ dataNatList ∷ []) []

@0 sc-length : RawSignatureScoped rs-length
sc-length = fromJust-ok (recognizeRawSignatureScoped rs-length) refl

-- 10. `treeSize` (binary tree size over `Tree` calling `add`)
rTree : RawTerm
rTree = RData 1 [] []

tyTree : RawType
tyTree = tySet0 rTree

dataTree : RawDataEntry
dataTree = MkRawDataEntry "Tree" (RSTyp RLZero) [] []
             (MkRawConEntry "leaf" [] []
              ∷ MkRawConEntry "node" ((QOmega , tyTree) ∷ (QOmega , tyTree) ∷ []) []
              ∷ [])

rs-treeSize : RawSignature
rs-treeSize = MkRawSignature
  (defAdd
   ∷ MkRawDefEntry "size" QOmega (tySet0 (RPi QOmega tyTree tyNat))
       (RFunctionDef (RLam (RCase 1 (RVar 0)
         (RBBranch 0 (rSuc rZero)
          ∷ RBBranch 1 (rSuc (RApp (RApp (RDef 0) (RApp (RDef 1) (RVar 1))) (RApp (RDef 1) (RVar 0))))
          ∷ [])
         tyNat)))
   ∷ [])
  (dataNat ∷ dataTree ∷ []) []

@0 sc-treeSize : RawSignatureScoped rs-treeSize
sc-treeSize = fromJust-ok (recognizeRawSignatureScoped rs-treeSize) refl

-- 11. `altMutual` (mutual recursion with DIFFERENT decreasing argument positions!)
rs-altMutual : RawSignature
rs-altMutual = MkRawSignature
  (MkRawDefEntry "f" QOmega tyNat2ToNat
     (RFunctionDef (RLam (RLam (RCase 0 (RVar 1)
       (RBBranch 0 (RVar 0)
        ∷ RBBranch 1 (RApp (RApp (RDef 1) (RVar 1)) (RVar 0))
        ∷ [])
       tyNat))))
   ∷ MkRawDefEntry "g" QOmega tyNat2ToNat
     (RFunctionDef (RLam (RLam (RCase 0 (RVar 0)
       (RBBranch 0 (RVar 1)
        ∷ RBBranch 1 (RApp (RApp (RDef 0) (RVar 0)) (RVar 2))
        ∷ [])
       tyNat))))
   ∷ [])
  (dataNat ∷ []) []

@0 sc-altMutual : RawSignatureScoped rs-altMutual
sc-altMutual = fromJust-ok (recognizeRawSignatureScoped rs-altMutual) refl

-- 12. `lexRec` (Ackermann-style 2-component lexicographic recursion!)
rs-lexRec : RawSignature
rs-lexRec = MkRawSignature
  (MkRawDefEntry "lex" QOmega tyNat2ToNat
    (RFunctionDef (RLam (RLam (RCase 0 (RVar 1)
      (RBBranch 0 (rSuc (RVar 0))
       ∷ RBBranch 1 (RCase 0 (RVar 1)
           (RBBranch 0 (RApp (RApp (RDef 0) (RVar 0)) (rSuc rZero))
            ∷ RBBranch 1 (RApp (RApp (RDef 0) (RVar 1))
                           (RApp (RApp (RDef 0) (rSuc (RVar 1))) (RVar 0)))
            ∷ [])
           tyNat)
       ∷ [])
      tyNat)))) ∷ [])
  (dataNat ∷ []) []

@0 sc-lexRec : RawSignatureScoped rs-lexRec
sc-lexRec = fromJust-ok (recognizeRawSignatureScoped rs-lexRec) refl

-- 13. `weakStrict` (weak-then-strict mutual recursion!)
rs-weakStrict : RawSignature
rs-weakStrict = MkRawSignature
  (MkRawDefEntry "f" QOmega tyNatToNat
     (RFunctionDef (RLam (RApp (RDef 1) (RVar 0))))
   ∷ MkRawDefEntry "g" QOmega tyNatToNat
     (RFunctionDef (RLam (RCase 0 (RVar 0)
       (RBBranch 0 rZero ∷ RBBranch 1 (RApp (RDef 0) (RVar 0)) ∷ []) tyNat)))
   ∷ [])
  (dataNat ∷ []) []

@0 sc-weakStrict : RawSignatureScoped rs-weakStrict
sc-weakStrict = fromJust-ok (recognizeRawSignatureScoped rs-weakStrict) refl

------------------------------------------------------------------------
-- MECHANIZED PROOFS FOR PROGRAMS 9–13 + CERTIFIED BUDGET (P21–P36)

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

  def0-length : NameIn (Globals.defScope (SC.buildGlobals rs-length))
  def0-length = ⟨ "length" ⟩ (Zero ⟨ IsZero refl ⟩)

  -- P21–P23: `length` discovery + concrete extracted graph + `checkWfTermination`
  @0 pos21-length-discover :
    Σ[ h ∈ SSR.SourceRecDef rs-length (scopedSigOf sc-length) (λ _ → 0) (λ _ → Zero) def0-length ]
      (SRV.discoverSingleRecArg rs-length (scopedSigOf sc-length) (λ _ → 0) def0-length ≡ Just (Zero , h))
  pos21-length-discover with scopedSigOf sc-length | scopedEqOf sc-length
  ... | sig | refl = maybeFst-just (SRV.discoverSingleRecArg rs-length sig (λ _ → 0) def0-length) refl

  @0 pos22-length-extracted :
    AST.extractedCallGraph rs-length (scopedSigOf sc-length)
    ≡ (MkCallEdge 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []) ∷ [])
  pos22-length-extracted with scopedSigOf sc-length | scopedEqOf sc-length
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-length} {sig = sig} (fuelOfNat 7)
      (λ { (More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore (flMore _))))))) → refl })

  @0 pos23-length-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-length (scopedSigOf sc-length))
  pos23-length-termination with scopedSigOf sc-length | scopedEqOf sc-length
  ... | sig | refl =
    STC.singleRec-termination-complete rs-length sig (λ _ → 0) Zero
      (fromJust-ok (SRV.recognizeSourceRecDefs rs-length sig (λ _ → 0) (λ _ → Zero)) refl)

  -- P24–P25: `treeSize` concrete extracted graph + `checkWfTermination`
  @0 pos24-treeSize-extracted :
    AST.extractedCallGraph rs-treeSize (scopedSigOf sc-treeSize)
    ≡ (MkCallEdge 1 (Suc (Suc Zero)) 1 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
       ∷ MkCallEdge 1 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ [])
       ∷ MkCallEdge 0 (Suc (Suc (Suc Zero))) 0
           ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ []) ∷ [])
  pos24-treeSize-extracted with scopedSigOf sc-treeSize | scopedEqOf sc-treeSize
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-treeSize} {sig = sig} (fuelOfNat 8)
      (λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore _)))))))) → refl })

  @0 pos25-treeSize-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-treeSize (scopedSigOf sc-treeSize))
  pos25-treeSize-termination with scopedSigOf sc-treeSize | scopedEqOf sc-treeSize
  ... | sig | refl =
    STC.stratifiedRec-termination-complete rs-treeSize sig id (λ _ → Zero)
      (fromJust-ok (SRV.recognizeSourceRecDefs rs-treeSize sig id (λ _ → Zero)) refl)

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

  -- P26–P28: `altMutual` automatic pair discovery `(Zero, Suc Zero)` + extracted graph + `checkWfTermination`
  @0 pos26-altMutual-discover :
    Σ[ h ∈ SSR.SourceRecDefs rs-altMutual (scopedSigOf sc-altMutual) (λ _ → 0)
             (SRV.pairDecArg rs-altMutual (scopedSigOf sc-altMutual) Zero (Suc Zero)) ]
      (SRV.discoverPairRecArgs rs-altMutual (scopedSigOf sc-altMutual) (λ _ → 0) (Suc (Suc Zero)) (Suc (Suc Zero))
       ≡ Just (Zero , (Suc Zero , h)))
  pos26-altMutual-discover with scopedSigOf sc-altMutual | scopedEqOf sc-altMutual
  ... | sig | refl =
    maybeFst2-just (SRV.discoverPairRecArgs rs-altMutual sig (λ _ → 0) (Suc (Suc Zero)) (Suc (Suc Zero))) refl

  @0 pos27-altMutual-extracted :
    AST.extractedCallGraph rs-altMutual (scopedSigOf sc-altMutual)
    ≡ (MkCallEdge 1 (Suc (Suc (Suc Zero))) 0
         ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLt ∷ []) ∷ (OUn ∷ OLe ∷ OUn ∷ []) ∷ [])
       ∷ MkCallEdge 0 (Suc (Suc (Suc Zero))) 1
         ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ []) ∷ [])
  pos27-altMutual-extracted with scopedSigOf sc-altMutual | scopedEqOf sc-altMutual
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-altMutual} {sig = sig} (fuelOfNat 7)
      (λ { (More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore (flMore _))))))) → refl })

  @0 pos28-altMutual-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-altMutual (scopedSigOf sc-altMutual))
  pos28-altMutual-termination with scopedSigOf sc-altMutual | scopedEqOf sc-altMutual
  ... | sig | refl =
    STC.mutualRec-termination-complete rs-altMutual sig (SRV.pairDecArg rs-altMutual sig Zero (Suc Zero))
      (fromJust-ok (SRV.recognizeSourceRecDefs rs-altMutual sig (λ _ → 0) (SRV.pairDecArg rs-altMutual sig Zero (Suc Zero))) refl)

  -- P29–P30: `lexRec` (Ackermann!) concrete extracted graph + `LexStructRecGraph` → `checkWfTermination`
  @0 pos29-lexRec-extracted :
    AST.extractedCallGraph rs-lexRec (scopedSigOf sc-lexRec)
    ≡ (MkCallEdge 0 (Suc (Suc (Suc Zero))) 0
         ((OUn ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLt ∷ []) ∷ [])
       ∷ MkCallEdge 0 (Suc (Suc (Suc Zero))) 0
         ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OUn ∷ []) ∷ []) ∷ [])
  pos29-lexRec-extracted with scopedSigOf sc-lexRec | scopedEqOf sc-lexRec
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-lexRec} {sig = sig} (fuelOfNat 9)
      (λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore _))))))))) → refl })

  @0 pos30-lexRec-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-lexRec (scopedSigOf sc-lexRec))
  pos30-lexRec-termination =
    let eqG = pos29-lexRec-extracted
    in ESR.checkWfTermination-lexStructRec-complete rs-lexRec (scopedSigOf sc-lexRec) (λ _ → 0) (λ _ → Zero) (λ _ → Suc Zero)
         (transport (λ g → ESR.LexStructRecGraph rs-lexRec (scopedSigOf sc-lexRec) (λ _ → 0) (λ _ → Zero) (λ _ → Suc Zero) g)
           (sym eqG)
           (allCons (ESR.lsreSecondary refl SSD.niLe refl)
             (allCons (ESR.lsrePrimary refl refl) allNil)))

  -- P31–P32: `weakStrict` concrete extracted graph + `PhaseRecGraph` → `checkWfTermination`
  @0 pos31-weakStrict-extracted :
    AST.extractedCallGraph rs-weakStrict (scopedSigOf sc-weakStrict)
    ≡ (MkCallEdge 1 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
       ∷ MkCallEdge 0 (Suc (Suc Zero)) 1 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ []) ∷ [])
  pos31-weakStrict-extracted with scopedSigOf sc-weakStrict | scopedEqOf sc-weakStrict
  ... | sig | refl =
    extractedGraph-eq-concrete {rs = rs-weakStrict} {sig = sig} (fuelOfNat 6)
      (λ { (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
           (flMore (flMore (flMore (flMore (flMore (flMore _)))))) → refl })

  @0 pos32-weakStrict-termination :
    EventuallyEither (SC.Scoped.checkWfTermination rs-weakStrict (scopedSigOf sc-weakStrict))
  pos32-weakStrict-termination =
    let eqG = pos31-weakStrict-extracted
    in ESR.checkWfTermination-phaseRec-complete rs-weakStrict (scopedSigOf sc-weakStrict) (λ _ → 0) phase (λ _ → Zero)
         (transport (λ g → ESR.PhaseRecGraph rs-weakStrict (scopedSigOf sc-weakStrict) (λ _ → 0) phase (λ _ → Zero) g)
           (sym eqG)
           (allCons (ESR.preStrict refl refl)
             (allCons (ESR.preWeakPhase refl refl SSD.niLe) allNil)))
    where
      phase : Nat → Nat
      phase 0       = 1
      phase (suc _) = 0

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
            lookupSizeEnv extendSizeEnvR rScopeVars SC.Scoped.collectAllDefCalls

  -- P33–P36: Executable proved-sufficient `CertifiedTerminationBudget` for `countdown` (ZERO unproved `≤Fuel`!)
  @0 pos33-countdown-closed-step :
    let g = MkCallEdge {{SC.buildGlobals rs-countdown}} {{scopedSigOf sc-countdown}}
              0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []) ∷ []
    in closeStepGo {{SC.buildGlobals rs-countdown}} {{scopedSigOf sc-countdown}} g g (g , False) ≡ (g , False)
  pos33-countdown-closed-step = refl

  @0 pos34-countdown-closure-budget-one :
    let g = MkCallEdge {{SC.buildGlobals rs-countdown}} {{scopedSigOf sc-countdown}}
              0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []) ∷ []
    in ∀ fl → fuelOfNat 1 ≤Fuel fl →
       runTCM {{SC.buildGlobals rs-countdown}} {{scopedSigOf sc-countdown}}
              (closeGraphF {{SC.buildGlobals rs-countdown}} {{scopedSigOf sc-countdown}} {{fl = fl}} g)
              (MkTCEnv {{SC.buildGlobals rs-countdown}} {{scopedSigOf sc-countdown}}
                 (sing (scopedSigOf sc-countdown)) fl) ≡ Right g
  pos34-countdown-closure-budget-one =
    TFB.closedGraph-budget-one rs-countdown (scopedSigOf sc-countdown) _ pos33-countdown-closed-step

  @0 pos35-countdown-cov-budget :
    let g = MkCallEdge {{SC.buildGlobals rs-countdown}} {{scopedSigOf sc-countdown}}
              0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []) ∷ []
    in ∀ fl → fuelOfNat 6 ≤Fuel fl →
       SucceedsAt (λ fl' → SC.Scoped.checkAllDefCalls rs-countdown (scopedSigOf sc-countdown) fl' g
                             (SC.Scoped.singDefScope rs-countdown) id) fl
  pos35-countdown-cov-budget with scopedSigOf sc-countdown | scopedEqOf sc-countdown
  ... | _ | refl =
    λ { (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
        (flMore (flMore (flMore (flMore (flMore (flMore _)))))) → _ , refl }

  @0 pos36-countdown-certified-term-budget : TFB.CertifiedTerminationBudget rs-countdown (scopedSigOf sc-countdown)
  pos36-countdown-certified-term-budget =
    TFB.combineTerminationBudgets rs-countdown (scopedSigOf sc-countdown)
      (fuelOfNat 6) (fuelOfNat 1) (fuelOfNat 6)
      (MkCallEdge 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []) ∷ [])
      (MkCallEdge 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []) ∷ [])
      (goExt (scopedSigOf sc-countdown) (scopedEqOf sc-countdown))
      pos34-countdown-closure-budget-one
      refl
      refl
      pos35-countdown-cov-budget
    where
      @0 goExt : (sig : Signature {{SC.buildGlobals rs-countdown}}) →
                 SC.Scoped.scopeCheckSignature rs-countdown ≡ Right sig →
                 ∀ fl → fuelOfNat 6 ≤Fuel fl →
                 SC.Scoped.collectAllDefCalls rs-countdown sig fl (SC.Scoped.singDefScope rs-countdown) id []
                 ≡ Right (MkCallEdge 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []) ∷ [])
      goExt _ refl (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                   (flMore (flMore (flMore (flMore (flMore (flMore _)))))) = refl

  -- Expose the numerical guarantee without requiring clients to unfold P36.
  @0 pos36-countdown-at-six :
    ∀ fl → fuelOfNat 6 ≤Fuel fl →
    SucceedsAt (SC.Scoped.checkWfTermination rs-countdown (scopedSigOf sc-countdown)) fl
  pos36-countdown-at-six =
    TFB.ctbSufficient pos36-countdown-certified-term-budget
