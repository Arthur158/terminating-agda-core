{-# OPTIONS --erasure #-}

-- | Part IX of C04: Negative & Adversarial Source-Level Rejection Audit.
--
-- Contains **30 mechanized negative & adversarial examples** (N01–N30)
-- covering all 15 required adversarial scenarios plus 2 positive boundary
-- counterexamples, explicitly distinguishing:
--
--   (A) Witness failure (`SourceRecDefs ... → ⊥`),
--   (B) Pure recognizer / automatic discovery rejection (`≡ Nothing`),
--   (C) Fragment exclusion vs actual `checkWfTermination` acceptance
--       (wrong `decArg`, OOB `decArg`, wrong stratum ordering, `weakStrict`,
--       and Ackermann `lexRec`),
--   (D) Actual production `checkWfTermination` rejection — including
--       PERMANENT rejection at EVERY sufficiently large fuel budget
--       (`∀ fl → fl₀ ≤Fuel fl → checkWfTermination sig fl ≡ Left "..."`)!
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
import Agda.Core.Metatheory.StructuralRecursionCompleteness as SRC
import Agda.Core.Metatheory.SourceStructuralDescent as SSD
import Agda.Core.Metatheory.SourceStructuralRecursion as SSR
import Agda.Core.Metatheory.SourceTerminationCompleteness as STC
import Agda.Core.Metatheory.SourceRecursionCoverage as SRV
import Agda.Core.Metatheory.TerminationFuelBound as TFB
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.RecursiveProgramAudit
open import Agda.Core.Metatheory.RecursiveExtendedAudit

module Agda.Core.Metatheory.RecursiveRejectionAudit where

------------------------------------------------------------------------
-- Shared Helpers & Permanent Rejection Lemma

private
  isJust : ∀ {A : Set} → Maybe A → Bool
  isJust (Just _) = True
  isJust Nothing  = False

  @0 fromJust-ok : ∀ {A : Set} (m : Maybe A) → isJust m ≡ True → A
  fromJust-ok (Just x) refl = x

  -- General PERMANENT rejection lemma for `checkWfTermination`:
  -- whenever extraction stabilizes to `g0`, closure stabilizes to `g*`,
  -- `isClosedGraph g* ≡ True`, and `isTerminatingGraph g* ≡ False`,
  -- `checkWfTermination sig fl` returns `Left "termination check failed: ..."`
  -- at EVERY fuel budget `fl ≥ maxF flExt flClose`!
  @0 checkWfTermination-permanent-reject :
    ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}}
    (flExt flClose : Fuel)
    (g0 g* : List (CallEdge {{SC.buildGlobals rs}} {{sig}})) →
    (∀ fl → flExt ≤Fuel fl →
      SC.Scoped.collectAllDefCalls rs sig fl (SC.Scoped.singDefScope rs) id [] ≡ Right g0) →
    (∀ fl → flClose ≤Fuel fl →
      runTCM {{SC.buildGlobals rs}} {{sig}}
             (closeGraphF {{SC.buildGlobals rs}} {{sig}} {{fl = fl}} g0)
             (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl) ≡ Right g*) →
    isClosedGraph {{SC.buildGlobals rs}} {{sig}} g* ≡ True →
    isTerminatingGraph {{SC.buildGlobals rs}} {{sig}} g* ≡ False →
    ∀ fl → maxF flExt flClose ≤Fuel fl →
    SC.Scoped.checkWfTermination rs sig fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  checkWfTermination-permanent-reject {rs = rs} {sig = sig} flExt flClose g0 g* hExt hCl hIsCl hNotTerm fl le =
    let eq1 = hExt fl (fl-trans (fl-maxL flExt flClose) le)
        eq2 = hCl  fl (fl-trans (fl-maxR flExt flClose) le)
        (Erased pCl , eq3) = TFB.checkClosedGraph-budget-zero rs sig g* hIsCl fl flNone
        eq4 : runTCM {{SC.buildGlobals rs}} {{sig}}
                     (checkTerminatingGraph {{SC.buildGlobals rs}} {{sig}} g*)
                     (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl)
              ≡ Left "termination check failed: non-terminating recursive call cycle detected"
        eq4 = InSig.tcm-ifDec-false {{SC.buildGlobals rs}} {{sig}}
                (isEquality (isTerminatingGraph {{SC.buildGlobals rs}} {{sig}} g*) True)
                hNotTerm
                (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl)
    in goChain eq1 eq2 eq3 eq4
    where
      @0 goChain :
        SC.Scoped.collectAllDefCalls rs sig fl (SC.Scoped.singDefScope rs) id [] ≡ Right g0 →
        runTCM {{SC.buildGlobals rs}} {{sig}}
               (closeGraphF {{SC.buildGlobals rs}} {{sig}} {{fl = fl}} g0)
               (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl) ≡ Right g* →
        ∀ {pCl} →
        runTCM {{SC.buildGlobals rs}} {{sig}}
               (checkClosedGraph {{SC.buildGlobals rs}} {{sig}} g*)
               (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl) ≡ Right (Erased pCl) →
        runTCM {{SC.buildGlobals rs}} {{sig}}
               (checkTerminatingGraph {{SC.buildGlobals rs}} {{sig}} g*)
               (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl)
          ≡ Left "termination check failed: non-terminating recursive call cycle detected" →
        SC.Scoped.checkWfTermination rs sig fl
        ≡ Left "termination check failed: non-terminating recursive call cycle detected"
      goChain e1 e2 e3 e4 rewrite e1 | e2 | e3 | e4 = refl

  -- Abstract-signature boolean check for closure + non-termination:
  -- runs `closeGraphF`, `isClosedGraph`, and `isTerminatingGraph` on an
  -- ABSTRACT `sig` variable so Agda never duplicates unfolded `Signature` records!
  @0 checkClosedRejectBool :
    ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}}
    (fl : Fuel) (g0 : List (CallEdge {{SC.buildGlobals rs}} {{sig}})) → Bool
  checkClosedRejectBool {rs = rs} {sig = sig} fl g0
    with runTCM {{SC.buildGlobals rs}} {{sig}}
           (closeGraphF {{SC.buildGlobals rs}} {{sig}} {{fl = fl}} g0)
           (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl)
  ... | Left _   = False
  ... | Right g* = isClosedGraph {{SC.buildGlobals rs}} {{sig}} g*
                   && not (isTerminatingGraph {{SC.buildGlobals rs}} {{sig}} g*)

  @0 and-bool-split : ∀ {a b : Bool} → (a && b) ≡ True → a ≡ True × b ≡ True
  and-bool-split {True}  refl = refl , refl
  and-bool-split {False} ()

  @0 not-true-false : ∀ {b : Bool} → not b ≡ True → b ≡ False
  not-true-false {False} refl = refl
  not-true-false {True}  ()

  @0 checkWfTerm-from-g0 :
    ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}}
    (fl : Fuel) (g0 : List (CallEdge {{SC.buildGlobals rs}} {{sig}})) →
    SC.Scoped.collectAllDefCalls rs sig fl (SC.Scoped.singDefScope rs) id [] ≡ Right g0 →
    checkClosedRejectBool {rs = rs} {sig = sig} fl g0 ≡ True →
    SC.Scoped.checkWfTermination rs sig fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  checkWfTerm-from-g0 {rs = rs} {sig = sig} fl g0 eqExt hRej
    with runTCM {{SC.buildGlobals rs}} {{sig}}
           (closeGraphF {{SC.buildGlobals rs}} {{sig}} {{fl = fl}} g0)
           (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl) in eqCl
  ... | Left _   = ⊥-elim {{SC.buildGlobals rs}} {{sig}} (fNeT hRej)
    where
      @0 fNeT : False ≡ True → ⊥
      fNeT ()
  ... | Right g* =
    let (hIsCl , hNotTm) = and-bool-split hRej
        hTmF = not-true-false hNotTm
        (Erased pCl , eq3) = TFB.checkClosedGraph-budget-zero rs sig g* hIsCl fl flNone
        eq4 : runTCM {{SC.buildGlobals rs}} {{sig}}
                     (checkTerminatingGraph {{SC.buildGlobals rs}} {{sig}} g*)
                     (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl)
              ≡ Left "termination check failed: non-terminating recursive call cycle detected"
        eq4 = InSig.tcm-ifDec-false {{SC.buildGlobals rs}} {{sig}}
                (isEquality (isTerminatingGraph {{SC.buildGlobals rs}} {{sig}} g*) True)
                hTmF
                (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl)
    in goChain eqExt eqCl eq3 eq4
    where
      @0 goChain :
        SC.Scoped.collectAllDefCalls rs sig fl (SC.Scoped.singDefScope rs) id [] ≡ Right g0 →
        runTCM {{SC.buildGlobals rs}} {{sig}}
               (closeGraphF {{SC.buildGlobals rs}} {{sig}} {{fl = fl}} g0)
               (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl) ≡ Right g* →
        ∀ {pCl} →
        runTCM {{SC.buildGlobals rs}} {{sig}}
               (checkClosedGraph {{SC.buildGlobals rs}} {{sig}} g*)
               (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl) ≡ Right (Erased pCl) →
        runTCM {{SC.buildGlobals rs}} {{sig}}
               (checkTerminatingGraph {{SC.buildGlobals rs}} {{sig}} g*)
               (MkTCEnv {{SC.buildGlobals rs}} {{sig}} (sing sig) fl)
          ≡ Left "termination check failed: non-terminating recursive call cycle detected" →
        SC.Scoped.checkWfTermination rs sig fl
        ≡ Left "termination check failed: non-terminating recursive call cycle detected"
      goChain e1 e2 e3 e4 rewrite e1 | e2 | e3 | e4 = refl

  -- Main permanent-rejection combinator: separates `collectAllDefCalls` (unfolded `sig`)
  -- from `closeGraphF`/`isClosedGraph`/`isTerminatingGraph` (ABSTRACT `sig`)!
  @0 permanent-reject-via-g0 :
    ∀ {rs : RawSignature} (sc : RawSignatureScoped rs)
    (flExt flClose : Fuel)
    (mkG0 : ∀ (sig : Signature {{SC.buildGlobals rs}}) → List (CallEdge {{SC.buildGlobals rs}} {{sig}})) →
    (∀ (sig : Signature {{SC.buildGlobals rs}}) →
      SC.Scoped.scopeCheckSignature rs ≡ Right sig →
      ∀ fl → flExt ≤Fuel fl →
        SC.Scoped.collectAllDefCalls rs sig fl (SC.Scoped.singDefScope rs) id [] ≡ Right (mkG0 sig)) →
    (∀ (sig : Signature {{SC.buildGlobals rs}}) fl → flClose ≤Fuel fl →
      checkClosedRejectBool {rs = rs} {sig = sig} fl (mkG0 sig) ≡ True) →
    ∀ fl → maxF flExt flClose ≤Fuel fl →
    SC.Scoped.checkWfTermination rs (scopedSigOf sc) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  permanent-reject-via-g0 sc flExt flClose mkG0 hExt hRej fl le =
    checkWfTerm-from-g0 fl (mkG0 (scopedSigOf sc))
      (hExt (scopedSigOf sc) (scopedEqOf sc) fl (fl-trans (fl-maxL flExt flClose) le))
      (hRej (scopedSigOf sc) fl (fl-trans (fl-maxR flExt flClose) le))

  -- Helper: contradiction from `SourceRecDefs` when `checkWfTermination` permanently rejects!
  @0 no-sourceRec-of-permanent-reject :
    ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}}
    {ord : DD.DefOrder rs sig} {decArg : Nat → Index}
    (flR : Fuel) →
    (∀ fl → flR ≤Fuel fl →
      SC.Scoped.checkWfTermination rs sig fl
      ≡ Left "termination check failed: non-terminating recursive call cycle detected") →
    SSR.SourceRecDefs rs sig ord decArg → ⊥
  no-sourceRec-of-permanent-reject {rs = rs} {sig = sig} flR hRej hSR =
    let (flS , hOk) = STC.sourceStructural-termination-complete rs sig hSR
        fl          = maxF flR flS
        (_ , eqR)   = hOk fl (fl-maxR flR flS)
        eqL         = hRej fl (fl-maxL flR flS)
    in left-ne-right (trans (sym eqL) eqR)
    where
      @0 left-ne-right : ∀ {A B : Set} {x : A} {y : B} → Left x ≡ Right y → ⊥
      left-ne-right ()

------------------------------------------------------------------------
-- Adversarial Raw Signatures (Scenarios 1–15)

-- 1. Direct self-loop: `f x = f x`
rs-selfLoop : RawSignature
rs-selfLoop = MkRawSignature
  (MkRawDefEntry "loop" QOmega tyNatToNat (RFunctionDef (RLam (RApp (RDef 0) (RVar 0)))) ∷ [])
  (dataNat ∷ []) []

@0 sc-selfLoop : RawSignatureScoped rs-selfLoop
sc-selfLoop = fromJust-ok (recognizeRawSignatureScoped rs-selfLoop) refl

-- 2. Growing recursion: `f x = f (suc x)`
rs-grow : RawSignature
rs-grow = MkRawSignature
  (MkRawDefEntry "grow" QOmega tyNatToNat (RFunctionDef (RLam (RApp (RDef 0) (rSuc (RVar 0))))) ∷ [])
  (dataNat ∷ []) []

@0 sc-grow : RawSignatureScoped rs-grow
sc-grow = fromJust-ok (recognizeRawSignatureScoped rs-grow) refl

-- 3. Ignoring the smaller pattern variable: `f zero = zero; f (suc n) = f (suc n)`
rs-ignoreSmaller : RawSignature
rs-ignoreSmaller = MkRawSignature
  (MkRawDefEntry "ign" QOmega tyNatToNat
    (RFunctionDef (RLam (RCase 0 (RVar 0)
      (RBBranch 0 rZero ∷ RBBranch 1 (RApp (RDef 0) (rSuc (RVar 0))) ∷ [])
      tyNat))) ∷ [])
  (dataNat ∷ []) []

@0 sc-ignoreSmaller : RawSignatureScoped rs-ignoreSmaller
sc-ignoreSmaller = fromJust-ok (recognizeRawSignatureScoped rs-ignoreSmaller) refl

-- 5. Mutual recursion without decrease: `f x = g x; g x = f x`
rs-mutLoop : RawSignature
rs-mutLoop = MkRawSignature
  (MkRawDefEntry "f" QOmega tyNatToNat (RFunctionDef (RLam (RApp (RDef 1) (RVar 0))))
   ∷ MkRawDefEntry "g" QOmega tyNatToNat (RFunctionDef (RLam (RApp (RDef 0) (RVar 0))))
   ∷ [])
  (dataNat ∷ []) []

@0 sc-mutLoop : RawSignatureScoped rs-mutLoop
sc-mutLoop = fromJust-ok (recognizeRawSignatureScoped rs-mutLoop) refl

-- 6. Mutual recursion with one decreasing edge and one growing edge:
--    `f zero = zero; f (suc n) = g n; g x = f (suc x)`
rs-mutGrow : RawSignature
rs-mutGrow = MkRawSignature
  (MkRawDefEntry "f" QOmega tyNatToNat
     (RFunctionDef (RLam (RCase 0 (RVar 0)
       (RBBranch 0 rZero ∷ RBBranch 1 (RApp (RDef 1) (RVar 0)) ∷ []) tyNat)))
   ∷ MkRawDefEntry "g" QOmega tyNatToNat
     (RFunctionDef (RLam (RApp (RDef 0) (rSuc (RVar 0)))))
   ∷ [])
  (dataNat ∷ []) []

@0 sc-mutGrow : RawSignatureScoped rs-mutGrow
sc-mutGrow = fromJust-ok (recognizeRawSignatureScoped rs-mutGrow) refl

-- 7. Branch with BOTH one valid recursive call AND one invalid recursive call:
--    `f zero = zero; f (suc n) = add (f n) (f (suc n))`
rs-mixedBranch : RawSignature
rs-mixedBranch = MkRawSignature
  (defAdd
   ∷ MkRawDefEntry "bad" QOmega tyNatToNat
       (RFunctionDef (RLam (RCase 0 (RVar 0)
         (RBBranch 0 rZero
          ∷ RBBranch 1 (RApp (RApp (RDef 0) (RApp (RDef 1) (RVar 0))) (RApp (RDef 1) (rSuc (RVar 0))))
          ∷ [])
         tyNat)))
   ∷ [])
  (dataNat ∷ []) []

@0 sc-mixedBranch : RawSignatureScoped rs-mixedBranch
sc-mixedBranch = fromJust-ok (recognizeRawSignatureScoped rs-mixedBranch) refl

-- 8. Invalid recursive call hidden inside a function application:
--    `bump x = suc x; f zero = zero; f (suc n) = bump (f (suc n))`
rs-hiddenApp : RawSignature
rs-hiddenApp = MkRawSignature
  (MkRawDefEntry "bump" QOmega tyNatToNat (RFunctionDef (RLam (rSuc (RVar 0))))
   ∷ MkRawDefEntry "f" QOmega tyNatToNat
       (RFunctionDef (RLam (RCase 0 (RVar 0)
         (RBBranch 0 rZero
          ∷ RBBranch 1 (RApp (RDef 0) (RApp (RDef 1) (rSuc (RVar 0))))
          ∷ [])
         tyNat)))
   ∷ [])
  (dataNat ∷ []) []

@0 sc-hiddenApp : RawSignatureScoped rs-hiddenApp
sc-hiddenApp = fromJust-ok (recognizeRawSignatureScoped rs-hiddenApp) refl

-- 9. Non-decreasing recursive call in the non-selected (`zero`) branch:
--    `f zero = f zero; f (suc n) = f n`
rs-badZeroBranch : RawSignature
rs-badZeroBranch = MkRawSignature
  (MkRawDefEntry "f" QOmega tyNatToNat
    (RFunctionDef (RLam (RCase 0 (RVar 0)
      (RBBranch 0 (RApp (RDef 0) rZero)
       ∷ RBBranch 1 (RApp (RDef 0) (RVar 0))
       ∷ [])
      tyNat))) ∷ [])
  (dataNat ∷ []) []

@0 sc-badZeroBranch : RawSignatureScoped rs-badZeroBranch
sc-badZeroBranch = fromJust-ok (recognizeRawSignatureScoped rs-badZeroBranch) refl

-- 10. Shadowed lambda binder hiding the decreasing variable:
--     `f zero = zero; f (suc n) = (λ n → f n) (suc n)`
rs-shadowLam : RawSignature
rs-shadowLam = MkRawSignature
  (MkRawDefEntry "f" QOmega tyNatToNat
    (RFunctionDef (RLam (RCase 0 (RVar 0)
      (RBBranch 0 rZero
       ∷ RBBranch 1 (RApp (RLam (RApp (RDef 0) (RVar 0))) (rSuc (RVar 0)))
       ∷ [])
      tyNat))) ∷ [])
  (dataNat ∷ []) []

@0 sc-shadowLam : RawSignatureScoped rs-shadowLam
sc-shadowLam = fromJust-ok (recognizeRawSignatureScoped rs-shadowLam) refl

-- 11. Wrong variable after branch context extension:
--     `addWrong zero m = m; addWrong (suc n) m = addWrong m m`
--     (arg 0 gets `m` = var 1 instead of `n` = var 0; creates idempotent non-decreasing loop!)
rs-wrongBranchVar : RawSignature
rs-wrongBranchVar = MkRawSignature
  (MkRawDefEntry "addWrong" QOmega tyNat2ToNat
    (RFunctionDef (RLam (RLam (RCase 0 (RVar 1)
      (RBBranch 0 (RVar 0)
       ∷ RBBranch 1 (RApp (RApp (RDef 0) (RVar 1)) (RVar 1))
       ∷ [])
      tyNat)))) ∷ [])
  (dataNat ∷ []) []

@0 sc-wrongBranchVar : RawSignatureScoped rs-wrongBranchVar
sc-wrongBranchVar = fromJust-ok (recognizeRawSignatureScoped rs-wrongBranchVar) refl

-- 13. Partial application of a recursive function:
--     `part : Nat → Nat → Nat; part zero = λ m → m; part (suc n) = part (suc n)`
rs-partialApp : RawSignature
rs-partialApp = MkRawSignature
  (MkRawDefEntry "part" QOmega tyNat2ToNat
    (RFunctionDef (RLam (RCase 0 (RVar 0)
      (RBBranch 0 (RLam (RVar 0))
       ∷ RBBranch 1 (RApp (RDef 0) (rSuc (RVar 0)))
       ∷ [])
      tyNatToNat))) ∷ [])
  (dataNat ∷ []) []

@0 sc-partialApp : RawSignatureScoped rs-partialApp
sc-partialApp = fromJust-ok (recognizeRawSignatureScoped rs-partialApp) refl

-- 14. 3-function non-decreasing cycle: `f x = g x; g x = h x; h x = f x`
rs-cycle3 : RawSignature
rs-cycle3 = MkRawSignature
  (MkRawDefEntry "f" QOmega tyNatToNat (RFunctionDef (RLam (RApp (RDef 1) (RVar 0))))
   ∷ MkRawDefEntry "g" QOmega tyNatToNat (RFunctionDef (RLam (RApp (RDef 2) (RVar 0))))
   ∷ MkRawDefEntry "h" QOmega tyNatToNat (RFunctionDef (RLam (RApp (RDef 0) (RVar 0))))
   ∷ [])
  (dataNat ∷ []) []

@0 sc-cycle3 : RawSignatureScoped rs-cycle3
sc-cycle3 = fromJust-ok (recognizeRawSignatureScoped rs-cycle3) refl

------------------------------------------------------------------------
-- Negative & Adversarial Theorems (N01–N30)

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
            lookupSizeEnv extendSizeEnvR rScopeVars
            SC.Scoped.collectAllDefCalls

  private
    @0 def0-selfLoop : NameIn (Globals.defScope (SC.buildGlobals rs-selfLoop))
    def0-selfLoop = ⟨ "loop" ⟩ inHere

    @0 def0-grow : NameIn (Globals.defScope (SC.buildGlobals rs-grow))
    def0-grow = ⟨ "grow" ⟩ inHere

  -- N01–N03: Scenario 1 — Direct self-loop (`f x = f x`)
  --   N01: `discoverSingleRecArg` returns `Nothing`
  --   N02: PERMANENT `checkWfTermination` rejection at EVERY fuel ≥ 4!
  --   N03: Witness impossibility: `∀ ord decArg → SourceRecDefs rs-selfLoop sig ord decArg → ⊥`!
  @0 neg01-selfLoop-discover :
    SRV.discoverSingleRecArg rs-selfLoop (scopedSigOf sc-selfLoop) (λ _ → 0) def0-selfLoop ≡ Nothing
  neg01-selfLoop-discover with scopedSigOf sc-selfLoop | scopedEqOf sc-selfLoop
  ... | _ | refl = refl

  @0 neg02-selfLoop-permanent-reject :
    ∀ fl → fuelOfNat 4 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-selfLoop (scopedSigOf sc-selfLoop) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg02-selfLoop-permanent-reject with scopedSigOf sc-selfLoop | scopedEqOf sc-selfLoop
  ... | sig | refl =
    let g0 = MkCallEdge {{SC.buildGlobals rs-selfLoop}} {{sig}} 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ []) ∷ []
    in checkWfTermination-permanent-reject {rs = rs-selfLoop} {sig = sig}
         (fuelOfNat 4) (fuelOfNat 1) g0 g0
         (λ { (More {{More {{More {{More {{_}}}}}}}}) (flMore (flMore (flMore (flMore _)))) → refl })
         (TFB.closedGraph-budget-one rs-selfLoop sig g0 refl)
         refl refl

  @0 neg03-selfLoop-no-witness :
    ∀ ord decArg → SSR.SourceRecDefs rs-selfLoop (scopedSigOf sc-selfLoop) ord decArg → ⊥
  neg03-selfLoop-no-witness ord decArg =
    no-sourceRec-of-permanent-reject (fuelOfNat 4) neg02-selfLoop-permanent-reject

  -- N04–N06: Scenario 2 — Growing recursion (`f x = f (suc x)`)
  @0 neg04-grow-discover :
    SRV.discoverSingleRecArg rs-grow (scopedSigOf sc-grow) (λ _ → 0) def0-grow ≡ Nothing
  neg04-grow-discover with scopedSigOf sc-grow | scopedEqOf sc-grow
  ... | _ | refl = refl

  @0 neg05-grow-permanent-reject :
    ∀ fl → fuelOfNat 5 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-grow (scopedSigOf sc-grow) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg05-grow-permanent-reject with scopedSigOf sc-grow | scopedEqOf sc-grow
  ... | sig | refl =
    let g0 = MkCallEdge {{SC.buildGlobals rs-grow}} {{sig}} 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ []) ∷ []
    in checkWfTermination-permanent-reject {rs = rs-grow} {sig = sig}
         (fuelOfNat 5) (fuelOfNat 1) g0 g0
         (λ { (More {{More {{More {{More {{More {{_}}}}}}}}}}) (flMore (flMore (flMore (flMore (flMore _))))) → refl })
         (TFB.closedGraph-budget-one rs-grow sig g0 refl)
         refl refl

  @0 neg06-grow-no-witness :
    ∀ ord decArg → SSR.SourceRecDefs rs-grow (scopedSigOf sc-grow) ord decArg → ⊥
  neg06-grow-no-witness ord decArg =
    no-sourceRec-of-permanent-reject (fuelOfNat 5) neg05-grow-permanent-reject

  -- N07–N09: Scenario 3 — Ignoring the smaller pattern variable (`f (suc n) = f (suc n)`)
  @0 neg07-ignoreSmaller-recognize :
    SRV.recognizeSourceRecDefs rs-ignoreSmaller (scopedSigOf sc-ignoreSmaller) (λ _ → 0) (λ _ → Zero) ≡ Nothing
  neg07-ignoreSmaller-recognize with scopedSigOf sc-ignoreSmaller | scopedEqOf sc-ignoreSmaller
  ... | _ | refl = refl

  @0 neg08-ignoreSmaller-permanent-reject :
    ∀ fl → fuelOfNat 6 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-ignoreSmaller (scopedSigOf sc-ignoreSmaller) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg08-ignoreSmaller-permanent-reject with scopedSigOf sc-ignoreSmaller | scopedEqOf sc-ignoreSmaller
  ... | sig | refl =
    let g0 = MkCallEdge {{SC.buildGlobals rs-ignoreSmaller}} {{sig}} 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ []) ∷ []
    in checkWfTermination-permanent-reject {rs = rs-ignoreSmaller} {sig = sig}
         (fuelOfNat 6) (fuelOfNat 1) g0 g0
         (λ { (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
              (flMore (flMore (flMore (flMore (flMore (flMore _)))))) → refl })
         (TFB.closedGraph-budget-one rs-ignoreSmaller sig g0 refl)
         refl refl

  @0 neg09-ignoreSmaller-no-witness :
    ∀ ord decArg → SSR.SourceRecDefs rs-ignoreSmaller (scopedSigOf sc-ignoreSmaller) ord decArg → ⊥
  neg09-ignoreSmaller-no-witness ord decArg =
    no-sourceRec-of-permanent-reject (fuelOfNat 6) neg08-ignoreSmaller-permanent-reject

  -- N10–N11: Scenario 4 — Wrong `decArg` on `add` (`Suc Zero` instead of `Zero`):
  --   FRAGMENT/CHOICE FAILURE while `checkWfTermination` ACCEPTS `rs-add` (`pos06-add-termination`)!
  @0 neg10-add-wrongDecArg-recognize :
    SRV.recognizeSourceRecDefs rs-add (scopedSigOf sc-add) (λ _ → 0) (λ _ → Suc Zero) ≡ Nothing
  neg10-add-wrongDecArg-recognize with scopedSigOf sc-add | scopedEqOf sc-add
  ... | _ | refl = refl

  @0 neg11-add-wrongDecArg-no-witness :
    SSR.SourceRecDefs rs-add (scopedSigOf sc-add) (λ _ → 0) (λ _ → Suc Zero) → ⊥
  neg11-add-wrongDecArg-no-witness hSR =
    let g = STC.sourceStructural-to-graph rs-add (scopedSigOf sc-add) hSR
        gEq = transport (λ es → AllList {{SC.buildGlobals rs-add}} {{scopedSigOf sc-add}}
                                  (SRC.StructRecEdge rs-add (scopedSigOf sc-add) (λ _ → 0) (λ _ → Suc Zero)) es)
                pos05-add-extracted g
    in go gEq
    where
      @0 go : AllList {{SC.buildGlobals rs-add}} {{scopedSigOf sc-add}}
                (SRC.StructRecEdge rs-add (scopedSigOf sc-add) (λ _ → 0) (λ _ → Suc Zero))
                (MkCallEdge {{SC.buildGlobals rs-add}} {{scopedSigOf sc-add}}
                   0 (Suc (Suc (Suc Zero))) 0
                   ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ []) ∷ []) → ⊥
      go (allCons (SRC.sreAcyclic ()) _)
      go (allCons (SRC.sreDec _ ()) _)

  -- N12–N13: Scenario 5 — Mutual recursion without decrease (`f x = g x; g x = f x`)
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
            lookupSizeEnv extendSizeEnvR rScopeVars
            SC.Scoped.collectAllDefCalls

  @0 neg12-mutLoop-recognize :
    SRV.recognizeSourceRecDefs rs-mutLoop (scopedSigOf sc-mutLoop) (λ _ → 0) (λ _ → Zero) ≡ Nothing
  neg12-mutLoop-recognize with scopedSigOf sc-mutLoop | scopedEqOf sc-mutLoop
  ... | _ | refl = refl

  @0 neg13-mutLoop-reject :
    ∀ fl → fuelOfNat 4 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-mutLoop (scopedSigOf sc-mutLoop) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg13-mutLoop-reject =
    permanent-reject-via-g0 sc-mutLoop (fuelOfNat 4) (fuelOfNat 3)
      (λ sig → MkCallEdge {{SC.buildGlobals rs-mutLoop}} {{sig}} 1 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ [])
             ∷ MkCallEdge {{SC.buildGlobals rs-mutLoop}} {{sig}} 0 (Suc (Suc Zero)) 1 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ []) ∷ [])
      (λ { _ refl (More {{More {{More {{More {{_}}}}}}}}) (flMore (flMore (flMore (flMore _)))) → refl })
      (λ { _ (More {{More {{More {{_}}}}}}) (flMore (flMore (flMore _))) → refl })

  -- N14–N15: Scenario 6 — Mutual recursion with one decreasing edge and one growing edge
  @0 neg14-mutGrow-recognize :
    SRV.recognizeSourceRecDefs rs-mutGrow (scopedSigOf sc-mutGrow) (λ _ → 0) (λ _ → Zero) ≡ Nothing
  neg14-mutGrow-recognize with scopedSigOf sc-mutGrow | scopedEqOf sc-mutGrow
  ... | _ | refl = refl

  @0 neg15-mutGrow-reject :
    ∀ fl → fuelOfNat 6 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-mutGrow (scopedSigOf sc-mutGrow) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg15-mutGrow-reject =
    permanent-reject-via-g0 sc-mutGrow (fuelOfNat 6) (fuelOfNat 3)
      (λ sig → MkCallEdge {{SC.buildGlobals rs-mutGrow}} {{sig}} 1 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ [])
             ∷ MkCallEdge {{SC.buildGlobals rs-mutGrow}} {{sig}} 0 (Suc (Suc Zero)) 1 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []) ∷ [])
      (λ { _ refl (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                  (flMore (flMore (flMore (flMore (flMore (flMore _)))))) → refl })
      (λ { _ (More {{More {{More {{_}}}}}}) (flMore (flMore (flMore _))) → refl })

  -- N16–N17: Scenario 7 — Branch with BOTH one valid call and one invalid call
  @0 neg16-mixedBranch-recognize :
    SRV.recognizeSourceRecDefs rs-mixedBranch (scopedSigOf sc-mixedBranch) id (λ _ → Zero) ≡ Nothing
  neg16-mixedBranch-recognize with scopedSigOf sc-mixedBranch | scopedEqOf sc-mixedBranch
  ... | _ | refl = refl

  @0 neg17-mixedBranch-reject :
    ∀ fl → fuelOfNat 8 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-mixedBranch (scopedSigOf sc-mixedBranch) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg17-mixedBranch-reject =
    permanent-reject-via-g0 sc-mixedBranch (fuelOfNat 8) (fuelOfNat 3)
      (λ sig → MkCallEdge {{SC.buildGlobals rs-mixedBranch}} {{sig}} 1 (Suc (Suc Zero)) 1 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ [])
             ∷ MkCallEdge {{SC.buildGlobals rs-mixedBranch}} {{sig}} 1 (Suc (Suc Zero)) 1 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
             ∷ MkCallEdge {{SC.buildGlobals rs-mixedBranch}} {{sig}} 1 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ [])
             ∷ MkCallEdge {{SC.buildGlobals rs-mixedBranch}} {{sig}} 0 (Suc (Suc (Suc Zero))) 0
                 ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ []) ∷ [])
      (λ { _ refl (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                  (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore _)))))))) → refl })
      (λ { _ (More {{More {{More {{_}}}}}}) (flMore (flMore (flMore _))) → refl })

  -- N18–N19: Scenario 8 — Invalid recursive call hidden inside a function application
  @0 neg18-hiddenApp-recognize :
    SRV.recognizeSourceRecDefs rs-hiddenApp (scopedSigOf sc-hiddenApp) id (λ _ → Zero) ≡ Nothing
  neg18-hiddenApp-recognize with scopedSigOf sc-hiddenApp | scopedEqOf sc-hiddenApp
  ... | _ | refl = refl

  @0 neg19-hiddenApp-reject :
    ∀ fl → fuelOfNat 7 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-hiddenApp (scopedSigOf sc-hiddenApp) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg19-hiddenApp-reject =
    permanent-reject-via-g0 sc-hiddenApp (fuelOfNat 7) (fuelOfNat 2)
      (λ sig → MkCallEdge {{SC.buildGlobals rs-hiddenApp}} {{sig}} 1 (Suc (Suc Zero)) 1 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ [])
             ∷ MkCallEdge {{SC.buildGlobals rs-hiddenApp}} {{sig}} 1 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ []) ∷ [])
      (λ { _ refl (More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}})
                  (flMore (flMore (flMore (flMore (flMore (flMore (flMore _))))))) → refl })
      (λ { _ (More {{More {{_}}}}) (flMore (flMore _)) → refl })

  -- N20–N21: Scenario 9 — Non-decreasing recursive call in non-selected (`zero`) branch
  @0 neg20-badZeroBranch-recognize :
    SRV.recognizeSourceRecDefs rs-badZeroBranch (scopedSigOf sc-badZeroBranch) (λ _ → 0) (λ _ → Zero) ≡ Nothing
  neg20-badZeroBranch-recognize with scopedSigOf sc-badZeroBranch | scopedEqOf sc-badZeroBranch
  ... | _ | refl = refl

  @0 neg21-badZeroBranch-reject :
    ∀ fl → fuelOfNat 6 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-badZeroBranch (scopedSigOf sc-badZeroBranch) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg21-badZeroBranch-reject =
    permanent-reject-via-g0 sc-badZeroBranch (fuelOfNat 6) (fuelOfNat 2)
      (λ sig → MkCallEdge {{SC.buildGlobals rs-badZeroBranch}} {{sig}} 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
             ∷ MkCallEdge {{SC.buildGlobals rs-badZeroBranch}} {{sig}} 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ []) ∷ [])
      (λ { _ refl (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                  (flMore (flMore (flMore (flMore (flMore (flMore _)))))) → refl })
      (λ { _ (More {{More {{_}}}}) (flMore (flMore _)) → refl })

  -- N22–N23: Scenario 10 — Shadowed lambda binder hiding the decreasing variable
  @0 neg22-shadowLam-recognize :
    SRV.recognizeSourceRecDefs rs-shadowLam (scopedSigOf sc-shadowLam) (λ _ → 0) (λ _ → Zero) ≡ Nothing
  neg22-shadowLam-recognize with scopedSigOf sc-shadowLam | scopedEqOf sc-shadowLam
  ... | _ | refl = refl

  @0 neg23-shadowLam-reject :
    ∀ fl → fuelOfNat 7 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-shadowLam (scopedSigOf sc-shadowLam) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg23-shadowLam-reject =
    permanent-reject-via-g0 sc-shadowLam (fuelOfNat 7) (fuelOfNat 1)
      (λ sig → MkCallEdge {{SC.buildGlobals rs-shadowLam}} {{sig}} 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ []) ∷ [])
      (λ { _ refl (More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}})
                  (flMore (flMore (flMore (flMore (flMore (flMore (flMore _))))))) → refl })
      (λ { _ (More {{_}}) (flMore _) → refl })

  -- N24–N25: Scenario 11 — Wrong variable after branch context extension (`swapBad (suc n) m = swapBad m n`)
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
            lookupSizeEnv extendSizeEnvR rScopeVars
            SC.Scoped.collectAllDefCalls

  @0 neg24-wrongBranchVar-recognize :
    SRV.recognizeSourceRecDefs rs-wrongBranchVar (scopedSigOf sc-wrongBranchVar) (λ _ → 0) (λ _ → Zero) ≡ Nothing
  neg24-wrongBranchVar-recognize with scopedSigOf sc-wrongBranchVar | scopedEqOf sc-wrongBranchVar
  ... | _ | refl = refl

  @0 neg25-wrongBranchVar-reject :
    ∀ fl → fuelOfNat 7 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-wrongBranchVar (scopedSigOf sc-wrongBranchVar) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg25-wrongBranchVar-reject =
    permanent-reject-via-g0 sc-wrongBranchVar (fuelOfNat 7) (fuelOfNat 1)
      (λ sig → MkCallEdge {{SC.buildGlobals rs-wrongBranchVar}} {{sig}} 0 (Suc (Suc (Suc Zero))) 0
                 ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ []) ∷ [])
      (λ { _ refl (More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}})
                  (flMore (flMore (flMore (flMore (flMore (flMore (flMore _))))))) → refl })
      (λ { _ (More {{_}}) (flMore _) → refl })

  -- N26: Scenario 12 — Out-of-bounds `decArg = Suc Zero` on 1-arg `countdown`
  --   (FRAGMENT CHOICE FAILURE while `checkWfTermination` accepts `rs-countdown` via `pos03-countdown-termination`!)
  @0 neg26-countdown-oobDecArg-recognize :
    SRV.recognizeSourceRecDefs rs-countdown (scopedSigOf sc-countdown) (λ _ → 0) (λ _ → Suc Zero) ≡ Nothing
  neg26-countdown-oobDecArg-recognize with scopedSigOf sc-countdown | scopedEqOf sc-countdown
  ... | _ | refl = refl

  -- N27–N28: Scenario 13 — Partial application of recursive function (`part (suc n) = part (suc n)`)
  @0 neg27-partialApp-recognize :
    SRV.recognizeSourceRecDefs rs-partialApp (scopedSigOf sc-partialApp) (λ _ → 0) (λ _ → Zero) ≡ Nothing
  neg27-partialApp-recognize with scopedSigOf sc-partialApp | scopedEqOf sc-partialApp
  ... | _ | refl = refl

  @0 neg28-partialApp-reject :
    ∀ fl → fuelOfNat 6 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-partialApp (scopedSigOf sc-partialApp) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg28-partialApp-reject =
    permanent-reject-via-g0 sc-partialApp (fuelOfNat 6) (fuelOfNat 1)
      (λ sig → MkCallEdge {{SC.buildGlobals rs-partialApp}} {{sig}} 0 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ []) ∷ [])
      (λ { _ refl (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                  (flMore (flMore (flMore (flMore (flMore (flMore _)))))) → refl })
      (λ { _ (More {{_}}) (flMore _) → refl })

  -- N29–N30: Scenario 14 — 3-function non-decreasing cycle (`f → g → h → f`)
  @0 neg29-cycle3-recognize :
    SRV.recognizeSourceRecDefs rs-cycle3 (scopedSigOf sc-cycle3) (λ _ → 0) (λ _ → Zero) ≡ Nothing
  neg29-cycle3-recognize with scopedSigOf sc-cycle3 | scopedEqOf sc-cycle3
  ... | _ | refl = refl

  @0 neg30-cycle3-reject :
    ∀ fl → fuelOfNat 4 ≤Fuel fl →
    SC.Scoped.checkWfTermination rs-cycle3 (scopedSigOf sc-cycle3) fl
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg30-cycle3-reject =
    permanent-reject-via-g0 sc-cycle3 (fuelOfNat 4) (fuelOfNat 4)
      (λ sig → MkCallEdge {{SC.buildGlobals rs-cycle3}} {{sig}} 2 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ [])
             ∷ MkCallEdge {{SC.buildGlobals rs-cycle3}} {{sig}} 1 (Suc (Suc Zero)) 2 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ [])
             ∷ MkCallEdge {{SC.buildGlobals rs-cycle3}} {{sig}} 0 (Suc (Suc Zero)) 1 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ []) ∷ [])
      (λ { _ refl (More {{More {{More {{More {{_}}}}}}}}) (flMore (flMore (flMore (flMore _)))) → refl })
      (λ { _ (More {{More {{More {{More {{_}}}}}}}}) (flMore (flMore (flMore (flMore _)))) → refl })

  -- N31: Scenario 15 — Wrong stratum ordering on `add` + `mul` (`ord(add) = 1, ord(mul) = 0`)
  --   (FRAGMENT CHOICE FAILURE while `checkWfTermination` accepts `rs-mul` via `pos14-mul-termination`!)
  @0 neg31-mul-wrongOrder-recognize :
    SRV.recognizeSourceRecDefs rs-mul (scopedSigOf sc-mul) (λ { 0 → 1 ; (suc _) → 0 }) (λ _ → Zero) ≡ Nothing
  neg31-mul-wrongOrder-recognize with scopedSigOf sc-mul | scopedEqOf sc-mul
  ... | _ | refl = refl

  -- N32–N33: POSITIVE BOUNDARY COUNTEREXAMPLES (outside restricted `SourceRecDefs`,
  --   REJECTED by `recognizeSourceRecDefs` / `discoverSingleRecArg`, yet ACCEPTED by
  --   production `checkWfTermination` via Part X `ExtendedStructuralRecursion`!)
  @0 neg32-weakStrict-outside-sourceRec :
    SRV.recognizeSourceRecDefs rs-weakStrict (scopedSigOf sc-weakStrict) (λ _ → 0) (λ _ → Zero) ≡ Nothing
  neg32-weakStrict-outside-sourceRec with scopedSigOf sc-weakStrict | scopedEqOf sc-weakStrict
  ... | _ | refl = refl

  @0 def0-lexRec : NameIn (Globals.defScope (SC.buildGlobals rs-lexRec))
  def0-lexRec = ⟨ "lex" ⟩ inHere

  @0 neg33-lexRec-outside-sourceRec :
    SRV.discoverSingleRecArg rs-lexRec (scopedSigOf sc-lexRec) (λ _ → 0) def0-lexRec ≡ Nothing
  neg33-lexRec-outside-sourceRec with scopedSigOf sc-lexRec | scopedEqOf sc-lexRec
  ... | _ | refl = refl

-- N32 and N33 above test search. These independent arguments rule out
-- every ordering and choice of argument, including out-of-range indices.
private
  module Boundary (rs : RawSignature) (sig : Signature {{SC.buildGlobals rs}}) where
    private
      instance
        @0 iGlobals : Globals
        iGlobals = SC.buildGlobals rs
        iSig : Signature
        iSig = sig

    open SRC rs sig using (StructRecGraph; sreAcyclic; sreDec; matEntry; nat-<-trans')

    @0 weakGraph : ∀ ord dec →
      StructRecGraph ord dec
        (MkCallEdge 1 (Suc (Suc Zero)) 0 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
         ∷ MkCallEdge 0 (Suc (Suc Zero)) 1 ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ []) ∷ []) → ⊥
    weakGraph ord dec (allCons (sreAcyclic a) (allCons (sreAcyclic b) _)) =
      nat-<-irrefl {ord 0} (nat-<-trans' {ord 0} {ord 1} {ord 0} a b)
    weakGraph ord dec (allCons (sreDec eq _) (allCons (sreAcyclic b) _)) =
      nat-<-irrefl {ord 1} (transport (λ k → (ord 1 < k) ≡ True)
        (nat-eq-to-≡ {ord 0} {ord 1} eq) b)
    weakGraph ord dec (allCons _ (allCons (sreDec _ bad) _)) =
      noStrict (dec 1) (dec 0) bad
      where
        @0 noStrict : ∀ i j → matEntry (Suc i) (Suc j)
          ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ []) ≡ OLt → ⊥
        noStrict Zero Zero ()
        noStrict Zero (Suc _) ()
        noStrict (Suc _) _ ()

    @0 lexGraph : ∀ ord dec →
      StructRecGraph ord dec
        (MkCallEdge 0 (Suc (Suc (Suc Zero))) 0
          ((OUn ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLt ∷ []) ∷ [])
         ∷ MkCallEdge 0 (Suc (Suc (Suc Zero))) 0
          ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OUn ∷ []) ∷ []) ∷ []) → ⊥
    lexGraph ord dec (allCons (sreAcyclic a) _) = nat-<-irrefl {ord 0} a
    lexGraph ord dec (allCons _ (allCons (sreAcyclic b) _)) = nat-<-irrefl {ord 0} b
    lexGraph ord dec (allCons (sreDec _ a) (allCons (sreDec _ b) _)) =
      incompatible (dec 0) a b
      where
        @0 incompatible : ∀ i →
          matEntry (Suc i) (Suc i)
            ((OUn ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLt ∷ []) ∷ []) ≡ OLt →
          matEntry (Suc i) (Suc i)
            ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OUn ∷ []) ∷ []) ≡ OLt → ⊥
        incompatible Zero () _
        incompatible (Suc Zero) _ ()
        incompatible (Suc (Suc _)) () _

@0 neg32-weakStrict-no-witness :
  ∀ ord dec → SSR.SourceRecDefs rs-weakStrict (scopedSigOf sc-weakStrict) ord dec → ⊥
neg32-weakStrict-no-witness ord dec h =
  let sig = scopedSigOf sc-weakStrict
  in Boundary.weakGraph rs-weakStrict sig ord dec
       (transport (SRC.StructRecGraph rs-weakStrict sig ord dec) pos31-weakStrict-extracted
         (STC.sourceStructural-to-graph rs-weakStrict sig h))

@0 neg33-lexRec-no-witness :
  ∀ ord dec → SSR.SourceRecDefs rs-lexRec (scopedSigOf sc-lexRec) ord dec → ⊥
neg33-lexRec-no-witness ord dec h =
  let sig = scopedSigOf sc-lexRec
  in Boundary.lexGraph rs-lexRec sig ord dec
       (transport (SRC.StructRecGraph rs-lexRec sig ord dec) pos29-lexRec-extracted
         (STC.sourceStructural-to-graph rs-lexRec sig h))
