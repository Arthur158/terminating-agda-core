{-# OPTIONS --erasure #-}

-- | Part XI of C04: Executable Proved-Sufficient Termination Fuel Bounds.
--
-- Derives computable, proved-sufficient fuel bounds for the stages of
-- `checkWfTermination` WITHOUT unproved `≤Fuel` assumptions:
--
--   1. `missing-le-len`: `missing U g ≤ listLen U` for any universe `U` and graph `g`.
--   2. `closureBudget maxN maxH maxW = natToFuel (suc (listLen (edgeUniverse maxN maxH maxW)))`:
--      computable closure fuel bound proved sufficient by `closureBudget-sufficient`
--      for ANY well-dimensioned call graph `g` (acyclic OR cyclic!).
--   3. `closedGraph-budget-one`: when `g` is already transitively closed
--      (`isClosedGraph g ≡ True`, e.g. single-function recursion), `fuelOfNat 1`
--      suffices for `closeGraphF`!
--   4. `checkClosedGraph-budget-zero` & `checkTerminatingGraph-budget-zero`:
--      `None` (`fuelOfNat 0`) suffices for both graph certification stages.
--   5. `CertifiedTerminationBudget rs sig`: pairs a non-erased runtime `Fuel`
--      with an erased `@0` proof that `checkWfTermination sig fl` succeeds
--      at EVERY `fl ≥ ctbBudget`.
--   6. `combineTerminationBudgets`: combines proved-sufficient runtime budgets
--      for extraction, closure, and coverage into a `CertifiedTerminationBudget`.
--   7. `certifyFromSourceRec`: connects any runtime `fl₀` dominating the
--      `SourceRecDefs` threshold to a `CertifiedTerminationBudget`.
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
open import Agda.Core.Metatheory.PositivityRelaxation
  using (⊥-elim; AllList; allNil; allCons; listLen; nat-≤-refl; nat-≤-trans)
import Agda.Core.Metatheory.DefinitionDependencies
import Agda.Core.Metatheory.CallClosureCompleteness
import Agda.Core.Metatheory.AcyclicSignatureTermination
import Agda.Core.Metatheory.SourceStructuralRecursion
import Agda.Core.Metatheory.SourceTerminationCompleteness

module Agda.Core.Metatheory.TerminationFuelBound
    (rs  : RawSignature)
    (sig : Signature {{SC.buildGlobals rs}})
  where

open SC.Scoped rs
private open module @0 G = Globals (SC.buildGlobals rs)
private
  instance
    @0 iGlob : Globals
    iGlob = SC.buildGlobals rs
    iSig : Signature
    iSig = sig

open Agda.Core.Metatheory.DefinitionDependencies rs sig
open Agda.Core.Metatheory.CallClosureCompleteness rs sig
open Agda.Core.Metatheory.AcyclicSignatureTermination rs sig
open Agda.Core.Metatheory.SourceStructuralRecursion rs sig
open Agda.Core.Metatheory.SourceTerminationCompleteness rs sig

------------------------------------------------------------------------
-- 1. Proved-sufficient computable closure fuel bound (`closureBudget`)

private
  @0 nat-le-suc : ∀ (n : Nat) → (n <= suc n) ≡ True
  nat-le-suc zero    = refl
  nat-le-suc (suc n) = nat-le-suc n

@0 missing-le-len :
  ∀ (U g : List CallEdge) →
  (missing U g <= listLen U) ≡ True
missing-le-len [] _ = refl
missing-le-len (u ∷ us) g with edgeInBool u g
... | True  = nat-≤-trans {missing us g} {listLen us} {suc (listLen us)}
                (missing-le-len us g) (nat-le-suc (listLen us))
... | False = missing-le-len us g

-- Computable closure fuel bound (depends only on dimensions `(maxN, maxH, maxW)`!).
closureBudget : Nat → Nat → Nat → Fuel
closureBudget maxN maxH maxW = natToFuel (suc (listLen (edgeUniverse maxN maxH maxW)))

-- PROVED SUFFICIENT: for ANY well-dimensioned graph `g` and any `compEdge`-closed
-- invariant `Inv`, `closeGraphF` succeeds at EVERY `fl ≥ closureBudget maxN maxH maxW`!
@0 closureBudget-sufficient :
  ∀ {maxN maxH maxW} {Inv : CallEdge → Set}
  (hComp : ∀ {e1 e2} → callDst e1 ≡ callSrc e2 → Inv e1 → Inv e2 → Inv (compEdge e2 e1))
  (g : List CallEdge) →
  WellDimGraph maxN maxH maxW g →
  AllList Inv g →
  Σ[ g* ∈ List CallEdge ]
    ((∀ fl → closureBudget maxN maxH maxW ≤Fuel fl →
        runTCM (closeGraphF {{fl = fl}} g) (MkTCEnv (sing sig) fl) ≡ Right g*)
     × (EdgeSub g g*
        × (isClosedGraph g* ≡ True
           × (WellDimGraph maxN maxH maxW g* × AllList Inv g*))))
closureBudget-sufficient {maxN} {maxH} {maxW} hComp g hWD hInv =
  closeGraphF-converges-bound hComp (listLen (edgeUniverse maxN maxH maxW)) g hWD hInv
    (missing-le-len (edgeUniverse maxN maxH maxW) g)

-- Tight bound for already-closed graphs: `fuelOfNat 1` (`More {{None}}`) suffices!
@0 closedGraph-budget-one :
  ∀ (g : List CallEdge) →
  closeStepGo g g (g , False) ≡ (g , False) →
  ∀ fl → fuelOfNat 1 ≤Fuel fl →
  runTCM (closeGraphF {{fl = fl}} g) (MkTCEnv (sing sig) fl) ≡ Right g
closedGraph-budget-one g eqStep (More {{_}}) (flMore _) rewrite eqStep = refl

------------------------------------------------------------------------
-- 2. Zero-fuel certification bounds (`checkClosedGraph`, `checkTerminatingGraph`)

@0 checkClosedGraph-budget-zero :
  ∀ (g : List CallEdge) → isClosedGraph g ≡ True →
  ∀ fl → None ≤Fuel fl →
  SucceedsAt (λ fl' → runTCM (checkClosedGraph g) (MkTCEnv (sing sig) fl')) fl
checkClosedGraph-budget-zero g hClosed fl le =
  snd (ev-checkClosedGraph g hClosed) fl le

@0 checkTerminatingGraph-budget-zero :
  ∀ (g : List CallEdge) → isTerminatingGraph g ≡ True →
  ∀ fl → None ≤Fuel fl →
  SucceedsAt (λ fl' → runTCM (checkTerminatingGraph g) (MkTCEnv (sing sig) fl')) fl
checkTerminatingGraph-budget-zero g hTerm fl le =
  snd (ev-checkTerminatingGraph g hTerm) fl le

------------------------------------------------------------------------
-- 3. Executable `CertifiedTerminationBudget` & stage combination

record CertifiedTerminationBudget : Set where
  constructor mkCertifiedTerminationBudget
  field
    ctbBudget       : Fuel
    @0 ctbSufficient : ∀ fl → ctbBudget ≤Fuel fl →
                         SucceedsAt (checkWfTermination sig) fl
open CertifiedTerminationBudget public

-- Combine proved-sufficient runtime budgets for extraction, closure, and coverage
-- into a single executable `CertifiedTerminationBudget`!
combineTerminationBudgets :
  (flExt flClose flCov : Fuel)
  (@0 g0 g* : List CallEdge) →
  @0 (∀ fl → flExt ≤Fuel fl → collectAllDefCalls sig fl singDefScope id [] ≡ Right g0) →
  @0 (∀ fl → flClose ≤Fuel fl → runTCM (closeGraphF {{fl = fl}} g0) (MkTCEnv (sing sig) fl) ≡ Right g*) →
  @0 (isClosedGraph g* ≡ True) →
  @0 (isTerminatingGraph g* ≡ True) →
  @0 (∀ fl → flCov ≤Fuel fl → SucceedsAt (λ fl' → checkAllDefCalls sig fl' g* singDefScope id) fl) →
  CertifiedTerminationBudget
combineTerminationBudgets flExt flClose flCov g0 g* hExt hClose hCl hTerm hCov =
  mkCertifiedTerminationBudget (maxF flExt (maxF flClose flCov)) go
  where
    @0 go : ∀ fl → maxF flExt (maxF flClose flCov) ≤Fuel fl → SucceedsAt (checkWfTermination sig) fl
    go fl le =
      let leExt   = fl-trans (fl-maxL flExt (maxF flClose flCov)) le
          leClCov = fl-trans (fl-maxR flExt (maxF flClose flCov)) le
          leClose = fl-trans (fl-maxL flClose flCov) leClCov
          leCov   = fl-trans (fl-maxR flClose flCov) leClCov
          eq1     = hExt fl leExt
          eq2     = hClose fl leClose
          (Erased pCl , eq3) = checkClosedGraph-budget-zero g* hCl fl flNone
          (Erased pTm , eq4) = checkTerminatingGraph-budget-zero g* hTerm fl flNone
          (wCov , eq5) = hCov fl leCov
      in MkWfTermination g* wCov pCl pTm ,
         goChain eq1 eq2 eq3 eq4 eq5
      where
        @0 goChain :
          collectAllDefCalls sig fl singDefScope id [] ≡ Right g0 →
          runTCM (closeGraphF {{fl = fl}} g0) (MkTCEnv (sing sig) fl) ≡ Right g* →
          ∀ {pCl pTm wCov} →
          runTCM (checkClosedGraph g*) (MkTCEnv (sing sig) fl) ≡ Right (Erased pCl) →
          runTCM (checkTerminatingGraph g*) (MkTCEnv (sing sig) fl) ≡ Right (Erased pTm) →
          checkAllDefCalls sig fl g* singDefScope id ≡ Right wCov →
          checkWfTermination sig fl ≡ Right (MkWfTermination g* wCov pCl pTm)
        goChain e1 e2 e3 e4 e5 rewrite e1 | e2 | e3 | e4 | e5 = refl

-- Certify any runtime budget `fl₀` that dominates the `SourceRecDefs` threshold.
certifyFromSourceRec :
  ∀ {ord : DefOrder} {decArg : Nat → Index}
  (fl₀ : Fuel)
  (@0 hDefs : SourceRecDefs ord decArg) →
  @0 (fst (sourceStructural-termination-complete hDefs) ≤Fuel fl₀) →
  CertifiedTerminationBudget
certifyFromSourceRec fl₀ hDefs hle =
  mkCertifiedTerminationBudget fl₀
    (λ fl le → snd (sourceStructural-termination-complete hDefs) fl (fl-trans hle le))
