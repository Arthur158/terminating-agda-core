{-# OPTIONS --erasure #-}

-- | Main acyclic signature termination completeness (C03 Section 15).
--
-- Composes:
--   - `CallExtractionCompleteness.collectAllDefCalls-complete` (unconditional
--     deterministic extraction `g0` + extraction-coverage duality),
--   - `CallClosureCompleteness.closeGraphF-converges` (unconditional finite
--     saturation to closed superset `g*`),
--   - `AcyclicTerminationCompleteness.compEdge-preserves-acyclic` and
--     `acyclic-isTerminatingGraph` (zero idempotent edges → `isTerminatingGraph g* ≡ True`),
--
-- to prove:
--   1. `checkWfTermination-from-invariant`: generic termination completeness
--      for ANY `compEdge`-closed edge invariant `Inv` whose graphs satisfy
--      `isTerminatingGraph g* ≡ True`.
--   2. `checkWfTermination-acyclic-complete`: for ANY signature whose
--      definitions respect an arbitrary topological ordering `ord : DefOrder`,
--      `EventuallyEither (checkWfTermination sig)` holds unconditionally —
--      completely eliminating C02's edge-free restriction.
--   3. `edgeFree-to-acyclicDefinitions`: backward compatibility with C02.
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
open import Agda.Core.Metatheory.PositivityRelaxation using (⊥-elim; AllList)
import Agda.Core.Metatheory.AcyclicTerminationCompleteness
import Agda.Core.Metatheory.DefinitionDependencies
import Agda.Core.Metatheory.CallClosureCompleteness
import Agda.Core.Metatheory.CallExtractionCompleteness

module Agda.Core.Metatheory.AcyclicSignatureTermination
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

open Agda.Core.Metatheory.AcyclicTerminationCompleteness rs sig
open Agda.Core.Metatheory.DefinitionDependencies rs sig
open Agda.Core.Metatheory.CallClosureCompleteness rs sig
open Agda.Core.Metatheory.CallExtractionCompleteness rs sig

------------------------------------------------------------------------
-- 1. `checkClosedGraph` and `checkTerminatingGraph` at `None` fuel

@0 ev-checkClosedGraph :
  ∀ g → isClosedGraph g ≡ True →
  EventuallyEither (λ fl → runTCM (checkClosedGraph g) (MkTCEnv (sing sig) fl))
ev-checkClosedGraph g hClosed =
  None , λ fl _ → go fl (isClosedGraph g) hClosed (((isClosedGraph g) == True) ⟨ isEquality (isClosedGraph g) True ⟩) refl
  where
    @0 go : ∀ fl (b : Bool) → b ≡ True → (d : Dec (b ≡ True)) → value d ≡ (b == True) →
            Σ[ e ∈ Erase (b ≡ True) ]
              (runTCM (ifDec d (λ where {{p}} → return (Erased p))
                               (tcError "termination call graph is not transitively closed"))
                      (MkTCEnv (sing sig) fl) ≡ Right e)
    go _ True refl (True  ⟨ p ⟩) _  = Erased p , refl
    go _ True refl (False ⟨ _ ⟩) ()

@0 ev-checkTerminatingGraph :
  ∀ g → isTerminatingGraph g ≡ True →
  EventuallyEither (λ fl → runTCM (checkTerminatingGraph g) (MkTCEnv (sing sig) fl))
ev-checkTerminatingGraph g hTerm =
  None , λ fl _ → go fl (isTerminatingGraph g) hTerm (((isTerminatingGraph g) == True) ⟨ isEquality (isTerminatingGraph g) True ⟩) refl
  where
    @0 go : ∀ fl (b : Bool) → b ≡ True → (d : Dec (b ≡ True)) → value d ≡ (b == True) →
            Σ[ e ∈ Erase (b ≡ True) ]
              (runTCM (ifDec d (λ where {{p}} → return (Erased p))
                               (tcError "termination check failed: non-terminating recursive call cycle detected"))
                      (MkTCEnv (sing sig) fl) ≡ Right e)
    go _ True refl (True  ⟨ p ⟩) _  = Erased p , refl
    go _ True refl (False ⟨ _ ⟩) ()

------------------------------------------------------------------------
-- 2. Generic `checkWfTermination` completeness for ANY comp-closed terminating invariant!

@0 evBindVal :
  ∀ {A B : Set} {m : Fuel → Either String A} (f : Fuel → A → Either String B) {a : A} →
  EventuallyValue m a →
  EventuallyEither (λ fl → f fl a) →
  EventuallyEither (λ fl → m fl >>= f fl)
evBindVal {m = m} f (fl1 , h1) (fl2 , h2) =
  maxF fl1 fl2 , λ fl le →
    let eq1 = h1 fl (fl-trans (fl-maxL fl1 fl2) le)
        (b , eq2) = h2 fl (fl-trans (fl-maxR fl1 fl2) le)
    in b , go (m fl) (f fl) eq1 eq2
  where
    @0 go : ∀ {A' B' : Set} (x : Either String A') (k : A' → Either String B') {a' : A'} {b' : B'} →
            x ≡ Right a' → k a' ≡ Right b' → (x >>= k) ≡ Right b'
    go _ _ refl eq2 = eq2

@0 evBindConst :
  ∀ {A B : Set} {m : Fuel → Either String A} (f : Fuel → A → Either String B) →
  EventuallyEither m →
  (Σ[ fl2 ∈ Fuel ] (∀ fl a → fl2 ≤Fuel fl → Σ[ b ∈ B ] (f fl a ≡ Right b))) →
  EventuallyEither (λ fl → m fl >>= f fl)
evBindConst {m = m} f (fl1 , h1) (fl2 , h2) =
  maxF fl1 fl2 , λ fl le →
    let (a , eq1) = h1 fl (fl-trans (fl-maxL fl1 fl2) le)
        (b , eq2) = h2 fl a (fl-trans (fl-maxR fl1 fl2) le)
    in b , go (m fl) (f fl) eq1 eq2
  where
    @0 go : ∀ {A' B' : Set} (x : Either String A') (k : A' → Either String B') {a' : A'} {b' : B'} →
            x ≡ Right a' → k a' ≡ Right b' → (x >>= k) ≡ Right b'
    go _ _ refl eq2 = eq2

-- The extracted initial call graph of `sig` (deterministic, independent of `ord`!):
@0 extractedCallGraph : List CallEdge
extractedCallGraph = fst (collectAllDefCalls-complete (λ _ → 0))

-- Helper: `collectAllDefCalls-complete ord` always produces the SAME `g0` for any `ord`
@0 extractedCallGraph-unique :
  ∀ (ord : DefOrder) → fst (collectAllDefCalls-complete ord) ≡ extractedCallGraph
extractedCallGraph-unique ord =
  let (g1 , (fl1 , h1) , _) = collectAllDefCalls-complete ord
      (g2 , (fl2 , h2) , _) = collectAllDefCalls-complete (λ _ → 0)
      fl = maxF fl1 fl2
  in right-inj (trans (sym (h1 fl (fl-maxL fl1 fl2))) (h2 fl (fl-maxR fl1 fl2)))
  where
    @0 right-inj : ∀ {E A : Set} {x y : A} → (Right {a = E} x ≡ Right y) → x ≡ y
    right-inj refl = refl

-- GENERIC TERMINATION COMPLETENESS ENGINE:
@0 checkWfTermination-from-invariant :
  ∀ {Inv : CallEdge → Set} →
  (∀ {e1 e2} → callDst e1 ≡ callSrc e2 → Inv e1 → Inv e2 → Inv (compEdge e2 e1)) →
  AllList Inv extractedCallGraph →
  (∀ g* → AllList Inv g* → isTerminatingGraph g* ≡ True) →
  EventuallyEither (checkWfTermination sig)
checkWfTermination-from-invariant hComp hInit hTerm =
  let (g0 , (evG0 , (wdG0 , (_ , chkG0)))) = collectAllDefCalls-complete (λ _ → 0)
      (g* , (evClose , (hSub , (hClosed , (_ , hInv*))))) = closeGraphF-converges hComp g0 wdG0 hInit
      evCl           = ev-checkClosedGraph g* hClosed
      (flTm  , hTm)  = ev-checkTerminatingGraph g* (hTerm g* hInv*)
      (flCov , hCov) = chkG0 g* hSub
      evAfterCl : Σ[ fl2 ∈ Fuel ]
                  (∀ fl (cl : Erase (isClosedGraph g* ≡ True)) → fl2 ≤Fuel fl →
                   Σ[ w ∈ WfTermination sig ]
                     ((runTCM (checkTerminatingGraph g*) (MkTCEnv (sing sig) fl) >>= λ where
                         (Erased pValid) →
                           checkAllDefCalls sig fl g* singDefScope id >>= λ wTermDefs →
                           Right (MkWfTermination g* wTermDefs (unErase cl) pValid)) ≡ Right w))
      evAfterCl =
        maxF flTm flCov , λ fl cl le →
          let (tm  , eqTm)  = hTm  fl (fl-trans (fl-maxL flTm flCov) le)
              (cov , eqCov) = hCov fl (fl-trans (fl-maxR flTm flCov) le)
          in MkWfTermination g* cov (unErase cl) (unErase tm) ,
             goBind2 (runTCM (checkTerminatingGraph g*) (MkTCEnv (sing sig) fl))
                     (checkAllDefCalls sig fl g* singDefScope id)
                     (λ pV c → MkWfTermination g* c (unErase cl) pV) eqTm eqCov
  in evBindVal (λ fl g →
       runTCM (closeGraphF {{fl = fl}} g) (MkTCEnv (sing sig) fl) >>= λ g1 →
       runTCM (checkClosedGraph g1) (MkTCEnv (sing sig) fl) >>= λ where
         (Erased pClosed) →
           runTCM (checkTerminatingGraph g1) (MkTCEnv (sing sig) fl) >>= λ where
             (Erased pValid) →
               checkAllDefCalls sig fl g1 singDefScope id >>= λ wTermDefs →
               Right (MkWfTermination g1 wTermDefs pClosed pValid))
       evG0
       (evBindVal (λ fl g1 →
         runTCM (checkClosedGraph g1) (MkTCEnv (sing sig) fl) >>= λ where
           (Erased pClosed) →
             runTCM (checkTerminatingGraph g1) (MkTCEnv (sing sig) fl) >>= λ where
               (Erased pValid) →
                 checkAllDefCalls sig fl g1 singDefScope id >>= λ wTermDefs →
                 Right (MkWfTermination g1 wTermDefs pClosed pValid))
         evClose
         (evBindConst (λ fl cl →
           runTCM (checkTerminatingGraph g*) (MkTCEnv (sing sig) fl) >>= λ where
             (Erased pValid) →
               checkAllDefCalls sig fl g* singDefScope id >>= λ wTermDefs →
               Right (MkWfTermination g* wTermDefs (unErase cl) pValid))
           evCl evAfterCl))
  where
    @0 unErase : ∀ {P : Set} → Erase P → P
    unErase (Erased p) = p
    @0 goBind2 : ∀ {P B C : Set} (ea : Either String (Erase P)) (eb : Either String B)
                 (k : @0 P → B → C) {a : Erase P} {b : B} →
                 ea ≡ Right a → eb ≡ Right b →
                 (ea >>= λ where (Erased p) → eb >>= λ y → Right (k p y)) ≡ Right (k (unErase a) b)
    goBind2 _ _ _ refl refl = refl

------------------------------------------------------------------------
-- 3. MAIN ACYCLIC TERMINATION THEOREM & C02 COMPATIBILITY

@0 checkWfTermination-acyclic-complete :
  ∀ (ord : DefOrder) →
  AcyclicDefinitions ord →
  EventuallyEither (checkWfTermination sig)
checkWfTermination-acyclic-complete ord hAcy =
  let (g0 , (_ , (_ , (toAcy , _)))) = collectAllDefCalls-complete ord
      hInit : AcyclicGraph ord extractedCallGraph
      hInit = transport (AcyclicGraph ord) (extractedCallGraph-unique ord) (toAcy hAcy)
  in checkWfTermination-from-invariant
       (λ {e1} {e2} eq h1 h2 → compEdge-preserves-acyclic ord e1 e2 eq h1 h2)
       hInit
       (acyclic-isTerminatingGraph ord)

-- Backward compatibility: every C02 edge-free definition respects ANY ordering!
@0 edgeFreeDefs-to-acyclic :
  ∀ (ord : DefOrder) →
  (∀ f body → getDefinition sig f ≡ FunctionDef body → NoFunCallsTerm body) →
  AcyclicDefinitions ord
edgeFreeDefs-to-acyclic ord hNFC f body eq = noFunCalls-respectsOrder (hNFC f body eq)
