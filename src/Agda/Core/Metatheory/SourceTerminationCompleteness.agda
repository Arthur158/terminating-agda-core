{-# OPTIONS --erasure #-}

-- | Part V of C04: Source-Level Termination Checker Completeness.
--
-- Composes Parts I–IV (`SourceStructuralDescent`, `CaseStructuralDescent`,
-- `SourceStructuralRecursion`, `StructuralCallExtraction`) with C03's
-- `StructuralRecursionCompleteness` (`checkWfTermination-structRec-complete`)
-- to prove that every signature satisfying the purely syntactic
-- `SourceRecDefs ord decArg` predicate is eventually accepted by the
-- actual production `checkWfTermination`:
--
--   1. `sourceStructural-to-graph`:
--        `SourceRecDefs ord decArg → StructRecGraph ord decArg extractedCallGraph`
--   2. `sourceStructural-termination-complete`:
--        `SourceRecDefs ord decArg → EventuallyEither (checkWfTermination sig)`
--   3. Specialized corollaries:
--        - `singleRec-termination-complete`: single recursive function at arg `p`.
--        - `mutualRec-termination-complete`: mutually recursive group in one stratum.
--        - `stratifiedRec-termination-complete`: multi-stratum mixed acyclic + recursive groups.
--        - `acyclic-via-sourceRec-complete`: backward compatibility with `AcyclicDefinitions`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.SignatureEventual
import Agda.Core.Metatheory.DefinitionDependencies
import Agda.Core.Metatheory.AcyclicSignatureTermination
import Agda.Core.Metatheory.StructuralRecursionCompleteness
import Agda.Core.Metatheory.SourceStructuralRecursion
import Agda.Core.Metatheory.StructuralCallExtraction

module Agda.Core.Metatheory.SourceTerminationCompleteness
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
open Agda.Core.Metatheory.AcyclicSignatureTermination rs sig
open Agda.Core.Metatheory.StructuralRecursionCompleteness rs sig
open Agda.Core.Metatheory.SourceStructuralRecursion rs sig
open Agda.Core.Metatheory.StructuralCallExtraction rs sig

------------------------------------------------------------------------
-- 1. Main source-level termination completeness theorems

@0 sourceStructural-to-graph :
  ∀ {ord : DefOrder} {decArg : Nat → Index} →
  SourceRecDefs ord decArg →
  StructRecGraph ord decArg extractedCallGraph
sourceStructural-to-graph = sourceRecDefs-to-structRecGraph

@0 sourceStructural-termination-complete :
  ∀ {ord : DefOrder} {decArg : Nat → Index} →
  SourceRecDefs ord decArg →
  EventuallyEither (checkWfTermination sig)
sourceStructural-termination-complete {ord = ord} {decArg = decArg} hDefs =
  checkWfTermination-structRec-complete ord decArg (sourceStructural-to-graph hDefs)

------------------------------------------------------------------------
-- 2. Specialized corollaries

-- Single-function structural recursion with decreasing argument `p`
-- (and any other definitions ordered strictly below or above).
@0 singleRec-termination-complete :
  ∀ (ord : DefOrder) (p : Index) →
  SourceRecDefs ord (λ _ → p) →
  EventuallyEither (checkWfTermination sig)
singleRec-termination-complete ord p =
  sourceStructural-termination-complete {ord = ord} {decArg = λ _ → p}

-- Mutually recursive group in a single stratum (`ord = λ _ → 0`) with
-- per-function decreasing argument positions `decArg : Nat → Index`.
@0 mutualRec-termination-complete :
  ∀ (decArg : Nat → Index) →
  SourceRecDefs (λ _ → 0) decArg →
  EventuallyEither (checkWfTermination sig)
mutualRec-termination-complete decArg =
  sourceStructural-termination-complete {ord = λ _ → 0} {decArg = decArg}

-- Multi-stratum mixed acyclic + recursive signature (e.g. `add` at stratum 0,
-- `mul` at stratum 1 calling `add`, nonrecursive helpers at lower strata).
@0 stratifiedRec-termination-complete :
  ∀ (ord : DefOrder) (decArg : Nat → Index) →
  SourceRecDefs ord decArg →
  EventuallyEither (checkWfTermination sig)
stratifiedRec-termination-complete ord decArg =
  sourceStructural-termination-complete {ord = ord} {decArg = decArg}

-- Backward compatibility with C03's `AcyclicDefinitions`.
@0 acyclic-via-sourceRec-complete :
  ∀ (ord : DefOrder) →
  AcyclicDefinitions ord →
  EventuallyEither (checkWfTermination sig)
acyclic-via-sourceRec-complete ord hAcy =
  sourceStructural-termination-complete (acyclicDefs-to-sourceRecDefs (λ _ → Zero) hAcy)
