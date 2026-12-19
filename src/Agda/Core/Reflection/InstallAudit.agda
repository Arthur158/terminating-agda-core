{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.DiscoverAudit
open import Agda.Core.Reflection.Install
open import Agda.Core.Reflection.Compare using (compareBodies)
import Agda.Core.Reflection
import Agda.Core.Reflection.Queries
open Agda.Core.Reflection.LiveMetaAgdaDemo using (isRightM)

module Agda.Core.Reflection.InstallAudit where

-- The generated declaration has a different body from the source.
fold-answer : RawTerm → RawTerm
fold-answer _ = RDataCon 1 0 []

paritySource : Program
paritySource = quoteProgram 64 parity

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  folded : Revision (dependencies bundle) budget fold-answer (entry bundle)
  folded = require (recheck (dependencies bundle) budget fold-answer (entry bundle)) tt

  agrees : isRightM (compareBodies folded)
  agrees = tt

  copy : Revision (dependencies paritySource) budget id (entry paritySource)
  copy = require (recheck (dependencies paritySource) budget id (entry paritySource)) tt

unquoteDecl foldedAnswer = install bundle folded foldedAnswer
unquoteDecl parityCopy = install paritySource copy parityCopy

constant-ok : foldedAnswer ≡ low
constant-ok = refl

recursive-ok : parityCopy (step (step (step end))) ≡ high
recursive-ok = refl

-- Inspect generated code too. Merely evaluating parityCopy would not
-- detect an accidental recursive reference back to the original.
installed : Program
installed = quoteProgram 64 parityCopy

self-slot : nextSlot (rawDefs (dependencies installed)) ≡ 1
self-slot = refl

same-code : rawDefBody (entry installed) ≡ rawDefBody (entry paritySource)
same-code = refl

constant-code : rawDefBody (entry (quoteProgram 16 foldedAnswer)) ≡
  RFunctionDef (RDataCon 0 0 [])
constant-code = refl

-- Both fields have the same type. A variable-order mistake would type
-- check but select the wrong bit, so evaluate an asymmetric input.
data Duo : Set where
  duo : Bit → Bit → Duo

firstBit : Duo → Bit
firstBit (duo x y) = x

pairSource : Program
pairSource = quoteProgram 32 firstBit

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  pairCopy : Revision (dependencies pairSource) budget id (entry pairSource)
  pairCopy = require (recheck (dependencies pairSource) budget id (entry pairSource)) tt

unquoteDecl projected = install pairSource pairCopy projected

order-ok : projected (duo high low) ≡ high
order-ok = refl

module PairQueries = Agda.Core.Reflection.Queries (Revision.before pairCopy)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope pairCopy
  core-order : isRightM (PairQueries.convert
    (RApp (RDef 0) (RDataCon 1 0 (RDataCon 0 1 [] ∷ RDataCon 0 0 [] ∷ [])))
    (RDataCon 0 1 []) (REl (RSTyp RLZero) (RData 0 [] [])))
  core-order = tt
