{-# OPTIONS --erasure #-}

import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open LiveMetaAgdaDemo using (isRightM)
import Agda.Core.Reflection.Queries as Queries

module Agda.Core.Reflection.DiscoverAudit where

data Bit : Set where
  low high : Bit

data Steps : Set where
  end : Steps
  step : Steps → Steps

-- Deliberately reverse source order relative to the datatype declaration.
flipBit : Bit → Bit
flipBit high = low
flipBit low = high

parity : Steps → Bit
parity end = low
parity (step n) = flipBit (parity n)

answer : Bit
answer = flipBit (parity (step end))

bundle : Program
bundle = quoteProgram 64 answer

-- flipBit is shared by the root and parity. Self-reference contributes
-- no extra slot. Neither datatype required a manually supplied name map.
unique : nextSlot (rawDefs (dependencies bundle)) ≡ 2
unique = refl

slots : qeDefs (forward bundle) ≡
  (quote parity , 0) ∷ (quote flipBit , 1) ∷ (quote answer , 2) ∷ []
slots = refl

root : rawDefBody (entry bundle) ≡ RFunctionDef
  (RApp (RDef 1) (RApp (RDef 0) (RDataCon 0 1 (RDataCon 0 0 [] ∷ []))))
root = refl

budget : Fuel
budget = metaFuel 80

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  unchanged : Revision (dependencies bundle) budget id (entry bundle)
  unchanged = require (recheck (dependencies bundle) budget id (entry bundle)) tt

  live : Bit
  live = unquoteRevision (backward bundle) unchanged

  live-ok : live ≡ low
  live-ok = refl

module Q = Queries (Revision.before unchanged)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope unchanged
  -- Core must evaluate the raw case terms, including the recursive branch.
  computes : isRightM (Q.convert (RDef 2) (RDataCon 1 0 []) (rawDefType (entry bundle)))
  computes = tt

  wrong : isRightM (Q.convert (RDef 2) (RDataCon 1 1 []) (rawDefType (entry bundle))) → ⊥
  wrong ()

-- The unsupported nested pattern must fail even though it has one
-- top-level scrutinee and Agda itself accepts the clauses.
nested : Steps → Bit
nested end = low
nested (step end) = low
nested (step (step n)) = high

macro
  discovered : Nat → R.Name → R.Term → R.TC ⊤
  discovered k n hole =
    R.bindTC (R.catchTC (R.bindTC (discover k n) λ _ → R.returnTC True) (R.returnTC False))
      λ b → R.bindTC (R.quoteTC b) (R.unify hole)

enough : discovered 64 answer ≡ True
enough = refl

exhausted : discovered 1 answer ≡ False
exhausted = refl

no-nested : discovered 64 nested ≡ False
no-nested = refl
