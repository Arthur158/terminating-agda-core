{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; Steps; end; step; nested; discovered)
open import Agda.Core.Reflection.Install
import Agda.Core.Reflection.Queries as Queries

module Agda.Core.Reflection.PatternAudit where
open LiveMetaAgdaDemo using (isRightM)

budget : Fuel
budget = metaFuel 96

open import Agda.Core.Reflection.IndexAudit using (Witness; onLow; onHigh)

oneCase : Witness high → Bit
oneCase onHigh = low

one : Program
one = quoteProgram 64 oneCase

tree = quoteProgram 64 nested

-- Outer variables are live under the second split. Clause order differs
-- from declaration order and both argument positions carry fields.
select : Steps → Steps → Steps
select (step x) (step y) = x
select (step x) end = x
select end y = y

twoArgs = quoteProgram 96 select

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  singleton-check : Revision (dependencies one) budget id (entry one)
  singleton-check = require (recheck (dependencies one) budget id (entry one)) tt

  tree-check : Revision (dependencies tree) budget id (entry tree)
  tree-check = require (recheck (dependencies tree) budget id (entry tree)) tt

  two-check : Revision (dependencies twoArgs) budget id (entry twoArgs)
  two-check = require (recheck (dependencies twoArgs) budget id (entry twoArgs)) tt

unquoteDecl oneCopy = install one singleton-check oneCopy
unquoteDecl nestedCopy = install tree tree-check nestedCopy
unquoteDecl selectCopy = install twoArgs two-check selectCopy

one-ok : oneCopy onHigh ≡ low
one-ok = refl

deep : ∀ n → nestedCopy (step (step n)) ≡ high
deep n = refl

shallow : nestedCopy (step end) ≡ low
shallow = refl

outer : ∀ x y → selectCopy (step x) (step y) ≡ x
outer x y = refl

other : ∀ y → selectCopy end y ≡ y
other y = refl

module S = Queries (Revision.before two-check)
private
  ty = REl (RSTyp RLZero) (RData 0 [] [])
  z = RDataCon 0 0 []
  up : RawTerm → RawTerm
  up t = RDataCon 0 1 (t ∷ [])

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope two-check
  outer-core : isRightM (S.convert (RApp (RApp (RDef 0) (up (up z))) (up z)) (up z) ty)
  outer-core = tt

  other-core : isRightM (S.convert (RApp (RApp (RDef 0) z) (up z)) (up z) ty)
  other-core = tt

catchAll : Steps → Bit
catchAll end = low
catchAll _ = high

reject-catchAll : discovered 32 catchAll ≡ False
reject-catchAll = refl

-- Matching the second argument forces the first. There is no runtime
-- branch on the dot pattern, and no new variable for it in the leaf.
recover : (b : Bit) → Witness b → Witness b
recover .low onLow = onLow
recover .high onHigh = onHigh

forced = quoteProgram 64 recover

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  forced-check : Revision (dependencies forced) budget id (entry forced)
  forced-check = require (recheck (dependencies forced) budget id (entry forced)) tt

unquoteDecl recovered = install forced forced-check recovered

forced-low : recovered low onLow ≡ onLow
forced-low = refl

forced-high : recovered high onHigh ≡ onHigh
forced-high = refl

-- An omitted constructor is a request to prove impossibility. Replacing
-- the only reachable branch by an absurd one must fail rechecking.
private
  eraseArms : RawTerm → RawTerm
  eraseArms (RLam (RCase d t bs a)) = RLam (RCase d t (RBAbsurd 0 ∷ RBAbsurd 1 ∷ []) a)
  eraseArms t = t
  targetFailure : ∀ {A : Set} → Either Failure A → Set
  targetFailure (Left (target _)) = ⊤
  targetFailure _ = ⊥

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  reachable : targetFailure (recheck (dependencies one) budget eraseArms (entry one))
  reachable = tt
