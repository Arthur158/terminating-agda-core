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
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; discovered)
open import Agda.Core.Reflection.Install
import Agda.Core.Reflection.Queries as Queries

module Agda.Core.Reflection.RecordAudit where

open LiveMetaAgdaDemo using (isRightM)

record Pair : Set where
  constructor pair
  field
    front back : Bit

swap : Pair → Pair
swap p = pair (Pair.back p) (Pair.front p)

swapper : Program
swapper = quoteProgram 64 swap

-- Projections are record metadata, even if reflected as functions.
no-extra-slots : rawDefs (dependencies swapper) ≡ []
no-extra-slots = refl

swap-body : rawDefBody (entry swapper) ≡ RFunctionDef
  (RLam (RRecCon 0 (RProj 0 (RVar 0) 1 ∷ RProj 0 (RVar 0) 0 ∷ [])))
swap-body = refl

budget : Fuel
budget = metaFuel 48

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  checked-swap : Revision (dependencies swapper) budget id (entry swapper)
  checked-swap = require (recheck (dependencies swapper) budget id (entry swapper)) tt

unquoteDecl swapCopy = install swapper checked-swap swapCopy

swapped : swapCopy (pair low high) ≡ pair high low
swapped = refl

module Q = Queries (Revision.before checked-swap)

private
  bit = REl (RSTyp RLZero) (RData 0 [] [])
  off = RDataCon 0 0 []
  on = RDataCon 0 1 []
  swappedTerm = RApp (RDef 0) (RRecCon 0 (off ∷ on ∷ []))

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope checked-swap
  first-ok : isRightM (Q.convert (RProj 0 swappedTerm 0) on bit)
  first-ok = tt

  second-ok : isRightM (Q.convert (RProj 0 swappedTerm 1) off bit)
  second-ok = tt

  unknown-field : isRightM (Q.infer (RProj 0 swappedTerm 2)) → ⊥
  unknown-field ()

  wrong-field : isRightM (Q.convert (RProj 0 swappedTerm 0) off bit) → ⊥
  wrong-field ()

-- A field name can be shared across records. Resolve by the qualified
-- projection name, independently of field spelling.
record Packet : Set where
  constructor packet
  field
    front : Pair
    flag : Bit

readPacket : Packet → Bit
readPacket p = Pair.back (Packet.front p)

reader : Program
reader = quoteProgram 64 readPacket

nested-body : rawDefBody (entry reader) ≡
  RFunctionDef (RLam (RProj 0 (RProj 1 (RVar 0) 0) 1))
nested-body = refl

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  checked-read : Revision (dependencies reader) budget id (entry reader)
  checked-read = require (recheck (dependencies reader) budget id (entry reader)) tt

unquoteDecl readCopy = install reader checked-read readCopy

nested-ok : readCopy (packet (pair low high) low) ≡ high
nested-ok = refl

module P = Queries (Revision.before checked-read)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope checked-read
  nested-core : isRightM (P.convert
    (RApp (RDef 0) (RRecCon 1 (RRecCon 0 (off ∷ on ∷ []) ∷ off ∷ []))) on bit)
  nested-core = tt

record Box (A : Set) : Set where
  constructor box
  field item : A

unbox : Box Bit → Bit
unbox b = Box.item b

no-parameters : discovered 64 unbox ≡ False
no-parameters = refl

no-projection-root : discovered 64 Pair.front ≡ False
no-projection-root = refl

record Chain : Set where
  inductive
  constructor link
  field next : Chain

nextChain : Chain → Chain
nextChain c = Chain.next c

no-recursion : discovered 64 nextChain ≡ False
no-recursion = refl

-- A cycle through an ordinary datatype must not bypass the record check.
mutual
  record Wrapper : Set where
    inductive
    constructor wrap
    field contents : Spine

  data Spine : Set where
    emptySpine : Spine
    moreSpine : Wrapper → Spine

unwrap : Wrapper → Spine
unwrap w = Wrapper.contents w

no-indirect-cycle : discovered 64 unwrap ≡ False
no-indirect-cycle = refl

-- Exercise the projection before its record name occurs in the traversal.
sample : Pair
sample = pair low high

selected : Bit
selected = Pair.back sample

selection : Program
selection = quoteProgram 64 selected

selection-code : rawDefBody (entry selection) ≡ RFunctionDef (RProj 0 (RDef 0) 1)
selection-code = refl

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  selection-check : Revision (dependencies selection) budget id (entry selection)
  selection-check = require (recheck (dependencies selection) budget id (entry selection)) tt

unquoteDecl selectedCopy = install selection selection-check selectedCopy

selected-ok : selectedCopy ≡ high
selected-ok = refl

-- Use an explicit reflected expression so Agda cannot simplify the
-- projection before the quotation bridge sees its literal argument.
literal : R.Term
literal = R.def (quote Pair.back)
  (vArg (R.con (quote pair) (vArg (R.con (quote low) []) ∷ vArg (R.con (quote high) []) ∷ [])) ∷ [])

projected : RawTerm
projected = RProj 0 (RAnn (RRecCon 0 (off ∷ on ∷ [])) (REl (RSTyp RLZero) (RRec 0 []))) 1

annotated : reflectTerm (forward swapper) literal ≡ Right projected
annotated = refl

round-trip : unquoteRawTerm (backward swapper) projected ≡ Right literal
round-trip = refl

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope checked-swap
  literal-ok : isRightM (Q.convert projected on bit)
  literal-ok = tt

byPattern : Pair → Pair
byPattern (pair a b) = pair b a

patternSource : Program
patternSource = quoteProgram 64 byPattern

pattern-same : rawDefBody (entry patternSource) ≡ rawDefBody (entry swapper)
pattern-same = refl

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  pattern-check : Revision (dependencies patternSource) budget id (entry patternSource)
  pattern-check = require (recheck (dependencies patternSource) budget id (entry patternSource)) tt

unquoteDecl patternCopy = install patternSource pattern-check patternCopy

pattern-ok : patternCopy (pair low high) ≡ pair high low
pattern-ok = refl

underBinder : Pair → Bit → Pair
underBinder (pair a b) = λ z → pair z a

binderSource : Program
binderSource = quoteProgram 64 underBinder

under-binder : rawDefBody (entry binderSource) ≡
  RFunctionDef (RLam (RLam (RRecCon 0 (RVar 0 ∷ RProj 0 (RVar 1) 0 ∷ []))))
under-binder = refl

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  binder-check : Revision (dependencies binderSource) budget id (entry binderSource)
  binder-check = require (recheck (dependencies binderSource) budget id (entry binderSource)) tt

unquoteDecl binderCopy = install binderSource binder-check binderCopy

binder-ok : binderCopy (pair low high) high ≡ pair high low
binder-ok = refl

nestedPattern : Packet → Bit
nestedPattern (packet (pair x y) b) = x

reject-nested-pattern : discovered 64 nestedPattern ≡ False
reject-nested-pattern = refl
