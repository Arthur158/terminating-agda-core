{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; Steps; end; step; flipBit; nested; discovered)
open import Agda.Core.Reflection.Install
import Agda.Core.Reflection.Queries as Queries

module Agda.Core.Reflection.BatchAudit where
open LiveMetaAgdaDemo using (isRightM)

budget : Fuel
budget = metaFuel 96
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.Compare using (module Group)

helper : Bit
helper = flipBit low

root : Bit
root = flipBit helper

chain = quoteProgram 96 root
order : ueDefs (backward chain) ≡ (quote helper) ∷ (quote flipBit) ∷ (quote root) ∷ []
order = refl

foldBoth : Pass
foldBoth = thenPass (atSlot 0 (λ _ → RDataCon 0 1 [])) (atSlot 2 (λ _ → RDataCon 0 0 []))

changeHelper : Pass
changeHelper = atSlot 0 (λ _ → RDataCon 0 0 [])

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  folded : Batch chain budget foldBoth
  folded = require (recheckAll chain budget foldBoth) tt

  changed : Batch chain budget changeHelper
  changed = require (recheckAll chain budget changeHelper) tt

  dangling : Succeeded (recheckAll chain budget (atSlot 0 (λ _ → RDef 3))) → ⊥
  dangling ()

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope folded changed
  agrees : isRightM (Group.compareAll folded)
  agrees = tt

  disagrees : isRightM (Group.compareAll changed) → ⊥
  disagrees ()

unquoteDecl newHelper newFlip newRoot =
  installAll chain changed (newHelper ∷ newFlip ∷ newRoot ∷ [])

original-low : root ≡ low
original-low = refl

uses-new-helper : newRoot ≡ high
uses-new-helper = refl
