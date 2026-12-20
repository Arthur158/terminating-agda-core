{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; flipBit)
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.Compare using (module Group)

module Agda.Core.Reflection.BatchCompositionAudit where
open LiveMetaAgdaDemo using (isRightM)

budget : Fuel
budget = metaFuel 96

helper : Bit
helper = flipBit low

root : Bit
root = flipBit helper

chain = quoteProgram 96 root

order : ueDefs (backward chain) ≡ (quote helper) ∷ (quote flipBit) ∷ (quote root) ∷ []
order = refl

-- Passes targeting slot 0 (`helper : Bit`, original value `high`) and slot 2 (`root : Bit`, original value `low`).
foldHelper : Pass
foldHelper = atSlot 0 (λ _ → RDataCon 0 1 [])

setHelperLow : Pass
setHelperLow = atSlot 0 (λ _ → RDataCon 0 0 [])

wrapHelperFlip : Pass
wrapHelperFlip = atSlot 0 (λ t → RApp (RDef 1) t)

foldRoot : Pass
foldRoot = atSlot 2 (λ _ → RDataCon 0 0 [])

outOfScopeRoot : Pass
outOfScopeRoot = atSlot 2 (λ _ → RDef 3)

outOfScopeHelper : Pass
outOfScopeHelper = atSlot 0 (λ _ → RDef 3)

-- 1. Same-slot composition (both orders): second pass receives the first pass's output.
--    1a. Overwrite passes on slot 0: order determines which body survives.
sameHighThenLow : Pass
sameHighThenLow = thenPass foldHelper setHelperLow

sameLowThenHigh : Pass
sameLowThenHigh = thenPass setHelperLow foldHelper

sameHighThenLow-eq : transform sameHighThenLow (whole chain) ≡ transform setHelperLow (whole chain)
sameHighThenLow-eq = refl

sameLowThenHigh-eq : transform sameLowThenHigh (whole chain) ≡ transform foldHelper (whole chain)
sameLowThenHigh-eq = refl

sameSlot-order-differs : transform sameHighThenLow (whole chain) ≡ transform sameLowThenHigh (whole chain) → ⊥
sameSlot-order-differs ()

--    1b. Non-constant second pass (`wrapHelperFlip`) vs overwrite (`setHelperLow`) on slot 0:
--        `lowThenFlip` produces `flipBit low` (= high, agrees); `flipThenLow` discards `wrapHelperFlip` (= low, disagrees).
sameLowThenFlip : Pass
sameLowThenFlip = thenPass setHelperLow wrapHelperFlip

sameFlipThenLow : Pass
sameFlipThenLow = thenPass wrapHelperFlip setHelperLow

sameFlipThenLow-eq : transform sameFlipThenLow (whole chain) ≡ transform setHelperLow (whole chain)
sameFlipThenLow-eq = refl

sameDataflow-order-differs : transform sameLowThenFlip (whole chain) ≡ transform sameFlipThenLow (whole chain) → ⊥
sameDataflow-order-differs ()

-- 2. Disjoint-slot composition (both orders): passes on slot 0 and slot 2 commute.
disjoint02 : Pass
disjoint02 = thenPass foldHelper foldRoot

disjoint20 : Pass
disjoint20 = thenPass foldRoot foldHelper

disjoint-commutes : transform disjoint02 (whole chain) ≡ transform disjoint20 (whole chain)
disjoint-commutes = refl

disjointChanged02 : Pass
disjointChanged02 = thenPass setHelperLow foldRoot

disjointChanged20 : Pass
disjointChanged20 = thenPass foldRoot setHelperLow

disjointChanged-commutes : transform disjointChanged02 (whole chain) ≡ transform disjointChanged20 (whole chain)
disjointChanged-commutes = refl

-- 3. Verify all transformed programs with `recheckAll` and reject out-of-scope references.
opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  sameHL : Batch chain budget sameHighThenLow
  sameHL = require (recheckAll chain budget sameHighThenLow) tt

  sameLH : Batch chain budget sameLowThenHigh
  sameLH = require (recheckAll chain budget sameLowThenHigh) tt

  sameLF : Batch chain budget sameLowThenFlip
  sameLF = require (recheckAll chain budget sameLowThenFlip) tt

  sameFL : Batch chain budget sameFlipThenLow
  sameFL = require (recheckAll chain budget sameFlipThenLow) tt

  disj02 : Batch chain budget disjoint02
  disj02 = require (recheckAll chain budget disjoint02) tt

  disj20 : Batch chain budget disjoint20
  disj20 = require (recheckAll chain budget disjoint20) tt

  disjChanged02 : Batch chain budget disjointChanged02
  disjChanged02 = require (recheckAll chain budget disjointChanged02) tt

  disjChanged20 : Batch chain budget disjointChanged20
  disjChanged20 = require (recheckAll chain budget disjointChanged20) tt

  -- Rejected out-of-scope references (`RDef 3`, when `chain` has only slots 0, 1, 2).
  rejected-disjoint02 : Succeeded (recheckAll chain budget (thenPass foldHelper outOfScopeRoot)) → ⊥
  rejected-disjoint02 ()

  rejected-disjoint20 : Succeeded (recheckAll chain budget (thenPass outOfScopeRoot foldHelper)) → ⊥
  rejected-disjoint20 ()

  rejected-sameSlot : Succeeded (recheckAll chain budget (thenPass foldHelper outOfScopeHelper)) → ⊥
  rejected-sameSlot ()

-- 4. Test `Group.compareAll` against the original `chain` for every accepted batch.
opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
            sameHL sameLH sameLF sameFL disj02 disj20 disjChanged02 disjChanged20

  sameHL-disagrees : isRightM (Group.compareAll sameHL) → ⊥
  sameHL-disagrees ()

  sameLH-agrees : isRightM (Group.compareAll sameLH)
  sameLH-agrees = tt

  sameLF-agrees : isRightM (Group.compareAll sameLF)
  sameLF-agrees = tt

  sameFL-disagrees : isRightM (Group.compareAll sameFL) → ⊥
  sameFL-disagrees ()

  disj02-agrees : isRightM (Group.compareAll disj02)
  disj02-agrees = tt

  disj20-agrees : isRightM (Group.compareAll disj20)
  disj20-agrees = tt

  disjChanged02-disagrees : isRightM (Group.compareAll disjChanged02) → ⊥
  disjChanged02-disagrees ()

  disjChanged20-disagrees : isRightM (Group.compareAll disjChanged20) → ⊥
  disjChanged20-disagrees ()
