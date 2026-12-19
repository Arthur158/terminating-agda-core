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

module Agda.Core.Reflection.GroupAudit where
open LiveMetaAgdaDemo using (isRightM)

budget : Fuel
budget = metaFuel 96
open import Agda.Core.Reflection.Batch

mutual
  evenBit : Steps → Bit
  evenBit end = high
  evenBit (step n) = oddBit n

  oddBit : Steps → Bit
  oddBit end = low
  oddBit (step n) = evenBit n

parity = quoteProgram 96 evenBit

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  parity-ok : Batch parity budget (λ _ → id)
  parity-ok = require (recheckAll parity budget (λ _ → id)) tt

unquoteDecl oddCopy evenCopy = installAll parity parity-ok (oddCopy ∷ evenCopy ∷ [])

roundTrip = quoteProgram 96 evenCopy

redirected : ueDefs (backward roundTrip) ≡ (quote oddCopy) ∷ (quote evenCopy) ∷ []
redirected = refl


odd-step : ∀ n → oddCopy (step n) ≡ evenCopy n
odd-step n = refl

even-step : ∀ n → evenCopy (step n) ≡ oddCopy n
even-step n = refl

sameBodies : map rawDefBody (rawDefs (whole roundTrip)) ≡ map rawDefBody (rawDefs (whole parity))
sameBodies = refl

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  checked-again : Accepted (whole roundTrip) budget
  checked-again = Batch.before (require (recheckAll roundTrip budget (λ _ → id)) tt)

  -- Remove the decrease from both edges. Each call still has the right type.
  loop : Pass
  loop zero t = RDef 1
  loop (suc _) t = RDef 0

  rejected : Succeeded (recheckAll parity budget loop) → ⊥
  rejected ()
