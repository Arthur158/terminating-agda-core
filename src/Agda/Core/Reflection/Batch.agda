{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover

module Agda.Core.Reflection.Batch where

Pass : Set
Pass = Nat → RawTerm → RawTerm

atSlot : Nat → (RawTerm → RawTerm) → Pass
atSlot zero f zero = f
atSlot (suc n) f (suc i) = atSlot n f i
atSlot _ _ _ = id

thenPass : Pass → Pass → Pass
thenPass f g i t = g i (f i t)

runFrom : Pass → Nat → List RawDefEntry → List RawDefEntry
runFrom f i [] = []
runFrom f i (d ∷ ds) = rewriteBody (f i) d ∷ runFrom f (suc i) ds

transform : Pass → RawSignature → RawSignature
transform f (MkRawSignature ds ts rs) = MkRawSignature (runFrom f 0 ds) ts rs

-- No insertion, permutation, change of declaration, or replacement of axioms.
data SameInterface : List RawDefEntry → List RawDefEntry → Set where
  done : SameInterface [] []
  fixed : ∀ {ds es n q a} → SameInterface ds es →
    SameInterface (MkRawDefEntry n q a RAxiomDef ∷ ds) (MkRawDefEntry n q a RAxiomDef ∷ es)
  edited : ∀ {ds es n q a t u} → SameInterface ds es →
    SameInterface (MkRawDefEntry n q a (RFunctionDef t) ∷ ds)
                  (MkRawDefEntry n q a (RFunctionDef u) ∷ es)

preserves : ∀ f i ds → SameInterface ds (runFrom f i ds)
preserves f i [] = done
preserves f i (MkRawDefEntry _ _ _ RAxiomDef ∷ ds) = fixed (preserves f (suc i) ds)
preserves f i (MkRawDefEntry _ _ _ (RFunctionDef _) ∷ ds) = edited (preserves f (suc i) ds)

record Batch (p : Program) (fl : Fuel) (f : Pass) : Set where
  constructor batch
  field
    before : Accepted (whole p) fl
    after : Accepted (transform f (whole p)) fl

recheckAll : ∀ p fl f → Either Failure (Batch p fl f)
recheckAll p fl f with verify (whole p) fl
... | Left err = Left (source err)
... | Right pre with verify (transform f (whole p)) fl
...   | Left err = Left (target err)
...   | Right post = Right (batch pre post)
