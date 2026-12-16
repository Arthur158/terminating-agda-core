{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Reduce

module Agda.Core.Metatheory.AuditSupport where

-- Take the type of just one non-dependent record field. No record
-- inhabitant or other projection is supplied to the counterexample.
FieldType : {A : Set₁} {B : Set} → (A → B) → Set
FieldType {B = B} _ = B

fuel : Nat → Fuel
fuel 0 = None
fuel (suc n) = More {{fuel n}}

ok : ∀ {A B : Set} → Either A B → Set
ok (Left _) = ⊥
ok (Right _) = ⊤

extract : ∀ {A B : Set} (e : Either A B) → ok e → B
extract (Right b) _ = b
