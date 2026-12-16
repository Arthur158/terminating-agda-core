{-# OPTIONS --two-level --prop #-}
module TwoLevelSSet where

open import Agda.Primitive

-- 1. Universe hierarchy: SSet ℓ : SSet (lsuc ℓ), SSetωₙ : SSetωₙ₊₁
testSSet0 : SSet₁
testSSet0 = SSet

testSSetPoly : (ℓ : Level) → SSet (lsuc ℓ)
testSSetPoly ℓ = SSet ℓ

testSSetOmega : SSetω₁
testSSetOmega = SSetω

-- 2. Mixed 2LTT + Prop function spaces
fnSSetToSet : (A : SSet) → (A → Set) → SSet
fnSSetToSet A F = (x : A) → F x

fnSetToSSet : (A : Set) → (A → SSet) → SSet
fnSetToSSet A F = (x : A) → F x

fnSSetToProp : (A : SSet) → (A → Prop) → SSet
fnSSetToProp A P = (x : A) → P x

fnPropToSSet : (P : Prop) → (P → SSet) → SSet
fnPropToSSet P F = (x : P) → F x

fnOmegaMix : SSetω
fnOmegaMix = (ℓ : Level) → SSet ℓ

fnOmegaMix2 : SSetω₁
fnOmegaMix2 = (A : SSetω) → Set

-- 3. Strict Equality in SSet (2LTT!) with Jˢ, symˢ, transˢ, congˢ
data _≡ˢ_ {ℓ : Level} {A : SSet ℓ} (x : A) : A → SSet ℓ where
  reflˢ : x ≡ˢ x

Jˢ : {ℓ₁ ℓ₂ : Level} {A : SSet ℓ₁} {x : A}
     (P : (y : A) → x ≡ˢ y → SSet ℓ₂) → P x reflˢ → {y : A} (p : x ≡ˢ y) → P y p
Jˢ P r reflˢ = r

symˢ : {ℓ : Level} {A : SSet ℓ} {x y : A} → x ≡ˢ y → y ≡ˢ x
symˢ reflˢ = reflˢ

transˢ : {ℓ : Level} {A : SSet ℓ} {x y z : A} → x ≡ˢ y → y ≡ˢ z → x ≡ˢ z
transˢ reflˢ q = q

congˢ : {ℓ₁ ℓ₂ : Level} {A : SSet ℓ₁} {B : SSet ℓ₂} (f : A → B) {x y : A} → x ≡ˢ y → f x ≡ˢ f y
congˢ f reflˢ = reflˢ

-- 4. Fibrant-to-Strict lifting (Set fields inside SSet records & datatypes!)
record StrictBox {ℓ : Level} (A : Set ℓ) : SSet ℓ where
  constructor sbox
  field
    sunbox : A
open StrictBox

-- η-equality on SSet records works just like Set records!
strictBoxEta : {ℓ : Level} {A : Set ℓ} (b : StrictBox A) → b ≡ˢ sbox (sunbox b)
strictBoxEta b = reflˢ

data StrictSum {ℓ : Level} (A : Set ℓ) (B : SSet ℓ) : SSet ℓ where
  sinl : A → StrictSum A B
  sinr : B → StrictSum A B

-- 5. Strict Refinement record combining SSet + Prop (proof-irrelevant field!)
record StrictRef {ℓ : Level} (A : SSet ℓ) (P : A → Prop ℓ) : SSet ℓ where
  constructor sref
  field
    sval : A
    sprf : P sval
open StrictRef

strictRefIrr : {ℓ : Level} {A : SSet ℓ} {P : A → Prop ℓ}
               (x : A) (p q : P x) → sref {P = P} x p ≡ˢ sref {P = P} x q
strictRefIrr x p q = reflˢ

-- 6. Polymorphic identity over SSet (lives in SSetω!)
idˢ : {ℓ : Level} {A : SSet ℓ} → A → A
idˢ x = x

-- 7. Strict Nat & strict arithmetic (also runnable after certified erasure!)
data SNat : SSet where
  szero : SNat
  ssuc  : SNat → SNat

addˢ : SNat → SNat → SNat
addˢ szero    n = n
addˢ (ssuc m) n = ssuc (addˢ m n)

testAddˢ : addˢ (ssuc (ssuc szero)) (ssuc (ssuc (ssuc szero))) ≡ˢ ssuc (ssuc (ssuc (ssuc (ssuc szero))))
testAddˢ = reflˢ

testIdˢ : idˢ (ssuc szero) ≡ˢ ssuc szero
testIdˢ = reflˢ
