{-# OPTIONS --prop #-}

module PropIrrel where

open import Agda.Primitive
open import Agda.Builtin.Equality

-- Propositional equality over Prop types (since Agda.Builtin.Equality._≡_ is over Set)
data _≡ᴾ_ {a} {P : Prop a} (x : P) : P → Set a where
  reflᴾ : x ≡ᴾ x

-- 1. Empty proposition ⊥ᵖ : Prop with large elimination into arbitrary Set a!
data ⊥ᵖ : Prop where

exfalsoᵖ : ∀ {a} {A : Set a} → ⊥ᵖ → A
exfalsoᵖ ()

-- 2. Unit proposition ⊤ᵖ : Prop with definitional proof irrelevance
data ⊤ᵖ : Prop where
  ttᵖ : ⊤ᵖ

topIrr : (x y : ⊤ᵖ) → x ≡ᴾ y
topIrr x y = reflᴾ

-- 3. Propositional truncation / Squash (Set → Prop) with definitional irrelevance!
data Squash {a} (A : Set a) : Prop a where
  squash : A → Squash A

squashIrr : ∀ {a} {A : Set a} (x y : A) → squash x ≡ᴾ squash y
squashIrr x y = reflᴾ

-- Elimination from Prop into Prop is allowed!
mapSquash : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → Squash A → Squash B
mapSquash f (squash x) = squash (f x)

bindSquash : ∀ {a b} {A : Set a} {P : Prop b} → (A → P) → Squash A → P
bindSquash f (squash x) = f x

-- 4. Propositional existential ∃ᵖ (Set witness + Prop predicate → Prop)
data ∃ᵖ {a b} (A : Set a) (P : A → Prop b) : Prop (a ⊔ b) where
  _,ᵖ_ : (x : A) → P x → ∃ᵖ A P

existsIrr : ∀ {a b} {A : Set a} {P : A → Prop b} (p q : ∃ᵖ A P) → p ≡ᴾ q
existsIrr p q = reflᴾ

-- 5. Prop conjunction record (Prop fields inside Prop record!)
record PAnd {a b} (P : Prop a) (Q : Prop b) : Prop (a ⊔ b) where
  constructor pand
  field
    pfst : P
    psnd : Q

open PAnd

pandSym : ∀ {a b} {P : Prop a} {Q : Prop b} → PAnd P Q → PAnd Q P
pandSym p = pand (psnd p) (pfst p)

pandIrr : ∀ {a b} {P : Prop a} {Q : Prop b} (p q : PAnd P Q) → p ≡ᴾ q
pandIrr p q = reflᴾ

-- 6. Subset record (Set value + Prop proof → Set!)
--    Proof irrelevance makes two subsets with the same value definitionally equal!
record Subset {a b} (A : Set a) (P : A → Prop b) : Set (a ⊔ b) where
  constructor sub
  eta-equality
  field
    val   : A
    proof : P val

open Subset

subsetIrr : ∀ {a b} {A : Set a} {P : A → Prop b} (x : A) (p q : P x)
          → sub {P = P} x p ≡ sub {P = P} x q
subsetIrr x p q = refl

-- 7. Indexed Prop equality (eliminates into Prop, AND absurdly into Set!)
data Bool : Set where
  true false : Bool

data _≡ᵖ_ {a} {A : Set a} (x : A) : A → Prop a where
  reflᵖ : x ≡ᵖ x

symᵖ : ∀ {a} {A : Set a} {x y : A} → x ≡ᵖ y → y ≡ᵖ x
symᵖ reflᵖ = reflᵖ

transᵖ : ∀ {a} {A : Set a} {x y z : A} → x ≡ᵖ y → y ≡ᵖ z → x ≡ᵖ z
transᵖ reflᵖ q = q

-- Absurd Prop-to-Set elimination: true ≡ᵖ false → A!
noConfusionᵖ : ∀ {a} {A : Set a} → true ≡ᵖ false → A
noConfusionᵖ ()

-- 8. Propω: universe-polymorphic function returning a Prop!
propId : ∀ {a} {P : Prop a} → P → P
propId p = p

propConst : ∀ {a b} {P : Prop a} {Q : Prop b} → P → Q → P
propConst p _ = p
