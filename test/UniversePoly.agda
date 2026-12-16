module UniversePoly where

open import Agda.Primitive
open import Agda.Builtin.Equality

-- 1. Universe-polymorphic combinators (types live in Setω!)
id : ∀ {a} {A : Set a} → A → A
id x = x

const : ∀ {a b} {A : Set a} {B : Set b} → A → B → A
const x _ = x

_∘_ : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)

-- 2. Universe-polymorphic datatypes & records with `a ⊔ b` sorts
data List {a} (A : Set a) : Set a where
  []  : List A
  _∷_ : A → List A → List A

map : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

_++_ : ∀ {a} {A : Set a} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

data _⊎_ {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

either : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → (A → C) → (B → C) → A ⊎ B → C
either f g (inj₁ x) = f x
either f g (inj₂ y) = g y

record Σ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  eta-equality
  field
    fst : A
    snd : B fst

open Σ

swap : ∀ {a b} {A : Set a} {B : Set b} → Σ A (λ _ → B) → Σ B (λ _ → A)
swap p = snd p , fst p

record Lift {a} b (A : Set a) : Set (a ⊔ b) where
  constructor lift
  eta-equality
  field
    lower : A

open Lift

-- 3. Dependent eliminator J on universe-polymorphic `_≡_`
J : ∀ {a b} {A : Set a} {x : A}
    (P : (y : A) → x ≡ y → Set b)
  → P x refl
  → {y : A} (p : x ≡ y) → P y p
J P pr refl = pr

sym : ∀ {a} {A : Set a} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {a} {A : Set a} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- 4. Max-Plus Level & Sort Algebra Identities (verified definitionally via refl!)
maxZeroR : ∀ a → (a ⊔ lzero) ≡ a
maxZeroR a = refl

maxComm : ∀ a b → (a ⊔ b) ≡ (b ⊔ a)
maxComm a b = refl

maxAssoc : ∀ a b c → ((a ⊔ b) ⊔ c) ≡ (a ⊔ (b ⊔ c))
maxAssoc a b c = refl

maxIdem : ∀ a → (a ⊔ a) ≡ a
maxIdem a = refl

sucDist : ∀ a b → lsuc (a ⊔ b) ≡ (lsuc a ⊔ lsuc b)
sucDist a b = refl

maxAbsorb : ∀ a → (a ⊔ lsuc a) ≡ lsuc a
maxAbsorb a = refl

sortComm : ∀ a b → Set (a ⊔ b) ≡ Set (b ⊔ a)
sortComm a b = refl

sortSucDist : ∀ a b → Set (lsuc (a ⊔ b)) ≡ Set (lsuc b ⊔ lsuc a)
sortSucDist a b = refl

-- 5. Mutual recursion & forward references (verified by two-pass module pre-registration!)
data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

even : Nat → Bool
odd  : Nat → Bool

even zero    = true
even (suc n) = odd n

odd zero    = false
odd (suc n) = even n

evenTwo : even (suc (suc zero)) ≡ true
evenTwo = refl
