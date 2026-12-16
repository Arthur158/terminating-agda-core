-- Comprehensive test suite for dependent pattern matching on indexed datatypes
-- and proof-relevant unification (Solution, Deletion, Injectivity, Conflict, Cycle, Swap).
module IndexedDatatypes where

data ⊥ : Set where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ (A : Set) (x : A) : A → Set where
  refl : _≡_ A x x

data Vec (A : Set) : Nat → Set where
  vnil  : Vec A zero
  vcons : (n : Nat) → A → Vec A n → Vec A (suc n)

data Fin : Nat → Set where
  fzero : (n : Nat) → Fin (suc n)
  fsuc  : (n : Nat) → Fin n → Fin (suc n)

-- 1. Empty datatype elimination
exfalso : (A : Set) → ⊥ → A
exfalso A ()

-- 2. Equality eliminations (SolutionR)
subst : (A : Set) (P : A → Set) (x y : A) → _≡_ A x y → P x → P y
subst A P x .x refl px = px

sym : (A : Set) (x y : A) → _≡_ A x y → _≡_ A y x
sym A x .x refl = refl

trans : (A : Set) (x y z : A) → _≡_ A x y → _≡_ A y z → _≡_ A x z
trans A x .x .x refl refl = refl

cong : (A B : Set) (f : A → B) (x y : A) → _≡_ A x y → _≡_ B (f x) (f y)
cong A B f x .x refl = refl

-- 3. No-confusion (ConflictCon) & injectivity (Injectivity + Solution)
noConfusion : (n : Nat) → _≡_ Nat zero (suc n) → ⊥
noConfusion n ()

sucInj : (m n : Nat) → _≡_ Nat (suc m) (suc n) → _≡_ Nat m n
sucInj m .m refl = refl

-- 4. Acyclicity / occurs check (CycleL)
cycleAbsurd : (n : Nat) → _≡_ Nat n (suc n) → ⊥
cycleAbsurd n ()

-- 5. Indexed Vec operations (ConflictCon + Injectivity + Solution + Swap!)
vhead : (A : Set) (n : Nat) → Vec A (suc n) → A
vhead A n (vcons .n x xs) = x

vtail : (A : Set) (n : Nat) → Vec A (suc n) → Vec A n
vtail A n (vcons .n x xs) = xs

vmap : (A B : Set) (f : A → B) (n : Nat) → Vec A n → Vec B n
vmap A B f .zero    vnil            = vnil
vmap A B f .(suc n) (vcons n x xs)  = vcons n (f x) (vmap A B f n xs)

vzip : (A B C : Set) (f : A → B → C) (n : Nat) → Vec A n → Vec B n → Vec C n
vzip A B C f .zero    vnil           vnil           = vnil
vzip A B C f .(suc n) (vcons n x xs) (vcons .n y ys) = vcons n (f x y) (vzip A B C f n xs ys)

-- 6. Fin absurd elimination & simultaneous indexed lookup (Fin n + Vec A n)
finZero : (A : Set) → Fin zero → A
finZero A ()

finToNat : (n : Nat) → Fin n → Nat
finToNat .(suc n) (fzero n)  = zero
finToNat .(suc n) (fsuc n i) = suc (finToNat n i)

vlookup : (A : Set) (n : Nat) → Fin n → Vec A n → A
vlookup A .(suc n) (fzero n)  (vcons .n x xs) = x
vlookup A .(suc n) (fsuc n i) (vcons .n x xs) = vlookup A n i xs
