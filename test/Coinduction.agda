{-# OPTIONS --guardedness #-}

-- | Comprehensive end-to-end test of Iteration 10: Coinductive Records & Guarded Corecursion.
--   Verifies MetaRocq-CoFix-equivalent coinductive streams, colists, mutual corecursion,
--   mixed induction + coinduction, and computational reduction across Tiers 1, 2, and 3!
module Coinduction where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.List

-- 1. Universe-polymorphic coinductive Stream
record Stream {a} (A : Set a) : Set a where
  coinductive
  field
    head : A
    tail : Stream A
open Stream

-- 2. 0-argument guarded corecursion
zeros : Stream Nat
head zeros = 0
tail zeros = zeros

-- 3. Polymorphic constant stream
repeat : ∀ {a} {A : Set a} → A → Stream A
head (repeat x) = x
tail (repeat x) = repeat x

-- 4. Growing-argument corecursion (arg increases `n -> suc n`, guarded by `Stream`!)
natsFrom : Nat → Stream Nat
head (natsFrom n) = n
tail (natsFrom n) = natsFrom (suc n)

-- 5. Functorial map & zipWith on Streams
mapStream : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → Stream A → Stream B
head (mapStream f s) = f (head s)
tail (mapStream f s) = mapStream f (tail s)

zipWith : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c}
        → (A → B → C) → Stream A → Stream B → Stream C
head (zipWith f s1 s2) = f (head s1) (head s2)
tail (zipWith f s1 s2) = zipWith f (tail s1) (tail s2)

-- 6. Mutual guarded corecursion
alt01 : Stream Nat
alt10 : Stream Nat

head alt01 = 0
tail alt01 = alt10

head alt10 = 1
tail alt10 = alt01

-- 7. Inductive consumption of a coinductive Stream
take : ∀ {a} {A : Set a} → Nat → Stream A → List A
take zero    s = []
take (suc n) s = head s ∷ take n (tail s)

-- 8. Mixed inductive + coinductive Colist (mutual record + datatype!)
data Colist' {a} (A : Set a) : Set a

record Colist {a} (A : Set a) : Set a where
  coinductive
  field
    force : Colist' A
open Colist

data Colist' A where
  cnil  : Colist' A
  ccons : A → Colist A → Colist' A

fromList : ∀ {a} {A : Set a} → List A → Colist A
force (fromList [])       = cnil
force (fromList (x ∷ xs)) = ccons x (fromList xs)

repeatColist : ∀ {a} {A : Set a} → A → Colist A
force (repeatColist x) = ccons x (repeatColist x)

takeColist : ∀ {a} {A : Set a} → Nat → Colist A → List A
takeColist zero    xs = []
takeColist (suc n) xs with force xs
... | cnil        = []
... | ccons y ys  = y ∷ takeColist n ys

-- 9. Mixed inductive countdown followed by guarded corecursion!
dropAndRepeat : ∀ {a} {A : Set a} → Nat → A → Stream A
dropAndRepeat (suc n) x = dropAndRepeat n x
head (dropAndRepeat zero x) = x
tail (dropAndRepeat zero x) = dropAndRepeat zero x

-- 10. Computational proofs via definitional reduction (`refl`)!
testZeros : take 3 zeros ≡ 0 ∷ 0 ∷ 0 ∷ []
testZeros = refl

testNats : take 4 (natsFrom 0) ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []
testNats = refl

testZip : take 4 (zipWith _+_ (natsFrom 0) (repeat 10)) ≡ 10 ∷ 11 ∷ 12 ∷ 13 ∷ []
testZip = refl

testAlt : take 4 alt01 ≡ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []
testAlt = refl

testColist : takeColist 3 (repeatColist 7) ≡ 7 ∷ 7 ∷ 7 ∷ []
testColist = refl

testFromList : takeColist 5 (fromList (1 ∷ 2 ∷ [])) ≡ 1 ∷ 2 ∷ []
testFromList = refl

testDropRep : take 3 (dropAndRepeat 2 9) ≡ 9 ∷ 9 ∷ 9 ∷ []
testDropRep = refl
