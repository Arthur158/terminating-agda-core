{-# OPTIONS --erasure #-}

-- | Comprehensive end-to-end test of Iteration 9:
--   - Agda.Builtin.{Equality, Bool, Unit, Nat, List, Maybe, Sigma, Char, String, Word, Float}
--   - Compiled primitive definitions (`_+_`, `_-_`, `_*_`, `_==_`, `_<_`, `div-helper`, `mod-helper`)
--   - Nat literal Peano desugaring (`2 + 3 ≡ 5`, `3 * 4 ≡ 12`, pattern matching on Nat literals)
--   - First-class primitive types & literals (`Char`, `String`, `Float`, `Word64`)
--   - Rank-indexed mutual strict positivity on mutual indexed datatypes (`Even` / `Odd`)
--   - Broad Agda surface syntax: `where`-blocks, `with`-abstractions, extended lambdas (`λ where`),
--     parameterized modules, `abstract`, `opaque`, and `@0` erased arguments.
module AgdaFeatures where

open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.Sigma
open import Agda.Builtin.Char
open import Agda.Builtin.String
open import Agda.Builtin.Word
open import Agda.Builtin.Float

-- 1. Built-in Nat arithmetic primitives & Nat literal Peano desugaring
addLit : 2 + 3 ≡ 5
addLit = refl

mulLit : 3 * 4 ≡ 12
mulLit = refl

subLit : 7 - 4 ≡ 3
subLit = refl

eqLitT : (5 == 5) ≡ true
eqLitT = refl

ltLitT : (2 < 5) ≡ true
ltLitT = refl

isTwo : Nat → Bool
isTwo 2 = true
isTwo _ = false

isTwoYes : isTwo 2 ≡ true
isTwoYes = refl

isTwoNo : isTwo 0 ≡ false
isTwoNo = refl

-- 2. First-class primitive types & literals (Char, String, Float, Word64)
myChar : Char
myChar = 'a'

myCharEq : myChar ≡ 'a'
myCharEq = refl

myStr : String
myStr = "agda-core"

myStrEq : myStr ≡ "agda-core"
myStrEq = refl

myFloat : Float
myFloat = 3.14

myFloatEq : myFloat ≡ 3.14
myFloatEq = refl

wordId : Word64 → Word64
wordId w = w

-- 3. Mutual indexed datatypes (verified by Bellman-Ford rank-indexed mutual positivity!)
data Even : Nat → Set
data Odd  : Nat → Set

data Even where
  eZero : Even 0
  eSuc  : ∀ {n} → Odd n → Even (suc n)

data Odd where
  oSuc  : ∀ {n} → Even n → Odd (suc n)

even2 : Even 2
even2 = eSuc (oSuc eZero)

odd3 : Odd 3
odd3 = oSuc even2

evenAdd2 : ∀ {n} → Even n → Even (2 + n)
evenAdd2 e = eSuc (oSuc e)

-- 4. `where`-blocks
doubleViaWhere : Nat → Nat
doubleViaWhere n = dbl n
  where
    dbl : Nat → Nat
    dbl zero    = zero
    dbl (suc k) = suc (suc (dbl k))

doubleWhereTest : doubleViaWhere 3 ≡ 6
doubleWhereTest = refl

-- 5. `with`-abstractions
maxNat : Nat → Nat → Nat
maxNat m n with m < n
... | true  = n
... | false = m

maxNatTest1 : maxNat 2 5 ≡ 5
maxNatTest1 = refl

maxNatTest2 : maxNat 5 2 ≡ 5
maxNatTest2 = refl

-- 6. Extended lambdas (`λ where`)
notExt : Bool → Bool
notExt = λ where
  true  → false
  false → true

notExtTest : notExt true ≡ false
notExtTest = refl

-- 7. Parameterized modules + Sigma + List + Maybe
module ListOps (A : Set) where
  headOpt : List A → Maybe A
  headOpt []      = nothing
  headOpt (x ∷ _) = just x

  dupPair : A → Σ A (λ _ → A)
  dupPair x = x , x

headTest : ListOps.headOpt Nat (1 ∷ 2 ∷ []) ≡ just 1
headTest = refl

-- 8. `abstract` and `opaque` definitions
abstract
  absInc : Nat → Nat
  absInc n = n + 1

  absIncTest : absInc 4 ≡ 5
  absIncTest = refl

opaque
  opInc : Nat → Nat
  opInc n = n + 2

useAbsOp : Nat → Nat
useAbsOp n = absInc (opInc n)

-- 9. Erased `@0` arguments
erasedFirst : ∀ {A : Set} → A → @0 A → A
erasedFirst x _ = x

erasedTest : erasedFirst 7 9 ≡ 7
erasedTest = refl
