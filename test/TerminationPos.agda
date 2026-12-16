module TerminationPos where

-- Natural numbers
data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

data Bool : Set where
  true false : Bool

-- 1. Non-recursive function
foo : ℕ → ℕ
foo n = suc n

-- 2. Simple structural recursion
infixl 6 _+_
_+_ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

-- 3. Nested constructor patterns (requires PatEq: `suc n ≡ m < x`)
fibonacci : ℕ → ℕ
fibonacci zero          = zero
fibonacci (suc zero)    = suc zero
fibonacci (suc (suc n)) = fibonacci (suc n) + fibonacci n

-- 4. Deep nested constructor pattern (`suc (suc n) ≡ m1 < x`)
deepFib : ℕ → ℕ
deepFib zero                = zero
deepFib (suc zero)          = suc zero
deepFib (suc (suc zero))    = suc zero
deepFib (suc (suc (suc n))) = deepFib (suc (suc n)) + deepFib (suc n) + deepFib n

-- 5. Baby Ackermann & Full Lexicographic Ackermann
--    (requires PatEq `suc m ≡ x` + lexicographic SCP matrices)
babyackermann : ℕ → ℕ → ℕ
babyackermann zero    n       = suc n
babyackermann (suc m) zero    = babyackermann m (suc zero)
babyackermann (suc m) (suc n) = babyackermann m (babyackermann zero n)

ackermann : ℕ → ℕ → ℕ
ackermann zero    n       = suc n
ackermann (suc m) zero    = ackermann m (suc zero)
ackermann (suc m) (suc n) = ackermann m (ackermann (suc m) n)

-- 6. Lee-Jones-Ben-Amram (POPL 2001) classic argument-swapping SCP benchmark:
--    No single lexicographic order works, but M · M has strict `<` on the diagonal!
countdown2 : ℕ → ℕ → ℕ
countdown2 zero    a = zero
countdown2 (suc b) a = countdown2 a b

-- 7. Binary trees (including preserving exact matched subtree `node l r`)
data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree

treeSize : Tree → ℕ
treeSize leaf       = zero
treeSize (node l r) = suc (treeSize l + treeSize r)

-- Nested tree pattern preserving `node l r` (sound because `node l r` was matched!)
treeShift : Tree → ℕ
treeShift leaf                = zero
treeShift (node leaf       r) = treeShift r
treeShift (node (node l m) r) = suc (treeShift (node l m) + treeShift r)

-- 8. Higher-order W-like branching tree (requires `appStrictOrder` for `f true < node f`)
data WTree : Set where
  wleaf : WTree
  wnode : (Bool → WTree) → WTree

wdepth : WTree → ℕ
wdepth wleaf     = zero
wdepth (wnode f) = suc (wdepth (f true) + wdepth (f false))

-- 9. Mutual recursion (even / odd)
even : ℕ → Bool
odd  : ℕ → Bool

even zero    = true
even (suc n) = odd n

odd zero    = false
odd (suc n) = even n

-- 10. Three-way mutual recursion (mod3)
isZero3 : ℕ → Bool
isOne3  : ℕ → Bool
isTwo3  : ℕ → Bool

isZero3 zero    = true
isZero3 (suc n) = isTwo3 n

isOne3 zero    = false
isOne3 (suc n) = isZero3 n

isTwo3 zero    = false
isTwo3 (suc n) = isOne3 n
