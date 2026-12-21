{-# OPTIONS --erasure #-}

-- | Positivity rank relaxation metatheory (C02 Section 7).
--
-- Proves the fundamental mathematical properties of `relaxOnce` and
-- `relaxPosRanks` from `Agda.Core.Checkers.Positivity`:
--
--   1. Monotonicity (`relaxOnce-mono`) and length/bounds preservation.
--   2. Fixed-point soundness (`relaxOnce-false-id`, `relaxOnce-false-valid`).
--   3. Soundness of `relaxPosRanks` (`relaxPosRanks-sound`).
--   4. Strict sum-of-ranks progress on every changing pass (`relaxOnce-true-sum-lt`).
--   5. Preservation of any valid upper bound (`relaxOnce-preserves-bound`).
--   6. Finite convergence with explicit fuel bound (`relaxPosRanks-converges-sum`).
--   7. Minimality of the converged rank assignment (`relaxPosRanks-minimal`).
--   8. Strict-cycle unsolvability and rejection (`strict-cycle-no-valid-ranks`,
--      `relaxPosRanks-rejects-strict-cycle`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.Positivity

module Agda.Core.Metatheory.PositivityRelaxation
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

@0 ⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

------------------------------------------------------------------------
-- 1. Nat arithmetic & order lemmas (for Haskell.Prim.Nat `<`, `<=`, `==`, `+`)

@0 nat-eq-refl : ∀ (n : Nat) → (n == n) ≡ True
nat-eq-refl zero    = refl
nat-eq-refl (suc n) = nat-eq-refl n

@0 nat-eq-to-≡ : ∀ {m n : Nat} → (m == n) ≡ True → m ≡ n
nat-eq-to-≡ {zero}  {zero}  _ = refl
nat-eq-to-≡ {zero}  {suc _} ()
nat-eq-to-≡ {suc _} {zero}  ()
nat-eq-to-≡ {suc m} {suc n} h = cong suc (nat-eq-to-≡ {m} {n} h)

@0 nat-eq-sym : ∀ (m n : Nat) → (m == n) ≡ (n == m)
nat-eq-sym zero    zero    = refl
nat-eq-sym zero    (suc _) = refl
nat-eq-sym (suc _) zero    = refl
nat-eq-sym (suc m) (suc n) = nat-eq-sym m n

@0 nat-+-zero : ∀ (n : Nat) → (n + 0) ≡ n
nat-+-zero zero    = refl
nat-+-zero (suc n) = cong suc (nat-+-zero n)

@0 nat-+-suc : ∀ (m n : Nat) → (m + suc n) ≡ suc (m + n)
nat-+-suc zero    _ = refl
nat-+-suc (suc m) n = cong suc (nat-+-suc m n)

@0 nat-+-assoc : ∀ (a b c : Nat) → ((a + b) + c) ≡ (a + (b + c))
nat-+-assoc zero    _ _ = refl
nat-+-assoc (suc a) b c = cong suc (nat-+-assoc a b c)

@0 nat-+-comm : ∀ (a b : Nat) → (a + b) ≡ (b + a)
nat-+-comm zero    b = sym (nat-+-zero b)
nat-+-comm (suc a) b = trans (cong suc (nat-+-comm a b)) (sym (nat-+-suc b a))

@0 nat-zero-≤ : ∀ (n : Nat) → (0 <= n) ≡ True
nat-zero-≤ zero    = refl
nat-zero-≤ (suc _) = refl

@0 nat-≤-refl : ∀ (n : Nat) → (n <= n) ≡ True
nat-≤-refl zero    = refl
nat-≤-refl (suc n) = nat-≤-refl n

@0 nat-≤-trans : ∀ {a b c : Nat} → (a <= b) ≡ True → (b <= c) ≡ True → (a <= c) ≡ True
nat-≤-trans {zero}  {_}     {c}     _  _  = nat-zero-≤ c
nat-≤-trans {suc _} {zero}  {_}     () _
nat-≤-trans {suc _} {suc _} {zero}  _  ()
nat-≤-trans {suc a} {suc b} {suc c} h1 h2 = nat-≤-trans {a} {b} {c} h1 h2

@0 nat-≤-antisym : ∀ {a b : Nat} → (a <= b) ≡ True → (b <= a) ≡ True → a ≡ b
nat-≤-antisym {zero}  {zero}  _  _  = refl
nat-≤-antisym {zero}  {suc _} _  ()
nat-≤-antisym {suc _} {zero}  () _
nat-≤-antisym {suc a} {suc b} h1 h2 = cong suc (nat-≤-antisym {a} {b} h1 h2)

@0 nat-<-to-≤ : ∀ {a b : Nat} → (a < b) ≡ True → (a <= b) ≡ True
nat-<-to-≤ {zero}  {zero}  ()
nat-<-to-≤ {zero}  {suc _} _  = refl
nat-<-to-≤ {suc _} {zero}  ()
nat-<-to-≤ {suc a} {suc b} h  = nat-<-to-≤ {a} {b} h

@0 nat-<-to-suc-≤ : ∀ {a b : Nat} → (a < b) ≡ True → (suc a <= b) ≡ True
nat-<-to-suc-≤ {zero}  {zero}  ()
nat-<-to-suc-≤ {zero}  {suc b} _  = nat-zero-≤ b
nat-<-to-suc-≤ {suc _} {zero}  ()
nat-<-to-suc-≤ {suc a} {suc b} h  = nat-<-to-suc-≤ {a} {b} h

@0 nat-suc-≤-to-< : ∀ {a b : Nat} → (suc a <= b) ≡ True → (a < b) ≡ True
nat-suc-≤-to-< {zero}  {zero}  ()
nat-suc-≤-to-< {zero}  {suc _} _  = refl
nat-suc-≤-to-< {suc _} {zero}  ()
nat-suc-≤-to-< {suc a} {suc b} h  = nat-suc-≤-to-< {a} {b} h

@0 nat-<-to-plus1-≤ : ∀ {a b : Nat} → (a < b) ≡ True → ((a + 1) <= b) ≡ True
nat-<-to-plus1-≤ {a} {b} h =
  transport (λ k → (k <= b) ≡ True) (sym (trans (nat-+-suc a 0) (cong suc (nat-+-zero a))))
            (nat-<-to-suc-≤ {a} {b} h)

@0 nat-plus1-≤-to-< : ∀ {a b : Nat} → ((a + 1) <= b) ≡ True → (a < b) ≡ True
nat-plus1-≤-to-< {a} {b} h =
  nat-suc-≤-to-< {a} {b}
    (transport (λ k → (k <= b) ≡ True) (trans (nat-+-suc a 0) (cong suc (nat-+-zero a))) h)

@0 nat-not-<-to-≤ : ∀ {a b : Nat} → (a < b) ≡ False → (b <= a) ≡ True
nat-not-<-to-≤ {zero}  {zero}  _  = refl
nat-not-<-to-≤ {zero}  {suc _} ()
nat-not-<-to-≤ {suc a} {zero}  _  = nat-zero-≤ (suc a)
nat-not-<-to-≤ {suc a} {suc b} h  = nat-not-<-to-≤ {a} {b} h

@0 nat-<-irrefl : ∀ {a : Nat} → (a < a) ≡ True → ⊥
nat-<-irrefl {zero}  ()
nat-<-irrefl {suc a} h = nat-<-irrefl {a} h

@0 nat-<-≤-trans : ∀ {a b c : Nat} → (a < b) ≡ True → (b <= c) ≡ True → (a < c) ≡ True
nat-<-≤-trans {zero}  {zero}  {_}     () _
nat-<-≤-trans {zero}  {suc _} {zero}  _  ()
nat-<-≤-trans {zero}  {suc _} {suc _} _  _  = refl
nat-<-≤-trans {suc _} {zero}  {_}     () _
nat-<-≤-trans {suc _} {suc _} {zero}  _  ()
nat-<-≤-trans {suc a} {suc b} {suc c} h1 h2 = nat-<-≤-trans {a} {b} {c} h1 h2

@0 nat-≤-<-trans : ∀ {a b c : Nat} → (a <= b) ≡ True → (b < c) ≡ True → (a < c) ≡ True
nat-≤-<-trans {zero}  {zero}  {zero}  _  ()
nat-≤-<-trans {zero}  {zero}  {suc _} _  _  = refl
nat-≤-<-trans {zero}  {suc _} {zero}  _  ()
nat-≤-<-trans {zero}  {suc _} {suc _} _  _  = refl
nat-≤-<-trans {suc _} {zero}  {_}     () _
nat-≤-<-trans {suc _} {suc _} {zero}  _  ()
nat-≤-<-trans {suc a} {suc b} {suc c} h1 h2 = nat-≤-<-trans {a} {b} {c} h1 h2

@0 nat-≤-plus-mono : ∀ {a b c d : Nat} → (a <= b) ≡ True → (c <= d) ≡ True → ((a + c) <= (b + d)) ≡ True
nat-≤-plus-mono {zero}  {zero}  {_} {_} _  h2 = h2
nat-≤-plus-mono {zero}  {suc b} {c} {d} _  h2 =
  nat-≤-trans {c} {d} {suc (b + d)} h2
    (nat-≤-trans {d} {b + d} {suc (b + d)} (go b d) (suc-le (b + d)))
  where
    @0 suc-le : ∀ (y : Nat) → (y <= suc y) ≡ True
    suc-le zero    = refl
    suc-le (suc y) = suc-le y
    @0 go : ∀ (k x : Nat) → (x <= (k + x)) ≡ True
    go zero    x = nat-≤-refl x
    go (suc k) x = nat-≤-trans {x} {k + x} {suc (k + x)} (go k x) (suc-le (k + x))
nat-≤-plus-mono {suc _} {zero}  {_} {_} () _
nat-≤-plus-mono {suc a} {suc b} {c} {d} h1 h2 = nat-≤-plus-mono {a} {b} {c} {d} h1 h2

@0 nat-<-plus-L : ∀ {a b : Nat} (c : Nat) → (a < b) ≡ True → ((a + c) < (b + c)) ≡ True
nat-<-plus-L {zero}  {zero}  _ ()
nat-<-plus-L {zero}  {suc b} c _ =
  transport (λ k → (c < suc k) ≡ True) (nat-+-comm c b) (go c b)
  where
    @0 go : ∀ (x y : Nat) → (x < suc (x + y)) ≡ True
    go zero    _ = refl
    go (suc x) y = go x y
nat-<-plus-L {suc _} {zero}  _ ()
nat-<-plus-L {suc a} {suc b} c h = nat-<-plus-L {a} {b} c h

@0 nat-<-plus-R : ∀ (c : Nat) {a b : Nat} → (a < b) ≡ True → ((c + a) < (c + b)) ≡ True
nat-<-plus-R zero    h = h
nat-<-plus-R (suc c) h = nat-<-plus-R c h

@0 nat-≤-plus-R-cancel : ∀ {a b : Nat} (c : Nat) → ((a + c) <= (b + c)) ≡ True → (a <= b) ≡ True
nat-≤-plus-R-cancel {a} {b} zero h =
  transport (λ x → (x <= b) ≡ True) (nat-+-zero a)
    (transport (λ y → ((a + 0) <= y) ≡ True) (nat-+-zero b) h)
nat-≤-plus-R-cancel {a} {b} (suc c) h =
  nat-≤-plus-R-cancel {a} {b} c
    (transport (λ x → (x <= (b + c)) ≡ True) refl
      (strip {a + c} {b + c} (transport (λ x → (x <= suc (b + c)) ≡ True) (nat-+-suc a c)
               (transport (λ y → ((a + suc c) <= y) ≡ True) (nat-+-suc b c) h))))
  where
    @0 strip : ∀ {x y : Nat} → (suc x <= suc y) ≡ True → (x <= y) ≡ True
    strip h' = h'

@0 nat-≤-plus-L-impossible : ∀ (a w : Nat) → ((a + suc w) <= a) ≡ True → ⊥
nat-≤-plus-L-impossible zero    _ ()
nat-≤-plus-L-impossible (suc a) w h = nat-≤-plus-L-impossible a w h

@0 nat-leq-neq-to-suc-≤ : ∀ {a b : Nat} → (a <= b) ≡ True → (a == b) ≡ False → (suc a <= b) ≡ True
nat-leq-neq-to-suc-≤ {zero}  {zero}  _  ()
nat-leq-neq-to-suc-≤ {zero}  {suc b} _  _  = nat-zero-≤ b
nat-leq-neq-to-suc-≤ {suc _} {zero}  () _
nat-leq-neq-to-suc-≤ {suc a} {suc b} h1 h2 = nat-leq-neq-to-suc-≤ {a} {b} h1 h2

private
  @0 bool-dec : ∀ (b : Bool) → Either (b ≡ False) (b ≡ True)
  bool-dec False = Left refl
  bool-dec True  = Right refl

------------------------------------------------------------------------
-- 2. List & PosRanks algebra

listLen : ∀ {A : Set} → List A → Nat
listLen []       = 0
listLen (_ ∷ xs) = suc (listLen xs)

sumList : List Nat → Nat
sumList []       = 0
sumList (x ∷ xs) = x + sumList xs

sumRanks : PosRanks → Nat
sumRanks (MkPosRanks dr rr fr) = sumList dr + (sumList rr + sumList fr)

@0 SameLengths : PosRanks → PosRanks → Set
SameLengths (MkPosRanks d1 r1 f1) (MkPosRanks d2 r2 f2) =
  (listLen d1 ≡ listLen d2) × ((listLen r1 ≡ listLen r2) × (listLen f1 ≡ listLen f2))

@0 InBoundsNode : PosRanks → PosNode → Set
InBoundsNode pr (PNData i) = (i < listLen (dataRanks pr)) ≡ True
InBoundsNode pr (PNRec  i) = (i < listLen (recRanks  pr)) ≡ True
InBoundsNode pr (PNDef  i) = (i < listLen (defRanks  pr)) ≡ True

data AllList {A : Set} (P : A → Set) : List A → Set where
  allNil  : AllList P []
  allCons : ∀ {x xs} → P x → AllList P xs → AllList P (x ∷ xs)

@0 AllSrcInBounds : PosRanks → List PosEdge → Set
AllSrcInBounds pr edges = AllList (λ e → InBoundsNode pr (peFrom e)) edges

@0 setListNat-len : ∀ cur i v xs → listLen (setListNat cur i v xs) ≡ listLen xs
setListNat-len _   _ _ []       = refl
setListNat-len cur i v (x ∷ xs) with bool-dec (cur == i)
... | Right eq rewrite eq = refl
... | Left  ne rewrite ne = cong suc (setListNat-len (cur + 1) i v xs)

@0 setNodeRank-sameLen : ∀ n v pr → SameLengths (setNodeRank n v pr) pr
setNodeRank-sameLen (PNData i) v (MkPosRanks dr rr fr) = setListNat-len 0 i v dr , (refl , refl)
setNodeRank-sameLen (PNRec  i) v (MkPosRanks dr rr fr) = refl , (setListNat-len 0 i v rr , refl)
setNodeRank-sameLen (PNDef  i) v (MkPosRanks dr rr fr) = refl , (refl , setListNat-len 0 i v fr)

@0 sameLen-preserves-bounds : ∀ {pr1 pr2 n} → SameLengths pr1 pr2 → InBoundsNode pr1 n → InBoundsNode pr2 n
sameLen-preserves-bounds {MkPosRanks _ _ _} {MkPosRanks _ _ _} {PNData i} (ed , _ , _) h =
  transport (λ k → (i < k) ≡ True) ed h
sameLen-preserves-bounds {MkPosRanks _ _ _} {MkPosRanks _ _ _} {PNRec  i} (_ , er , _) h =
  transport (λ k → (i < k) ≡ True) er h
sameLen-preserves-bounds {MkPosRanks _ _ _} {MkPosRanks _ _ _} {PNDef  i} (_ , _ , ef) h =
  transport (λ k → (i < k) ≡ True) ef h

@0 sameLen-sym : ∀ {pr1 pr2} → SameLengths pr1 pr2 → SameLengths pr2 pr1
sameLen-sym {MkPosRanks _ _ _} {MkPosRanks _ _ _} (ed , er , ef) = sym ed , (sym er , sym ef)

@0 sameLen-trans : ∀ {pr1 pr2 pr3} → SameLengths pr1 pr2 → SameLengths pr2 pr3 → SameLengths pr1 pr3
sameLen-trans {MkPosRanks _ _ _} {MkPosRanks _ _ _} {MkPosRanks _ _ _} (d1 , r1 , f1) (d2 , r2 , f2) =
  trans d1 d2 , (trans r1 r2 , trans f1 f2)

@0 allSrc-sameLen : ∀ {pr1 pr2 edges} → SameLengths pr1 pr2 → AllSrcInBounds pr1 edges → AllSrcInBounds pr2 edges
allSrc-sameLen _   allNil         = allNil
allSrc-sameLen sl  (allCons h hs) = allCons (sameLen-preserves-bounds sl h) (allSrc-sameLen sl hs)

@0 getListNat-setListNat-mono :
  ∀ cur i v xs →
  (getListNat cur i xs <= v) ≡ True →
  ∀ j → (getListNat cur j xs <= getListNat cur j (setListNat cur i v xs)) ≡ True
getListNat-setListNat-mono _ _ _ [] _ _ = refl
getListNat-setListNat-mono cur i v (x ∷ xs) hle j with bool-dec (cur == i)
... | Right eqI rewrite eqI with bool-dec (cur == j)
...   | Right eqJ rewrite eqJ = hle
...   | Left  neJ rewrite neJ = nat-≤-refl (getListNat (cur + 1) j xs)
getListNat-setListNat-mono cur i v (x ∷ xs) hle j | Left neI rewrite neI with bool-dec (cur == j)
...   | Right eqJ rewrite eqJ = nat-≤-refl x
...   | Left  neJ rewrite neJ = getListNat-setListNat-mono (cur + 1) i v xs hle j

@0 getListNat-setListNat-preserves-le :
  ∀ cur i v xs ys →
  (∀ j → (getListNat cur j xs <= getListNat cur j ys) ≡ True) →
  (v <= getListNat cur i ys) ≡ True →
  ∀ j → (getListNat cur j (setListNat cur i v xs) <= getListNat cur j ys) ≡ True
getListNat-setListNat-preserves-le _ _ _ [] ys _ _ j = nat-zero-≤ (getListNat _ j ys)
getListNat-setListNat-preserves-le cur i v (x ∷ xs) [] hle hv j with bool-dec (cur == i)
... | Right eqI rewrite eqI with bool-dec (cur == j)
...   | Right eqJ rewrite eqJ = hv
...   | Left  neJ rewrite neJ =
        let h = hle j
        in transport (λ b → ((if b then x else getListNat (cur + 1) j xs) <= 0) ≡ True) neJ h
getListNat-setListNat-preserves-le cur i v (x ∷ xs) [] hle hv j | Left neI rewrite neI with bool-dec (cur == j)
...   | Right eqJ rewrite eqJ =
        let h = hle j
        in transport (λ b → ((if b then x else getListNat (cur + 1) j xs) <= 0) ≡ True) eqJ h
...   | Left  neJ rewrite neJ =
        getListNat-setListNat-preserves-le (cur + 1) i v xs []
          (λ k →
            let hk = hle k
            in go-nil cur k x xs hk)
          hv j
        where
          @0 go-nil : ∀ c k x' xs' → ((if c == k then x' else getListNat (c + 1) k xs') <= 0) ≡ True →
                      (getListNat (c + 1) k xs' <= 0) ≡ True
          go-nil c k x' xs' hk with bool-dec (c == k)
          ... | Left ne rewrite ne = hk
          ... | Right eq = go-out (c + 1) k xs' (nat-<-to-suc-≤-eq c k (nat-eq-to-≡ {c} {k} eq))
            where
              @0 nat-<-to-suc-≤-eq : ∀ c' k' → c' ≡ k' → (k' < c' + 1) ≡ True
              nat-<-to-suc-≤-eq c' .c' refl =
                nat-suc-≤-to-< {c'} {c' + 1}
                  (transport (λ z → (suc c' <= z) ≡ True) (sym (trans (nat-+-suc c' 0) (cong suc (nat-+-zero c'))))
                             (nat-≤-refl (suc c')))
              @0 go-out : ∀ c' k' zs → (k' < c') ≡ True → (getListNat c' k' zs <= 0) ≡ True
              go-out _  _  []       _   = refl
              go-out c' k' (_ ∷ zs) hlt with bool-dec (c' == k')
              ... | Right eq' = ⊥-elim (nat-<-irrefl {k'} (transport (λ z → (k' < z) ≡ True) (nat-eq-to-≡ {c'} {k'} eq') hlt))
              ... | Left  ne' rewrite ne' =
                    go-out (c' + 1) k' zs
                      (nat-<-≤-trans {k'} {c'} {c' + 1} hlt
                        (transport (λ z → (c' <= z) ≡ True) (sym (trans (nat-+-suc c' 0) (cong suc (nat-+-zero c'))))
                                   (nat-<-to-≤ {c'} {suc c'} (nat-suc-≤-to-< {c'} {suc c'} (nat-≤-refl (suc c'))))))
getListNat-setListNat-preserves-le cur i v (x ∷ xs) (y ∷ ys) hle hv j with bool-dec (cur == i)
... | Right eqI rewrite eqI with bool-dec (cur == j)
...   | Right eqJ rewrite eqJ = hv
...   | Left  neJ rewrite neJ =
        transport (λ b → ((if b then x else getListNat (cur + 1) j xs)
                          <= (if b then y else getListNat (cur + 1) j ys)) ≡ True) neJ (hle j)
getListNat-setListNat-preserves-le cur i v (x ∷ xs) (y ∷ ys) hle hv j | Left neI rewrite neI with bool-dec (cur == j)
...   | Right eqJ rewrite eqJ =
        transport (λ b → ((if b then x else getListNat (cur + 1) j xs)
                          <= (if b then y else getListNat (cur + 1) j ys)) ≡ True) eqJ (hle j)
...   | Left  neJ rewrite neJ =
        getListNat-setListNat-preserves-le (cur + 1) i v xs ys
          (λ k → go-tail cur k x y xs ys (hle k))
          hv j
        where
          @0 go-tail : ∀ c k x' y' xs' ys' →
                       ((if c == k then x' else getListNat (c + 1) k xs')
                        <= (if c == k then y' else getListNat (c + 1) k ys')) ≡ True →
                       (getListNat (c + 1) k xs' <= getListNat (c + 1) k ys') ≡ True
          go-tail c k x' y' xs' ys' hk with bool-dec (c == k)
          ... | Left  ne rewrite ne = hk
          ... | Right eq =
                transport (λ z → (z <= getListNat (c + 1) k ys') ≡ True)
                  (sym (go-zero (c + 1) k xs' (lt-suc c k (nat-eq-to-≡ {c} {k} eq)))) (nat-zero-≤ (getListNat (c + 1) k ys'))
            where
              @0 lt-suc : ∀ c' k' → c' ≡ k' → (k' < c' + 1) ≡ True
              lt-suc c' .c' refl =
                nat-suc-≤-to-< {c'} {c' + 1}
                  (transport (λ z → (suc c' <= z) ≡ True) (sym (trans (nat-+-suc c' 0) (cong suc (nat-+-zero c'))))
                             (nat-≤-refl (suc c')))
              @0 go-zero : ∀ c' k' zs → (k' < c') ≡ True → getListNat c' k' zs ≡ 0
              go-zero _  _  []       _   = refl
              go-zero c' k' (_ ∷ zs) hlt with bool-dec (c' == k')
              ... | Right eq' = ⊥-elim (nat-<-irrefl {k'} (transport (λ z → (k' < z) ≡ True) (nat-eq-to-≡ {c'} {k'} eq') hlt))
              ... | Left  ne' rewrite ne' =
                    go-zero (c' + 1) k' zs
                      (nat-<-≤-trans {k'} {c'} {c' + 1} hlt
                        (transport (λ z → (c' <= z) ≡ True) (sym (trans (nat-+-suc c' 0) (cong suc (nat-+-zero c'))))
                                   (nat-<-to-≤ {c'} {suc c'} (nat-suc-≤-to-< {c'} {suc c'} (nat-≤-refl (suc c'))))))

@0 setListNat-sum-lt :
  ∀ cur i v xs →
  (cur <= i) ≡ True →
  (i < cur + listLen xs) ≡ True →
  (getListNat cur i xs < v) ≡ True →
  (sumList xs < sumList (setListNat cur i v xs)) ≡ True
setListNat-sum-lt cur i v [] hle hlt _ =
  ⊥-elim (nat-<-irrefl {cur} (nat-≤-<-trans {cur} {i} {cur} hle (transport (λ z → (i < z) ≡ True) (nat-+-zero cur) hlt)))
setListNat-sum-lt cur i v (x ∷ xs) hle hlt hlv with bool-dec (cur == i)
... | Right eq rewrite eq = nat-<-plus-L {x} {v} (sumList xs) hlv
... | Left  ne rewrite ne =
      nat-<-plus-R x {sumList xs} {sumList (setListNat (cur + 1) i v xs)}
        (setListNat-sum-lt (cur + 1) i v xs
          (transport (λ z → (z <= i) ≡ True) (sym (trans (nat-+-suc cur 0) (cong suc (nat-+-zero cur))))
                     (nat-<-to-suc-≤ {cur} {i} (or-false-R hle)))
          (transport (λ z → (i < z) ≡ True)
                     (trans (nat-+-suc cur (listLen xs))
                            (sym (trans (cong (_+ listLen xs) (trans (nat-+-suc cur 0) (cong suc (nat-+-zero cur)))) refl)))
                     hlt)
          hlv)
  where
    @0 or-false-R : ∀ {b : Bool} → (b || False) ≡ True → b ≡ True
    or-false-R {True}  _ = refl
    or-false-R {False} ()

@0 setNodeRank-sum-lt :
  ∀ pr n v →
  InBoundsNode pr n →
  (getNodeRank pr n < v) ≡ True →
  (sumRanks pr < sumRanks (setNodeRank n v pr)) ≡ True
setNodeRank-sum-lt (MkPosRanks dr rr fr) (PNData i) v hb hlt =
  nat-<-plus-L {sumList dr} {sumList (setListNat 0 i v dr)} (sumList rr + sumList fr)
    (setListNat-sum-lt 0 i v dr (nat-zero-≤ i) hb hlt)
setNodeRank-sum-lt (MkPosRanks dr rr fr) (PNRec  i) v hb hlt =
  nat-<-plus-R (sumList dr) {sumList rr + sumList fr} {sumList (setListNat 0 i v rr) + sumList fr}
    (nat-<-plus-L {sumList rr} {sumList (setListNat 0 i v rr)} (sumList fr)
      (setListNat-sum-lt 0 i v rr (nat-zero-≤ i) hb hlt))
setNodeRank-sum-lt (MkPosRanks dr rr fr) (PNDef  i) v hb hlt =
  nat-<-plus-R (sumList dr) {sumList rr + sumList fr} {sumList rr + sumList (setListNat 0 i v fr)}
    (nat-<-plus-R (sumList rr) {sumList fr} {sumList (setListNat 0 i v fr)}
      (setListNat-sum-lt 0 i v fr (nat-zero-≤ i) hb hlt))

@0 sumList-le :
  ∀ cur xs ys →
  listLen xs ≡ listLen ys →
  (∀ j → (getListNat cur j xs <= getListNat cur j ys) ≡ True) →
  (sumList xs <= sumList ys) ≡ True
sumList-le _ [] [] _ _ = refl
sumList-le _ [] (_ ∷ _) () _
sumList-le _ (_ ∷ _) [] () _
sumList-le cur (x ∷ xs) (y ∷ ys) hlen hle =
  nat-≤-plus-mono {x} {y} {sumList xs} {sumList ys} hxy (sumList-le (cur + 1) xs ys (cong predNat hlen) htl)
  where
    predNat : Nat → Nat
    predNat zero    = zero
    predNat (suc n) = n

    @0 hxy : (x <= y) ≡ True
    hxy = transport (λ b → ((if b then x else getListNat (cur + 1) cur xs)
                            <= (if b then y else getListNat (cur + 1) cur ys)) ≡ True)
                    (nat-eq-refl cur) (hle cur)

    @0 lt-suc : ∀ c' k' → c' ≡ k' → (k' < c' + 1) ≡ True
    lt-suc c' .c' refl =
      nat-suc-≤-to-< {c'} {c' + 1}
        (transport (λ z → (suc c' <= z) ≡ True) (sym (trans (nat-+-suc c' 0) (cong suc (nat-+-zero c'))))
                   (nat-≤-refl (suc c')))

    @0 go-zero : ∀ c' k' zs → (k' < c') ≡ True → getListNat c' k' zs ≡ 0
    go-zero _  _  []       _   = refl
    go-zero c' k' (_ ∷ zs) hlt with bool-dec (c' == k')
    ... | Right eq' = ⊥-elim (nat-<-irrefl {k'} (transport (λ z → (k' < z) ≡ True) (nat-eq-to-≡ {c'} {k'} eq') hlt))
    ... | Left  ne' rewrite ne' =
          go-zero (c' + 1) k' zs
            (nat-<-≤-trans {k'} {c'} {c' + 1} hlt
              (transport (λ z → (c' <= z) ≡ True) (sym (trans (nat-+-suc c' 0) (cong suc (nat-+-zero c'))))
                         (nat-<-to-≤ {c'} {suc c'} (nat-suc-≤-to-< {c'} {suc c'} (nat-≤-refl (suc c'))))))

    @0 htl : ∀ j → (getListNat (cur + 1) j xs <= getListNat (cur + 1) j ys) ≡ True
    htl j with bool-dec (cur == j)
    ... | Left  ne =
          transport (λ b → ((if b then x else getListNat (cur + 1) j xs)
                            <= (if b then y else getListNat (cur + 1) j ys)) ≡ True)
                    ne (hle j)
    ... | Right eq =
          transport (λ z → (z <= getListNat (cur + 1) j ys) ≡ True)
            (sym (go-zero (cur + 1) j xs (lt-suc cur j (nat-eq-to-≡ {cur} {j} eq)))) (nat-zero-≤ (getListNat (cur + 1) j ys))

------------------------------------------------------------------------
-- 3. Edge validity, rank ordering, and basic properties

edgeNeeded : PosRanks → PosEdge → Nat
edgeNeeded pr (MkPosEdge _ dst isStrict) =
  if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst

@0 ValidEdge : PosRanks → PosEdge → Set
ValidEdge pr e = (edgeNeeded pr e <= getNodeRank pr (peFrom e)) ≡ True

@0 ValidRanks : List PosEdge → PosRanks → Set
ValidRanks edges pr = AllList (ValidEdge pr) edges

@0 RanksLe : PosRanks → PosRanks → Set
RanksLe pr1 pr2 = ∀ (n : PosNode) → (getNodeRank pr1 n <= getNodeRank pr2 n) ≡ True

@0 ranksLe-refl : ∀ pr → RanksLe pr pr
ranksLe-refl pr n = nat-≤-refl (getNodeRank pr n)

@0 ranksLe-trans : ∀ {pr1 pr2 pr3} → RanksLe pr1 pr2 → RanksLe pr2 pr3 → RanksLe pr1 pr3
ranksLe-trans {pr1} {pr2} {pr3} h12 h23 n =
  nat-≤-trans {getNodeRank pr1 n} {getNodeRank pr2 n} {getNodeRank pr3 n} (h12 n) (h23 n)

@0 ranksLe-sum : ∀ {pr1 pr2} → SameLengths pr1 pr2 → RanksLe pr1 pr2 → (sumRanks pr1 <= sumRanks pr2) ≡ True
ranksLe-sum {MkPosRanks d1 r1 f1} {MkPosRanks d2 r2 f2} (ed , er , ef) hle =
  nat-≤-plus-mono {sumList d1} {sumList d2} {sumList r1 + sumList f1} {sumList r2 + sumList f2}
    (sumList-le 0 d1 d2 ed (λ i → hle (PNData i)))
    (nat-≤-plus-mono {sumList r1} {sumList r2} {sumList f1} {sumList f2}
      (sumList-le 0 r1 r2 er (λ i → hle (PNRec i)))
      (sumList-le 0 f1 f2 ef (λ i → hle (PNDef i))))

@0 edgeNeeded-mono : ∀ {pr1 pr2} → RanksLe pr1 pr2 → ∀ e → (edgeNeeded pr1 e <= edgeNeeded pr2 e) ≡ True
edgeNeeded-mono hle (MkPosEdge _ dst False) = hle dst
edgeNeeded-mono {pr1} {pr2} hle (MkPosEdge _ dst True) =
  nat-≤-plus-mono {getNodeRank pr1 dst} {getNodeRank pr2 dst} {1} {1} (hle dst) refl

@0 setNodeRank-mono :
  ∀ pr n v →
  (getNodeRank pr n <= v) ≡ True →
  RanksLe pr (setNodeRank n v pr)
setNodeRank-mono (MkPosRanks dr rr fr) (PNData i) v hle (PNData j) = getListNat-setListNat-mono 0 i v dr hle j
setNodeRank-mono (MkPosRanks dr rr fr) (PNData i) v _   (PNRec  j) = nat-≤-refl (getListNat 0 j rr)
setNodeRank-mono (MkPosRanks dr rr fr) (PNData i) v _   (PNDef  j) = nat-≤-refl (getListNat 0 j fr)
setNodeRank-mono (MkPosRanks dr rr fr) (PNRec  i) v _   (PNData j) = nat-≤-refl (getListNat 0 j dr)
setNodeRank-mono (MkPosRanks dr rr fr) (PNRec  i) v hle (PNRec  j) = getListNat-setListNat-mono 0 i v rr hle j
setNodeRank-mono (MkPosRanks dr rr fr) (PNRec  i) v _   (PNDef  j) = nat-≤-refl (getListNat 0 j fr)
setNodeRank-mono (MkPosRanks dr rr fr) (PNDef  i) v _   (PNData j) = nat-≤-refl (getListNat 0 j dr)
setNodeRank-mono (MkPosRanks dr rr fr) (PNDef  i) v _   (PNRec  j) = nat-≤-refl (getListNat 0 j rr)
setNodeRank-mono (MkPosRanks dr rr fr) (PNDef  i) v hle (PNDef  j) = getListNat-setListNat-mono 0 i v fr hle j

@0 setNodeRank-preserves-le :
  ∀ pr bound n v →
  RanksLe pr bound →
  (v <= getNodeRank bound n) ≡ True →
  RanksLe (setNodeRank n v pr) bound
setNodeRank-preserves-le (MkPosRanks dr rr fr) (MkPosRanks db rb fb) (PNData i) v hle hv (PNData j) =
  getListNat-setListNat-preserves-le 0 i v dr db (λ k → hle (PNData k)) hv j
setNodeRank-preserves-le (MkPosRanks _ _ _) (MkPosRanks _ _ _) (PNData _) _ hle _ (PNRec  j) = hle (PNRec  j)
setNodeRank-preserves-le (MkPosRanks _ _ _) (MkPosRanks _ _ _) (PNData _) _ hle _ (PNDef  j) = hle (PNDef  j)
setNodeRank-preserves-le (MkPosRanks _ _ _) (MkPosRanks _ _ _) (PNRec  _) _ hle _ (PNData j) = hle (PNData j)
setNodeRank-preserves-le (MkPosRanks dr rr fr) (MkPosRanks db rb fb) (PNRec  i) v hle hv (PNRec  j) =
  getListNat-setListNat-preserves-le 0 i v rr rb (λ k → hle (PNRec k)) hv j
setNodeRank-preserves-le (MkPosRanks _ _ _) (MkPosRanks _ _ _) (PNRec  _) _ hle _ (PNDef  j) = hle (PNDef  j)
setNodeRank-preserves-le (MkPosRanks _ _ _) (MkPosRanks _ _ _) (PNDef  _) _ hle _ (PNData j) = hle (PNData j)
setNodeRank-preserves-le (MkPosRanks _ _ _) (MkPosRanks _ _ _) (PNDef  _) _ hle _ (PNRec  j) = hle (PNRec  j)
setNodeRank-preserves-le (MkPosRanks dr rr fr) (MkPosRanks db rb fb) (PNDef  i) v hle hv (PNDef  j) =
  getListNat-setListNat-preserves-le 0 i v fr fb (λ k → hle (PNDef k)) hv j

------------------------------------------------------------------------
-- 4. Theorems 1–5: Properties of `relaxOnce`

-- Length preservation
@0 relaxOnce-sameLen : ∀ edges pr → SameLengths (snd (relaxOnce edges pr)) pr
relaxOnce-sameLen [] (MkPosRanks _ _ _) = refl , (refl , refl)
relaxOnce-sameLen (MkPosEdge src dst isStrict ∷ es) pr
  with bool-dec (getNodeRank pr src < (if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst))
... | Left  hF rewrite hF = relaxOnce-sameLen es pr
... | Right hT rewrite hT =
      let needed = if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst
          pr1    = setNodeRank src needed pr
      in sameLen-trans (relaxOnce-sameLen es pr1) (setNodeRank-sameLen src needed pr)

-- Theorem 1: Monotonicity of `relaxOnce`
@0 relaxOnce-mono : ∀ edges pr → RanksLe pr (snd (relaxOnce edges pr))
relaxOnce-mono [] pr = ranksLe-refl pr
relaxOnce-mono (MkPosEdge src dst isStrict ∷ es) pr
  with bool-dec (getNodeRank pr src < (if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst))
... | Left  hF rewrite hF = relaxOnce-mono es pr
... | Right hT rewrite hT =
      let needed = if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst
          pr1    = setNodeRank src needed pr
      in ranksLe-trans (setNodeRank-mono pr src needed (nat-<-to-≤ {getNodeRank pr src} {needed} hT)) (relaxOnce-mono es pr1)

-- Theorem 2a: Fixed-point identity when `relaxOnce` reports no change
@0 relaxOnce-false-id : ∀ edges pr → fst (relaxOnce edges pr) ≡ False → snd (relaxOnce edges pr) ≡ pr
relaxOnce-false-id [] _ _ = refl
relaxOnce-false-id (MkPosEdge src dst isStrict ∷ es) pr hF
  with bool-dec (getNodeRank pr src < (if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst))
... | Right hT rewrite hT = ⊥-elim (true≢false hF)
  where
    @0 true≢false : True ≡ False → ⊥
    true≢false ()
... | Left  hN rewrite hN = relaxOnce-false-id es pr hF

-- Theorem 2b: Fixed-point validity when `relaxOnce` reports no change
@0 relaxOnce-false-valid : ∀ edges pr → fst (relaxOnce edges pr) ≡ False → ValidRanks edges pr
relaxOnce-false-valid [] _ _ = allNil
relaxOnce-false-valid (MkPosEdge src dst isStrict ∷ es) pr hF
  with bool-dec (getNodeRank pr src < (if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst))
... | Right hT rewrite hT = ⊥-elim (true≢false hF)
  where
    @0 true≢false : True ≡ False → ⊥
    true≢false ()
... | Left  hN rewrite hN = allCons (nat-not-<-to-≤ {getNodeRank pr src} {if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst} hN) (relaxOnce-false-valid es pr hF)

-- Theorem 4: Strict sum-of-ranks progress when `relaxOnce` reports a change
@0 relaxOnce-true-sum-lt :
  ∀ edges pr →
  AllSrcInBounds pr edges →
  fst (relaxOnce edges pr) ≡ True →
  (sumRanks pr < sumRanks (snd (relaxOnce edges pr))) ≡ True
relaxOnce-true-sum-lt [] _ _ ()
relaxOnce-true-sum-lt (MkPosEdge src dst isStrict ∷ es) pr (allCons hb hbs) hT
  with bool-dec (getNodeRank pr src < (if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst))
... | Left  hN rewrite hN = relaxOnce-true-sum-lt es pr hbs hT
... | Right hC rewrite hC =
      let needed = if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst
          pr1    = setNodeRank src needed pr
          h1     = setNodeRank-sum-lt pr src needed hb hC
          h2     = ranksLe-sum (sameLen-sym (relaxOnce-sameLen es pr1)) (relaxOnce-mono es pr1)
      in nat-<-≤-trans {sumRanks pr} {sumRanks pr1} {sumRanks (snd (relaxOnce es pr1))} h1 h2

-- Theorem 5: Preservation of ANY valid upper bound
@0 relaxOnce-preserves-bound :
  ∀ edges pr bound →
  ValidRanks edges bound →
  RanksLe pr bound →
  RanksLe (snd (relaxOnce edges pr)) bound
relaxOnce-preserves-bound [] _ _ _ hle = hle
relaxOnce-preserves-bound (MkPosEdge src dst isStrict ∷ es) pr bound (allCons hv hvs) hle
  with bool-dec (getNodeRank pr src < (if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst))
... | Left  hN rewrite hN = relaxOnce-preserves-bound es pr bound hvs hle
... | Right hC rewrite hC =
      let needed = if isStrict then getNodeRank pr dst + 1 else getNodeRank pr dst
          pr1    = setNodeRank src needed pr
          hNeededLe : (needed <= getNodeRank bound src) ≡ True
          hNeededLe = nat-≤-trans {needed} {edgeNeeded bound (MkPosEdge src dst isStrict)} {getNodeRank bound src}
                        (edgeNeeded-mono hle (MkPosEdge src dst isStrict)) hv
      in relaxOnce-preserves-bound es pr1 bound hvs
           (setNodeRank-preserves-le pr bound src needed hle hNeededLe)

------------------------------------------------------------------------
-- 5. Theorems 3, 6, 7: Soundness, convergence, and minimality of `relaxPosRanks`

private
  @0 relaxPosRanks-nil-true :
    ∀ edges pr pr1 → relaxOnce edges pr ≡ (True , pr1) →
    relaxPosRanks [] edges pr ≡ Left "mutual non-strictly-positive datatype/record cycle detected"
  relaxPosRanks-nil-true edges pr pr1 eq rewrite eq = refl

  @0 relaxPosRanks-nil-false :
    ∀ edges pr pr1 → relaxOnce edges pr ≡ (False , pr1) →
    relaxPosRanks [] edges pr ≡ Right pr1
  relaxPosRanks-nil-false edges pr pr1 eq rewrite eq = refl

  @0 relaxPosRanks-cons-false :
    ∀ x rest edges pr pr1 → relaxOnce edges pr ≡ (False , pr1) →
    relaxPosRanks (x ∷ rest) edges pr ≡ Right pr1
  relaxPosRanks-cons-false x rest edges pr pr1 eq rewrite eq = refl

  @0 relaxPosRanks-cons-true :
    ∀ x rest edges pr pr1 → relaxOnce edges pr ≡ (True , pr1) →
    relaxPosRanks (x ∷ rest) edges pr ≡ relaxPosRanks rest edges pr1
  relaxPosRanks-cons-true x rest edges pr pr1 eq rewrite eq = refl

  @0 left≢right : ∀ {A B : Set} {x : A} {y : B} → Left x ≡ Right y → ⊥
  left≢right ()

  @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
  right-inj refl = refl

-- Theorem 3: Soundness of `relaxPosRanks`
@0 relaxPosRanks-sound :
  ∀ fuel edges pr pr' →
  relaxPosRanks fuel edges pr ≡ Right pr' →
  ValidRanks edges pr' × RanksLe pr pr'
relaxPosRanks-sound [] edges pr pr' eq = go (relaxOnce edges pr) refl
  where
    @0 go : (res : Bool × PosRanks) → relaxOnce edges pr ≡ res →
            ValidRanks edges pr' × RanksLe pr pr'
    go (True  , pr1) eqR = ⊥-elim (left≢right (trans (sym (relaxPosRanks-nil-true edges pr pr1 eqR)) eq))
    go (False , pr1) eqR =
      let eq1 = right-inj (trans (sym (relaxPosRanks-nil-false edges pr pr1 eqR)) eq)
          eq2 = relaxOnce-false-id edges pr (cong fst eqR)
          eq3 = trans (sym eq1) (trans (sym (cong snd eqR)) eq2)
      in transport (λ y → ValidRanks edges y × RanksLe pr y) (sym eq3)
           (relaxOnce-false-valid edges pr (cong fst eqR) , ranksLe-refl pr)
relaxPosRanks-sound (x ∷ rest) edges pr pr' eq = go (relaxOnce edges pr) refl
  where
    @0 go : (res : Bool × PosRanks) → relaxOnce edges pr ≡ res →
            ValidRanks edges pr' × RanksLe pr pr'
    go (False , pr1) eqR =
      let eq1 = right-inj (trans (sym (relaxPosRanks-cons-false x rest edges pr pr1 eqR)) eq)
          eq2 = relaxOnce-false-id edges pr (cong fst eqR)
          eq3 = trans (sym eq1) (trans (sym (cong snd eqR)) eq2)
      in transport (λ y → ValidRanks edges y × RanksLe pr y) (sym eq3)
           (relaxOnce-false-valid edges pr (cong fst eqR) , ranksLe-refl pr)
    go (True , pr1) eqR =
      let (hv , hle) = relaxPosRanks-sound rest edges pr1 pr'
                         (trans (sym (relaxPosRanks-cons-true x rest edges pr pr1 eqR)) eq)
          hmono      = transport (λ y → RanksLe pr y) (cong snd eqR) (relaxOnce-mono edges pr)
      in hv , ranksLe-trans hmono hle

-- Theorem 7: Minimality of `relaxPosRanks` against ANY valid upper bound!
@0 relaxPosRanks-minimal :
  ∀ fuel edges pr pr' bound →
  relaxPosRanks fuel edges pr ≡ Right pr' →
  ValidRanks edges bound →
  RanksLe pr bound →
  RanksLe pr' bound
relaxPosRanks-minimal [] edges pr pr' bound eq hv hle = go (relaxOnce edges pr) refl
  where
    @0 go : (res : Bool × PosRanks) → relaxOnce edges pr ≡ res → RanksLe pr' bound
    go (True  , pr1) eqR = ⊥-elim (left≢right (trans (sym (relaxPosRanks-nil-true edges pr pr1 eqR)) eq))
    go (False , pr1) eqR =
      let eq1 = right-inj (trans (sym (relaxPosRanks-nil-false edges pr pr1 eqR)) eq)
          eq2 = relaxOnce-false-id edges pr (cong fst eqR)
          eq3 = trans (sym eq1) (trans (sym (cong snd eqR)) eq2)
      in transport (λ y → RanksLe y bound) (sym eq3) hle
relaxPosRanks-minimal (x ∷ rest) edges pr pr' bound eq hv hle = go (relaxOnce edges pr) refl
  where
    @0 go : (res : Bool × PosRanks) → relaxOnce edges pr ≡ res → RanksLe pr' bound
    go (False , pr1) eqR =
      let eq1 = right-inj (trans (sym (relaxPosRanks-cons-false x rest edges pr pr1 eqR)) eq)
          eq2 = relaxOnce-false-id edges pr (cong fst eqR)
          eq3 = trans (sym eq1) (trans (sym (cong snd eqR)) eq2)
      in transport (λ y → RanksLe y bound) (sym eq3) hle
    go (True , pr1) eqR =
      let hle1 = transport (λ y → RanksLe y bound) (cong snd eqR)
                   (relaxOnce-preserves-bound edges pr bound hv hle)
      in relaxPosRanks-minimal rest edges pr1 pr' bound
           (trans (sym (relaxPosRanks-cons-true x rest edges pr pr1 eqR)) eq) hv hle1

-- Theorem 6: Finite convergence of `relaxPosRanks` with explicit sum bound!
@0 relaxPosRanks-converges-sum :
  ∀ fuel edges pr bound →
  AllSrcInBounds pr edges →
  ValidRanks edges bound →
  SameLengths pr bound →
  RanksLe pr bound →
  (sumRanks bound <= (sumRanks pr + listLen fuel)) ≡ True →
  Σ[ pr' ∈ PosRanks ]
    (relaxPosRanks fuel edges pr ≡ Right pr'
     × (ValidRanks edges pr'
        × RanksLe pr' bound))
relaxPosRanks-converges-sum [] edges pr bound hIn hVal hSL hLe hSum =
  go (relaxOnce edges pr) refl
  where
    @0 go : (res : Bool × PosRanks) → relaxOnce edges pr ≡ res →
            Σ[ pr' ∈ PosRanks ]
              (relaxPosRanks [] edges pr ≡ Right pr'
               × (ValidRanks edges pr'
                  × RanksLe pr' bound))
    go (False , pr1) eqR =
      let eqId  = relaxOnce-false-id edges pr (cong fst eqR)
          eqPr  = trans (sym (cong snd eqR)) eqId
          hVal' = transport (λ y → ValidRanks edges y) (sym eqPr) (relaxOnce-false-valid edges pr (cong fst eqR))
          hLe'  = transport (λ y → RanksLe y bound) (sym eqPr) hLe
      in pr1 , (relaxPosRanks-nil-false edges pr pr1 eqR , (hVal' , hLe'))
    go (True , pr1) eqR =
      let hLt   : (sumRanks pr < sumRanks pr1) ≡ True
          hLt   = transport (λ y → (sumRanks pr < sumRanks y) ≡ True) (cong snd eqR)
                    (relaxOnce-true-sum-lt edges pr hIn (cong fst eqR))
          hSL1  : SameLengths pr1 bound
          hSL1  = sameLen-trans (transport (λ y → SameLengths y pr) (cong snd eqR) (relaxOnce-sameLen edges pr)) hSL
          hLe1  : RanksLe pr1 bound
          hLe1  = transport (λ y → RanksLe y bound) (cong snd eqR)
                    (relaxOnce-preserves-bound edges pr bound hVal hLe)
          hSum1 : (sumRanks pr1 <= sumRanks bound) ≡ True
          hSum1 = ranksLe-sum hSL1 hLe1
          hSum0 : (sumRanks bound <= sumRanks pr) ≡ True
          hSum0 = transport (λ z → (sumRanks bound <= z) ≡ True) (nat-+-zero (sumRanks pr)) hSum
      in ⊥-elim (nat-<-irrefl {sumRanks pr}
                   (nat-<-≤-trans {sumRanks pr} {sumRanks pr1} {sumRanks pr} hLt
                     (nat-≤-trans {sumRanks pr1} {sumRanks bound} {sumRanks pr} hSum1 hSum0)))
relaxPosRanks-converges-sum (x ∷ rest) edges pr bound hIn hVal hSL hLe hSum =
  go (relaxOnce edges pr) refl
  where
    @0 go : (res : Bool × PosRanks) → relaxOnce edges pr ≡ res →
            Σ[ pr' ∈ PosRanks ]
              (relaxPosRanks (x ∷ rest) edges pr ≡ Right pr'
               × (ValidRanks edges pr'
                  × RanksLe pr' bound))
    go (False , pr1) eqR =
      let eqId  = relaxOnce-false-id edges pr (cong fst eqR)
          eqPr  = trans (sym (cong snd eqR)) eqId
          hVal' = transport (λ y → ValidRanks edges y) (sym eqPr) (relaxOnce-false-valid edges pr (cong fst eqR))
          hLe'  = transport (λ y → RanksLe y bound) (sym eqPr) hLe
      in pr1 , (relaxPosRanks-cons-false x rest edges pr pr1 eqR , (hVal' , hLe'))
    go (True , pr1) eqR =
      let hSL10 : SameLengths pr1 pr
          hSL10 = transport (λ y → SameLengths y pr) (cong snd eqR) (relaxOnce-sameLen edges pr)
          hIn1  : AllSrcInBounds pr1 edges
          hIn1  = allSrc-sameLen (sameLen-sym hSL10) hIn
          hSL1  : SameLengths pr1 bound
          hSL1  = sameLen-trans hSL10 hSL
          hLe1  : RanksLe pr1 bound
          hLe1  = transport (λ y → RanksLe y bound) (cong snd eqR)
                    (relaxOnce-preserves-bound edges pr bound hVal hLe)
          hLt   : (sumRanks pr < sumRanks pr1) ≡ True
          hLt   = transport (λ y → (sumRanks pr < sumRanks y) ≡ True) (cong snd eqR)
                    (relaxOnce-true-sum-lt edges pr hIn (cong fst eqR))
          hSuc  : (suc (sumRanks pr) <= sumRanks pr1) ≡ True
          hSuc  = nat-<-to-suc-≤ {sumRanks pr} {sumRanks pr1} hLt
          hSum1 : (sumRanks bound <= (sumRanks pr1 + listLen rest)) ≡ True
          hSum1 = nat-≤-trans {sumRanks bound} {suc (sumRanks pr) + listLen rest} {sumRanks pr1 + listLen rest}
                    (transport (λ z → (sumRanks bound <= z) ≡ True) (nat-+-suc (sumRanks pr) (listLen rest)) hSum)
                    (nat-≤-plus-mono {suc (sumRanks pr)} {sumRanks pr1} {listLen rest} {listLen rest} hSuc (nat-≤-refl (listLen rest)))
          (pr' , eq' , hVal' , hLe') = relaxPosRanks-converges-sum rest edges pr1 bound hIn1 hVal hSL1 hLe1 hSum1
      in pr' , (trans (relaxPosRanks-cons-true x rest edges pr pr1 eqR) eq' , (hVal' , hLe'))

------------------------------------------------------------------------
-- 6. Theorem 8: Strict-cycle unsolvability and permanent rejection!

data InList {A : Set} (x : A) : List A → Set where
  elemHere  : ∀ {xs} → InList x (x ∷ xs)
  elemThere : ∀ {y xs} → InList x xs → InList x (y ∷ xs)

@0 allList-lookup : ∀ {A : Set} {P : A → Set} {x : A} {xs : List A} → AllList P xs → InList x xs → P x
allList-lookup (allCons h _)  elemHere      = h
allList-lookup (allCons _ hs) (elemThere m) = allList-lookup hs m

-- Directed path in `edges` from `u` to `v` with total strict-edge weight `w`.
data PosPath (edges : List PosEdge) : PosNode → PosNode → Nat → Set where
  ppNil  : ∀ {u} → PosPath edges u u 0
  ppStep : ∀ {u v z b w} →
           InList (MkPosEdge u v b) edges →
           PosPath edges v z w →
           PosPath edges u z (if b then suc w else w)

@0 validRanks-path :
  ∀ {edges pr u v w} →
  ValidRanks edges pr →
  PosPath edges u v w →
  ((getNodeRank pr v + w) <= getNodeRank pr u) ≡ True
validRanks-path {pr = pr} {u = u} _ ppNil =
  transport (λ k → (k <= getNodeRank pr u) ≡ True) (sym (nat-+-zero (getNodeRank pr u)))
            (nat-≤-refl (getNodeRank pr u))
validRanks-path {pr = pr} hv (ppStep {u = u} {v = v} {z = z} {b = False} {w = w} mem path) =
  nat-≤-trans {getNodeRank pr z + w} {getNodeRank pr v} {getNodeRank pr u}
    (validRanks-path hv path) (allList-lookup hv mem)
validRanks-path {pr = pr} hv (ppStep {u = u} {v = v} {z = z} {b = True} {w = w} mem path) =
  let ih : ((getNodeRank pr z + w) <= getNodeRank pr v) ≡ True
      ih = validRanks-path hv path
      he : ((getNodeRank pr v + 1) <= getNodeRank pr u) ≡ True
      he = allList-lookup hv mem
      h1 : (((getNodeRank pr z + w) + 1) <= (getNodeRank pr v + 1)) ≡ True
      h1 = nat-≤-plus-mono {getNodeRank pr z + w} {getNodeRank pr v} {1} {1} ih refl
      eq : (getNodeRank pr z + suc w) ≡ ((getNodeRank pr z + w) + 1)
      eq = trans (nat-+-suc (getNodeRank pr z) w)
                 (sym (trans (nat-+-suc (getNodeRank pr z + w) 0) (cong suc (nat-+-zero (getNodeRank pr z + w)))))
  in transport (λ k → (k <= getNodeRank pr u) ≡ True) (sym eq)
       (nat-≤-trans {(getNodeRank pr z + w) + 1} {getNodeRank pr v + 1} {getNodeRank pr u} h1 he)

-- No valid rank assignment can exist if there is a cycle with ≥ 1 strict edge!
@0 strict-cycle-no-valid-ranks :
  ∀ {edges pr u w} →
  PosPath edges u u (suc w) →
  ValidRanks edges pr →
  ⊥
strict-cycle-no-valid-ranks {pr = pr} {u = u} {w = w} cyc hv =
  nat-≤-plus-L-impossible (getNodeRank pr u) w (validRanks-path hv cyc)

-- Therefore `relaxPosRanks` ALWAYS rejects any graph containing a strict cycle!
@0 relaxPosRanks-rejects-strict-cycle :
  ∀ {edges u w} →
  PosPath edges u u (suc w) →
  ∀ fuel pr →
  Σ[ err ∈ String ] (relaxPosRanks fuel edges pr ≡ Left err)
relaxPosRanks-rejects-strict-cycle {edges = edges} cyc fuel pr with relaxPosRanks fuel edges pr in eq
... | Left  err = err , refl
... | Right pr' = ⊥-elim (strict-cycle-no-valid-ranks cyc (fst (relaxPosRanks-sound fuel edges pr pr' eq)))
