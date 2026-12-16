{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.CoreMetatheory using
  (InList; InHere; InThere; eqMat-sound; closedGraph-comp-in; allBool-sound; natEq-refl)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using
  (_≤ℕ_; z≤n; s≤s; ≤ℕ-trans; ≤ℕ-refl; ≤ℕ-step; ≤ℕ-add-l)
open import Agda.Core.Metatheory.MatrixProduct
import Agda.Core.Metatheory.Disjunctive as H

module Agda.Core.Metatheory.MatrixPowers
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  module B = H {Nat}

  @0 plus-suc : ∀ (a b : Nat) → a + suc b ≡ suc (a + b)
  plus-suc zero b = refl
  plus-suc (suc a) b = cong suc (plus-suc a b)

  @0 difference : ∀ i j → i ≤ℕ j → Σ[ k ∈ Nat ] (k + i ≡ j)
  difference zero j _ = j , plus-zero j
    where
      plus-zero : ∀ (k : Nat) → k + 0 ≡ k
      plus-zero zero = refl
      plus-zero (suc k) = cong suc (plus-zero k)
  difference (suc i) (suc j) (s≤s p) with difference i j p
  ... | k , refl = k , plus-suc k i

-- The finite list is a cover. It need not be duplicate-free.
module Finite (f : Nat → CallMat) where
  @0 Different : Nat → Nat → Set
  Different i j = eqMat (f i) (f j) ≡ False

  @0 Listed : List CallEdge → Nat → Set
  Listed g i = Σ[ e ∈ CallEdge ] InList e g × (callMat e ≡ f i)

  @0 finite : ∀ g → B.Bar Different (Listed g)
  finite [] = B.node λ where _ (_ , () , _)
  finite (e ∷ g) = B.restrict partition (B.merge one-value (finite g))
    where
      @0 partition : ∀ i → Listed (e ∷ g) i → Either (callMat e ≡ f i) (Listed g i)
      partition i (_ , InHere , p) = Left p
      partition i (a , InThere h , p) = Right (a , h , p)

      @0 clash : ∀ i j → callMat e ≡ f i → callMat e ≡ f j → Different i j → ⊥
      clash i j p q h rewrite sym p | sym q | eqMat-refl (callMat e) = case h of λ ()

      @0 one-value : B.Bar Different (λ i → callMat e ≡ f i)
      one-value = B.node λ i p → B.node λ where
        j (q , h) → case clash i j p q h of λ ()

  @0 Repeat : Set
  Repeat = Σ[ i ∈ Nat ] Σ[ j ∈ Nat ] (f (suc (j + i)) ≡ f i)

  @0 search : ∀ {P} → B.Bar Different P → ∀ i →
    (∀ k → i ≤ℕ k → Either Repeat (P k)) → Repeat
  search {P} (B.node rec) i avail with avail i ≤ℕ-refl
  ... | Left found = found
  ... | Right p = search (rec i p) (suc i) advance
    where
      @0 advance : ∀ k → suc i ≤ℕ k → Either Repeat (P k × Different i k)
      advance k lt with avail k (≤ℕ-trans (≤ℕ-step ≤ℕ-refl) lt)
      ... | Left found = Left found
      ... | Right q with eqMat (f i) (f k) in eq
      ...   | False = Right (q , refl)
      ...   | True with difference (suc i) k lt
      ...     | j , refl = Left (i , j , trans (cong f (sym (plus-suc j i))) (sym (eqMat-sound eq)))
  @0 repeat-power : ∀ g → (∀ i → Listed g i) → Repeat
  repeat-power g finite-range = search (finite g) zero (λ i _ → Right (finite-range i))

-- The exponent is one more than the index, so no identity matrix or
-- zero-length path is needed.
module Powers (ar : Index) (m : CallMat) (@0 shape : Columns ar m) where
  @0 power : Nat → CallMat
  power zero = m
  power (suc n) = mulMat ar (power n) m

  @0 width : ∀ i → Columns ar (power i)
  width zero = shape
  width (suc i) = product-columns (power i) shape

  @0 multiply : ∀ i j → mulMat ar (power i) (power j) ≡ power (suc (j + i))
  multiply i zero = refl
  multiply i (suc j) rewrite sym (associative ar (power i) (power j) shape) | multiply i j = refl

  @0 Fixes : Nat → Nat → Set
  Fixes i j = mulMat ar (power i) (power j) ≡ power i

  -- A period at i persists at every later power.
  @0 shift : ∀ i j k → Fixes i j → Fixes (k + i) j
  shift i j zero h = h
  shift i j (suc k) h =
    trans (multiply (suc (k + i)) j)
      (trans (cong (λ n → power (suc n)) (plus-suc j (k + i)))
        (cong (λ a → mulMat ar a m) (trans (sym (multiply (k + i) j)) (shift i j k h))))

  @0 double : ∀ i j → Fixes i j → Fixes i (suc (j + j))
  double i j h rewrite sym (multiply j j) | sym (associative ar (power i) (power j) (width j))
    | h = h

  -- Double the period until it reaches the periodic part of the sequence.
  @0 grow : ∀ k i j → Fixes i j → Σ[ l ∈ Nat ] (k ≤ℕ l) × Fixes i l
  grow zero i j h = j , z≤n , h
  grow (suc k) i j h with grow k i j h
  ... | l , p , q = suc (l + l) , s≤s (≤ℕ-trans p (≤ℕ-add-l l l)) , double i l q

  module @0 F = Finite power

  @0 idempotent : ∀ g → (∀ i → F.Listed g i) → Σ[ j ∈ Nat ] Fixes j j
  idempotent g cover with F.repeat-power g cover
  ... | i , j , p with grow i i j (trans (multiply i j) p)
  ...   | l , bound , fixes with difference i l bound
  ...     | k , refl = k + i , shift i (k + i) k fixes

-- The graph's Boolean edge equality forgets the stored arity. Recover
-- it from a row when there is one. An empty matrix squares to itself
-- at every arity.
@0 width-unique : ∀ {i j r} → Width i r → Width j r → i ≡ j
width-unique nil nil = refl
width-unique (cons a) (cons b) = cong Suc (width-unique a b)

@0 change-arity : ∀ {a b m} → Columns a m → Columns b m →
  mulMat a m m ≡ m → mulMat b m m ≡ m
change-arity empty empty _ = refl
change-arity (row h _) (row k _) p rewrite width-unique h k = p

@0 Sized : List CallEdge → Set
Sized g = ∀ {e} → InList e g → Columns (callSrcAr e) (callMat e)

module Closed (g : List CallEdge) (@0 sized : Sized g)
  (@0 closed : isClosedGraph g ≡ True) (@0 accepted : isTerminatingGraph g ≡ True)
  (x : Nat) (ar : Index) (m : CallMat) (@0 member : InList (MkCallEdge x ar x m) g) where

  module @0 P = Powers ar m (sized member)

  @0 present : ∀ i → Σ[ k ∈ Index ] InList (MkCallEdge x k x (P.power i)) g
  present zero = ar , member
  present (suc i) with present i
  ... | k , h with closedGraph-comp-in closed member h refl
  ...   | MkCallEdge ._ l ._ ._ , p , refl , refl , refl = l , p

  @0 listed : ∀ i → P.F.Listed g i
  listed i with present i
  ... | k , h = MkCallEdge x k x (P.power i) , h , refl

  @0 strict : Σ[ i ∈ Nat ] (hasStrictDiag (P.power i) ≡ True)
  strict with P.idempotent g listed
  ... | i , p with present i
  ...   | k , h = i , extract i k (change-arity (P.width i) (sized h) p) (allBool-sound accepted h)
    where
      @0 extract : ∀ i k → mulMat k (P.power i) (P.power i) ≡ P.power i →
        (not (isIdempotentEdge (MkCallEdge x k x (P.power i))) || hasStrictDiag (P.power i)) ≡ True →
        hasStrictDiag (P.power i) ≡ True
      extract i k q test rewrite natEq-refl x | q | eqMat-refl (P.power i) = test
