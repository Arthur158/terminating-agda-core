{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.CoreMetatheory
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (_≤ℕ_; z≤n; s≤s; ≤ℕ-trans)
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)

module Agda.Core.Metatheory.CallAccessibility
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open import Agda.Core.Metatheory.SizeDomain public using (Access; enter)

-- Remove one candidate at a time. If the removed target is reachable,
-- all its successors are in the tail, so we can discharge it first.
module Finite {A : Set} (R : A → A → Set)
  (compose : ∀ {x y z} → R x y → R y z → R x z)
  (never : ∀ {x} → R x x → ⊥) (target : CallEdge → A) where

  @0 Found : List CallEdge → A → Set
  Found xs y = Σ[ e ∈ CallEdge ] InList e xs × (target e ≡ y)

  @0 visit : (xs : List CallEdge) (x : A)
    → (∀ y → R x y → Either (Access R y) (Found xs y)) → Access R x
  visit [] x get = enter λ y p → case get y p of λ where
    (Left a) → a
    (Right (_ , () , _))
  visit (e ∷ xs) x get = visit xs x rest
    where
      after : R x (target e) → ∀ y → R (target e) y → Either (Access R y) (Found xs y)
      after p y q with get y (compose p q)
      ... | Left a = Left a
      ... | Right (.e , InHere , refl) = ⊥-elim (never q)
      ... | Right (f , InThere h , eq) = Right (f , h , eq)

      rest : ∀ y → R x y → Either (Access R y) (Found xs y)
      rest y p with get y p
      ... | Left a = Left a
      ... | Right (.e , InHere , refl) = Left (visit xs (target e) (after p))
      ... | Right (f , InThere h , eq) = Right (f , h , eq)

private variable
  @0 g : List CallEdge
  @0 x y z : Nat
  @0 o p : Order
  @0 m n : Index

-- Edges with no arguments, or with all argument sizes unknown.
-- The leading entry tracks guardedness. Only non-strict edges qualify.
data Weak : Order → Set where
  same : Weak OLe
  lost : Weak OUn

@0 row : Order → Index → CallMat
row o n = (o ∷ unknownRow n) ∷ []

@0 pad : Index → Index → Index
pad n Zero = n
pad Zero (Suc m) = m
pad (Suc n) (Suc m) = Suc (pad n m)

private
  @0 scale : ∀ p n → scaleRow p (unknownRow n) ≡ unknownRow n
  scale p Zero = refl
  scale p (Suc n) rewrite scale p n = cong (_∷ unknownRow n) (annihilate p)
    where
      annihilate : ∀ p → compOrder p OUn ≡ OUn
      annihilate OLt = refl
      annihilate OLe = refl
      annihilate OUn = refl

  @0 merge : ∀ n m → joinRows (unknownRow n) (unknownRow m) ≡ unknownRow (pad n (Suc m))
  merge Zero m = refl
  merge (Suc n) Zero = refl
  merge (Suc n) (Suc m) = cong (OUn ∷_) (merge n m)

  @0 empty : ∀ ar m → mulRowMat ar (unknownRow m) [] ≡ unknownRow ar
  empty ar Zero = refl
  empty ar (Suc m) = refl

  @0 multiply : ∀ ar n m p o → mulMat ar (row p m) (row o n) ≡ row (compOrder p o) (pad n ar)
  multiply Zero n m p o rewrite empty Zero m | scale p n = refl
  multiply (Suc ar) n m p o rewrite empty (Suc ar) m | scale p n | merge n ar = finish (compOrder p o)
    where
      finish : ∀ q → ((minOrder q OUn ∷ unknownRow (pad n (Suc ar))) ∷ []) ≡ row q (pad n (Suc ar))
      finish OLt = refl
      finish OLe = refl
      finish OUn = refl

  @0 combine : Weak p → Weak o → Weak (compOrder p o)
  combine same same = same
  combine same lost = lost
  combine lost same = lost
  combine lost lost = lost

  @0 repeated : Weak o → compOrder o o ≡ o
  repeated same = refl
  repeated lost = refl

  @0 wider : ∀ n ar → Either (pad n ar ≡ n) (suc (idxToNat n) ≤ℕ idxToNat (pad n ar))
  wider n Zero = Left refl
  wider Zero (Suc Zero) = Left refl
  wider Zero (Suc (Suc m)) = Right (s≤s z≤n)
  wider (Suc n) (Suc m) with wider n m
  ... | Left h = Left (cong Suc h)
  ... | Right h = Right (s≤s h)

  @0 count : SizeRow → Nat
  count [] = zero
  count (_ ∷ xs) = suc (count xs)

  @0 width : CallMat → Nat
  width [] = zero
  width (r ∷ _) = count r

  @0 measured : ∀ o n → width (row o n) ≡ suc (idxToNat n)
  measured o Zero = refl
  measured o (Suc n) = cong suc (measured OUn n)

  @0 reflected : ∀ r → eqRow r r ≡ True
  reflected [] = refl
  reflected (a ∷ r) rewrite eqOrder-refl a = reflected r

  @0 conflict : ∀ x ar o n → Weak o → pad n ar ≡ n →
    let e = MkCallEdge x ar x (row o n)
    in (not (isIdempotentEdge e) || hasStrictDiag (callMat e)) ≡ True → ⊥
  conflict x ar o n w h = contradiction w (natEq-refl x)
    (matches (trans (multiply ar n n o o) (trans (cong (λ p → row p (pad n ar)) (repeated w))
      (cong (row o) h))))
    where
      matches : ∀ {m} → m ≡ row o n → eqMat m (row o n) ≡ True
      matches refl rewrite reflected (o ∷ unknownRow n) = refl
      contradiction : ∀ {p a b} → Weak p → a ≡ True → b ≡ True →
        (not (a && b) || hasStrictDiag (row p n)) ≡ True → ⊥
      contradiction same refl refl ()
      contradiction lost refl refl ()

  @0 Larger : List CallEdge → CallEdge → CallEdge → Set
  Larger g e f = InList f g × (suc (width (callMat e)) ≤ℕ width (callMat f))

  @0 further : ∀ {e f k} → Larger g e f → Larger g f k → Larger g e k
  further (_ , h) (i , p) = i , ≤ℕ-trans h (≤ℕ-suc-l-drop p)

  @0 growth : ∀ g e → Access (Larger g) e
  growth g = λ e → F.visit g e (λ f p → Right (f , fst p , refl))
    where
      module F = Finite (Larger g) (λ {x} {y} {z} → further {g = g} {x} {y} {z}) (λ p → ≤ℕ-irrefl-suc (snd p)) id

-- Equality of graph edges ignores the stored source arity. Squaring a
-- weak loop either preserves its matrix or strictly increases its width.
-- The second alternative cannot continue indefinitely in a finite graph.
  @0 exclude : isClosedGraph g ≡ True → isTerminatingGraph g ≡ True →
    (e : CallEdge) → Access (Larger g) e → InList e g → callSrc e ≡ callDst e →
    callMat e ≡ row o n → Weak o → ⊥
  exclude {g = g} {o = o} {n = n} cl tr (MkCallEdge x ar .x _) (enter rec) i refl refl w
    with wider n ar
  ... | Left h = conflict x ar o n w h (allBool-sound tr i)
  ... | Right h =
    let f , j , a , b , c = closedGraph-comp-in cl i i refl
        eq = trans (sym c) (trans (multiply ar n n o o) (cong (λ p → row p (pad n ar)) (repeated w)))
        lt = transport (λ m → suc (width (row o n)) ≤ℕ width m) (sym eq)
          (transport (λ k → suc (width (row o n)) ≤ℕ k) (sym (measured o (pad n ar)))
            (transport (λ k → suc k ≤ℕ suc (idxToNat (pad n ar))) (sym (measured o n)) (s≤s h)))
    in exclude cl tr f (rec f (j , lt)) j (trans (sym a) b) eq w

data Link (g : List CallEdge) (x y : Nat) : Set where
  link : ∀ {o n} (e : CallEdge) → InList e g → x ≡ callSrc e → y ≡ callDst e
    → callMat e ≡ row o n → Weak o → Link g x y

@0 direct : ∀ {g x y o n ar} → Weak o → edgeInBool (MkCallEdge x ar y (row o n)) g ≡ True → Link g x y
direct {g = g} {x = x} {y = y} {o = o} {n = n} {ar} w h =
  let e , i , a , b , c = edgeInBool-sound {e = MkCallEdge x ar y (row o n)} {g} h
  in link e i a b (sym c) w

@0 compose : isClosedGraph g ≡ True → Link g x y → Link g y z → Link g x z
compose cl (link {o} {n} e i a b l w) (link {p} {m} f j c d r v) =
  let k , h , s , t , mat = closedGraph-comp-in cl i j (trans (sym b) c)
      eq = trans (cong (λ u → mulMat (callSrcAr e) u (callMat e)) r)
        (trans (cong (mulMat (callSrcAr e) (row p m)) l) (multiply (callSrcAr e) n m p o))
  in link k h (trans a s) (trans d t) (trans (sym mat) eq) (combine v w)

@0 acyclic : isClosedGraph g ≡ True → isTerminatingGraph g ≡ True → Link g x x → ⊥
acyclic {g = g} cl tr (link e i a b eq w) = exclude cl tr e (growth g e) i (trans (sym a) b) eq w

@0 accessible : isClosedGraph g ≡ True → isTerminatingGraph g ≡ True → ∀ x → Access (Link g) x
accessible {g = g} cl tr x = F.visit g x (λ where
  y (link e i a b eq w) → Right (e , i , sym b))
  where
    module F = Finite (Link g) (compose cl) (acyclic cl tr) callDst
