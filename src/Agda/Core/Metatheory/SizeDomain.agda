{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using
  (_≤ℕ_; z≤n; s≤s; ≤ℕ-trans; ≤ℕ-refl; ≤ℕ-step-inv)

module Agda.Core.Metatheory.SizeDomain where

-- Edges point from callers to callees. Comparisons put the smaller value first.
data Access {A : Set} (R : A → A → Set) (x : A) : Set where
  enter : (∀ y → R x y → Access R y) → Access R x

@0 pullback : ∀ {A B : Set} {R : A → A → Set} {S : B → B → Set}
  (f : A → B) → (∀ x y → R x y → S (f x) (f y)) → ∀ x → Access S (f x) → Access R x
pullback f step x (enter rec) = enter λ y h → pullback f step y (rec _ (step x y h))

@0 no-chain : ∀ {A : Set} {R : A → A → Set} (f : Nat → A)
  → Access R (f zero) → (∀ n → R (f n) (f (suc n))) → ⊥
no-chain f (enter rec) step =
  no-chain (λ n → f (suc n)) (rec _ (step zero)) (λ n → step (suc n))

record Domain : Set₁ where
  field
    Carrier : Set
    _≺_ _≼_ : Carrier → Carrier → Set
    @0 reflexive : ∀ {a} → a ≼ a
    @0 forget : ∀ {a b} → a ≺ b → a ≼ b
    @0 weak-weak : ∀ {a b c} → a ≼ b → b ≼ c → a ≼ c
    @0 strict-weak : ∀ {a b c} → a ≺ b → b ≼ c → a ≺ c
    @0 weak-strict : ∀ {a b c} → a ≼ b → b ≺ c → a ≺ c
    @0 well-founded : ∀ x → Access (λ a b → b ≺ a) x

module Naturals {{@0 globals : Globals}} where
  private
    @0 bounded : ∀ n m → m ≤ℕ n → Access (λ a b → suc b ≤ℕ a) m
    bounded zero _ z≤n = enter λ _ ()
    bounded (suc n) m h = enter λ k p → bounded n k (lower (≤ℕ-trans p h))
      where
        lower : ∀ {a b} → suc a ≤ℕ suc b → a ≤ℕ b
        lower (s≤s q) = q

  natural : Domain
  natural = record
    { Carrier = Nat
    ; _≺_ = λ a b → suc a ≤ℕ b
    ; _≼_ = _≤ℕ_
    ; reflexive = ≤ℕ-refl
    ; forget = ≤ℕ-step-inv
    ; weak-weak = ≤ℕ-trans
    ; strict-weak = ≤ℕ-trans
    ; weak-strict = λ p q → ≤ℕ-trans (s≤s p) q
    ; well-founded = λ x → bounded x x ≤ℕ-refl
    }

open Naturals public

-- Any accessible step relation yields a domain. Use its nonempty
-- transitive closure for strict descent and allow equality for weak edges.
module Paths {A : Set} (R : A → A → Set) where
  data Below (x : A) : A → Set where
    edge : ∀ {y} → R y x → Below x y
    extend : ∀ {y z} → Below x y → R z y → Below x z

  compose : ∀ {x y z} → Below x y → Below y z → Below x z
  compose p (edge q) = extend p q
  compose p (extend q r) = extend (compose p q) r

  @0 descend : ∀ {x y} → Access (λ a b → Below b a) x → Below y x → Access (λ a b → Below b a) y
  descend (enter rec) p = rec _ p

  @0 closure : ∀ {x} → Access R x → Access (λ a b → Below b a) x
  closure (enter rec) = enter λ where
    y (edge p) → closure (rec y p)
    y (extend q p) → descend (closure (rec _ p)) q

  domain : (@0 wf : ∀ x → Access R x) → Domain
  domain wf = record
    { Carrier = A
    ; _≺_ = Below
    ; _≼_ = λ a b → Either (a ≡ b) (Below a b)
    ; reflexive = Left refl
    ; forget = Right
    ; weak-weak = λ where
        (Left refl) q → q
        (Right p) (Left refl) → Right p
        (Right p) (Right q) → Right (compose p q)
    ; strict-weak = λ where
        p (Left refl) → p
        p (Right q) → compose p q
    ; weak-strict = λ where
        (Left refl) q → q
        (Right p) q → compose p q
    ; well-founded = accessible
    }
    where
      @0 accessible : ∀ x → Access (λ a b → Below b a) x
      accessible x = closure (wf x)
