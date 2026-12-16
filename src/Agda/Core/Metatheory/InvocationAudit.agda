{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.BranchingRankAudit
open import Agda.Core.Metatheory.SizeDomain using (Access; pullback)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj)

module Agda.Core.Metatheory.InvocationAudit where

private
  instance
    @0 ig : Globals
    ig = audit-globals

-- A left inverse on the image of term. This is not a recognizer for
-- arbitrary programs. The final selector is essential to injectivity.
@0 read-state : Term mempty → Invocation
read-state (TApp (TApp _ (TApp _ k)) m) = Just (depth k) , depth m
read-state (TApp _ m) = Nothing , depth m
read-state _ = Nothing , zero

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig run runTree root child
  @0 recover : ∀ x → read-state (term x) ≡ x
  recover (Nothing , n) = cong (λ k → Nothing , k) (count n)
  recover (Just n , m) = trans (cong (λ k → Just k , depth (numeral m)) (count n))
    (cong (λ k → Just n , k) (count m))

@0 unique : ∀ {x y} → term x ≡ term y → x ≡ y
unique {x} {y} eq = trans (sym (recover x)) (trans (cong read-state eq) (recover y))

@0 same-size : ∀ n m k → measure (Just n , m) ≡ measure (Just n , k)
same-size _ _ _ = refl

@0 selector : ∀ n m k → term (Just n , m) ≡ term (Just n , k) → m ≡ k
selector n m k eq = cong (λ (z : Invocation) → snd z) (unique {Just n , m} {Just n , k} eq)

-- Characterize the one-step relation recovered from closed branch results.
module Trace (@0 next : Invocation → Maybe (Term mempty))
  (@0 root-step : ∀ n → next (Nothing , n) ≡ Just (term (Just n , n)))
  (@0 down : ∀ n m → next (Just (suc n) , m) ≡ Just (term (Just n , m)))
  (@0 stop : ∀ m → next (Just zero , m) ≡ Nothing) where

  @0 Follows : Invocation → Invocation → Set
  Follows x y = next x ≡ Just (term y)

  @0 sound : ∀ x y → Follows x y → Call x y
  sound (Nothing , n) y eq = transport (Call (Nothing , n))
    (unique {Just n , n} {y} (just-inj (trans (sym (root-step n)) eq))) (select n)
  sound (Just (suc n) , m) y eq = transport (Call (Just (suc n) , m))
    (unique {Just n , m} {y} (just-inj (trans (sym (down n m)) eq))) (peel n m)
  sound (Just zero , m) y eq with trans (sym (stop m)) eq
  ... | ()

  @0 complete : ∀ x y → Call x y → Follows x y
  complete _ _ (select n) = root-step n
  complete _ _ (peel n m) = down n m

  @0 deterministic : ∀ x y z → Follows x y → Follows x z → y ≡ z
  deterministic x y z a b = unique {y} {z} (just-inj (trans (sym a) b))

  @0 rejects-change : ∀ n m k → Follows (Just (suc n) , m) (Just n , k) → m ≡ k
  rejects-change n m k eq = selector n m k (just-inj (trans (sym (down n m)) eq))

  @0 accessible : (∀ x → Access Call x) → ∀ x → Access Follows x
  accessible acc x = pullback (λ y → y) sound x (acc x)
