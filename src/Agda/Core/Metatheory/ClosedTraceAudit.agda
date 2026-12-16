{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.BranchingRankAudit
open import Agda.Core.Metatheory.SizeDomain using (Access; enter; pullback)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj)
open import Agda.Core.Metatheory.InvocationAudit using (read-state; recover)
open import Agda.Core.Metatheory.SignatureTerminationAudit
  using (module Trace; target-accessible; stopped)
  renaming (next-term to next; limit-target to root-step; step-target to down)

module Agda.Core.Metatheory.ClosedTraceAudit where

private
  instance
    @0 ig : Globals
    ig = audit-globals

open Trace using (Follows)

-- The target comes from the observation. Do not assume it already
-- encodes a state merely to argue that the next step stays in range.
@0 in-range : ∀ x t → next x ≡ Just t → term (read-state t) ≡ t
in-range (Nothing , n) t p = image (Just n , n) (just-inj (trans (sym (root-step n)) p))
  where
    image : ∀ y {u} → term y ≡ u → term (read-state u) ≡ u
    image y refl = cong term (recover y)
in-range (Just zero , m) t p with trans (sym (stopped m)) p
... | ()
in-range (Just (suc n) , m) t p with just-inj (trans (sym (down n m)) p)
... | refl = cong term (recover (Just n , m))

-- This is a relation on closed terms at the example's observation
-- points. Successor arguments are demanded by numeric observation.
data Next : Term mempty → Term mempty → Set where
  found : ∀ x {u} → next x ≡ Just u → Next (term x) u

@0 projects : ∀ t u → Next t u → Follows (read-state t) (read-state u)
projects _ u (found x p) = trans (cong next (recover x))
  (trans p (cong Just (sym (in-range x u p))))

@0 closed-access : (∀ x → Access Follows x) → ∀ t → Access Next t
closed-access acc t = pullback read-state projects t (acc (read-state t))

-- Interpret the observed target through the evaluation rules. This is
-- the only program-specific part of resuming a recursive observation.
@0 resume : ∀ x y → Follows x y → Exact (term y) (answer y) → Exact (term x) (answer x)
resume x y edge p with Trace.sound x y edge
... | select n = at-root n p
... | peel n m = tick (run-next n m) p

@0 finish : ∀ x → next x ≡ Nothing → Exact (term x) (answer x)
finish (Just zero , m) _ = done (run-zero m)
finish (Nothing , n) eq with trans (sym (root-step n)) eq
... | ()
finish (Just (suc n) , m) eq with trans (sym (down n m)) eq
... | ()

-- Recurse on the actual returned term. Keep the range proof separate
-- from accessibility, so the recursive argument is exactly rec u edge.
@0 compute : ∀ t x → term x ≡ t → Access Next t → Exact t (answer x)
compute .(term x) x refl (enter rec) with next x in output
... | Nothing = finish x output
... | Just u =
  let same = in-range x u output
      ih = compute u (read-state u) same (rec u (found x output))
  in resume x (read-state u) (trans output (cong Just (sym same)))
       (transport (λ v → Exact v (answer (read-state u))) (sym same) ih)

@0 exact : ∀ x → Exact (term x) (answer x)
exact x = compute (term x) x refl (closed-access target-accessible (term x))

@0 root-exact : ∀ n → Exact (run root n) n
root-exact n = exact (Nothing , n)

-- Both selectors have the same size vector. The actual next term rules
-- out the wrong one, even if it would have satisfied the same matrix.
@0 wrong-selector : ∀ n → Follows (Just (suc n) , zero) (Just n , suc zero) → ⊥
wrong-selector n eq with Trace.rejects-change n zero (suc zero) eq
... | ()
