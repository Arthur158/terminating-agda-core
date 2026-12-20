{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SizeDomain using (Access)
import Agda.Core.Metatheory.BranchingRankAudit as T
import Agda.Core.Metatheory.GraphTermination as GT
import Agda.Core.Metatheory.GraphWidths as W

-- Supplement to the paper. Keep the original program, direct graph,
-- observation domain and execution relation from the branching audit.
module BranchingGraph where

open T using (Invocation; Call; graph; measure; Exact; run; root)
module G = GT {{T.audit-globals}} {{T.sig}} (T.B.domain T.branch-wf)
  (λ _ → suc zero) measure

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings T.sig T.graph T.collected
  @0 widths : W.sized? {{T.audit-globals}} {{T.sig}} graph ≡ True
  widths = refl

  @0 closed : isClosedGraph {{T.audit-globals}} {{T.sig}} graph ≡ True
  closed = refl

  @0 accepted : isTerminatingGraph {{T.audit-globals}} {{T.sig}} graph ≡ True
  accepted = refl

  module @0 Certified = G.Certified graph
    (W.sized-ok {{T.audit-globals}} {{T.sig}} graph widths) closed accepted

  @0 simulated : ∀ x y → Call x y → G.Related graph x y
  simulated _ _ (T.select n) = G.realize (Suc (Suc Zero)) (T.matrix OLe)
    T.limit-present (T.sat-limit n)
  simulated _ _ (T.peel n m) = G.realize (Suc (Suc Zero)) (T.matrix OUn)
    T.step-present (T.sat-step n)

  @0 accessible : ∀ x → Access Call x
  accessible = Certified.accessible Call simulated

  @0 computes : ∀ n → Exact (run root n) n
  computes n = T.execute (Nothing , n) (accessible _)

  -- An intensional regression test for the full collector output.
  @0 concrete : graph ≡
    (MkCallEdge 2 (Suc Zero) 0 ((OLe ∷ []) ∷ (OUn ∷ []) ∷ []) ∷
     MkCallEdge 1 (Suc (Suc Zero)) 1 (T.matrix OLe) ∷
     MkCallEdge 1 (Suc (Suc Zero)) 1 (T.matrix OUn) ∷
     MkCallEdge 0 (Suc (Suc Zero)) 0 (T.matrix OLe) ∷ [])
  concrete = refl

-- Count recursive consumer transitions only. The selector is now
-- available as part of the invocation, in contrast to the tree rank.
module K = T.Tracked.Blocks Call

@0 remaining : Invocation → Nat
remaining (Nothing , n) = suc n
remaining (Just k , _) = k

@0 unit-cost : ∀ {x y} → Call x y → remaining x ≡ suc (remaining y)
unit-cost (T.select n) = refl
unit-cost (T.peel n m) = refl

@0 accounting : ∀ {x y k} → K.Steps k x y → remaining x ≡ k + remaining y
accounting K.idle = refl
accounting (K.next p ps) = trans (unit-cost p) (cong suc (accounting ps))

@0 peels : ∀ n m → K.Steps n (Just n , m) (Just zero , m)
peels zero m = K.idle
peels (suc n) m = K.next (T.peel n m) (peels n m)

@0 complete : ∀ n → K.Steps (suc n) (Nothing , n) (Just zero , n)
complete n = K.next (T.select n) (peels n n)

@0 terminal : ∀ {m y} → Call (Just zero , m) y → ⊥
terminal ()

@0 exact-cost : ∀ {n m k} → K.Steps k (Nothing , n) (Just zero , m) → suc n ≡ k
exact-cost {k = k} ps = trans (accounting ps) (right-zero k)
  where
  @0 right-zero : ∀ j → j + zero ≡ j
  right-zero zero = refl
  right-zero (suc j) = cong suc (right-zero j)

@0 terminal-shape : ∀ x → (∀ y → Call x y → ⊥) →
  Σ[ m ∈ Nat ] (x ≡ (Just zero , m))
terminal-shape (Nothing , n) h with h _ (T.select n)
... | ()
terminal-shape (Just zero , m) h = m , refl
terminal-shape (Just (suc n) , m) h with h _ (T.peel n m)
... | ()

@0 terminal-cost : ∀ {n k y} → K.Steps k (Nothing , n) y →
  (∀ z → Call y z → ⊥) → suc n ≡ k
terminal-cost {y = y} ps end with terminal-shape y end
... | m , refl = exact-cost ps
