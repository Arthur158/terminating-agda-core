{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (extract)
open import Agda.Core.Metatheory.SizeDomain using (Access)
import Agda.Core.Metatheory.BranchingRankAudit as T
open import Agda.Core.Metatheory.TreeFieldAudit

-- An arbitrary height function may duplicate, discard or increase the
-- selector. Only constructor depth after selection counts for descent.
module Agda.Core.Metatheory.FieldExecution where

private
  instance
    @0 ig : Globals
    ig = T.audit-globals
    @0 sig : Signature
    sig = T.sig

open T using (Invocation; limit; run; Exact)

module Model (h : Nat → Nat) where
  data Move : Invocation → Invocation → Set where
    select-child : ∀ n → Move (Nothing , n) (Just (h n) , n)
    peel : ∀ k m → Move (Just (suc k) , m) (Just k , m)

  module E = T.Tracked.Execution Move T.graph (λ _ → 1) (λ _ → Suc Zero) T.measure
  module @0 Check = R.O.Checked Move T.graph (λ _ → 1) (λ _ → Suc Zero) T.measure
  module K = T.Tracked.Blocks Move

  opaque
    unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings T.sig T.graph T.collected
      T.sizes T.fvar T.sel T.locals T.one T.instantiateBranch T.Tree T.lim T.cover
      T.equations T.recur lookupSizeEnv

    -- The open call is unchanged. Its function variable is now
    -- instantiated with any computed field satisfying the contract.
    @0 selection : ∀ {f} → R.Field Nothing f (Input h) → ∀ n →
      E.Realizes (Nothing , n) (Just (h n) , n)
    selection {f} cert n = P.realize
      (extract (T.cover OLe T.lim (TApp (TVar T.fvar) (TVar T.sel))) tt)
      (environment cert n) (Left refl)
      (P.direct refl (T.Tracked.skip (T.Tracked.at refl))
        (P.S.arg (tt , R.push {f = f} {u = T.numeral n})
          (R.Field.produces cert (pick n)) P.S.done))
      where
      module P = Check.At (Nothing , n) (Just (h n) , n) T.one OLe
        T.sizes (T.equations T.lim) (T.instantiateBranch (limit f) f n)

  @0 realizes : ∀ {f} → R.Field Nothing f (Input h) →
    ∀ x y → Move x y → E.Realizes x y
  realizes cert _ _ (select-child n) = selection cert n
  realizes cert x y (peel k m) with T.calls x y (T.peel k m)
  ... | T.Execution.via ar mat hit strict sat = E.via ar mat hit strict sat

  @0 accessible : ∀ {f} → R.Field Nothing f (Input h) → ∀ x → Access Move x
  accessible cert = E.accessible (realizes cert)

  @0 remaining : Invocation → Nat
  remaining (Nothing , n) = suc (h n)
  remaining (Just k , _) = k

  @0 unit-cost : ∀ {x y} → Move x y → remaining x ≡ suc (remaining y)
  unit-cost (select-child n) = refl
  unit-cost (peel k m) = refl

  @0 accounting : ∀ {x y k} → K.Steps k x y → remaining x ≡ k + remaining y
  accounting K.idle = refl
  accounting (K.next p ps) = trans (unit-cost p) (cong suc (accounting ps))

  @0 peels : ∀ k m → K.Steps k (Just k , m) (Just zero , m)
  peels zero m = K.idle
  peels (suc k) m = K.next (peel k m) (peels k m)

  @0 complete : ∀ n → K.Steps (suc (h n)) (Nothing , n) (Just zero , n)
  complete n = K.next (select-child n) (peels (h n) n)

  @0 terminal : ∀ {m y} → Move (Just zero , m) y → ⊥
  terminal ()

  @0 cost : ∀ {n k y} → K.Steps k (Nothing , n) y →
    (∀ z → Move y z → ⊥) → suc (h n) ≡ k
  cost {y = Nothing , n} ps stop with stop _ (select-child n)
  ... | ()
  cost {y = Just (suc k) , m} ps stop with stop _ (peel k m)
  ... | ()
  cost {k = k} {Just zero , m} ps stop = trans (accounting ps) (right-zero k)
    where
    @0 right-zero : ∀ j → j + zero ≡ j
    right-zero zero = refl
    right-zero (suc j) = cong suc (right-zero j)
