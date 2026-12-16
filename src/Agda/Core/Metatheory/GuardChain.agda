{-# OPTIONS --erasure #-}

-- Finite reachability for the actual typed equations of a branch.
-- Every discovered vertex carries the composite equality from the root.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.DependentTransport using (same-type; carry; bridge)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.StableConversion using (TermEq; terms; proofs; chain-term; reverse-term; same-head)
import Agda.Core.Metatheory.GuardedCase as GC

module Agda.Core.Metatheory.GuardChain
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 u v w : Term mempty
  @0 a : Type mempty

data Reach (u : Term mempty) : Set where
  empty : Reach u
  add : TermEq CtxEmpty a u v → Reach u → Reach u

@0 find : (a : Type mempty) (v : Term mempty) → Reach u → Maybe (TermEq CtxEmpty a u v)
find a v empty = Nothing
find a v (add {a = b} {v = w} p rest) with same-head v w | same-type a b
... | Just (Erased refl) | Just (Erased refl) = Just p
... | _ | _ = find a v rest

private
  -- Keep at most one proof per recognized (type, term) pair. In particular
  -- a reversed edge cannot keep duplicating an already discovered path.
  @0 insert : TermEq CtxEmpty a u v → Reach u → Reach u
  insert {a = a} {v = v} p rs with find a v rs
  ... | Just _ = rs
  ... | Nothing = add p rs

  @0 formed : TermEq CtxEmpty a v w → CtxEmpty ⊢ unType a ∶ sortType (typeSort a)
  formed (terms ta _ _ _) = ta
  formed (proofs ta _ _ _) = ta

  -- A shared vertex may be typed at different indices. Convert the
  -- incoming path to the outgoing edge's type before composing it.
  @0 connect : TermEq CtxEmpty a v w → Reach u → TCM (TermEq CtxEmpty a u w)
  connect p empty = tcError "No compatible intermediate guard"
  connect {a = a} {v = v} p (add {a = b} {v = z} q rest) with same-head v z
  ... | Nothing = connect p rest
  ... | Just (Erased refl) = tryTCM
    (do cv ← bridge CtxEmpty b a
        return (chain-term (carry cv (formed p) q) p))
    (connect p rest)

  @0 follow : TermEq CtxEmpty a v w → Reach u → TCM (Reach u)
  follow {a = a} {v = v} {u = u} p rs with same-head u v
  ... | Just (Erased refl) = return (insert p rs)
  ... | Nothing with find a v rs
  ...   | Just q = return (insert (chain-term q p) rs)
  ...   | Nothing = tryTCM
    (do q ← connect p rs
        return (insert q rs))
    (return rs)

  @0 scan : (θ : α ⇒ mempty) (gs : GC.Guards α) → GC.Satisfied θ gs → Reach u → TCM (Reach u)
  scan θ GC.done _ rs = return rs
  scan θ (GC.require _ _ _ gs) (p , ps) rs = do
    left ← follow p rs
    both ← follow (reverse-term p) left
    scan θ gs ps both

  -- One pass per equation allows paths in reverse input order. The
  -- decreasing argument bounds the search even on cyclic guard sets.
  @0 passes : GC.Guards α → (θ : α ⇒ mempty) (gs : GC.Guards α) → GC.Satisfied θ gs
    → Reach u → TCM (Reach u)
  passes GC.done θ gs ps rs = return rs
  passes (GC.require _ _ _ n) θ gs ps rs = do
    rs′ ← scan θ gs ps rs
    passes n θ gs ps rs′

@0 closure : (θ : α ⇒ mempty) (gs : GC.Guards α) → GC.Satisfied θ gs
  → (u : Term mempty) → TCM (Reach u)
closure θ gs ps u = passes gs θ gs ps empty
