{-# OPTIONS --erasure #-}

-- Compatibility interface. New callers can use StackReplay.direct
-- with an arbitrary open stack and no naturality premise.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.StackReplay using (direct; backward; enter)
open import Agda.Core.Metatheory.ResumedConversion using (suffix; prepend)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (sing-eq)

module Agda.Core.Metatheory.CaseContext
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β : Scope Name

@0 Runs : State mempty → Term mempty → Set
Runs st v = Σ[ f ∈ Fuel ] reduceState CtxEmpty (sing sig) st {{f}} ≡ Just v

module Under (k : ∀ {@0 α} → Frame α)
  (natural : ∀ {@0 α β} (p : α ⊆ β) → weakenFrame p k ≡ k) where

  module Select (d : NameData) (c : NameDataCon d) (w : Term mempty)
    (finish : ∀ {@0 α} (e : Environment mempty α) (us : TermS α (dataFieldScope c))
       → Runs (MkState e (TDataCon c us) (k ∷ [])) w) where

    @0 select : ∀ {v vs} → ReducesTo CtxEmpty v (TDataCon c vs)
      → Runs (MkState EnvNil v (k ∷ [])) w
    select {v} {vs} h with finish EnvNil vs
    ... | i , run with backward (direct h (k ∷ []))
      (⟨ sing sig ⟩ (prepend (enter (TDataCon c vs) (k ∷ [])) (i ⟨ run ⟩)))
    ...   | ⟨ r ⟩ q with suffix (enter v (k ∷ [])) q
    ...     | j ⟨ p ⟩ = j , transport
      (λ a → reduceState CtxEmpty a (MkState EnvNil v (k ∷ [])) {{j}} ≡ Just w)
      (sing-eq r (sing sig)) p
