{-# OPTIONS --erasure #-}

-- Local transport for two substitutions under the same open telescope.
-- Unlike closed field instantiation the new variables remain in scope.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Metatheory.CoreSubjectReduction
import Agda.Core.Metatheory.BinderTransport as BT
import Agda.Core.Metatheory.DependentTransport as DT
import Agda.Core.Metatheory.PersistentTyping as P
import Agda.Core.Metatheory.TypedSubstitution as TS
import Agda.Core.Metatheory.SubstitutionCongruence as C

module Agda.Core.Metatheory.PairedBinders
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 r : RScope Name

-- Neither endpoint needs to be the chosen domain. Supply both casts
-- in the direction required by lookup of the fresh variable.
@0 keep : ∀ {@0 x} {σ τ : α ⇒ β} {Γ : Context α} {Δ : Context β}
  {a : Type α} {b : Type β}
  → TS.Pair Γ Δ σ τ
  → DT.Bridge Δ b (substType σ a) → DT.Bridge Δ b (substType τ a)
  → TS.Pair (Γ , x ∶ a) (Δ , x ∶ b) (liftBindSubst σ) (liftBindSubst τ)
keep {b = b} p l h = TS.pair
  (BT.extend (TS.first p) (DT.conversion l))
  (BT.extend (TS.second p) (DT.conversion h))
  (C.lift-related b (TS.agreement p))

opaque
  unfolding ScopeThings RScope extScope substExtScopeKeep
  @0 align : ∀ {σ τ : α ⇒ β} {Γ : Context α} {Δ : Context β}
    → TS.Pair Γ Δ σ τ → (ri : Singleton r) → (src : Telescope α r) (dst : Telescope β r)
    → TCM (TS.Pair (addContextTel Γ src) (addContextTel Δ dst)
        (substExtScopeKeep ri σ) (substExtScopeKeep ri τ))
  align p (sing []) EmptyTel EmptyTel = return p
  align {σ = σ} {τ} {Δ = Δ} p (sing (_ ∷ rs)) (ExtendTel q x a src) (ExtendTel k .x b dst)
    with decQty q k
  ... | False ⟨ _ ⟩ = tcError "Incompatible telescope quantities"
  ... | True ⟨ refl ⟩ = do
    _ ← checkType Δ (unType b) (sortType (typeSort b))
    l ← DT.bridge Δ b (substType σ a)
    h ← DT.bridge Δ b (substType τ a)
    align (keep {x = x} {a = a} p l h) (sing rs) src dst

-- Specialize an arbitrary persistent goal, including guarded goals.
@0 both : ∀ {σ τ : α ⇒ β} {Γ : Context α} {Δ : Context β} {g}
  → TS.Pair Γ Δ σ τ → P.Valid Γ g
  → P.Holds Δ (P.apply σ g) × P.Holds Δ (P.apply τ g)
both env p = P.later p (TS.first env) , P.later p (TS.second env)

-- The two typings are preserved separately. A common result type
-- requires an additional bridge, even for related substitutions.
@0 at-left : ∀ {σ τ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u a}
  → TS.Pair Γ Δ σ τ → P.Valid Γ (P.has u a)
  → DT.Bridge Δ (substType τ a) (substType σ a)
  → (Δ ⊢ substTerm σ u ∶ substType σ a) × (Δ ⊢ substTerm τ u ∶ substType σ a)
at-left env p cv = let l , h = both env p in l , DT.retype cv h

@0 formed : ∀ {σ τ : α ⇒ β} {Γ : Context α} {Δ : Context β} {a : Type α}
  → TS.Pair Γ Δ σ τ → P.Valid Γ (P.has (unType a) (sortType (typeSort a)))
  → DT.Bridge Δ (substType σ a) (substType τ a)
  → TS.Formed Δ (substType σ a) (substType τ a)
formed {σ = σ} {τ} {Δ = Δ} {a = El s u} env p cv =
  let l , h = both env p
  in TS.formed
    (transport (λ z → Δ ⊢ substTerm σ u ∶ z) (subst-sortType σ s) l)
    (transport (λ z → Δ ⊢ substTerm τ u ∶ z) (subst-sortType τ s) h)
    (DT.conversion cv)
