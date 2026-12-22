{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.SimpleWeakening using (StableType; Mobile; stable)
open StableType
open import Agda.Core.Metatheory.CoreTypingMetatheory using
  (CtxWk; ctxWk-refl; ctxWk-extend; ctxWk-let; inBindCase-there)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ctxWk-comp)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (weakenType-comp; weakenType-id)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; ContextOK; formed)

module Agda.Core.Metatheory.MobileContext
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 a : Type α

-- Only declaration formation is claimed. In particular this table
-- alone does not establish that the values of all lets are well typed.
@0 Entries : Context α → Set
Entries {α} Γ = (i : NameIn α) → StableType Γ (lookupVar Γ i)

@0 empty : Entries CtxEmpty
empty i = nameInEmptyCase i

@0 current : Entries Γ → ContextOK Γ
current {Γ = Γ} e i = transport (Formed Γ) (weakenType-id (lookupVar Γ i))
  (at-type (e i) (ctxWk-refl Γ))

@0 push : ∀ {Γ : Context α} {Δ : Context β} {p : α ⊆ β} {a} →
  CtxWk p Γ Δ → StableType Γ a → StableType Δ (weakenType p a)
at-type (push {p = p} {a} cw h) {p = q} dw rewrite weakenType-comp p q a =
  at-type h (ctxWk-comp cw dw)

@0 result : ∀ {Γ : Context α} {u a} → Mobile Γ u a → StableType Γ a
at-type (result m) cw = formed (m cw)

opaque
  unfolding ScopeThings
  -- Both forms of extension have the same variable lookup equation.
  private
    @0 step : ∀ {@0 x} {Γ : Context α} {Δ : Context (α ▸ x)} {a} →
      CtxWk (subBindDrop subRefl) Γ Δ → Entries Γ → StableType Γ a →
      (i : NameIn (α ▸ x)) → StableType Δ (lookupVar (Γ , x ∶ a) i)
    step cw e h (⟨ _ ⟩ Zero ⟨ IsZero refl ⟩) = push cw h
    step {x = x} {Γ} {Δ} cw e h (⟨ w ⟩ Suc n ⟨ IsSuc k ⟩) =
      let j = n ⟨ k ⟩
      in transport (StableType Δ) (sym (inBindCase-there {x = x} j
        (λ r → weakenType (subBindDrop {y = x} subRefl) (lookupVar Γ (⟨ w ⟩ r))) _))
        (push cw (e (⟨ w ⟩ j)))

@0 extend : ∀ {@0 x} → Entries Γ → StableType Γ a → Entries (Γ , x ∶ a)
extend {Γ = Γ} {a} {x} = step {x = x} {a = a} (ctxWk-extend Γ a)

-- A table records lookup types alone. A let value is still checked
-- separately when replaying the typing rule.
@0 declare-let : ∀ {@0 x} {Γ : Context α} {u a} → Entries Γ → StableType Γ a →
  Entries (CtxLet Γ x u a)
declare-let {x = x} {Γ} {u} {a} = step {x = x} {a = a} (ctxWk-let Γ u a)

@0 define : ∀ {@0 x} {Γ : Context α} {u a} → Entries Γ → Mobile Γ u a →
  Entries (CtxLet Γ x u a)
define {x = x} {Γ} {u} {a} e m = declare-let {x = x} {u = u} e (result m)

-- An open derivation may arrive without any context evidence. Once
-- available, a complete table stays complete through every binder.
data Source (Γ : Context α) : Set where
  discover : Source Γ
  supplied : Entries Γ → Source Γ

@0 initial : (Γ : Context α) → Source Γ
initial CtxEmpty = supplied empty
initial _ = discover

@0 under : ∀ {@0 x} → Source Γ → StableType Γ a → Source (Γ , x ∶ a)
under discover _ = discover
under (supplied e) h = supplied (extend e h)

@0 local : ∀ {@0 x} {Γ : Context α} {u a} → Source Γ → Mobile Γ u a → Source (CtxLet Γ x u a)
local discover _ = discover
local (supplied e) m = supplied (define e m)
