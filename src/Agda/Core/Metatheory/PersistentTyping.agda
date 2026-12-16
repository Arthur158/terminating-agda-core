{-# OPTIONS --erasure #-}

-- Typed judgments stable under repeated instantiation. Branch assumptions
-- concern the instantiated indices, never a particular unifier trace.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-comp; substType-comp)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (DirectTy)
open import Agda.Core.Metatheory.CoreSubjectReduction
open import Agda.Core.Metatheory.StableConversion

module Agda.Core.Metatheory.PersistentTyping
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β γ δ : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 Θ : Context γ
  @0 a b c : Type α
  @0 u v w : Term α

data Goal (α : Scope Name) : Set where
  has : Term α → Type α → Goal α
  types : Type α → Type α → Goal α
  equal : Type α → Term α → Term α → Goal α
  under : Type α → Term α → Term α → Goal α → Goal α
  impossible : Goal α

@0 Holds : Context α → Goal α → Set
Holds Γ (has u a) = Γ ⊢ u ∶ a
Holds Γ (types a b) = TypeEq Γ a b
Holds Γ (equal a u v) = TermEq Γ a u v
Holds Γ (under a u v g) = TermEq Γ a u v → Holds Γ g
Holds Γ impossible = ⊥

@0 apply : α ⇒ β → Goal α → Goal β
apply σ (has u a) = has (substTerm σ u) (substType σ a)
apply σ (types a b) = types (substType σ a) (substType σ b)
apply σ (equal a u v) = equal (substType σ a) (substTerm σ u) (substTerm σ v)
apply σ (under a u v g) = under (substType σ a) (substTerm σ u) (substTerm σ v) (apply σ g)
apply σ impossible = impossible

@0 apply-comp : (σ : α ⇒ β) (τ : β ⇒ γ) (g : Goal α)
  → apply τ (apply σ g) ≡ apply (composeSubst σ τ) g
apply-comp σ τ (has u a) rewrite substTerm-comp σ τ u | substType-comp σ τ a = refl
apply-comp σ τ (types a b) rewrite substType-comp σ τ a | substType-comp σ τ b = refl
apply-comp σ τ (equal a u v) rewrite substType-comp σ τ a | substTerm-comp σ τ u | substTerm-comp σ τ v = refl
apply-comp σ τ (under a u v g) rewrite substType-comp σ τ a | substTerm-comp σ τ u | substTerm-comp σ τ v | apply-comp σ τ g = refl
apply-comp σ τ impossible = refl

record Valid (Γ : Context α) (g : Goal α) : Set where
  constructor valid
  field
    @0 now : Holds Γ g
    @0 later : ∀ {@0 β} {σ : _ ⇒ β} {Δ : Context β} → CtxSubst σ Γ Δ → Holds Δ (apply σ g)
open Valid public

-- Raw CtxSubst does not guarantee composition. Track it locally.
record Env (σ : α ⇒ β) (Γ : Context α) (Δ : Context β) : Set where
  constructor env
  field
    @0 base : CtxSubst σ Γ Δ
    @0 extend : ∀ {@0 γ} {τ : _ ⇒ γ} {Θ : Context γ} → CtxSubst τ Δ Θ → CtxSubst (composeSubst σ τ) Γ Θ
open Env public

@0 instantiate : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {g}
  → Env σ Γ Δ → Valid Γ g → Valid Δ (apply σ g)
instantiate {σ = σ} {g = g} e p = valid (later p (base e))
  (λ { {σ = τ} {Δ = Θ} cs → transport (Holds Θ) (sym (apply-comp σ τ g)) (later p (extend e cs)) })

@0 typing : (t : Γ ⊢ u ∶ a) → SubstDirectTy t → Valid Γ (has u a)
typing t d = valid t (λ cs → TyTerm-subst cs t d)

@0 type-eq : (p : TypeEq Γ a b) → direct-types p → Valid Γ (types a b)
type-eq p d = valid p (λ cs → substitute-types cs p d)

@0 term-eq : (p : TermEq Γ a u v) → direct-terms p → Valid Γ (equal a u v)
term-eq p d = valid p (λ cs → substitute-terms cs p d)

@0 empty : Env SNil CtxEmpty Δ
empty = env ctxSubst-empty (λ _ → ctxSubst-empty)

private
  @0 assoc : (σ : α ⇒ β) (τ : β ⇒ γ) (ρ : γ ⇒ δ)
    → composeSubst (composeSubst σ τ) ρ ≡ composeSubst σ (composeSubst τ ρ)
  assoc SNil τ ρ = refl
  assoc (σ ▹ x ↦ u) τ ρ rewrite assoc σ τ ρ | substTerm-comp τ ρ u = refl

@0 compose : ∀ {σ : α ⇒ β} {τ : β ⇒ γ} {Γ : Context α} {Δ : Context β} {Θ : Context γ}
  → Env σ Γ Δ → Env τ Δ Θ → Env (composeSubst σ τ) Γ Θ
compose {σ = σ} {τ} {Γ} e f = env (extend e (base f))
  (λ { {τ = ρ} {Θ = Ω} cs → transport (λ ξ → CtxSubst ξ Γ Ω) (sym (assoc σ τ ρ))
    (extend e (extend f cs)) })

-- Witnesses for context extension also have to survive weakening.
@0 extend-env : ∀ {@0 x} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {a : Type α} {u : Term β}
  → Env σ Γ Δ → (t : Δ ⊢ u ∶ substType σ a) → DirectTy t
  → (∀ {@0 γ} {τ : β ⇒ γ} {Θ : Context γ} → CtxSubst τ Δ Θ
    → Σ[ p ∈ (Θ ⊢ substTerm τ u ∶ substType (composeSubst σ τ) a) ] DirectTy p)
  → Env (σ ▹ x ↦ u) (Γ , x ∶ a) Δ
extend-env e t d h = env (ctxSubst-cons-extend (base e) t d)
  (λ cs → ctxSubst-cons-extend (extend e cs) (fst (h cs)) (snd (h cs)))

@0 convert : Valid Γ (has u a) → Valid Γ (types a b) → Valid Γ (has u b)
convert t e = valid (TyConv (now t) (cast (now e)))
  (λ cs → TyConv (later t cs) (cast (later e cs)))

@0 type-trans : Valid Γ (types a b) → Valid Γ (types b c) → Valid Γ (types a c)
type-trans p q = valid (transitive (now p) (now q))
  (λ cs → transitive (later p cs) (later q cs))

@0 term-trans : Valid Γ (equal a u v) → Valid Γ (equal a v w) → Valid Γ (equal a u w)
term-trans p q = valid (chain-term (now p) (now q))
  (λ cs → chain-term (later p cs) (later q cs))

@0 discharge : ∀ {g} → Valid Γ (under a u v g) → Valid Γ (equal a u v) → Valid Γ g
discharge p q = valid (now p (now q)) (λ cs → later p cs (later q cs))

@0 run-branch : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {a u v g}
  → Valid Γ (under a u v g) → CtxSubst σ Γ Δ
  → TermEq Δ (substType σ a) (substTerm σ u) (substTerm σ v)
  → Holds Δ (apply σ g)
run-branch p cs eq = later p cs eq

@0 type-sym : Valid Γ (types a b) → Valid Γ (types b a)
type-sym p = valid (symmetric (now p)) (λ cs → symmetric (later p cs))

@0 term-sym : Valid Γ (equal a u v) → Valid Γ (equal a v u)
term-sym p = valid (reverse-term (now p)) (λ cs → reverse-term (later p cs))

-- A Prop annotation alone never licenses this rule. All three typing
-- judgments must remain valid in the target context.
@0 irrelevant : ∀ {Γ : Context α} {s : Sort α} {A u v}
  → isPropSort s ≡ True → Valid Γ (has A (sortType s))
  → Valid Γ (has u (El s A)) → Valid Γ (has v (El s A))
  → Valid Γ (equal (El s A) u v)
irrelevant {s = s} {A} prop kind l r = valid (proofs (now kind) (now l) (now r) prop)
  (λ { {σ = σ} {Δ} cs →
    proofs (transport (λ a → Δ ⊢ substTerm σ A ∶ a) (subst-sortType σ s) (later kind cs))
      (later l cs) (later r cs) (trans (substSort-preserves-prop σ s) prop) })
