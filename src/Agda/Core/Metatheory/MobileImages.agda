{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.ComputedSyntax using (same-type)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk; ctxWk-refl; ctxWk-extend)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ctxWk-comp)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (weakenTerm-comp; weakenType-comp; weakenTerm-id; weakenType-id;
   weakenTerm-subst; lookupSubst-cons-there-c)

module Agda.Core.Metatheory.MobileImages
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 v : Term α
  @0 a : Type α

-- Evidence is indexed by the exact substitution image. Its assigned
-- type travels with it and must match the type requested at each use.
record Entry (Γ : Context α) (v : Term α) : Set where
  constructor entry
  field
    @0 assigned : Type α
    @0 mobile : Mobile Γ v assigned

@0 Table : α ⇒ β → Context β → Set
Table {α} σ Δ = ∀ {@0 w} (k : w ∈ α) → Maybe (Entry Δ (lookupSubst σ w k))

@0 push : ∀ {Γ : Context α} {Δ : Context β} {p : α ⊆ β} {v} →
  CtxWk p Γ Δ → Entry Γ v → Entry Δ (weakenTerm p v)
push {Δ = Δ} {p} {v} cw (entry a h) = entry (weakenType p a) later
  where
  @0 later : Mobile Δ (weakenTerm p v) (weakenType p a)
  later {p = q} dw rewrite weakenTerm-comp p q v | weakenType-comp p q a = h (ctxWk-comp cw dw)

@0 now : Mobile Γ v a → Γ ⊢ⁱ v ∶ a
now {Γ = Γ} {v} {a} h =
  transport (λ b → Γ ⊢ⁱ v ∶ b) (weakenType-id a)
    (transport (λ t → Γ ⊢ⁱ t ∶ weakenType subRefl a) (weakenTerm-id v) (h (ctxWk-refl Γ)))

-- Keep the full weakening proof when a caller must cross more binders.
record Witness (Γ : Context α) (v : Term α) (a : Type α) : Set where
  constructor witness
  field
    @0 later : Mobile Γ v a

@0 recover : ∀ {σ : α ⇒ β} {Δ : Context β} → Table σ Δ → (t : Term α) (b : Type β) →
  Maybe (Witness Δ (substTerm σ t) b)
recover tab (TVar (⟨ w ⟩ k)) b = do
  entry a h ← tab k
  Erased refl ← same-type a b
  Just (witness h)
recover _ _ _ = Nothing

@0 use : ∀ {σ : α ⇒ β} {Δ : Context β} → Table σ Δ → (t : Term α) (b : Type β) →
  Maybe (Δ ⊢ⁱ substTerm σ t ∶ b)
use {σ = σ} tab t b = do
  witness m ← recover {σ = σ} tab t b
  Just (now m)

-- Keep the assigned type computationally visible even when the
-- equality of substitution images is proved by an opaque lemma.
@0 retarget : ∀ {Γ : Context α} {u v} → u ≡ v → Entry Γ u → Entry Γ v
retarget {Γ = Γ} e (entry a h) = entry a (transport (λ t → Mobile Γ t a) e h)

opaque
  unfolding ScopeThings
  @0 single : ∀ {Γ : Context α} {x v a} → Mobile Γ v a →
    Table (idSubst (singScope Γ) ▹ x ↦ v) Γ
  single {a = a} h (Zero ⟨ IsZero refl ⟩) = Just (entry a h)
  single h (Suc n ⟨ IsSuc k ⟩) = Nothing

  -- A fresh variable is handled by ordinary lookup. Older entries
  -- shift by exactly one binder, even when the names coincide.
  @0 lift : ∀ {@0 x} (σ : α ⇒ β) (Δ : Context β) (a : Type α) →
    Table σ Δ → Table (liftBindSubst {x = x} {y = x} σ) (Δ , x ∶ substType σ a)
  lift σ Δ a tab (Zero ⟨ IsZero refl ⟩) = Nothing
  lift {x = x} σ Δ a tab {w} (Suc n ⟨ IsSuc k ⟩) =
    let j = n ⟨ k ⟩
        p = subBindDrop {y = x} subRefl
        e = trans (weakenTerm-subst p σ (TVar (⟨ w ⟩ j)))
          (sym (lookupSubst-cons-there-c {y = x} (weakenSubst p σ) (TVar (⟨ x ⟩ inHere)) w j))
    in do
      m ← tab j
      Just (retarget {Γ = Δ , x ∶ substType σ a} e (push (ctxWk-extend Δ (substType σ a)) m))

data Store (σ : α ⇒ β) (Δ : Context β) : Set where
  empty : Store σ Δ
  keep : Table σ Δ → Store σ Δ

@0 under : ∀ {@0 x} (σ : α ⇒ β) (Δ : Context β) (a : Type α) →
  Store σ Δ → Store (liftBindSubst {x = x} {y = x} σ) (Δ , x ∶ substType σ a)
under σ Δ a empty = empty
under {x = x} σ Δ a (keep tab) = keep (lift {x = x} σ Δ a tab)
