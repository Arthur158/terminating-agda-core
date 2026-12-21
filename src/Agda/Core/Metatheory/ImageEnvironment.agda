{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk; ctxWk-extend)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-weaken-drop; inBindCase-there)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (substTerm-id; substType-id; weakenTerm-subst; weakenType-subst; lookupSubst-cons-there-c)

module Agda.Core.Metatheory.ImageEnvironment
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 x : Name
  @0 a : Type α

-- Only fresh variables and weakening are required. No assumption
-- that arbitrary typed substitutions compose, or preserve let laws.
module For
  (@0 Image : ∀ {@0 α} → Context α → Term α → Type α → Set)
  (@0 variable′ : ∀ {@0 α} {Γ : Context α} i → Image Γ (TVar i) (lookupVar Γ i))
  (@0 push : ∀ {@0 α β} {Γ : Context α} {Δ : Context β} {u a} {p : α ⊆ β} →
    CtxWk p Γ Δ → Image Γ u a → Image Δ (weakenTerm p u) (weakenType p a)) where

  @0 Env : (σ : α ⇒ β) → Context α → Context β → Set
  Env {α} σ Γ Δ = ∀ {@0 w} (k : w ∈ α) →
    Image Δ (lookupSubst σ w k) (substType σ (lookupVar Γ (⟨ w ⟩ k)))

  @0 identity : (Γ : Context α) → Env (idSubst (singScope Γ)) Γ Γ
  identity Γ {w} k rewrite substTerm-id (singScope Γ) (TVar (⟨ w ⟩ k))
    | substType-id (singScope Γ) (lookupVar Γ (⟨ w ⟩ k)) = variable′ (⟨ w ⟩ k)

  opaque
    unfolding ScopeThings
    @0 extend : ∀ {σ : α ⇒ β} {v} → Env σ Γ Δ → Image Δ v (substType σ a) →
      Env (σ ▹ x ↦ v) (Γ , x ∶ a) Δ
    extend {Δ = Δ} {a = a} {x = x} {σ} {v} h m (Zero ⟨ IsZero refl ⟩) =
      transport (Image Δ v) (sym (substType-weaken-drop {x = x} σ v a)) m
    extend {Γ = Γ} {Δ = Δ} {a = a} {x = x} {σ} {v} h m {w} (Suc n ⟨ IsSuc k ⟩) =
      let j = n ⟨ k ⟩
          e = trans (sym (substType-weaken-drop {x = x} σ v (lookupVar Γ (⟨ w ⟩ j))))
                (cong (substType (σ ▹ x ↦ v)) (sym (inBindCase-there j _ _)))
      in transport (Image Δ _) e (transport (λ u → Image Δ u _)
           (sym (lookupSubst-cons-there-c {y = x} σ v w j)) (h j))

    @0 lift : ∀ {σ : α ⇒ β} → Env σ Γ Δ →
      Env (liftBindSubst σ) (Γ , x ∶ a) (Δ , x ∶ substType σ a)
    lift {β = β} {Γ = Γ} {Δ = Δ} {x = x} {a} {σ} h =
      extend {Γ = Γ} {a = a} {x = x} {σ = weakenSubst p σ} old fresh
      where
      @0 p : β ⊆ (β ▸ x)
      p = subBindDrop {y = x} subRefl
      @0 old : Env (weakenSubst p σ) Γ (Δ , x ∶ substType σ a)
      old {w} k = transport (Image _ _) (weakenType-subst p σ (lookupVar Γ (⟨ w ⟩ k)))
        (transport (λ u → Image _ u (weakenType p (substType σ (lookupVar Γ (⟨ w ⟩ k))))) (weakenTerm-subst p σ (TVar (⟨ w ⟩ k)))
          (push (ctxWk-extend Δ (substType σ a)) (h k)))
      @0 fresh : Image (Δ , x ∶ substType σ a) (TVar (⟨ x ⟩ inHere)) (substType (weakenSubst p σ) a)
      fresh = transport (Image _ _) (weakenType-subst p σ a) (variable′ (⟨ x ⟩ inHere))
