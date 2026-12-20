{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.PolyFamilies using (Poly; Residual; instantiate; valid; more)
open import Agda.Core.Metatheory.PolyImages using (Image; Env; push; extend; identity)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk; ctxWk-refl; weakenType-substTop)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (weakenType-id; weakenType-subst; weakenTerm-subst; substType-id)
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.PolyResidual
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β γ : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 Θ : Context γ
  @0 a : Type α
  @0 n : Nat

-- Retain the source telescope after substitution, in every weakening
-- of the target context. The substituted syntax need not be Poly.
@0 Stable : Context α → Type α → Nat → Set
Stable {α} Γ a n = ∀ {@0 β} {Δ : Context β} {p : α ⊆ β} →
  CtxWk p Γ Δ → Residual Δ (weakenType p a) n

@0 current : Stable Γ a n → Residual Γ a n
current {Γ = Γ} {a} {n} r = transport (λ b → Residual Γ b n) (weakenType-id a) (r (ctxWk-refl Γ))

@0 weakened-env : ∀ {σ : α ⇒ β} {p : β ⊆ γ} → CtxWk p Δ Θ →
  Env σ Γ Δ → Env (weakenSubst p σ) Γ Θ
weakened-env {Γ = Γ} {σ = σ} {p} cw h {w} k =
  transport (Image _ _) (weakenType-subst p σ (lookupVar Γ (⟨ w ⟩ k)))
    (transport (λ u → Image _ u (weakenType p (substType σ (lookupVar Γ (⟨ w ⟩ k)))))
      (weakenTerm-subst p σ (TVar (⟨ w ⟩ k))) (push cw (h k)))

@0 substitute : ∀ {σ : α ⇒ β} → Env σ Γ Δ → Poly Γ a n → Stable Δ (substType σ a) n
substitute {Γ = Γ} {a = a} {n} {σ} h t {Δ = Θ} {p} cw =
  transport (λ b → Residual Θ b n) (sym (weakenType-subst p σ a))
    (instantiate {σ = weakenSubst p σ} (weakened-env {Γ = Γ} {σ = σ} cw h) t)

@0 close-let : ∀ {Γ : Context α} {x u a n} {b : Type (α ▸ x)} →
  Image Γ u a → Poly (CtxLet Γ x u a) b n → Stable Γ (substTop (singScope Γ) u b) n
close-let {Γ = Γ} {x} {u} {a} h t =
  let σ = idSubst (singScope Γ)
      m = transport (Image Γ u) (sym (substType-id (singScope Γ) a)) h
  in substitute {Γ = CtxLet Γ x u a} {σ = σ ▹ x ↦ u}
    (extend {Γ = Γ} {a = a} {x = x} {σ = σ} (identity Γ) m) t

private
  @0 resume-at : ∀ {Γ : Context α} {x q s a n v} {b : Type (α ▸ x)} →
    Residual Γ (El s (TPi q x a b)) (suc n) → Image Γ v a →
    Residual Γ (substTop (singScope Γ) v b) n
  resume-at (more _ _ k) m = k _ m

@0 apply-stable : ∀ {Γ : Context α} {x q s a n v} {b : Type (α ▸ x)} →
  Stable Γ (El s (TPi q x a b)) (suc n) → Image Γ v a →
  Stable Γ (substTop (singScope Γ) v b) n
apply-stable {Γ = Γ} {x} {n = n} {v} {b} r m {Δ = Δ} {p} cw =
  transport (λ a → Residual Δ a n)
    (sym (weakenType-substTop {x = x} p (singScope Γ) (singScope Δ) v b))
    (resume-at (r cw) (push cw m))

open import Agda.Core.Metatheory.PolyFamilies using (initial)
open import Agda.Core.Metatheory.PolySubstitution using (wk-poly)

@0 start-stable : Poly Γ a n → Stable Γ a n
start-stable p cw = initial (wk-poly cw p)
