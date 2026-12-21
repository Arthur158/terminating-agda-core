{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CoreTypingMetatheory using (DirectTy)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substType-id)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (CtxSubst; ctxSubst-cons-extend; ctxSubst-cons-let)
open import Agda.Core.Metatheory.BinderTransport using (identity)
open import Agda.Core.Metatheory.LocalSubstitution using (NeedsTerm; TyTerm-local)

module Agda.Core.Metatheory.LocalContraction
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 x : Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

private
  @0 move : ∀ {Γ : Context α} {u v a b} → u ≡ v → a ≡ b → Γ ⊢ u ∶ a → Γ ⊢ v ∶ b
  move refl refl t = t

  @0 moved : ∀ {Γ : Context α} {u v a b} (p : u ≡ v) (q : a ≡ b) (t : Γ ⊢ u ∶ a) →
    DirectTy t → DirectTy (move p q t)
  moved refl refl t h = h

-- The two extensions share the same substitution. A definition
-- additionally requires preservation of the equation for x.
@0 bind-var : (arg : Γ ⊢ u ∶ a) → DirectTy arg →
  CtxSubst (idSubst (singScope Γ) ▹ x ↦ u) (Γ , x ∶ a) Γ
bind-var {Γ = Γ} {a = a} arg h =
  let q = sym (substType-id (singScope Γ) a)
  in ctxSubst-cons-extend (identity Γ) (move refl q arg) (moved refl q arg h)

@0 define : (arg : Γ ⊢ u ∶ a) → DirectTy arg →
  CtxSubst (idSubst (singScope Γ) ▹ x ↦ u) (CtxLet Γ x u a) Γ
define {Γ = Γ} {u} {a} {x} arg h =
  let σ = idSubst (singScope Γ)
      p = sym (substTerm-id (singScope Γ) u)
      q = sym (substType-id (singScope Γ) a)
      cs = ctxSubst-cons-let {x = x} {u = u} {a = a} (identity Γ)
             (move p q arg) (moved p q arg h)
  in transport (λ v → CtxSubst (σ ▹ x ↦ v) (CtxLet Γ x u a) Γ) (sym p) cs

@0 beta : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} {b : Type (α ▸ x)}
  (arg : Γ ⊢ u ∶ a) (body : Γ , x ∶ a ⊢ v ∶ b) →
  DirectTy arg → NeedsTerm (idSubst (singScope Γ) ▹ x ↦ u) Γ body →
  Γ ⊢ substTerm (idSubst (singScope Γ) ▹ x ↦ u) v ∶ substTop (singScope Γ) u b
beta arg body h k = TyTerm-local (bind-var arg h) body k

@0 zeta : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} {b : Type (α ▸ x)}
  (arg : Γ ⊢ u ∶ a) (body : CtxLet Γ x u a ⊢ v ∶ b) →
  DirectTy arg → NeedsTerm (idSubst (singScope Γ) ▹ x ↦ u) Γ body →
  Γ ⊢ substTerm (idSubst (singScope Γ) ▹ x ↦ u) v ∶ substTop (singScope Γ) u b
zeta arg body h k = TyTerm-local (define arg h) body k
