{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CoreTypingMetatheory using (DirectTy)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substType-id)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (CtxSubst)
open import Agda.Core.Metatheory.BinderTransport using (identity)
open import Agda.Core.Metatheory.LocalSubstitution using (NeedsTerm; TyTerm-local)

import Agda.Core.Metatheory.WeakeningImages as W

module Agda.Core.Metatheory.LocalContraction
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 x : Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

-- The two extensions share the same substitution. A definition
-- additionally requires preservation of the equation for x.
@0 bind-stable : W.Stable Γ u a →
  CtxSubst (idSubst (singScope Γ) ▹ x ↦ u) (Γ , x ∶ a) Γ
bind-stable {Γ = Γ} {u} {a} h =
  W.extend (identity Γ) (transport (W.Stable Γ u) (sym (substType-id (singScope Γ) a)) h)

@0 define-stable : W.Stable Γ u a →
  CtxSubst (idSubst (singScope Γ) ▹ x ↦ u) (CtxLet Γ x u a) Γ
define-stable {Γ = Γ} {u} {a} {x} h =
  let σ = idSubst (singScope Γ)
      p = substTerm-id (singScope Γ) u
      i = transport (W.Stable Γ u) (sym (substType-id (singScope Γ) a)) h
  in W.define-as (identity Γ) (sym p) i

@0 bind-var : (arg : Γ ⊢ u ∶ a) → DirectTy arg →
  CtxSubst (idSubst (singScope Γ) ▹ x ↦ u) (Γ , x ∶ a) Γ
bind-var arg h = bind-stable (W.direct arg h)

@0 define : (arg : Γ ⊢ u ∶ a) → DirectTy arg →
  CtxSubst (idSubst (singScope Γ) ▹ x ↦ u) (CtxLet Γ x u a) Γ
define arg h = define-stable (W.direct arg h)

@0 beta-stable : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} {b : Type (α ▸ x)}
  (arg : W.Stable Γ u a) (body : Γ , x ∶ a ⊢ v ∶ b) →
  NeedsTerm (idSubst (singScope Γ) ▹ x ↦ u) Γ body →
  Γ ⊢ substTerm (idSubst (singScope Γ) ▹ x ↦ u) v ∶ substTop (singScope Γ) u b
beta-stable arg body k = TyTerm-local (bind-stable arg) body k

@0 zeta-stable : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} {b : Type (α ▸ x)}
  (arg : W.Stable Γ u a) (body : CtxLet Γ x u a ⊢ v ∶ b) →
  NeedsTerm (idSubst (singScope Γ) ▹ x ↦ u) Γ body →
  Γ ⊢ substTerm (idSubst (singScope Γ) ▹ x ↦ u) v ∶ substTop (singScope Γ) u b
zeta-stable arg body k = TyTerm-local (define-stable arg) body k

@0 beta : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} {b : Type (α ▸ x)}
  (arg : Γ ⊢ u ∶ a) (body : Γ , x ∶ a ⊢ v ∶ b) →
  DirectTy arg → NeedsTerm (idSubst (singScope Γ) ▹ x ↦ u) Γ body →
  Γ ⊢ substTerm (idSubst (singScope Γ) ▹ x ↦ u) v ∶ substTop (singScope Γ) u b
beta arg body h k = beta-stable (W.direct arg h) body k

@0 zeta : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} {b : Type (α ▸ x)}
  (arg : Γ ⊢ u ∶ a) (body : CtxLet Γ x u a ⊢ v ∶ b) →
  DirectTy arg → NeedsTerm (idSubst (singScope Γ) ▹ x ↦ u) Γ body →
  Γ ⊢ substTerm (idSubst (singScope Γ) ▹ x ↦ u) v ∶ substTop (singScope Γ) u b
zeta arg body h k = zeta-stable (W.direct arg h) body k
