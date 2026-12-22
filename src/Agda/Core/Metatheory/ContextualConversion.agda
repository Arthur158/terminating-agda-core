{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.ReductionReplay
open import Agda.Core.Metatheory.ResumedConversion using (next; done)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations; Law)
open import Agda.Core.Metatheory.IntrinsicLets using (define-law)
open import Agda.Core.Metatheory.StableConversion using (same-head)
open import Agda.Core.Metatheory.StackReplay using (forward)

module Agda.Core.Metatheory.ContextualConversion
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v t : Term α
  @0 a : Type α
  @0 x : Name

-- These rules do not require the body or the argument to terminate.
@0 instantiate : (Γ : Context α) (t : Term α) → Term (α ▸ x) → Term α
instantiate {x = x} Γ t = substTerm (idSubst (singScope Γ) ▹ x ↦ t)

@0 zeta : (Γ : Context α) (t : Term α) (u : Term (α ▸ x)) →
  Connected Γ (TLet x t u) (instantiate Γ t u)
zeta {x = x} Γ t u =
  transport (λ v → Connected Γ (TLet x t u) (instantiate Γ v u)) (substTerm-id (singScope Γ) t)
    (prefix {t = MkState (EnvCons EnvNil x t) u []} (next refl done))

@0 beta : (Γ : Context α) (t : Term α) (u : Term (α ▸ x)) →
  Connected Γ (TApp (TLam x u) t) (instantiate Γ t u)
beta {x = x} Γ t u =
  transport (λ v → Connected Γ (TApp (TLam x u) t) (instantiate Γ v u)) (substTerm-id (singScope Γ) t)
    (prefix {t = MkState (EnvCons EnvNil x t) u []} (next refl (next refl done)))

@0 local : ∀ {Γ : Context α} {t a} {u v : Term (α ▸ x)} →
  Connected (CtxLet Γ x t a) u v → Connected Γ (TLet x t u) (TLet x t v)
local {x = x} {Γ = Γ} {t} {a} {u} {v} p =
  chain (zeta Γ t u) (chain (image e p) (reverse-edge (zeta Γ t v)))
  where
  r = singScope Γ
  @0 law : Law (idSubst r) Γ Γ
  law {w} k b h = Right (k , substTerm-id r (TVar (⟨ w ⟩ k)) ,
    trans h (cong Just (sym (substTerm-id r b))))
  @0 e : Equations (idSubst r ▹ x ↦ t) (CtxLet Γ x t a) Γ
  e = transport (λ z → Equations (idSubst r ▹ x ↦ z) (CtxLet Γ x t a) Γ) (substTerm-id r t)
    (equations (define-law {x = x} {idSubst r} {Γ} {Γ} {a} {t} law))

-- Recover the relation directly from recorded reductions on either side.
@0 same : (Γ : Context α) (u v : Term α) → Maybe (Connected Γ u v)
same Γ u v = do
  Erased refl ← same-head u v
  Just identity

@0 inspect-heads : Γ ⊢ u ≅ᵀᵐ v → Maybe (Connected Γ u v)
inspect-heads CTRefl = Just identity
inspect-heads (CTRedL h p) = chain (edge h) <$> inspect-heads p
inspect-heads (CTRedR h p) = (λ q → chain q (reverse-edge (edge h))) <$> inspect-heads p
inspect-heads {Γ = Γ} {u} {v} _ = same Γ u v

@0 inspect-terms : Γ ⊢ u ≅ v ∶ a → Maybe (Connected Γ u v)
inspect-terms CRefl = Just identity
inspect-terms (CTyRed _ p) = inspect-terms p
inspect-terms (CRedL h p) = chain (edge h) <$> inspect-terms p
inspect-terms (CRedR h p) = (λ q → chain q (reverse-edge (edge h))) <$> inspect-terms p
inspect-terms (CTypeTerm p) = inspect-heads p
inspect-terms {Γ = Γ} {u} {v} _ = same Γ u v

-- A single run of the whole elimination suffices. Evaluating the
-- head on its own or normalizing the arguments is unnecessary.
@0 observe : ∀ {σ : α ⇒ β} {Γ Δ u v w} → Connected Γ u v → Equations σ Γ Δ →
  (k : Stack β) → ReducesTo Δ (unStack k (substTerm σ u)) w →
  Result Δ (unStack k (substTerm σ u)) (unStack k (substTerm σ v))
observe p e k h = joined (_ , h , forward (contextual p e k) h)
