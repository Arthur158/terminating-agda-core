{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (substTerm-subToSubst; substType-subToSubst-gen; lookup-subToSubst)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile; StableType; module General)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.MobileContext using (Entries)
import Agda.Core.Metatheory.IntrinsicLets as L
import Agda.Core.Metatheory.IntrinsicApplication as A

module Agda.Core.Metatheory.MobileFamilies
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

private
  @0 as-image : ∀ {p : α ⊆ β} {Δ : Context β} (r : Singleton α) (u : Term α) (a : Type α) →
    Δ ⊢ⁱ weakenTerm p u ∶ weakenType p a →
    Δ ⊢ⁱ substTerm (subToSubst r p) u ∶ substType (subToSubst r p) a
  as-image {p = p} {Δ} r u a d =
    transport (λ t → Δ ⊢ⁱ t ∶ substType (subToSubst r p) a) (sym (substTerm-subToSubst r p u))
      (transport (λ b → Δ ⊢ⁱ weakenTerm p u ∶ b)
        (sym (substType-subToSubst-gen (lookup-subToSubst r p) a)) d)

-- Only the images of the source variables need formation. No evidence
-- is needed for additional declarations in the weakening target.
@0 environment : ∀ {p : α ⊆ β} {Γ Δ} → Entries Γ → CtxWk p Γ Δ →
  L.Env (subToSubst (singScope Γ) p) Γ Δ
environment {p = p} {Γ} {Δ} e cw = images , L.weakening-law cw
  where
  @0 images : ∀ {@0 w} (k : w ∈ _) →
    Δ ⊢ⁱ lookupSubst (subToSubst (singScope Γ) p) w k ∶
      substType (subToSubst (singScope Γ) p) (lookupVar Γ (⟨ w ⟩ k))
  images {w} k = let i = ⟨ w ⟩ k in
    as-image {p = p} (singScope Γ) (TVar i) (lookupVar Γ i) (General.variable′ i (e i) cw)

@0 mobile : ∀ {Γ : Context α} {u a} → Entries Γ → L.Stable Γ u a → Mobile Γ u a
mobile {Γ = Γ} {u} {a} e h {Δ = Δ} {p} cw =
  let r = singScope Γ
  in transport (λ v → Δ ⊢ⁱ v ∶ weakenType p a) (substTerm-subToSubst r p u)
    (transport (λ b → Δ ⊢ⁱ substTerm (subToSubst r p) u ∶ b)
      (substType-subToSubst-gen (lookup-subToSubst r p) a)
      (h (environment e cw)))

-- A family handles every admissible substitution. Its argument need
-- only be typed in weakenings, even when the body uses let equations.
@0 result : ∀ {@0 x} {Γ : Context α} {Ξ a v} {c : Type (α ▸ x)} →
  Entries Γ → A.Site Γ x a v Ξ → A.Family Ξ c → Mobile Γ v a →
  StableType Γ (substTop {t = Type} {x = x} (singScope Γ) v c)
StableType.at-type (result {x = x} {Γ} {a = a} {v} {c} e site cod m) {Δ = Δ} {p} cw =
  let r = singScope Γ
      ty = substType-subToSubst-gen {σ = subToSubst r p} {p = p} (lookup-subToSubst r p)
      arg = as-image {p = p} r v a (m cw)
  in transport (Formed Δ) (ty (substTop {t = Type} {x = x} r v c))
    (A.instantiate {c = c} site cod (environment e cw) arg)

@0 apply : ∀ {Γ : Context α} {x q a s u v} {b : Type (α ▸ x)} →
  Entries Γ → A.Family (Γ , x ∶ a) b →
  Mobile Γ u (El s (TPi q x a b)) → Mobile Γ v a →
  Mobile Γ (TApp u v) (substTop (singScope Γ) v b)
apply {x = x} {v = v} {b} e cod f m = General.apply {x = x} {b = b}
  (result {x = x} {v = v} {c = b} e A.argument cod m) f m

@0 let-in : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} {b : Type (α ▸ x)} →
  Entries Γ → A.Family (CtxLet Γ x u a) b →
  Mobile Γ u a → Mobile (CtxLet Γ x u a) v b →
  Mobile Γ (TLet x u v) (substTop (singScope Γ) u b)
let-in {x = x} {u} {b = b} e cod m body = General.let-in′ {x = x} {b = b}
  (result {x = x} {v = u} {c = b} e A.binding cod m) m body
