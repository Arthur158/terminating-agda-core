{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-substTop; substType-weaken-drop)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substType-id)
open import Agda.Core.Metatheory.PolyMobileChain using (Run; Supply; consume)
open import Agda.Core.Metatheory.PolyRunLet using (top; variable-run; let-run)
open import Agda.Core.Metatheory.PolyResidual using (Stable; current; apply-stable)
open import Agda.Core.Metatheory.PolyFamilies using (Residual; more)
open import Agda.Core.Metatheory.PolyImages using (Image)
open import Agda.Core.Metatheory.PolyComputedArguments using (Offer)
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.PolyReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u v : Term α
  @0 a : Type α
  @0 n : Nat

-- A worker check can be replayed before domain formation is available.
-- The resulting image is conditional on that formation witness.
@0 Pending : Context α → Term α → Type α → Set
Pending Γ v a = I.Formed Γ a → Image Γ v a

@0 replay : (ρ : TCEnv) → Offer Γ v a → Maybe (Pending Γ v a)
replay {Γ = Γ} {v} {a} ρ h with runTCM (checkTypeF {{fl = tcFuel ρ}} Γ v a) ρ in e
... | Left _ = Nothing
... | Right _ = Just (λ w → snd (h w (tcFuel ρ) ρ e))

private
  @0 domain : ∀ {Γ : Context α} {x s q a n} {b : Type (α ▸ x)} →
    Residual Γ (El s (TPi q x a b)) (suc n) → I.Formed Γ a
  domain (more _ w _) = w

-- Both components refer to the same type and remaining arity. The
-- second component lives outside the binder, after substitution.
@0 Pairing : Set → Context α → Context β → (β ⇒ α) → Term β → Type β → Nat → Set
Pairing P Γ Δ σ f b n =
  (P → Run Δ f b n) × (P → Stable Γ (substType σ b) n)

@0 advance : ∀ {P : Set} {σ : β ⇒ α} {x s q a n f v} {b : Type (β ▸ x)} →
  Pairing P Γ Δ σ f (El s (TPi q x a b)) (suc n) →
  Supply Δ v a → Pending Γ (substTerm σ v) (substType σ a) →
  Pairing P Γ Δ σ (TApp f v) (substTop (singScope Δ) v b) n
advance {Γ = Γ} {Δ} {σ = σ} {x} {n = n} {v = v} {b} (h , r) k m =
  (λ p → consume (h p) k) , λ p →
    let t = r p
        im = m (domain (current t))
        e = substType-substTop {x = x} σ (singScope Δ) (singScope Γ) v b
    in transport (λ z → Stable Γ z n) (sym e) (apply-stable t im)

@0 Local : (Γ : Context α) (x : Name) (u : Term α) → Type α → Nat →
  Term (α ▸ x) → Type (α ▸ x) → Nat → Set
Local Γ x u a i = Pairing (Stable Γ a i) Γ (CtxLet Γ x u a) (idSubst (singScope Γ) ▹ x ↦ u)

opaque
  unfolding ScopeThings
  @0 start : (Γ : Context α) (x : Name) (u : Term α) (a : Type α) (n : Nat) →
    Local Γ x u a n (TVar (⟨ x ⟩ inHere)) (weakenType (subBindDrop subRefl) a) n
  start Γ x u a n =
    let e = trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) u a)
                  (substType-id (singScope Γ) a)
    in (λ p → variable-run (top Γ x u a n p)) ,
       (λ p → transport (λ z → Stable Γ z n) (sym e) p)

@0 close : ∀ {Γ : Context α} {x u a i n} {v : Term (α ▸ x)} {b} →
  Run Γ u a i → Local Γ x u a i v b n →
  Run Γ (TLet x u v) (substTop (singScope Γ) u b) n
close f (h , r) = let-run f h (λ _ → r)
