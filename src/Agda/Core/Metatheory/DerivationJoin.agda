{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substType-id)
open import Agda.Core.Metatheory.ReductionSubst using (Law)
open import Agda.Core.Metatheory.IntrinsicLets using (define-law)
open import Agda.Core.Metatheory.IntrinsicApplication using (direct)
open import Agda.Core.Metatheory.TraceJoin using (Pair; leaf; image; assemble)
open import Agda.Core.Metatheory.StableConversion using (TypeEq; chain; reverse-join; same)
open import Agda.Core.Metatheory.DependentTransport using (same-type)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Metatheory.Regularity using (check-valid)

module Agda.Core.Metatheory.DerivationJoin
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b c : Type α

@0 compose : Pair Γ a b → Pair Γ b c → Pair Γ a c
compose (p , j) (q , k) = trans p q , chain j k

@0 reverse-pair : Pair Γ a b → Pair Γ b a
reverse-pair (p , j) = sym p , reverse-join j

-- Recover an earlier type across an arbitrary sequence of casts and
-- lets. The context can change at each let. Keep the two searches
-- independent so they need never agree on the types of bound values.
@0 Origin : Context α → Type α → Set
Origin {α} Γ b = Σ[ a ∈ Type α ] Pair Γ a b

@0 scan : ∀ {σ : α ⇒ β} {Γ Δ u b} → Law σ Γ Δ → Γ ⊢ u ∶ b →
  Maybe (Origin Δ (substType σ b))
scan {σ = σ} {Δ = Δ} {b = b} h (TyConv {a = a} d cv) = do
  j ← leaf cv
  c , k ← scan h d
  Just (c , compose {Γ = Δ} {c} {substType σ a} {substType σ b} k (image {σ = σ} {a = a} {b} h j))
scan {σ = σ} {Γ} {Δ} {TLet x u _} h (TyLet {a = a} {b = b} t d) = do
  c , j ← scan (define-law {x = x} {σ} {Γ} {Δ} {a} {u} h) d
  Just (c , transport (Pair Δ c) (sym (direct {x = x} σ (singScope Γ) u b)) j)
scan {σ = σ} {b = b} h _ = Just (substType σ b , refl , same)

@0 origin : Γ ⊢ u ∶ b → Maybe (Origin Γ b)
origin {Γ = Γ} {b = b} d = do
  c , j ← scan law d
  Just (c , transport (Pair Γ c) (substType-id s b) j)
  where
  s = singScope Γ
  @0 law : Law (idSubst s) Γ Γ
  law {w} k v eq = Right (k , substTerm-id s (TVar (⟨ w ⟩ k)) ,
    trans eq (cong Just (sym (substTerm-id s v))))

@0 compare-types : Γ ⊢ u ∶ a → Γ ⊢ v ∶ b → WfType Γ a → WfType Γ b → Maybe (TypeEq Γ a b)
compare-types {Γ = Γ} {a = a} {b = b} d e l r = do
  x , j ← origin d
  y , k ← origin e
  Erased refl ← same-type x y
  Just (assemble l r (compose {Γ = Γ} {a} {x} {b} (reverse-pair {Γ = Γ} {x} {a} j) k))

@0 checks : ∀ (ρ τ : TCEnv) (Γ : Context α) (u v : Term α)
  {a b} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ v ∶ b} →
  runTCM (checkType Γ u a) ρ ≡ Right d →
  runTCM (checkType Γ v b) τ ≡ Right e → Maybe (TypeEq Γ a b)
checks ρ τ Γ u v {d = d} {e} i j =
  compare-types d e (check-valid {env = ρ} {d = d} i) (check-valid {env = τ} {d = e} j)
