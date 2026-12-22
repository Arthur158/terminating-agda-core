{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.ComputedSyntax using (same-sort)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (successor; maximum-level)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile; StableType; StableKind; stable; stable-kind)
open import Agda.Core.Metatheory.CoreSubjectReduction using (subst-sortType; substSort-piSort)
open import Agda.Core.Metatheory.TypeReadback using (align; mobile-formation)
import Agda.Core.Metatheory.MobileFormation as M
import Agda.Core.Metatheory.MobileImages as B

module Agda.Core.Metatheory.MobileInstantiation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

-- Inspect the open level first. Its image may be a computation whose
-- typing is available only through the original argument derivation.
@0 level : (σ : α ⇒ β) (Δ : Context β) → B.Table σ Δ → (l : Term α) →
  Maybe (M.LevelImage Δ (substTerm σ l))
level σ Δ tab (TLSuc l) = do
  M.image m ← level σ Δ tab l
  Just (M.image (λ cw → successor (m cw)))
level σ Δ tab (TLMax l k) = do
  M.image m ← level σ Δ tab l
  M.image n ← level σ Δ tab k
  Just (M.image (λ cw → maximum-level (m cw) (n cw)))
level σ Δ tab l with B.recover {σ = σ} tab l levelType
... | Just (B.witness m) = Just (M.image m)
... | Nothing = M.level Δ (substTerm σ l)

@0 kinds : (σ : α ⇒ β) (Δ : Context β) → B.Table σ Δ → (s : Sort α) →
  Maybe (StableKind Δ (substSort σ s))
kinds σ Δ tab (STyp l) = do
  M.image m ← level σ Δ tab l
  Just (stable-kind λ cw → let t , n , h = m cw in n , t , h)
kinds σ Δ tab (SProp l) = do
  M.image m ← level σ Δ tab l
  Just (stable-kind λ cw → let t , n , h = m cw in n , t , h)
kinds σ Δ tab (SSSet l) = do
  M.image m ← level σ Δ tab l
  Just (stable-kind λ cw → let t , n , h = m cw in n , t , h)
kinds σ Δ tab s = M.kinds Δ (substSort σ s)

private
  @0 arrow : ∀ {@0 x} (σ : α ⇒ β) (Δ : Context β) (q : Qty)
    (a : Type α) (b : Type (α ▸ x)) →
    StableType Δ (substType σ a) →
    StableType (Δ , x ∶ substType σ a) (substType (liftBindSubst σ) b) →
    StableKind Δ (substSort σ (piSort (typeSort a) (typeSort b))) →
    StableType Δ (substType σ (El (piSort (typeSort a) (typeSort b)) (TPi q x a b)))
  arrow {x = x} σ Δ q (El s u) (El k v) d c j
    rewrite substSort-piSort {x = x} σ s k = M.arrow {x = x} {q} d c j

-- The certificate returned here is valid in every weakening of Δ.
-- Variable images used as types must still pass the boundary check.
@0 instantiate : (σ : α ⇒ β) (Δ : Context β) → B.Table σ Δ → (c : Type α) →
  Maybe (StableType Δ (substType σ c))
instantiate σ Δ tab (El s (TSort k)) = do
  Erased refl ← same-sort s (sucSort k)
  h ← kinds σ Δ tab k
  Just (transport (StableType Δ) (sym (subst-sortType σ k)) (M.sort-code h))
instantiate σ Δ tab (El s (TPi q x a b)) = do
  let k = piSort {x = x} (typeSort a) (typeSort b)
  Erased refl ← same-sort s k
  h ← kinds σ Δ tab k
  d ← instantiate σ Δ tab a
  c ← instantiate (liftBindSubst σ) (Δ , x ∶ substType σ a) (B.lift σ Δ a tab) b
  Just (arrow σ Δ q a b d c h)
instantiate σ Δ tab (El s t) with B.recover {σ = σ} tab t (sortType (substSort σ s))
... | Nothing = M.recognize Δ (substType σ (El s t))
... | Just (B.witness m) = do
  ok ← align (boundary (substType σ (El s t)))
  Just (stable (mobile-formation {s = substSort σ s} {u = substTerm σ t} ok m))

-- Application and let share the same result substitution. Retain the
-- existing recognizer for outputs that are already easy to form.
@0 result : ∀ {@0 x} {Γ : Context α} {v a} → Mobile Γ v a → (c : Type (α ▸ x)) →
  Maybe (StableType Γ (substTop {t = Type} {x = x} (singScope Γ) v c))
result {x = x} {Γ} {v} {a} m c with M.recognize Γ (substTop (singScope Γ) v c)
... | Just f = Just f
... | Nothing = instantiate (idSubst (singScope Γ) ▹ x ↦ v) Γ (B.single {x = x} {a = a} m) c
