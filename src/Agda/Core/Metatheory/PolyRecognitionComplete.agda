{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter using (synEqType; synEqSort; synEqTerm)
open import Agda.Core.Metatheory.LevelFamilies using (Universe; small; large; slot-type; Expr; var; z; up; mx)
open import Agda.Core.Metatheory.PolyFamilies using (Poly; lev; set-at; ref; arr; sort-of)
open import Agda.Core.Metatheory.PolyChecking using (Code; as-level; as-type; Body; use; lam; annotated-body; app; call-code; shape; count)
open import Agda.Core.Metatheory.PolyRecognition
open import Agda.Core.Metatheory.ParallelReduction using (decNamesIn-refl)

module Agda.Core.Metatheory.PolyRecognitionComplete
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u l v : Term α
  @0 a : Type α
  @0 s : Sort α
  @0 n : Nat

-- Recognition may reconstruct a different proof of the same membership.
@0 Hit : ∀ {A : Set} → Maybe A → Set
Hit {A} m = Σ[ p ∈ A ] m ≡ Just p

private
  @0 self-level : Expr Γ l → synEqTerm l l ≡ Just (Erased refl)
  self-level z = refl
  self-level (var {i} _) rewrite decNamesIn-refl i = refl
  self-level (up h) rewrite self-level h = refl
  self-level (mx h r) rewrite self-level h | self-level r = refl

  @0 self-sort : Universe Γ s → synEqSort s s ≡ Just (Erased refl)
  self-sort large = refl
  self-sort (small p) rewrite self-level p = refl

  @0 level-entry : a ≡ levelType → Hit (synEqType a levelType)
  level-entry refl = _ , refl

  @0 type-entry : Expr Γ l → a ≡ sortType (STyp l) → Hit (synEqType a (sortType (STyp l)))
  type-entry h refl rewrite self-level h | self-level h = _ , refl

@0 expressions : Expr Γ l → Hit (expression Γ l)
expressions z = _ , refl
expressions (var h) rewrite snd (level-entry (slot-type h)) = _ , refl
expressions (up p) rewrite snd (expressions p) = _ , refl
expressions (mx p q) rewrite snd (expressions p) | snd (expressions q) = _ , refl

@0 families : ∀ {n} → Poly Γ a n → Hit (family Γ a)
families lev = _ , refl
families (set-at p) rewrite snd (expressions p) | self-level p = _ , refl
families (ref p e) rewrite snd (expressions p) | snd (type-entry p e) = _ , refl
families h@(arr p q) rewrite snd (families p) | snd (families q) | self-sort (sort-of h) = _ , refl

@0 codes : Code Γ v a → Hit (code Γ v a)
codes (as-level p) rewrite snd (expressions p) = _ , refl
codes (as-type p) with sort-of p
... | small h rewrite self-level h | snd (families p) = _ , refl

private
  @0 names : (x : Name) → binder x x ≡ True ⟨ refl ⟩
  names x with binder x x
  ... | True ⟨ refl ⟩ = refl
  ... | False ⟨ no ⟩ = case no refl of λ ()

  @0 quantities : (q : Qty) → decQty q q ≡ True ⟨ refl ⟩
  quantities Q0 = refl
  quantities QOmega = refl

  @0 self-type : Poly Γ a n → same a a ≡ Just (Erased refl)
  self-type lev = refl
  self-type (set-at p) rewrite self-level p | self-level p = refl
  self-type (ref {i = i} p _) rewrite self-level p | decNamesIn-refl i = refl
  self-type h@(arr {x = x} {q} p r) rewrite names x | quantities q | self-sort (sort-of h)
    | self-type p | self-type r = refl

-- Bare lambdas are checkable only. An annotation restores synthesis.
@0 CanInfer : Term α → Set
CanInfer (TLam _ _) = ⊥
CanInfer _ = ⊤

@0 Ready : Body Γ u a n → Set
Ready (use _) = ⊤
Ready (lam _ t) = Ready t
Ready (annotated-body t) = Ready t
Ready (app {u = u} f t _) = CanInfer u × (Ready f × Ready t)
Ready (call-code {u = u} f _) = CanInfer u × Ready f

@0 Finds : (Γ : Context α) (u : Term α) (a : Type α) → Set
Finds Γ u a = Σ[ t ∈ At Γ u a ] infer-body Γ u ≡ Just (a , t)

open import Agda.Core.Metatheory.TypeSchemes using (pi)
open import Agda.Core.Metatheory.PolyChecking using (arity)

private
  @0 function : ∀ {Γ : Context α} {x q a u} {b : Type (α ▸ x)} →
    Finds Γ u (pi q a b) →
    Σ[ f ∈ Body Γ u (pi q a b) (suc (arity b)) ]
      infer-body Γ u ≡ Just (pi q a b , suc (arity b) , f)
  function ((n , f) , e) with count (shape f)
  ... | refl = f , e

@0 synthesis : (t : Body Γ u a n) → CanInfer u → Ready t → Finds Γ u a
@0 checking : (t : Body Γ u a n) → Ready t → Hit (check-body Γ u a)

synthesis (use p) _ _ rewrite snd (families p) = _ , refl
synthesis (lam _ _) () _
synthesis (annotated-body t) _ r rewrite snd (checking t r) = _ , refl
synthesis (call-code f p) _ (h , r)
  rewrite snd (function (synthesis f h r)) | self-sort (sort-of (shape f)) | snd (codes p) = _ , refl
synthesis {Γ = Γ} (app {a = a} {v = v} f t p) _ (h , r , s)
  rewrite snd (function (synthesis f h r)) | self-sort (sort-of (shape f)) with code Γ v a
... | Just _ = _ , refl
... | Nothing rewrite snd (checking t s) | snd (families p) = _ , refl

checking t@(lam {x = x} p b) r rewrite names x | self-sort (sort-of (shape t))
  | snd (families p) | snd (checking b r) = _ , refl
checking t@(use _) r rewrite snd (synthesis t tt r) | self-type (shape t) = _ , refl
checking t@(annotated-body _) r rewrite snd (synthesis t tt r) | self-type (shape t) = _ , refl
checking t@(app _ _ _) r rewrite snd (synthesis t tt r) | self-type (shape t) = _ , refl
checking t@(call-code _ _) r rewrite snd (synthesis t tt r) | self-type (shape t) = _ , refl

open import Agda.Core.Metatheory.SimpleRecognition using (project)

@0 infer-complete : (ρ : TCEnv) (t : Body Γ u a n) → CanInfer u → Ready t →
  project (infer ρ Γ u) ≡ Just (runTCM (inferType Γ u) ρ)
infer-complete {Γ = Γ} {u} ρ t h r rewrite infer-exact ρ Γ u | snd (synthesis t h r) = refl

@0 check-complete : (ρ : TCEnv) (t : Body Γ u a n) → Ready t →
  project (check ρ Γ u a) ≡ Just (runTCM (checkType Γ u a) ρ)
check-complete {Γ = Γ} {u} {a} ρ t r rewrite check-exact ρ Γ u a | snd (checking t r) = refl

import Agda.Core.Metatheory.SimpleFormation as F
import Agda.Core.Metatheory.SimpleRecognition as S
open import Agda.Core.Metatheory.PolyChecking using (Chain)

-- Extend any previously recognized spine. The preferred body route
-- might also succeed, so the two paths need not return the same proof.
@0 extend-hit : ∀ {Γ : Context α} {x q s u v a n} {b : Type (α ▸ x)}
  {f : Chain Γ u (El s (TPi q x a b)) (suc n)} →
  spine Γ u ≡ Just (_ , suc n , f) → Hit (offer Γ v a) → Hit (spine Γ (TApp u v))
extend-hit {Γ = Γ} {u = u} {v} e h with infer-body Γ (TApp u v)
... | Just _ = _ , refl
... | Nothing rewrite e | snd h = _ , refl

import Agda.Core.Metatheory.SimpleAccess as Access

@0 input-hit : Access.Input Γ v → Hit (offer Γ v levelType)
input-hit {Γ = Γ} p rewrite S.input-ok {Γ = Γ} p = _ , refl

@0 level-hit : F.Local Γ → F.Fragment v → Hit (offer Γ v levelType)
level-hit {Γ = Γ} g p = input-hit {Γ = Γ} (Access.local-input g p)

@0 computed-complete : ∀ {Γ : Context α} {x q u v n} {b : Type (α ▸ x)} →
  (ρ : TCEnv) (t : Body Γ u (pi q levelType b) (suc n)) →
  CanInfer u → Ready t → Access.Input Γ v →
  project (infer ρ Γ (TApp u v)) ≡ Just (runTCM (inferType Γ (TApp u v)) ρ)
computed-complete {Γ = Γ} {u = u} {v} ρ t h r p
  = trans (infer-exact ρ Γ (TApp u v)) (cong (λ m → runTCM (inferType Γ (TApp u v)) ρ <$ m) (snd hit))
  where
  @0 hit : Hit (spine Γ (TApp u v))
  hit with infer-body Γ (TApp u v)
  ... | Just _ = _ , refl
  ... | Nothing rewrite snd (function (synthesis t h r)) | snd (input-hit {Γ = Γ} p) = _ , refl

@0 level-complete : ∀ {Γ : Context α} {x q u v n} {b : Type (α ▸ x)} →
  (ρ : TCEnv) (t : Body Γ u (pi q levelType b) (suc n)) →
  CanInfer u → Ready t → F.Local Γ → F.Fragment v →
  project (infer ρ Γ (TApp u v)) ≡ Just (runTCM (inferType Γ (TApp u v)) ρ)
level-complete ρ t h r g p = computed-complete ρ t h r (Access.local-input g p)
