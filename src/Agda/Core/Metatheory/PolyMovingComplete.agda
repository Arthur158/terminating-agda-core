{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.PolyFamilies using (Poly)
open import Agda.Core.Metatheory.PolyChecking using (Code; Body)
open import Agda.Core.Metatheory.PolyRecognition

module Agda.Core.Metatheory.PolyMovingComplete
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open import Agda.Core.Metatheory.PolyRecognitionComplete
open import Agda.Core.Metatheory.SimpleRecognition using (project)
import Agda.Core.Metatheory.SimpleRecognition as S
import Agda.Core.Metatheory.PolyLevels as L

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α
  @0 n : Nat

@0 Moves : Context α → Term α → Type α → Set
Moves Γ u a = Σ[ h ∈ L.Binding Γ u a ] moving Γ u ≡ Just (a , h)

@0 moves-body : (t : Body Γ u a n) → CanInfer u → Ready t → Moves Γ u a
moves-body t c r rewrite snd (synthesis t c r) = _ , refl

-- A let at the head stays outside the ordinary body grammar as we
-- consume arguments. This selects the mobile route at every step.
@0 Returned : Context α → Term α → Type α → Set
Returned Γ u a = (infer-body Γ u ≡ Nothing) × Moves Γ u a

@0 returns : ∀ {Γ : Context α} {x u a n} {v : Term (α ▸ x)} {b} →
  Moves Γ u a → Moves (CtxLet Γ x u a) v b →
  Poly Γ (substTop (singScope Γ) u b) n →
  Returned Γ (TLet x u v) (substTop (singScope Γ) u b)
returns (_ , e) (_ , d) p rewrite e | d | snd (families p) = refl , _ , refl

private
  @0 no-body : infer-body Γ u ≡ Nothing → infer-body Γ (TApp u v) ≡ Nothing
  no-body e rewrite e = refl

@0 consume-code : ∀ {Γ : Context α} {x s q u v a n} {b : Type (α ▸ x)} →
  Returned Γ u (El s (TPi q x a b)) → Code Γ v a →
  Poly Γ (substTop (singScope Γ) v b) n →
  Returned Γ (TApp u v) (substTop (singScope Γ) v b)
consume-code {Γ = Γ} {u = u} {v} (h , _ , e) t p rewrite no-body {Γ = Γ} {u} {v} h | e | snd (codes t) | snd (families p) = refl , _ , refl

@0 consume-body : ∀ {Γ : Context α} {x s q u v a n m} {b : Type (α ▸ x)} →
  Returned Γ u (El s (TPi q x a b)) → (t : Body Γ v a m) → Ready t →
  Poly Γ (substTop (singScope Γ) v b) n →
  Returned Γ (TApp u v) (substTop (singScope Γ) v b)
consume-body {Γ = Γ} {u = u} {v} {a} (h , _ , e) t r p
  rewrite no-body {Γ = Γ} {u} {v} h | e | snd (families p) with code Γ v a
... | Just _ = refl , _ , refl
... | Nothing rewrite snd (checking t r) = refl , _ , refl

@0 returned-level : Moves Γ (TApp u v) levelType → Hit (calculation Γ (TApp u v))
returned-level {Γ = Γ} {u} {v} (_ , e) with check-body Γ (TApp u v) levelType
... | Just _ = _ , refl
... | Nothing rewrite e = _ , refl

@0 returned-offer : Moves Γ (TApp u v) levelType → Hit (offer Γ (TApp u v) levelType)
returned-offer {Γ = Γ} {u} {v} h with S.input Γ (TApp u v)
... | Just _ = _ , refl
... | Nothing rewrite snd (returned-level h) = _ , refl

@0 returned-complete : ∀ {Γ : Context α} {x s q f u v n} {b : Type (α ▸ x)} →
  (ρ : TCEnv) → Tracks Γ f (El s (TPi q x levelType b)) (suc n) →
  Moves Γ (TApp u v) levelType →
  project (infer ρ Γ (TApp f (TApp u v))) ≡ Just (runTCM (inferType Γ (TApp f (TApp u v))) ρ)
returned-complete ρ t h = tracked-application ρ t (returned-offer h)

-- Checking a function-valued let can use an expected arrow even
-- when the body (for example a bare lambda) cannot synthesize it.
@0 offered-let : ∀ {Γ : Context α} {x y u a q s d n} {v : Term (α ▸ x)} {b : Type (α ▸ y)} →
  Moves Γ u a → Poly Γ (El s (TPi q y d b)) n →
  Hit (argument (CtxLet Γ x u a) v (weakenType (subBindDrop subRefl) (El s (TPi q y d b)))) →
  Hit (argument Γ (TLet x u v) (El s (TPi q y d b)))
offered-let {Γ = Γ} {x} {y} {u} {q = q} {s} {d} {v = v} {b} (_ , e) p r
  with code Γ (TLet x u v) (El s (TPi q y d b))
... | Just _ = _ , refl
... | Nothing rewrite e | snd (families p) | snd r = _ , refl

@0 consume-argument : ∀ {Γ : Context α} {x s q u v a n} {b : Type (α ▸ x)} →
  Returned Γ u (El s (TPi q x a b)) → Hit (argument Γ v a) →
  Poly Γ (substTop (singScope Γ) v b) n →
  Returned Γ (TApp u v) (substTop (singScope Γ) v b)
consume-argument {Γ = Γ} {u = u} {v} (h , _ , e) t p
  rewrite no-body {Γ = Γ} {u} {v} h | e | snd t | snd (families p) = refl , _ , refl

-- Mobile inference also survives closing a computed level, whether
-- the syntactic recount succeeds or the residual is needed.
@0 moves-level-let : ∀ {Γ : Context α} {x u n} {v : Term (α ▸ x)} {b} →
  Moves Γ u levelType → Moves (CtxLet Γ x u levelType) v b →
  Poly (CtxLet Γ x u levelType) b n →
  Returned Γ (TLet x u v) (substTop (singScope Γ) u b)
moves-level-let {Γ = Γ} {u = u} {b = b} (_ , e) (_ , d) p
  rewrite e | d with family Γ (substTop (singScope Γ) u b)
... | Just _ = refl , _ , refl
... | Nothing rewrite snd (families p) = refl , _ , refl
