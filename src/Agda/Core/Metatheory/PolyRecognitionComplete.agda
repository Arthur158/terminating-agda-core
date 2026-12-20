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

@0 offered-complete : ∀ {Γ : Context α} {x q u v n} {b : Type (α ▸ x)} →
  (ρ : TCEnv) (t : Body Γ u (pi q levelType b) (suc n)) →
  CanInfer u → Ready t → Hit (offer Γ v levelType) →
  project (infer ρ Γ (TApp u v)) ≡ Just (runTCM (inferType Γ (TApp u v)) ρ)
offered-complete {Γ = Γ} {u = u} {v} ρ t h r p
  = trans (infer-exact ρ Γ (TApp u v)) (cong (λ m → runTCM (inferType Γ (TApp u v)) ρ <$ m) (snd hit))
  where
  @0 hit : Hit (spine Γ (TApp u v))
  hit with infer-body Γ (TApp u v)
  ... | Just _ = _ , refl
  ... | Nothing rewrite snd (function (synthesis t h r)) | snd p = _ , refl

@0 computed-complete : ∀ {Γ : Context α} {x q u v n} {b : Type (α ▸ x)} →
  (ρ : TCEnv) (t : Body Γ u (pi q levelType b) (suc n)) →
  CanInfer u → Ready t → Access.Input Γ v →
  project (infer ρ Γ (TApp u v)) ≡ Just (runTCM (inferType Γ (TApp u v)) ρ)
computed-complete {Γ = Γ} ρ t h r p = offered-complete ρ t h r (input-hit {Γ = Γ} p)

@0 level-complete : ∀ {Γ : Context α} {x q u v n} {b : Type (α ▸ x)} →
  (ρ : TCEnv) (t : Body Γ u (pi q levelType b) (suc n)) →
  CanInfer u → Ready t → F.Local Γ → F.Fragment v →
  project (infer ρ Γ (TApp u v)) ≡ Just (runTCM (inferType Γ (TApp u v)) ρ)
level-complete ρ t h r g p = computed-complete ρ t h r (Access.local-input g p)

import Agda.Core.Metatheory.PolyLevels as L

-- A let may bind a synthesizable polymorphic body or a recursively
-- computed level. In both cases the next context is fixed by syntax.
data Nested : ∀ {@0 α} → Context α → Term α → Set where
  atom : (t : Body Γ u levelType n) → Ready t → Nested Γ u
  base : Nested Γ TLZero
  rise : Nested Γ u → Nested Γ (TLSuc u)
  join : Nested Γ u → Nested Γ v → Nested Γ (TLMax u v)
  let-body : ∀ {Γ : Context α} {x u a n} {v : Term (α ▸ x)} →
    (t : Body Γ u a n) → CanInfer u → Ready t →
    Nested (CtxLet Γ x u a) v → Nested Γ (TLet x u v)
  let-level : ∀ {Γ : Context α} {x u} {v : Term (α ▸ x)} →
    Nested Γ u → Nested (CtxLet Γ x u levelType) v → Nested Γ (TLet x u v)

private
  @0 atom-hit : Body Γ u a n → Hit (check-body Γ u levelType) → Hit (calculation Γ u)
  atom-hit t@(use _) r rewrite snd r = _ , refl
  atom-hit t@(annotated-body _) r rewrite snd r = _ , refl
  atom-hit t@(app _ _ _) r rewrite snd r = _ , refl
  atom-hit t@(call-code _ _) r rewrite snd r = _ , refl

  @0 can : Body Γ u a n → a ≡ levelType → CanInfer u
  can (use _) _ = tt
  can (lam _ _) ()
  can (annotated-body _) _ = tt
  can (app _ _ _) _ = tt
  can (call-code _ _) _ = tt

  @0 level-source : Nested Γ u → Hit (calculation Γ u) →
    Σ[ h ∈ L.Binding Γ u levelType ] source Γ u ≡ Just (levelType , h)
  level-source (atom t r) _ rewrite snd (synthesis t (can t refl) r) = _ , refl
  level-source base _ = _ , refl
  level-source (rise _) (_ , e) rewrite e = _ , refl
  level-source (join _ _) (_ , e) rewrite e = _ , refl
  level-source (let-body _ _ _ _) (_ , e) rewrite e = _ , refl
  level-source (let-level _ _) (_ , e) rewrite e = _ , refl

@0 calculations : Nested Γ u → Hit (calculation Γ u)
calculations (atom t r) = atom-hit t (checking t r)
calculations base = _ , refl
calculations (rise p) rewrite snd (calculations p) = _ , refl
calculations (join p q) rewrite snd (calculations p) | snd (calculations q) = _ , refl
calculations (let-body t h r p)
  rewrite snd (synthesis t h r) | snd (calculations p) = _ , refl
calculations (let-level p q)
  rewrite snd (level-source p (calculations p)) | snd (calculations q) = _ , refl

@0 nested-hit : Nested Γ v → Hit (offer Γ v levelType)
nested-hit {Γ = Γ} {v} p with S.input Γ v
... | Just _ = _ , refl
... | Nothing rewrite snd (calculations p) = _ , refl

@0 nested-complete : ∀ {Γ : Context α} {x q u v n} {b : Type (α ▸ x)} →
  (ρ : TCEnv) (t : Body Γ u (pi q levelType b) (suc n)) →
  CanInfer u → Ready t → Nested Γ v →
  project (infer ρ Γ (TApp u v)) ≡ Just (runTCM (inferType Γ (TApp u v)) ρ)
nested-complete ρ t h r p = offered-complete ρ t h r (nested-hit p)

-- Record both the exact result type and its available application count.
@0 Tracks : Context α → Term α → Type α → Nat → Set
Tracks Γ u a n = Σ[ f ∈ Chain Γ u a n ] spine Γ u ≡ Just (a , n , f)

private
  @0 agree : ∀ {i j} → Poly Γ a i → Poly Γ a j → i ≡ j
  agree p q = trans (count p) (sym (count q))

@0 tracks-body : (t : Body Γ u a n) → CanInfer u → Ready t → Tracks Γ u a n
tracks-body t h r with synthesis t h r
... | (j , f) , e with agree (shape t) (shape f)
...   | refl rewrite e = _ , refl

@0 tracks-let : ∀ {Γ : Context α} {x u a i j n} {v : Term (α ▸ x)} {b} →
  Tracks Γ u a i → Tracks (CtxLet Γ x u a) v b j →
  Poly Γ (substTop (singScope Γ) u b) n →
  Tracks Γ (TLet x u v) (substTop (singScope Γ) u b) n
tracks-let (_ , e) (_ , d) p with families p
... | (_ , q) , h with agree p q
...   | refl rewrite e | d | h = _ , refl

@0 tracks-level : Nested Γ u → Tracks Γ u levelType 0
tracks-level (atom t r) with count (shape t)
... | refl = tracks-body t (can t refl) r
tracks-level base = _ , refl
tracks-level p@(rise _) rewrite snd (calculations p) = _ , refl
tracks-level p@(join _ _) rewrite snd (calculations p) = _ , refl
tracks-level (let-body t h r p) = tracks-let (tracks-body t h r) (tracks-level p) lev
tracks-level (let-level p q) = tracks-let (tracks-level p) (tracks-level q) lev

@0 tracked-inference : (ρ : TCEnv) → Tracks Γ u a n →
  project (infer ρ Γ u) ≡ Just (runTCM (inferType Γ u) ρ)
tracked-inference {Γ = Γ} {u} ρ (_ , e) rewrite infer-exact ρ Γ u | e = refl

private
  @0 level-coverage : Nested Γ u → Hit (level-check Γ u)
  level-coverage {Γ = Γ} {u} p with S.input Γ u
  ... | Just _ = _ , refl
  ... | Nothing rewrite snd (calculations p) = _ , refl

  @0 checkable : Nested Γ u → Hit (coverage Γ u levelType)
  checkable (atom t r) rewrite snd (checking t r) = _ , refl
  checkable base = _ , refl
  checkable p@(rise _) rewrite snd (level-coverage p) = _ , refl
  checkable p@(join _ _) rewrite snd (level-coverage p) = _ , refl
  checkable p@(let-body _ _ _ _) rewrite snd (level-coverage p) = _ , refl
  checkable p@(let-level _ _) rewrite snd (level-coverage p) = _ , refl

@0 nested-inference : (ρ : TCEnv) → Nested Γ u →
  project (infer ρ Γ u) ≡ Just (runTCM (inferType Γ u) ρ)
nested-inference ρ p = tracked-inference ρ (tracks-level p)

@0 nested-checking : (ρ : TCEnv) → Nested Γ u →
  project (check ρ Γ u levelType) ≡ Just (runTCM (checkType Γ u levelType) ρ)
nested-checking {Γ = Γ} {u} ρ p rewrite check-exact ρ Γ u levelType | snd (checkable p) = refl

-- The head may have come from a let. Only its recovered arrow and
-- the argument offer matter for the next inference step.
@0 tracked-application : ∀ {Γ : Context α} {x q s u v a n} {b : Type (α ▸ x)} →
  (ρ : TCEnv) → Tracks Γ u (El s (TPi q x a b)) (suc n) → Hit (offer Γ v a) →
  project (infer ρ Γ (TApp u v)) ≡ Just (runTCM (inferType Γ (TApp u v)) ρ)
tracked-application {Γ = Γ} {u = u} {v} ρ (_ , e) h
  rewrite infer-exact ρ Γ (TApp u v) | snd (extend-hit {Γ = Γ} {u = u} {v} e h) = refl

-- Even when substitution leaves the syntactic family, the source
-- telescope determines the exact number of remaining arguments.
@0 tracks-residual : ∀ {Γ : Context α} {x u i j n} {v : Term (α ▸ x)} {b} →
  Tracks Γ u levelType i → Hit (calculation Γ u) →
  Tracks (CtxLet Γ x u levelType) v b j → Poly (CtxLet Γ x u levelType) b n →
  family Γ (substTop (singScope Γ) u b) ≡ Nothing →
  Tracks Γ (TLet x u v) (substTop (singScope Γ) u b) n
tracks-residual (_ , e) h (_ , d) p miss with families p
... | (_ , q) , f with agree p q
...   | refl rewrite e | d | miss | snd h | f = _ , refl
