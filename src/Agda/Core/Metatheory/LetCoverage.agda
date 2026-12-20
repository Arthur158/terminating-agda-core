{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerTransfer using (infer-worker; map-ok)

open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substType-id)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-weaken-drop)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; formed)
open import Agda.Core.Metatheory.CheckerCoverage
open import Agda.Core.Metatheory.IntroductionCoverage using (Checkable; cast)

module Agda.Core.Metatheory.LetCoverage
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name

-- Inspect the type actually chosen by TyLet, even underneath casts.
@0 BoundFormed : ∀ {Γ : Context α} {x u v a} → Γ ⊢ TLet x u v ∶ a → Set
BoundFormed (TyConv t _) = BoundFormed t
BoundFormed {Γ = Γ} (TyLet {a = b} _ _) = WfType Γ b

@0 checked-bound : ∀ (fl : Fuel) (env : TCEnv) (Γ : Context α) (x : Name)
  (u : Term α) (v : Term (α ▸ x)) (a : Type α) {d}
  → runTCM (checkTypeF {{fl = fl}} Γ (TLet x u v) a) env ≡ Right d → BoundFormed d
checked-bound None env Γ x u v a ()
checked-bound (More {{fl}}) env Γ x u v a eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) env
... | Left _ = case eq of λ ()
... | Right (b , t) with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) env
...   | Left _ = case eq of λ ()
...   | Right w with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) a)) env
...     | Left _ = case eq of λ ()
...     | Right s =
  map-ok (runTCM (convertType Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) a)) a) env)
    (TyConv (TyLet t s)) eq λ cv _ h → transport BoundFormed h w

@0 inferred-bound : ∀ (fl : Fuel) (env : TCEnv) (Γ : Context α) (x : Name)
  (u : Term α) (v : Term (α ▸ x)) {r}
  → runTCM (inferTypeF {{fl = fl}} Γ (TLet x u v)) env ≡ Right r → BoundFormed (snd r)
inferred-bound None env Γ x u v ()
inferred-bound (More {{fl}}) env Γ x u v eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) env
... | Left _ = case eq of λ ()
... | Right (b , t) with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) env
...   | Left _ = case eq of λ ()
...   | Right w with runTCM (inferTypeF {{fl = fl}} (CtxLet Γ x u b) v) env
...     | Left _ = case eq of λ ()
...     | Right (c , s) with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) (unType c) (sortType (typeSort c))) env
...       | Left _ = case eq of λ ()
...       | Right _ with eq
...         | refl = w

@0 synth : ∀ {Γ : Context α} {u} → Synthesizes Γ u → (fl : Fuel) (env : TCEnv) → ∀ {r}
  → runTCM (inferTypeF {{fl = fl}} Γ u) env ≡ Right r → Certified (snd r)
synth h None env ()
synth h (More {{fl}}) env e = h fl env e

@0 let-checkable : ∀ {Γ : Context α} {x : Name} {u : Term α} {v : Term (α ▸ x)} {a : Type α}
  → Synthesizes Γ u
  → (∀ {b} → Formed Γ b → Checks (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) a))
  → Checkable Γ (TLet x u v) a
let-checkable hu hv wa None env ()
let-checkable {Γ = Γ} {x} {u} {v} {a} hu hv wa (More {{fl}}) env eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) env in et
... | Left _ = case eq of λ ()
... | Right (b , t) with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) env
...   | Left _ = case eq of λ ()
...   | Right _ with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) a)) env in es
...     | Left _ = case eq of λ ()
...     | Right s =
  let ct = synth {Γ = Γ} {u} hu fl env et
      cs = hv (formed (t , ct)) fl env es
      n , h = join t s ct cs
      e = trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) u a) (substType-id (singScope Γ) a)
      tree = attach (TyLet t s) (transport (Formed Γ) (sym e) wa) n h
  in map-ok (runTCM (convertType Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) a)) a) env)
    (TyConv (TyLet t s)) eq λ cv _ ed → transport Certified ed (cast {t = TyLet t s} cv wa tree)

-- The public wrapper has checked the substituted result type.
@0 infer-formation : ∀ {Γ : Context α} {u} (env : TCEnv) {r}
  → runTCM (inferType Γ u) env ≡ Right r → TypeCovered Γ (fst r) → Formed Γ (fst r)
infer-formation {Γ = Γ} {u} env eq h with runTCM (inferTypeF {{fl = tcFuel env}} Γ u) env
... | Left _ = case eq of λ ()
... | Right (a , t) with runTCM (checkTypeF {{fl = tcFuel env}} Γ (annotationLevel (typeSort a)) levelType) env
...   | Left _ = case eq of λ ()
...   | Right _ with runTCM (checkTypeF {{fl = tcFuel env}} Γ (unType a) (sortType (typeSort a))) env in ew
...   | Left _ = case eq of λ ()
...   | Right _ with eq
...     | refl = fst (h (tcFuel env) env ew)

@0 infer-let : ∀ (fl : Fuel) (env : TCEnv) (Γ : Context α) (x : Name)
  (u : Term α) (v : Term (α ▸ x)) {r}
  → Synthesizes Γ u → (∀ {b} → Formed Γ b → Synthesizes (CtxLet Γ x u b) v)
  → runTCM (inferTypeF {{fl = fl}} Γ (TLet x u v)) env ≡ Right r → Formed Γ (fst r) → Certified (snd r)
infer-let None env Γ x u v hu hv ()
infer-let (More {{fl}}) env Γ x u v hu hv eq wa
  with runTCM (inferTypeF {{fl = fl}} Γ u) env in et
... | Left _ = case eq of λ ()
... | Right (b , t) with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) env
...   | Left _ = case eq of λ ()
...   | Right w with runTCM (inferTypeF {{fl = fl}} (CtxLet Γ x u b) v) env in es
...     | Left _ = case eq of λ ()
...     | Right (c , s) with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) (unType c) (sortType (typeSort c))) env
...       | Left _ = case eq of λ ()
...       | Right _ with eq
...         | refl =
  let ct = synth {Γ = Γ} {u} hu fl env et
      cs = synth {Γ = CtxLet Γ x u b} {v} (hv (formed (t , ct))) fl env es
      n , h = join t s ct cs
  in attach (TyLet t s) wa n h

@0 public-let : ∀ {Γ : Context α} {x : Name} {u : Term α} {v : Term (α ▸ x)}
  → Synthesizes Γ u → (∀ {b} → Formed Γ b → Synthesizes (CtxLet Γ x u b) v)
  → (env : TCEnv) → ∀ {r} → runTCM (inferType Γ (TLet x u v)) env ≡ Right r
  → TypeCovered Γ (fst r) → Certified (snd r)
public-let {Γ = Γ} {x} {u} {v} hu hv env eq h =
  infer-let (tcFuel env) env Γ x u v hu hv (infer-worker {Γ = Γ} {TLet x u v} env eq)
    (infer-formation {Γ = Γ} {TLet x u v} env eq h)
