{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (reduceToPi; convertType)
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; formed)
open import Agda.Core.Metatheory.CheckerCoverage
open import Agda.Core.Metatheory.LetCoverage using (synth)
open import Agda.Core.Metatheory.IntroductionCoverage using (Checkable; cast)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ResultFormation using (Result)

open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substType-id)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-weaken-drop)
open import Agda.Core.Metatheory.CheckerTransfer using (map-ok)

module Agda.Core.Metatheory.ApplicationRunValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α

@0 Fixed : (Γ : Context α) → Term α → Type α → Set
Fixed Γ u a = (fl : Fuel) (ρ : TCEnv) → ∀ {r} →
  runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right r → fst r ≡ a

@0 fixed-ann : Fixed Γ (TAnn u a) a
fixed-ann None ρ ()
fixed-ann {Γ = Γ} {u} {a} (More {{fl}}) ρ eq
  with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) ρ
... | Left _ = case eq of λ ()
... | Right _ with runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ
...   | Left _ = case eq of λ ()
...   | Right _ with runTCM (checkTypeF {{fl = fl}} Γ u a) ρ
...     | Left _ = case eq of λ ()
...     | Right _ = case eq of λ where refl → refl

@0 application : ∀ {Γ : Context α} {u v s q x a} {c : Type (α ▸ x)} →
  Synthesizes Γ u → Fixed Γ u (El s (TPi q x a c)) →
  Checks Γ v a → Result Γ a v c → Covered Γ (TApp u v)
application {Γ = Γ} {u} {v} {s} {q} {x} {a} {c} hu fixed hv result =
  go , (λ _ _ _ → refl)
  where
  @0 go : Synthesizes Γ (TApp u v)
  go fl ρ eq with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in ef
  ... | Left _ = case eq of λ ()
  ... | Right (ty , f) with fixed fl ρ ef
  ...   | refl with runTCM (reduceToPi Γ (TPi q x a c) "couldn't reduce term to a pi type") ρ
  ...     | Left _ = case eq of λ ()
  ...     | Right (q′ , (⟨ y ⟩ ((b , d) ⟨ red ⟩))) with ReducesTo-det ReducesTo-refl-Pi red
  ...       | refl with runTCM (checkTypeF {{fl = fl}} Γ (TPi q x a c) (sortType s)) ρ
  ...         | Left _ = case eq of λ ()
  ...         | Right _ with runTCM (checkTypeF {{fl = fl}} Γ v a) ρ in ev
  ...           | Left _ = case eq of λ ()
  ...           | Right t =
    let cf = synth {Γ = Γ} {u} hu fl ρ ef
        ct = hv fl ρ ev
        cv = CType CSortRefl (CTRedL red CTRefl)
        g = TyConv f cv
        n , l , r = join g t (cast {t = f} cv (formed (f , cf)) cf) ct
    in finish (TyApp g t) eq (attach (TyApp g t) (result (t , ct)) n (l , r))

-- Fix the actual let type before entering the body, so the newest
-- variable can be used as a level even in dependent applications.
@0 fixed-let : ∀ {Γ : Context α} {x : Name} {u : Term α} {v : Term (α ▸ x)} {a b : Type α}
  → Synthesizes Γ u → Fixed Γ u b
  → (Checks (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) a))
  → Checkable Γ (TLet x u v) a
fixed-let hu fixed hv wa None env ()
fixed-let {Γ = Γ} {x} {u} {v} {a} {b} hu fixed hv wa (More {{fl}}) env eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) env in et
... | Left _ = case eq of λ ()
... | Right (b′ , t) with fixed fl env et
...   | refl with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) env
...   | Left _ = case eq of λ ()
...   | Right _ with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) a)) env in es
...     | Left _ = case eq of λ ()
...     | Right s =
  let ct = synth {Γ = Γ} {u} hu fl env et
      cs = hv fl env es
      n , h = join t s ct cs
      e = trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) u a) (substType-id (singScope Γ) a)
      tree = attach (TyLet t s) (transport (Formed Γ) (sym e) wa) n h
  in map-ok (runTCM (convertType Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) a)) a) env)
    (TyConv (TyLet t s)) eq λ cv _ ed → transport Certified ed (cast {t = TyLet t s} cv wa tree)
