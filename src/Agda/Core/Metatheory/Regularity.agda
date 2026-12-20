{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Regular
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.TCM.TCM using (runTCM; TCEnv)

module Agda.Core.Metatheory.Regularity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α
  @0 env : TCEnv

-- Invert the actual public checker result. No well-formedness assumption
-- on the supplied type, context or signature is needed for either proof.
@0 check-valid : ∀ {d : Γ ⊢ u ∶ a}
  → runTCM (checkType Γ u a) env ≡ Right d → WfType Γ a
check-valid {Γ = Γ} {u} {a} {env} eq with runTCM (checkRegular Γ u a) env
... | Right (_ , wf) = wf
... | Left _ = case eq of λ ()

@0 infer-valid : ∀ {d : Γ ⊢ u ∶ a}
  → runTCM (inferType Γ u) env ≡ Right (a , d) → WfType Γ a
infer-valid {Γ = Γ} {u} {a} {env} eq with runTCM (inferRegular Γ u) env
... | Left _ = case eq of λ ()
... | Right (b , t , wf) with eq
...   | refl = wf

@0 checked : ∀ {d : Γ ⊢ u ∶ a}
  → runTCM (checkType Γ u a) env ≡ Right d → Γ ⊢ʳ u ∶ a
checked {env = env} {d = d} eq = d , check-valid {env = env} {d = d} eq

@0 inferred : ∀ {d : Γ ⊢ u ∶ a}
  → runTCM (inferType Γ u) env ≡ Right (a , d) → Γ ⊢ʳ u ∶ a
inferred {env = env} {d = d} eq = d , infer-valid {env = env} {d = d} eq

open import Agda.Core.Rules.WellFormed using (WfSort)
open import Agda.Core.Metatheory.AnnotationValidity using (universe)
open import Agda.Core.TCM.TCM using (tcFuel)

-- A caller can supply a type directly. Even then, conversion cannot
-- replace typing of its original universe level.
@0 check-level : ∀ {d : Γ ⊢ u ∶ a}
  → runTCM (checkType Γ u a) env ≡ Right d
  → Γ ⊢ annotationLevel (typeSort a) ∶ levelType
check-level {Γ = Γ} {a = a} {env} eq
  with runTCM (checkTypeF {{fl = tcFuel env}} Γ (annotationLevel (typeSort a)) levelType) env
... | Left _ = case eq of λ ()
... | Right l = l

@0 infer-level : ∀ {d : Γ ⊢ u ∶ a}
  → runTCM (inferType Γ u) env ≡ Right (a , d)
  → Γ ⊢ annotationLevel (typeSort a) ∶ levelType
infer-level {Γ = Γ} {u} {env = env} eq
  with runTCM (inferTypeF {{fl = tcFuel env}} Γ u) env
... | Left _ = case eq of λ ()
... | Right (b , t) with runTCM (checkTypeF {{fl = tcFuel env}} Γ (annotationLevel (typeSort b)) levelType) env
...   | Left _ = case eq of λ ()
...   | Right l with runTCM (checkTypeF {{fl = tcFuel env}} Γ (unType b) (sortType (typeSort b))) env
...     | Left _ = case eq of λ ()
...     | Right _ with eq
...       | refl = l

@0 checked-formation : ∀ {d : Γ ⊢ u ∶ a}
  → runTCM (checkType Γ u a) env ≡ Right d → WfSort Γ (typeSort a) × WfType Γ a
checked-formation {a = a} {env} {d} h =
  universe (typeSort a) (check-level {env = env} {d = d} h) , check-valid {env = env} {d = d} h

@0 inferred-formation : ∀ {d : Γ ⊢ u ∶ a}
  → runTCM (inferType Γ u) env ≡ Right (a , d) → WfSort Γ (typeSort a) × WfType Γ a
inferred-formation {a = a} {env} {d} h =
  universe (typeSort a) (infer-level {env = env} {d = d} h) , infer-valid {env = env} {d = d} h
