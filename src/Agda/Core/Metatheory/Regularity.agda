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
