{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerAgreement using (FormationRun)
open import Agda.Core.Metatheory.CheckerTransfer using (infer-worker; check-worker)
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Valid)
open import Agda.Core.Reflection.Checked using (Accepted)
import Agda.Core.Checkers.ScopeCheck as SC

module Agda.Core.Metatheory.PublicRunValidity where

-- Both directions keep the exact returned derivation, including its casts.
module Runs {{@0 globals : Globals}} {{@0 sig : Signature}} (ρ : TCEnv) where
  private variable
    @0 α : Scope Name
    @0 Γ : Context α
    @0 u : Term α
    @0 a : Type α

  @0 Infer Check : Γ ⊢ u ∶ a → Set
  Infer {Γ = Γ} {u} {a} d = runTCM (inferType Γ u) ρ ≡ Right (a , d)
  Check {Γ = Γ} {u} {a} d = runTCM (checkType Γ u a) ρ ≡ Right d

  @0 Synthesis Checking : Γ ⊢ u ∶ a → Set
  Synthesis {Γ = Γ} {u} {a} d =
    (runTCM (inferTypeF {{fl = tcFuel ρ}} Γ u) ρ ≡ Right (a , d)) × FormationRun ρ Γ a
  Checking {Γ = Γ} {u} {a} d =
    FormationRun ρ Γ a × (runTCM (checkTypeF {{fl = tcFuel ρ}} Γ u a) ρ ≡ Right d)

  @0 split-infer : (d : Γ ⊢ u ∶ a) → Infer d → Synthesis d
  split-infer {Γ = Γ} {u} {a} d h = infer-worker {Γ = Γ} {u} ρ h , form (infer-worker {Γ = Γ} {u} ρ h) h
    where
    @0 form : runTCM (inferTypeF {{fl = tcFuel ρ}} Γ u) ρ ≡ Right (a , d) → Infer d → FormationRun ρ Γ a
    form e i with runTCM (inferTypeF {{fl = tcFuel ρ}} Γ u) ρ
    ... | Left _ = case e of λ ()
    ... | Right (b , t) with runTCM (checkFormationF {{fl = tcFuel ρ}} Γ b) ρ in f
    ...   | Left _ = case i of λ ()
    ...   | Right w with e
    ...     | refl = w , f

  @0 split-check : (d : Γ ⊢ u ∶ a) → Check d → Checking d
  split-check {Γ = Γ} {u} {a} d h = form h , check-worker ρ h
    where
    @0 form : Check d → FormationRun ρ Γ a
    form i with runTCM (checkFormationF {{fl = tcFuel ρ}} Γ a) ρ
    ... | Left _ = case i of λ ()
    ... | Right w = w , refl

  @0 replay-infer : (d : Γ ⊢ u ∶ a) → Synthesis d → Infer d
  replay-infer d (i , w , f) rewrite i | f = refl

  @0 replay-check : (d : Γ ⊢ u ∶ a) → Checking d → Check d
  replay-check d ((w , f) , c) rewrite f | c = refl

-- Goals only. Accepted contains the exact checkCore equality and full
-- signature derivation. Signature fuel and term fuel are independent.
module Contract {rs : RawSignature} {fl : Fuel} (@0 ok : Accepted rs fl) where
  private
    instance
      @0 g : Globals
      g = SC.buildGlobals rs
      @0 s : Signature
      s = Accepted.signature ok

  @0 InferValidity CheckValidity : Set
  InferValidity = ∀ (ρ : TCEnv) {@0 α} {Γ : Context α} {u a} →
    Valid Γ → (d : Γ ⊢ u ∶ a) → Runs.Infer ρ d → Certified d
  CheckValidity = ∀ (ρ : TCEnv) {@0 α} {Γ : Context α} {u a} →
    Valid Γ → (d : Γ ⊢ u ∶ a) → Runs.Check ρ d → Certified d
