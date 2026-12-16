{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Metatheory.CheckerCompleteness

module Agda.Core.Metatheory.ConversionReduction
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- A terminating run gives a threshold for all larger fuel bounds.
@0 more-state : (Γ : Context α) (rs : Singleton sig) (s : State α)
  {f g : Fuel} {w : Term α} → f ≤F g
  → reduceState Γ rs s {{f}} ≡ Just w → reduceState Γ rs s {{g}} ≡ Just w
more-state Γ rs s {w = w} (FLeMore {fl₁ = f} {fl₂ = g} le) = go (step Γ rs s)
  where
    @0 go : (ms : Maybe (State _)) → reduceStep Γ rs s ms {{f}} ≡ Just w
      → reduceStep Γ rs s ms {{g}} ≡ Just w
    go (Just t) = more-state Γ rs t le
    go Nothing p = p
more-state Γ rs s FLeNone ()

@0 succeeds : (Γ : Context α) (rs : Singleton sig) (fl : Fuel) (u w : Term α)
  → (p : reduce Γ rs u {{fl}} ≡ Just w)
  → runTCM (reduceTo Γ u) (MkTCEnv rs fl) ≡ Right (w ⟨ ⟨ rs ⟩ (fl ⟨ p ⟩) ⟩)
succeeds Γ rs fl u w p = go _ refl p
  where
    comp : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
    comp refl q = q
    @0 go : (r : Maybe (Term _)) (e : reduce Γ rs u {{fl}} ≡ r) (q : r ≡ Just w)
      → runTCM (reductionResult Γ u rs fl r e) (MkTCEnv rs fl) ≡ Right (w ⟨ ⟨ rs ⟩ (fl ⟨ comp e q ⟩) ⟩)
    go .(Just w) e refl = cong (λ z → Right (w ⟨ ⟨ rs ⟩ (fl ⟨ z ⟩) ⟩)) (sym (unit e))
      where
        unit : ∀ {A : Set} {x y : A} (e : x ≡ y) → comp e refl ≡ e
        unit refl = refl

@0 second-ok : ∀ {A : Set} (env : TCEnv) (m n : TCM A) → TCMOk env n → TCMOk env (tryTCM m n)
second-ok env m n h with runTCM m env
... | Left _ = h
... | Right x = x , refl

@0 prefer-ok : ∀ {A : Set} (env : TCEnv) (b : Bool) (m n : TCM A)
  → TCMOk env n → TCMOk env (preferNeutral b m n)
prefer-ok env True m n = second-ok env m n
prefer-ok env False m n h = h
