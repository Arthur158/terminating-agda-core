{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.DependentCompleteness using (Above)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Level)
open import Agda.Core.Metatheory.NumericLevels using (Numeric; height)
open import Agda.Core.Metatheory.IndexLevels using (equation; equal; different; Stuck)
import Agda.Core.Metatheory.IndexOutcome as I
import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.EliminationCompleteness as E

module Agda.Core.Metatheory.IndexClassification
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open E.Helpers
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 rs : Singleton sig

private
  @0 decide : (i j : Index) → Either (i ≡ j) (i ≡ j → ⊥)
  decide Zero Zero = Left refl
  decide Zero (Suc _) = Right (λ ())
  decide (Suc _) Zero = Right (λ ())
  decide (Suc i) (Suc j) with decide i j
  ... | Left refl = Left refl
  ... | Right neq = Right λ where refl → neq refl

  -- Compare outcomes only at a common pair of sufficient budgets.
  @0 common-budget : ∀ {P Q : Fuel → Fuel → Set} → Above P → Above Q →
    Σ[ n ∈ Fuel ] P n n × Q n n
  common-budget p q = let n , h = pair p q in n , h n n (fLe-refl n) (fLe-refl n)

@0 Solved : Singleton sig → (Γ : Context α) → Term α → Term α → Set
Solved rs Γ u v = Above (V.Result rs Γ (equation u v) Γ (idSubst (singScope Γ)))

@0 classify : (rs : Singleton sig) (a : Numeric Γ u) (b : Numeric Γ v) →
  Either ((height a ≡ height b) × Solved rs Γ u v)
         ((height a ≡ height b → ⊥) × Stuck rs Γ (equation u v))
classify rs a b with decide (height a) (height b)
... | Left eq = Left (eq , equal rs a b eq)
... | Right neq = Right (neq , different rs a b neq ReducesTo-refl-Level)

@0 solved-height : (a : Numeric Γ u) (b : Numeric Γ v) →
  Solved rs Γ u v → height a ≡ height b
solved-height {rs = rs} a b ok with classify rs a b
... | Left (eq , _) = eq
... | Right (_ , bad) with common-budget ok bad
... | _ , (_ , p , _) , _ , q with trans (sym p) q
... | ()

@0 stuck-height : (a : Numeric Γ u) (b : Numeric Γ v) →
  Stuck rs Γ (equation u v) → height a ≡ height b → ⊥
stuck-height {rs = rs} a b bad eq with common-budget (equal rs a b eq) bad
... | _ , (_ , p , _) , _ , q with trans (sym p) q
... | ()

@0 no-conflict : Numeric Γ u → Numeric Γ v → I.Conflict rs Γ (equation u v) → ⊥
no-conflict {rs = rs} a b clash with classify rs a b
... | Left (_ , ok) with common-budget ok clash
...   | _ , (_ , p , _) , _ , q with trans (sym p) q
...     | ()
no-conflict {rs = rs} a b clash | Right (_ , bad) with common-budget bad clash
...   | _ , (_ , p) , _ , q with trans (sym p) q
...     | ()
