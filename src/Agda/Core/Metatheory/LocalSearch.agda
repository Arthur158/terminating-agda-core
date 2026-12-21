{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Unifier using (unify; UnifySolved; UnifyAbsurd; UnifyStuck)
open import Agda.Core.Checkers.Converter using (convertType)
open import Agda.Core.Metatheory.CoreSubjectReduction using (CtxSubst)
open import Agda.Core.Metatheory.LocalSubstitution
open import Agda.Core.Metatheory.EquationInspection using (inspect-types)
import Agda.Core.Metatheory.BranchFactor as BF
import Agda.Core.Metatheory.SubstitutionSearch as S

module Agda.Core.Metatheory.LocalSearch
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

private
  @0 check-cast : ∀ {Γ : Context α} {a b} (σ : α ⇒ β) (Δ : Context β)
    (cv : Γ ⊢ a ≅ᵀ b) → TCM (Cast σ Δ cv)
  check-cast {a = a} {b} σ Δ cv with inspect-types cv
  ... | Just h = return (structural h)
  -- convertType tries syntactic equality before running the converter.
  ... | Nothing = MkTCM run
    where
    @0 run : TCEnv → Either TCError (Cast σ Δ cv)
    run env with runTCM (convertType Δ (substType σ a) (substType σ b)) env in eq
    ... | Left err = Left err
    ... | Right p = Right (rechecked env eq)

-- Each leaf must justify the original rule. Stuck never witnesses a
-- conflict and a conflict never supplies a reachable branch body.
@0 solver : Solver
Solver.refine solver source δ Θ eqs = do
  I {{fl}} ← tcmFuel
  out ← unify Θ eqs
  case out of λ where
    (UnifySolved Ω steps) → BF.Compare.synthesize source δ steps
    (UnifyAbsurd _) → tcError "Target equations conflict in a reachable branch"
    (UnifyStuck err) → tcError err
Solver.conflict solver Θ eqs = do
  I {{fl}} ← tcmFuel
  out ← unify Θ eqs
  case out of λ where
    (UnifyAbsurd stops) → return stops
    (UnifySolved _ _) → tcError "Target equations have a solution in an absurd branch"
    (UnifyStuck err) → tcError err
Solver.cast solver = check-cast

@0 solve : (p : Goal) → TCM (Evidence p)
solve p = attempt p solver

-- Accept an abstract substitution proof or check its concrete images.
@0 apply-typed : ∀ {σ : α ⇒ β} {Γ Δ u a} → CtxSubst σ Γ Δ →
  (d : Γ ⊢ u ∶ a) → TCM (Δ ⊢ substTerm σ u ∶ substType σ a)
apply-typed {σ = σ} {Δ = Δ} cs d = TyTerm-local cs d <$> solve (planTerm σ Δ d)

@0 apply-images : ∀ (Δ : Context β) (σ : α ⇒ β) {Γ u a} →
  (d : Γ ⊢ u ∶ a) → TCM (Δ ⊢ substTerm σ u ∶ substType σ a)
apply-images Δ σ {Γ} d = do
  cs ← S.validate Δ Γ σ
  apply-typed cs d
