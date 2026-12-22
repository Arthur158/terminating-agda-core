{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Unifier using (unify; UnifySolved; UnifyAbsurd; UnifyStuck)
open import Agda.Core.Checkers.Converter using (convertType; reduceTo)
open import Agda.Core.Metatheory.CoreSubjectReduction using (CtxSubst)
open import Agda.Core.Metatheory.LocalSubstitution
open import Agda.Core.Metatheory.EquationInspection using (inspect-types; inspect-sorts)
import Agda.Core.Metatheory.ReductionReplay as R
open import Agda.Core.Metatheory.StableConversion using (same-head)
import Agda.Core.Metatheory.BranchFactor as BF
import Agda.Core.Metatheory.SubstitutionSearch as S

module Agda.Core.Metatheory.LocalSearch
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

-- Peel both recorded prefixes before choosing what to run. Even if
-- the exposed term is a variable, its image can compute further.
@0 Pivot : Context α → Term α → Term α → Set
Pivot {α} Γ u v = Σ[ t ∈ Term α ] (R.Continue Γ u t × R.Continue Γ v t)

@0 pivot : ∀ {Γ : Context α} {u v} → Γ ⊢ u ≅ᵀᵐ v → Maybe (Pivot Γ u v)
pivot {u = u} CTRefl = Just (u , (λ _ q → q) , (λ _ q → q))
pivot (CTRedL h p) = do
  t , l , r ← pivot p
  Just (t , (λ e q → R.extract h e (l e q)) , r)
pivot (CTRedR h p) = do
  t , l , r ← pivot p
  Just (t , l , (λ e q → R.extract h e (r e q)))
pivot {u = u} {v} _ = do
  Erased refl ← same-head u v
  Just (u , (λ _ q → q) , (λ _ q → q))

@0 replay-cast : ∀ {Γ : Context α} {a b} (σ : α ⇒ β) (Δ : Context β)
  (cv : Γ ⊢ a ≅ᵀ b) → TCM (Cast σ Δ cv)
replay-cast σ Δ CTypeRefl = return (structural tt)
replay-cast σ Δ (CType p q) = do
  ok ← liftMaybe (inspect-sorts p) "Unsupported sort comparison"
  t , l , r ← liftMaybe (pivot q) "No shared reduct"
  w ⟨ run ⟩ ← reduceTo Δ (substTerm σ t)
  return (replayed p ok (λ e → w , l e run , r e run))

private
  @0 check-cast : ∀ {Γ : Context α} {a b} (σ : α ⇒ β) (Δ : Context β)
    (cv : Γ ⊢ a ≅ᵀ b) → TCM (Cast σ Δ cv)
  check-cast {a = a} {b} σ Δ cv with inspect-types cv
  ... | Just h = return (structural h)
  -- Preserve the full converter as fallback, including its syntax shortcut.
  ... | Nothing = MkTCM run
    where
    @0 run : TCEnv → Either TCError (Cast σ Δ cv)
    run env with runTCM (replay-cast σ Δ cv) env
    ... | Right c = Right c
    ... | Left _ with runTCM (convertType Δ (substType σ a) (substType σ b)) env in eq
    ...   | Left err = Left err
    ...   | Right p = Right (rechecked env eq)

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

open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Metatheory.CheckerCompleteness using (TCMOk; EventuallyOk)
import Agda.Core.Metatheory.EliminationCompleteness as E

-- The bound comes entirely from running the substituted pivot.
@0 replay-ok : ∀ {Γ : Context α} {s t u v} (σ : α ⇒ β) (Δ : Context β)
  (rs : Singleton sig) (p : Γ ⊢ s ≅ˢ t) (q : Γ ⊢ u ≅ᵀᵐ v) {ok a} {l : R.Continue Γ u a} {r : R.Continue Γ v a} {w} →
  inspect-sorts p ≡ Just ok → pivot q ≡ Just (a , l , r) →
  ReducesTo Δ (substTerm σ a) w →
  EventuallyOk rs (λ _ → replay-cast σ Δ (CType p q))
replay-ok σ Δ rs p q {ok} {a} {l} {r} {w} sorts found h =
  let n , run = E.Helpers.reduce-ok {rs = rs} h
  in n , λ i bound → success i (run i i bound bound)
  where
  @0 success : ∀ i → (Σ[ d ∈ ReducesTo Δ (substTerm σ a) w ]
    runTCM (reduceTo Δ (substTerm σ a)) (MkTCEnv rs i) ≡ Right (w ⟨ d ⟩)) →
    TCMOk (MkTCEnv rs i) (replay-cast σ Δ (CType p q))
  success i (d , eq) rewrite sorts | found | eq =
    replayed p ok (λ e → w , l e d , r e d) , refl
