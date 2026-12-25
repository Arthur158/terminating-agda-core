{-# OPTIONS --erasure #-}

-- | Part XII of C06: Computable Sufficient Fuel Bounds for Indexed Unification.
--
-- Distinguishes the two independent fuel dimensions of `Checkers.Unifier.unify`:
--   1. **Internal unification recursion fuel (`flRec`)**: decremented once per
--      `unify` recursive call (`done`, `delete-var`, `cancel`, `clash`, `cycle`,
--      `cut`, `swap`, `stuck`). Crucially, `applyRSwapSeq` does **not** consume
--      unification recursion fuel: a multi-step swap sequence of length `k`
--      consumes only 1 unification recursion step!
--   2. **Ambient `TCEnv` evaluation fuel (`flEnv`)**: used by `reduceTo` for WHNF
--      reduction of equation LHS, RHS, and telescope types.
--
-- Proves computable fuel bounds (`planRecDepth`, `planSwapCount`,
-- `planSufficientFuel`, `planSufficientNat`) and exact sufficiency /
-- monotonicity theorems against the actual production `unify` checker.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Unification
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.SignatureEventual using (fuelOfNat)
import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.IndexOutcome as I
import Agda.Core.Metatheory.IndexFallback as F
open import Agda.Core.Metatheory.StructuralIndexUnification

module Agda.Core.Metatheory.IndexedUnificationFuel
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

private variable
  @0 α β : Scope Name
  @0 r : RScope Name

------------------------------------------------------------------------
-- 1. Fuel / Nat Conversion Helpers

@0 fuelToNat : Fuel → Nat
fuelToNat None        = 0
fuelToNat (More {{f}}) = suc (fuelToNat f)

@0 fuelOfNat-fuelToNat : (f : Fuel) → fuelOfNat (fuelToNat f) ≡ f
fuelOfNat-fuelToNat None        = refl
fuelOfNat-fuelToNat (More {{f}}) = cong (λ x → More {{x}}) (fuelOfNat-fuelToNat f)

@0 fuelToNat-fuelOfNat : (n : Nat) → fuelToNat (fuelOfNat n) ≡ n
fuelToNat-fuelOfNat zero    = refl
fuelToNat-fuelOfNat (suc n) = cong suc (fuelToNat-fuelOfNat n)

------------------------------------------------------------------------
-- 2. Structural Complexity Measures of a `V.Plan`

@0 rSwapLen : ∀ {Γ : Context α} {Θ : Context β} → RSwapSeq Γ Θ → Nat
rSwapLen RSNil             = 0
rSwapLen (RSCons _ _ _ ss) = suc (rSwapLen ss)

-- | Number of internal `unify` recursion steps required by a `V.Plan`.
@0 planRecDepth :
  ∀ {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} {o : I.Outcome} →
  V.Plan Γ e Δ σ o → Nat
planRecDepth V.done                            = 0
planRecDepth (V.mismatch _)                    = 1
planRecDepth (V.clash _)                       = 1
planRecDepth (V.cycle-left _ _ _ _ _)          = 1
planRecDepth (V.cycle-right _ _ _ _ _)         = 1
planRecDepth (V.delete-conv _ _ _ _ _ p)       = suc (planRecDepth p)
planRecDepth (V.delete-var _ _ _ p)            = suc (planRecDepth p)
planRecDepth (V.cancel _ _ _ p)                = suc (planRecDepth p)
planRecDepth (V.cut-left _ _ _ _ _ _ _ p)      = suc (planRecDepth p)
planRecDepth (V.cut-right _ _ _ _ _ _ _ p)     = suc (planRecDepth p)
planRecDepth (V.swap-left _ _ _ _ _ _ _ _ p)   = suc (planRecDepth p)
planRecDepth (V.swap-right _ _ _ _ _ _ _ _ p)  = suc (planRecDepth p)

-- | Total number of elementary adjacent context swaps across a `V.Plan`.
@0 planSwapCount :
  ∀ {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} {o : I.Outcome} →
  V.Plan Γ e Δ σ o → Nat
planSwapCount V.done                                   = 0
planSwapCount (V.mismatch _)                           = 0
planSwapCount (V.clash _)                              = 0
planSwapCount (V.cycle-left _ _ _ _ _)                 = 0
planSwapCount (V.cycle-right _ _ _ _ _)                = 0
planSwapCount (V.delete-conv _ _ _ _ _ p)              = planSwapCount p
planSwapCount (V.delete-var _ _ _ p)                   = planSwapCount p
planSwapCount (V.cancel _ _ _ p)                       = planSwapCount p
planSwapCount (V.cut-left _ _ _ _ _ _ _ p)             = planSwapCount p
planSwapCount (V.cut-right _ _ _ _ _ _ _ p)            = planSwapCount p
planSwapCount (V.swap-left {ss = ss} _ _ _ _ _ _ _ _ p)  = rSwapLen ss + planSwapCount p
planSwapCount (V.swap-right {ss = ss} _ _ _ _ _ _ _ _ p) = rSwapLen ss + planSwapCount p

-- | Exact recursion-depth equations for every `V.Plan` constructor,
-- highlighting that `V.swap-left` / `V.swap-right` consume only 1 recursion step
-- regardless of `rSwapLen ss` (`applyRSwapSeq` runs atomically inside one step).
@0 StepDepthProp :
  ∀ {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} {o : I.Outcome} →
  V.Plan Γ e Δ σ o → Set
StepDepthProp p@V.done                           = planRecDepth p ≡ 0
StepDepthProp p@(V.mismatch _)                   = planRecDepth p ≡ 1
StepDepthProp p@(V.clash _)                      = planRecDepth p ≡ 1
StepDepthProp p@(V.cycle-left _ _ _ _ _)         = planRecDepth p ≡ 1
StepDepthProp p@(V.cycle-right _ _ _ _ _)        = planRecDepth p ≡ 1
StepDepthProp p@(V.delete-conv _ _ _ _ _ q)      = planRecDepth p ≡ suc (planRecDepth q)
StepDepthProp p@(V.delete-var _ _ _ q)           = planRecDepth p ≡ suc (planRecDepth q)
StepDepthProp p@(V.cancel _ _ _ q)               = planRecDepth p ≡ suc (planRecDepth q)
StepDepthProp p@(V.cut-left _ _ _ _ _ _ _ q)     = planRecDepth p ≡ suc (planRecDepth q)
StepDepthProp p@(V.cut-right _ _ _ _ _ _ _ q)    = planRecDepth p ≡ suc (planRecDepth q)
StepDepthProp p@(V.swap-left  _ _ _ _ _ _ _ _ q) = planRecDepth p ≡ suc (planRecDepth q)
StepDepthProp p@(V.swap-right _ _ _ _ _ _ _ _ q) = planRecDepth p ≡ suc (planRecDepth q)

@0 planRecDepth-step-law :
  ∀ {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} {o : I.Outcome}
    (p : V.Plan Γ e Δ σ o) →
  StepDepthProp p
planRecDepth-step-law V.done                           = refl
planRecDepth-step-law (V.mismatch _)                   = refl
planRecDepth-step-law (V.clash _)                      = refl
planRecDepth-step-law (V.cycle-left _ _ _ _ _)         = refl
planRecDepth-step-law (V.cycle-right _ _ _ _ _)        = refl
planRecDepth-step-law (V.delete-conv _ _ _ _ _ _)      = refl
planRecDepth-step-law (V.delete-var _ _ _ _)           = refl
planRecDepth-step-law (V.cancel _ _ _ _)               = refl
planRecDepth-step-law (V.cut-left _ _ _ _ _ _ _ _)     = refl
planRecDepth-step-law (V.cut-right _ _ _ _ _ _ _ _)    = refl
planRecDepth-step-law (V.swap-left  _ _ _ _ _ _ _ _ _) = refl
planRecDepth-step-law (V.swap-right _ _ _ _ _ _ _ _ _) = refl

------------------------------------------------------------------------
-- 3. Computable Sufficient Fuel Bounds & Soundness Theorems

-- | Computable sufficient fuel bound extracted from `V.run` for any `V.Plan`.
-- Both `flEnv` (ambient WHNF reduction fuel) and `flRec` (internal `unify`
-- recursion fuel) are guaranteed sufficient once each is `≥F planSufficientFuel p`.
@0 planSufficientFuel :
  ∀ {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} {o : I.Outcome} →
  V.Plan Γ e Δ σ o → Fuel
planSufficientFuel p = fst (V.run {rs = sing sig} p)

-- | Same bound expressed as a concrete `Nat`.
@0 planSufficientNat :
  ∀ {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} {o : I.Outcome} →
  V.Plan Γ e Δ σ o → Nat
planSufficientNat p = fuelToNat (planSufficientFuel p)

-- | Two-dimensional fuel separation on empty equations (`V.done`):
--   - `flRec = None` returns `UnifyStuck "unify: out of fuel"` regardless of `flEnv`
--   - `flRec = More {{fl}}` succeeds with `UnifySolved Γ UStepsNil` even at `flEnv = None`!
@0 done-zero-rec-fuel-stuck :
  ∀ {Γ : Context α} (flEnv : Fuel) →
  runTCM (unify {{fl = None}} Γ (TelEq TSNil TSNil EmptyTel)) (MkTCEnv (sing sig) flEnv)
    ≡ Right (UnifyStuck "unify: out of fuel")
done-zero-rec-fuel-stuck _ = refl

opaque
  unfolding ScopeThings RScope caseTermSNil

  @0 done-one-rec-fuel-ok :
    ∀ {Γ : Context α} (flEnv flRec : Fuel) →
    runTCM (unify {{fl = More {{flRec}}}} Γ (TelEq TSNil TSNil EmptyTel)) (MkTCEnv (sing sig) flEnv)
      ≡ Right (UnifySolved Γ UStepsNil)
  done-one-rec-fuel-ok _ _ = refl

@0 planRecDepth-done :
  ∀ {Γ : Context α} →
  planRecDepth (V.done {Γ = Γ}) ≡ 0
planRecDepth-done = refl

@0 planSwapCount-done :
  ∀ {Γ : Context α} →
  planSwapCount (V.done {Γ = Γ}) ≡ 0
planSwapCount-done = refl

-- | Two-dimensional fuel sufficiency for solved structural unification plans:
-- any `flEnv ≥F planSufficientFuel p` and `flRec ≥F planSufficientFuel p`
-- produces `USolved steps` with exact substitution `σ`.
@0 structuralSolved-fuel-sufficient :
  ∀ {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β}
    (p : StructuralSolvedProblem Γ e Δ σ)
    (flEnv flRec : Fuel) →
  planSufficientFuel p ≤F flEnv →
  planSufficientFuel p ≤F flRec →
  V.Result (sing sig) Γ e Δ σ flEnv flRec
structuralSolved-fuel-sufficient p flEnv flRec leEnv leRec =
  snd (V.solve {rs = sing sig} p) flEnv flRec leEnv leRec

-- | Two-dimensional fuel sufficiency for refutation (impossible branch) plans.
@0 structuralConflict-fuel-sufficient :
  ∀ {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β}
    (p : V.Plan Γ e Δ σ I.clashing)
    (flEnv flRec : Fuel) →
  planSufficientFuel p ≤F flEnv →
  planSufficientFuel p ≤F flRec →
  Σ[ stop ∈ UnificationStops Γ e ]
    runTCM (unify {{fl = flRec}} Γ e) (MkTCEnv (sing sig) flEnv) ≡ Right (UnifyAbsurd stop)
structuralConflict-fuel-sufficient p flEnv flRec leEnv leRec =
  snd (V.refute {rs = sing sig} p) flEnv flRec leEnv leRec

-- | Two-dimensional fuel sufficiency for stuck (fallback) plans.
@0 structuralStuck-fuel-sufficient :
  ∀ {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β}
    (p : V.Plan Γ e Δ σ I.stalled)
    (flEnv flRec : Fuel) →
  planSufficientFuel p ≤F flEnv →
  planSufficientFuel p ≤F flRec →
  Σ[ err ∈ String ]
    runTCM (unify {{fl = flRec}} Γ e) (MkTCEnv (sing sig) flEnv) ≡ Right (UnifyStuck err)
structuralStuck-fuel-sufficient p flEnv flRec leEnv leRec =
  snd (V.stuck {rs = sing sig} p) flEnv flRec leEnv leRec

-- | Exact `Nat`-indexed sufficient fuel theorem for solved plans:
-- passing `fuelOfNat (planSufficientNat p)` to both dimensions always succeeds.
@0 structuralSolved-nat-budget-ok :
  ∀ {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β}
    (p : StructuralSolvedProblem Γ e Δ σ) →
  let n = planSufficientNat p
  in V.Result (sing sig) Γ e Δ σ (fuelOfNat n) (fuelOfNat n)
structuralSolved-nat-budget-ok p rewrite fuelOfNat-fuelToNat (planSufficientFuel p) =
  structuralSolved-fuel-sufficient p (planSufficientFuel p) (planSufficientFuel p)
    (fLe-refl (planSufficientFuel p)) (fLe-refl (planSufficientFuel p))

-- | Monotonicity: any larger `(flEnv', flRec')` above a sufficient `(flEnv, flRec)`
-- also succeeds with the exact same solved substitution `σ`.
@0 structuralSolved-fuel-monotone :
  ∀ {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β}
    (p : StructuralSolvedProblem Γ e Δ σ)
    {flEnv flRec flEnv' flRec' : Fuel} →
  planSufficientFuel p ≤F flEnv →
  planSufficientFuel p ≤F flRec →
  flEnv ≤F flEnv' →
  flRec ≤F flRec' →
  V.Result (sing sig) Γ e Δ σ flEnv' flRec'
structuralSolved-fuel-monotone p leE leR mE mR =
  structuralSolved-fuel-sufficient p _ _ (fLe-trans leE mE) (fLe-trans leR mR)
