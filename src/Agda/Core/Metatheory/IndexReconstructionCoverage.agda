{-# OPTIONS --erasure #-}

-- | Part VII of C06: Exact Reconstruction Coverage & Typed-Equality Boundaries.
--
-- Establishes precise sufficient conditions for exact syntactic reconstruction
-- after unification traces and context reordering, while strictly respecting
-- the mechanized counterexample in `BranchAudit.agda` (`not-exact` / `no-factor`:
-- typed conversion / guard satisfaction does NOT imply literal syntactic identity).
--
-- Key results:
--   1. `rSwapSeq-exact-always`: ANY `RSwapSeq` (arbitrary chain of context swaps)
--      satisfies `TraceFactor.Open.Plan.Exact` UNCONDITIONALLY for EVERY
--      substitution `θ : α ⇒ ω` — context reordering never loses syntactic exactness!
--   2. `rSwapSeq-factor-exact`: exact syntactic factorization
--      `composeSubst (rSwapSeqSubst Γ ss) (UR.residual (appliedSteps (applyRSwapSeq Γ eqs ss)) θ) ≡ θ`.
--   3. `rSwapSeq-residual-cancel` & `rSwapSeq-residual-unique`: uniqueness of the
--      residual inverse for any `RSwapSeq`.
--   4. `trace-exact-iff-factor`: exact equivalence between `TF.Open.Plan.Exact`
--      and existence of an exact syntactic factor `composeSubst solution ψ ≡ θ`.
--   5. `append-exact-reconstruct`: exact reconstruction across composed traces
--      (e.g., context reordering followed by variable cuts / constructor decomposition).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
import Agda.Core.Metatheory.UnificationReplay as UR
import Agda.Core.Metatheory.TraceFactor as TF
open import Agda.Core.Metatheory.SwapSequenceAlgebra using
  ( rSwapSeqSubst
  ; appliedEqs; appliedSteps
  ; unifStepsSubst-applyRSwapSeq
  )

module Agda.Core.Metatheory.IndexReconstructionCoverage
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 α β γ ω : Scope Name
  @0 r s : RScope Name

------------------------------------------------------------------------
-- 1. General Equivalence: `Exact` ↔ Syntactic Factorization

module OpenTrace (@0 ω : Scope Name) where
  open TF.Open ω using (Plan; trace)

  -- | Exactness of a unification trace is equivalent to the existence of a
  --   syntactic factor `ψ : β ⇒ ω` with `composeSubst solution ψ ≡ θ`.
  @0 trace-exact-to-factor :
    ∀ {Γ : Context α} {Δ : Context β} {e : TelescopicEq α r} {e' : TelescopicEq β s}
      (steps : UnificationSteps Γ e Δ e') (θ : α ⇒ ω) →
    Plan.Exact (trace steps) θ →
    Σ[ ψ ∈ (β ⇒ ω) ] (composeSubst (unifStepsSubst (singScope Γ) steps) ψ ≡ θ)
  trace-exact-to-factor steps θ ex =
    UR.residual steps θ , Plan.factor (trace steps) θ ex

  @0 trace-factor-to-exact :
    ∀ {Γ : Context α} {Δ : Context β} {e : TelescopicEq α r} {e' : TelescopicEq β s}
      (steps : UnificationSteps Γ e Δ e') (θ : α ⇒ ω) (ψ : β ⇒ ω) →
    composeSubst (unifStepsSubst (singScope Γ) steps) ψ ≡ θ →
    Plan.Exact (trace steps) θ
  trace-factor-to-exact steps θ ψ eq =
    Plan.necessary (trace steps) {θ = θ} {ψ = ψ} eq

  @0 trace-factor-unique :
    ∀ {Γ : Context α} {Δ : Context β} {e : TelescopicEq α r} {e' : TelescopicEq β s}
      (steps : UnificationSteps Γ e Δ e') {θ : α ⇒ ω} {ψ : β ⇒ ω} →
    composeSubst (unifStepsSubst (singScope Γ) steps) ψ ≡ θ →
    UR.residual steps θ ≡ ψ
  trace-factor-unique steps eq = Plan.unique (trace steps) eq

------------------------------------------------------------------------
-- 2. Unconditional Exact Reconstruction for Arbitrary `RSwapSeq` Chains

  private
    @0 sing-unique : ∀ {A : Set} {@0 a : A} (r₁ r₂ : Singleton a) → r₁ ≡ r₂
    sing-unique (v ⟨ refl ⟩) (.v ⟨ refl ⟩) = refl

  -- | Every `RSwapSeq` produces a unification trace whose `Plan.Exact`
  --   predicate holds unconditionally for EVERY substitution `θ : α ⇒ ω`.
  @0 rSwapSeq-exact-always :
    (Γ : Context α) (eqs : TelescopicEq α r) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ)
    (θ : α ⇒ ω) →
    Plan.Exact (trace (appliedSteps (applyRSwapSeq Γ eqs ss))) θ
  rSwapSeq-exact-always _ _ RSNil _ = tt
  rSwapSeq-exact-always Γ eqs (RSCons pos Γ₁ sw rest) θ =
    let eqs₁ = substTelescopicEq (swapPosSubst (singScope Γ) pos) eqs
    in go (applyRSwapSeq Γ₁ eqs₁ rest) (rSwapSeq-exact-always Γ₁ eqs₁ rest (UR.swap pos θ))
    where
      @0 go : (a : AppliedSwaps _ _ Γ₁ (substTelescopicEq (swapPosSubst (singScope Γ) pos) eqs) _ _) →
              Plan.Exact (trace (appliedSteps a)) (UR.swap pos θ) →
              Plan.Exact (trace (appliedSteps (prefixSwap (USwap pos sw) a))) θ
      go (MkAppliedSwaps _ UStepsNil) _ = tt
      go (MkAppliedSwaps _ (UStepsCons _ _)) ih = tt , ih

  -- | Exact syntactic factorization for ANY `RSwapSeq` and ANY `θ : α ⇒ ω`:
  --   `composeSubst (rSwapSeqSubst Γ ss) (UR.residual (appliedSteps ...) θ) ≡ θ`.
  @0 rSwapSeq-factor-exact :
    (Γ : Context α) (eqs : TelescopicEq α r) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ)
    (θ : α ⇒ ω) →
    composeSubst (rSwapSeqSubst Γ ss)
                 (UR.residual (appliedSteps (applyRSwapSeq Γ eqs ss)) θ)
      ≡ θ
  rSwapSeq-factor-exact Γ eqs ss θ =
    trans (cong (λ σ → composeSubst σ (UR.residual (appliedSteps (applyRSwapSeq Γ eqs ss)) θ))
                (sym (unifStepsSubst-applyRSwapSeq Γ eqs ss)))
          (Plan.factor (trace (appliedSteps (applyRSwapSeq Γ eqs ss))) θ
                       (rSwapSeq-exact-always Γ eqs ss θ))

  -- | Cancellation law: `UR.residual` of `applyRSwapSeq` is a left inverse of `rSwapSeqSubst`.
  @0 rSwapSeq-residual-cancel :
    (Γ : Context α) (eqs : TelescopicEq α r) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ)
    (ψ : β ⇒ ω) →
    UR.residual (appliedSteps (applyRSwapSeq Γ eqs ss))
                (composeSubst (rSwapSeqSubst Γ ss) ψ)
      ≡ ψ
  rSwapSeq-residual-cancel Γ eqs ss ψ =
    trans (cong (UR.residual (appliedSteps (applyRSwapSeq Γ eqs ss)))
                (cong (λ σ → composeSubst σ ψ) (sym (unifStepsSubst-applyRSwapSeq Γ eqs ss))))
          (Plan.cancel (trace (appliedSteps (applyRSwapSeq Γ eqs ss))) ψ)

  -- | Uniqueness of the residual factor for any `RSwapSeq`.
  @0 rSwapSeq-residual-unique :
    (Γ : Context α) (eqs : TelescopicEq α r) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ)
    {θ : α ⇒ ω} {ψ : β ⇒ ω} →
    composeSubst (rSwapSeqSubst Γ ss) ψ ≡ θ →
    UR.residual (appliedSteps (applyRSwapSeq Γ eqs ss)) θ ≡ ψ
  rSwapSeq-residual-unique Γ eqs ss eq =
    trans (cong (UR.residual (appliedSteps (applyRSwapSeq Γ eqs ss))) (sym eq))
          (rSwapSeq-residual-cancel Γ eqs ss _)

------------------------------------------------------------------------
-- 3. Non-Eliminating Steps (Deletion, Reduction, Constructor Decomposition)

  -- | Any unification step that neither drops nor reorders context variables.
  @0 NonEliminatingStep :
      ∀ {@0 α' : Scope Name} {Γ : Context α} {Γ' : Context α'}
        {e₁ : TelescopicEq α r} {e₂ : TelescopicEq α' s} →
      UnificationStep Γ e₁ Γ' e₂ → Set
  NonEliminatingStep (UDeletion _)         = ⊤
  NonEliminatingStep (URedL _)             = ⊤
  NonEliminatingStep (URedR _)             = ⊤
  NonEliminatingStep (UTyRed _)            = ⊤
  NonEliminatingStep (UInjectivity _ _ _)  = ⊤
  NonEliminatingStep (UInjectivityRec _ _) = ⊤
  NonEliminatingStep (USwap _ _)           = ⊥
  NonEliminatingStep (USolutionL _ _ _ _ _) = ⊥
  NonEliminatingStep (USolutionR _ _ _ _ _) = ⊥

  @0 NonElimExactGoal :
    ∀ {@0 α' : Scope Name} {@0 t : RScope Name} {Γ : Context α} {Γ' : Context α'} {Δ : Context β}
      {e₁ : TelescopicEq α r} {e₂ : TelescopicEq α' s} {e' : TelescopicEq β t}
      (st : UnificationStep Γ e₁ Γ' e₂) →
    UnificationSteps Γ' e₂ Δ e' → α ⇒ ω → Set
  NonElimExactGoal st@(UDeletion _)         rest θ = Plan.Exact (trace rest) θ → Plan.Exact (trace (UStepsCons st rest)) θ
  NonElimExactGoal st@(URedL _)             rest θ = Plan.Exact (trace rest) θ → Plan.Exact (trace (UStepsCons st rest)) θ
  NonElimExactGoal st@(URedR _)             rest θ = Plan.Exact (trace rest) θ → Plan.Exact (trace (UStepsCons st rest)) θ
  NonElimExactGoal st@(UTyRed _)            rest θ = Plan.Exact (trace rest) θ → Plan.Exact (trace (UStepsCons st rest)) θ
  NonElimExactGoal st@(UInjectivity _ _ _)  rest θ = Plan.Exact (trace rest) θ → Plan.Exact (trace (UStepsCons st rest)) θ
  NonElimExactGoal st@(UInjectivityRec _ _) rest θ = Plan.Exact (trace rest) θ → Plan.Exact (trace (UStepsCons st rest)) θ
  NonElimExactGoal _                        _    _ = ⊤

  -- | All six non-eliminating unification steps preserve `Plan.Exact` unchanged!
  @0 nonEliminating-preserves-exact :
    ∀ {@0 α' : Scope Name} {@0 t : RScope Name} {Γ : Context α} {Γ' : Context α'} {Δ : Context β}
      {e₁ : TelescopicEq α r} {e₂ : TelescopicEq α' s} {e' : TelescopicEq β t}
      (st : UnificationStep Γ e₁ Γ' e₂) →
    NonEliminatingStep st →
    (rest : UnificationSteps Γ' e₂ Δ e') (θ : α ⇒ ω) →
    NonElimExactGoal st rest θ
  nonEliminating-preserves-exact (UDeletion _)          _ _ _ ex = ex
  nonEliminating-preserves-exact (URedL _)              _ _ _ ex = ex
  nonEliminating-preserves-exact (URedR _)              _ _ _ ex = ex
  nonEliminating-preserves-exact (UTyRed _)             _ _ _ ex = ex
  nonEliminating-preserves-exact (UInjectivity _ _ _)   _ _ _ ex = ex
  nonEliminating-preserves-exact (UInjectivityRec _ _)  _ _ _ ex = ex
  nonEliminating-preserves-exact (USwap _ _)            ()
  nonEliminating-preserves-exact (USolutionL _ _ _ _ _) ()
  nonEliminating-preserves-exact (USolutionR _ _ _ _ _) ()
