{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CoreSubjectReduction using (CtxSubst)
open import Agda.Core.Metatheory.LocalSubstitution using (Square; square)
import Agda.Core.Metatheory.SubstitutionSearch as S
import Agda.Core.Metatheory.TraceFactor as T
import Agda.Core.Metatheory.UnificationReplay as U

module Agda.Core.Metatheory.BranchFactor
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

-- Fix the two traces. The candidate substitution is determined by
-- projecting the target solution through the original trace.
module Compare {@0 α β γ ω : Scope Name} {@0 r s : RScope Name}
  {Γ : Context α} {Ξ : Context γ} {Θ : Context β} {Ω : Context ω}
  {e : TelescopicEq α r} {d : TelescopicEq β s}
  (source : UnificationSteps Γ e Ξ (TelEq TSNil TSNil EmptyTel))
  (δ : α ⇒ β) (target : UnificationSteps Θ d Ω (TelEq TSNil TSNil EmptyTel)) where

  private
    module F = T.Open ω
    @0 plan : F.Plan (unifStepsSubst (singScope Γ) source) (U.residual source)
    plan = F.trace source
    @0 solution : α ⇒ γ
    solution = unifStepsSubst (singScope Γ) source
    @0 actual : α ⇒ ω
    actual = composeSubst δ (unifStepsSubst (singScope Θ) target)

  @0 candidate : γ ⇒ ω
  candidate = U.residual source actual

  @0 Required : Set
  Required = F.Plan.Exact plan actual × CtxSubst candidate Ξ Ω

  @0 complete : ∀ {ρ} → CtxSubst ρ Ξ Ω → composeSubst solution ρ ≡ actual → Required
  complete {ρ} typed eq = F.Plan.necessary plan {ψ = ρ} eq ,
    transport (λ σ → CtxSubst σ Ξ Ω) (sym (F.Plan.unique plan {ψ = ρ} eq)) typed

  @0 build : Required → Square δ solution Ξ Θ d
  build (exact , typed) = square ω Ω target candidate typed (F.Plan.factor plan actual exact)

  @0 check : CtxSubst candidate Ξ Ω → TCM (Square δ solution Ξ Θ d)
  check typed = (λ h → build (h , typed)) <$> F.Plan.check plan actual

  -- Fail on incompatible indices before spending fuel on image typing.
  @0 discover : TCM Required
  discover = do
    exact ← F.Plan.check plan actual
    typed ← S.validate Ω Ξ candidate
    return (exact , typed)

  @0 synthesize : TCM (Square δ solution Ξ Θ d)
  synthesize = build <$> discover
