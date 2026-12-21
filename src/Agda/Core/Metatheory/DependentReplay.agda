{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTermS-comp; substTelescope-comp)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (substTerm-weaken-lift; subst-typeSort; substSort-preserves-prop)
open import Agda.Core.Metatheory.LocalSubstitution using (Square)
open import Agda.Core.Metatheory.TraceComposition using (Replay; replay; induced; prepend)
import Agda.Core.Metatheory.FreshSolution as F

module Agda.Core.Metatheory.DependentReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β γ : Scope Name
  @0 r : RScope Name

-- A commuting substitution square acts on the entire residual problem.
@0 residual : ∀ {@0 δ} {τ : α ⇒ β} {σ : α ⇒ γ} {ρ : β ⇒ δ} {υ : γ ⇒ δ} →
  composeSubst τ ρ ≡ composeSubst σ υ → (e : TelescopicEq α r) →
  substTelescopicEq ρ (substTelescopicEq τ e) ≡ substTelescopicEq υ (substTelescopicEq σ e)
residual {τ = τ} {σ} {ρ} {υ} eq (TelEq l k tel)
  rewrite substTermS-comp τ ρ l | substTermS-comp τ ρ k | substTelescope-comp τ ρ tel
        | substTermS-comp σ υ l | substTermS-comp σ υ k | substTelescope-comp σ υ tel
        | eq = refl

module Head {@0 α : Scope Name} {@0 r : RScope Name}
  (side : F.Side) (Γ : Context α) (x i : Name) (q : Qty)
  (dom : Type α) (a : Type (α ▸ x)) (u : Term α)
  (np : isPropSort (typeSort a) ≡ False)
  (l k : TermS (α ▸ x) r) (tel : Telescope (α ▸ x ▸ i) r) where

  @0 problem : TelescopicEq (α ▸ x) (i ◂ r)
  problem = F.problem-with side x i q a u l k tel

  @0 remaining : TelescopicEq (α ▸ x) r
  remaining = F.tail-at Γ x i dom u l k tel

  @0 rest : TelescopicEq α r
  rest = substTelescopicEq (idSubst (singScope Γ) ▹ x ↦ u) remaining

  @0 source : UnificationSteps (CtxExtend Γ x dom) problem Γ rest
  source = fst (F.peel side Γ x i q dom a u np l k tel)

  module At {@0 β : Scope Name} (σ : α ⇒ β) (Δ : Context β) where
    @0 lifted : (α ▸ x) ⇒ (β ▸ x)
    lifted = liftBindSubst σ
    @0 next : Context (β ▸ x)
    next = CtxExtend Δ x (substType σ dom)

    private
      @0 u′ : Term β
      u′ = substTerm σ u
      @0 tel′ : Telescope (β ▸ x ▸ i) r
      tel′ = substTelescope (liftBindSubst lifted) tel
      @0 here : TelescopicEq (β ▸ x) r
      here = F.tail-at Δ x i (substType σ dom) u′ (substTermS lifted l) (substTermS lifted k) tel′

      -- Dropping the head instantiates the rest of the telescope with
      -- its value. This second substitution must commute as well.
      @0 drop-head : substTelescopicEq lifted remaining ≡ here
      drop-head =
        let v = weakenTerm (subBindDrop {y = x} subRefl) u
            p = idSubst (singScope (CtxExtend Γ x dom)) ▹ i ↦ v
            b = singScope next
            eq = trans (F.commute {x = i} (singScope (CtxExtend Γ x dom)) b lifted v)
                   (cong (λ w → composeSubst (liftBindSubst lifted) (idSubst b ▹ i ↦ w))
                     (substTerm-weaken-lift {x = x} σ u))
        in cong (TelEq (substTermS lifted l) (substTermS lifted k))
             (trans (substTelescope-comp p lifted tel)
               (trans (cong (λ θ → substTelescope θ tel) eq)
                 (sym (substTelescope-comp (liftBindSubst lifted)
                   (idSubst b ▹ i ↦ weakenTerm (subBindDrop subRefl) u′) tel))))

      opaque
        unfolding ScopeThings
        @0 head-eq : (s : F.Side) →
          substTelescopicEq lifted (F.problem-with s x i q a u l k tel) ≡
          F.problem-with s x i q (substType lifted a) u′ (substTermS lifted l) (substTermS lifted k) tel′
        head-eq F.lhs rewrite substTerm-weaken-lift {x = x} σ u = refl
        head-eq F.rhs rewrite substTerm-weaken-lift {x = x} σ u = refl

      @0 υ : (β ▸ x) ⇒ β
      υ = idSubst (singScope Δ) ▹ x ↦ u′

      @0 target : Σ[ st ∈ UnificationSteps next (substTelescopicEq lifted problem) Δ
        (substTelescopicEq σ rest) ] (induced st ≡ υ)
      target rewrite trans (residual {τ = idSubst (singScope Γ) ▹ x ↦ u} {σ = lifted} {ρ = σ} {υ = υ}
                       (F.commute (singScope Γ) (singScope Δ) σ u) remaining) (cong (substTelescopicEq υ) drop-head)
                   | head-eq side =
        F.peel side Δ x i q (substType σ dom) (substType lifted a) u′
          (trans (cong isPropSort (sym (subst-typeSort lifted a)))
            (trans (substSort-preserves-prop lifted (typeSort a)) np))
          (substTermS lifted l) (substTermS lifted k) tel′

    @0 prefix : Replay source lifted next (substTelescopicEq lifted problem) σ Δ (substTelescopicEq σ rest)
    prefix = replay (fst target)
      (trans (cong (λ θ → composeSubst θ σ) (snd (F.peel side Γ x i q dom a u np l k tel)))
        (trans (F.commute (singScope Γ) (singScope Δ) σ u)
          (cong (composeSubst lifted) (sym (snd target)))))

    @0 continue : ∀ {Ξ : Context γ} (suffix : UnificationSteps Γ rest Ξ (TelEq TSNil TSNil EmptyTel)) →
      Square σ (induced suffix) Ξ Δ (substTelescopicEq σ rest) →
      Square lifted (induced (appendSteps source suffix)) Ξ next (substTelescopicEq lifted problem)
    continue = prepend prefix
