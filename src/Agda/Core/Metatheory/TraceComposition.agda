{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.Metatheory.CoreTypingMetatheory using (sing-eq)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.LocalSubstitution using (Square; square)
import Agda.Core.Metatheory.TraceFactor as T

module Agda.Core.Metatheory.TraceComposition
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β γ δ ε ζ : Scope Name
  @0 r s t r′ s′ t′ : RScope Name

@0 induced : ∀ {Γ : Context α} {Δ : Context β} {e : TelescopicEq α r} {f : TelescopicEq β s} →
  UnificationSteps Γ e Δ f → α ⇒ β
induced {Γ = Γ} = unifStepsSubst (singScope Γ)

@0 right-id : (σ : α ⇒ β) (b : Singleton β) → composeSubst σ (idSubst b) ≡ σ
right-id SNil b = refl
right-id (SCons σ u) b = cong₂ SCons (right-id σ b) (substTerm-id b u)

-- Expose the composition hidden by the identity and final-step fast paths.
private
  @0 cons : ∀ {Γ : Context α} {Δ : Context β} {Θ : Context γ}
    {e : TelescopicEq α r} {f : TelescopicEq β s} {g : TelescopicEq γ t}
    (h : UnificationStep Γ e Δ f) (k : UnificationSteps Δ f Θ g) →
    induced (UStepsCons h k) ≡ composeSubst (unifStepSubst (singScope Γ) h) (induced k)
  cons {γ = γ} {Γ = Γ} (UDeletion _) k = sym (T.Open.identity γ (singScope Γ) (induced k))
  cons {γ = γ} {Γ = Γ} (URedL _) k = sym (T.Open.identity γ (singScope Γ) (induced k))
  cons {γ = γ} {Γ = Γ} (URedR _) k = sym (T.Open.identity γ (singScope Γ) (induced k))
  cons {γ = γ} {Γ = Γ} (UTyRed _) k = sym (T.Open.identity γ (singScope Γ) (induced k))
  cons {γ = γ} {Γ = Γ} (UInjectivity _ _ _) k = sym (T.Open.identity γ (singScope Γ) (induced k))
  cons {γ = γ} {Γ = Γ} (UInjectivityRec _ _) k = sym (T.Open.identity γ (singScope Γ) (induced k))
  cons {Γ = Γ} {Δ = Δ} h@(USwap _ _) UStepsNil =
    sym (right-id (unifStepSubst (singScope Γ) h) (singScope Δ))
  cons {Γ = Γ} {Δ = Δ} h@(USwap _ _) k@(UStepsCons _ _) =
    cong (λ b → composeSubst (unifStepSubst (singScope Γ) h) (unifStepsSubst b k))
      (sing-eq (unifStepTargetSing (singScope Γ) h) (singScope Δ))
  cons {Γ = Γ} {Δ = Δ} h@(USolutionL _ _ _ _ _) UStepsNil =
    sym (right-id (unifStepSubst (singScope Γ) h) (singScope Δ))
  cons {Γ = Γ} {Δ = Δ} h@(USolutionL _ _ _ _ _) k@(UStepsCons _ _) =
    cong (λ b → composeSubst (unifStepSubst (singScope Γ) h) (unifStepsSubst b k))
      (sing-eq (unifStepTargetSing (singScope Γ) h) (singScope Δ))
  cons {Γ = Γ} {Δ = Δ} h@(USolutionR _ _ _ _ _) UStepsNil =
    sym (right-id (unifStepSubst (singScope Γ) h) (singScope Δ))
  cons {Γ = Γ} {Δ = Δ} h@(USolutionR _ _ _ _ _) k@(UStepsCons _ _) =
    cong (λ b → composeSubst (unifStepSubst (singScope Γ) h) (unifStepsSubst b k))
      (sing-eq (unifStepTargetSing (singScope Γ) h) (singScope Δ))

@0 append : ∀ {Γ : Context α} {Δ : Context β} {Θ : Context γ}
    {e : TelescopicEq α r} {f : TelescopicEq β s} {g : TelescopicEq γ t}
    (p : UnificationSteps Γ e Δ f) (q : UnificationSteps Δ f Θ g) →
  induced (appendSteps p q) ≡ composeSubst (induced p) (induced q)
append {γ = γ} {Γ = Γ} UStepsNil q = sym (T.Open.identity γ (singScope Γ) (induced q))
append {γ = γ} {Γ = Γ} (UStepsCons h p) q =
  let σ = unifStepSubst (singScope Γ) h
  in trans (cons h (appendSteps p q))
    (trans (cong (composeSubst σ) (append p q))
      (trans (sym (T.Open.assoc γ σ (induced p) (induced q)))
        (cong (λ θ → composeSubst θ (induced q)) (sym (cons h p)))))

-- Intermediate factors need only commute. Typing is consumed once,
-- at the final refined context where the body is checked.
record Replay {@0 α β γ δ : Scope Name} {@0 r s r′ s′ : RScope Name}
  {Γ : Context α} {Ξ : Context β} {e : TelescopicEq α r} {f : TelescopicEq β s}
  (source : UnificationSteps Γ e Ξ f) (σ : α ⇒ γ) (Δ : Context γ)
  (d : TelescopicEq γ r′) (ρ : β ⇒ δ) (Ω : Context δ) (b : TelescopicEq δ s′) : Set where
  constructor replay
  field
    @0 target : UnificationSteps Δ d Ω b
    @0 exact : composeSubst (induced source) ρ ≡ composeSubst σ (induced target)

@0 chain : ∀ {Γ : Context α} {Ξ : Context β} {Λ : Context γ}
  {Δ : Context δ} {Ω : Context ε} {Φ : Context ζ}
  {e : TelescopicEq α r} {f : TelescopicEq β s} {g : TelescopicEq γ t}
  {d : TelescopicEq δ r′} {b : TelescopicEq ε s′} {c : TelescopicEq ζ t′}
  {p : UnificationSteps Γ e Ξ f} {q : UnificationSteps Ξ f Λ g}
  {σ : α ⇒ δ} {ρ : β ⇒ ε} {τ : γ ⇒ ζ} →
  Replay p σ Δ d ρ Ω b → Replay q ρ Ω b τ Φ c →
  Replay (appendSteps p q) σ Δ d τ Φ c
chain {ζ = ζ} {p = p} {q} {σ} {ρ} {τ} (replay l h) (replay k j) =
  replay (appendSteps l k)
    (trans (cong (λ θ → composeSubst θ τ) (append p q))
      (trans (T.Open.assoc ζ (induced p) (induced q) τ)
        (trans (cong (composeSubst (induced p)) j)
          (trans (sym (T.Open.assoc ζ (induced p) ρ (induced k)))
            (trans (cong (λ θ → composeSubst θ (induced k)) h)
              (trans (T.Open.assoc ζ σ (induced l) (induced k))
                (cong (composeSubst σ) (sym (append l k)))))))))

-- Reuse an existing proof for the residual problem. The result
-- exposes exactly the same target context, factor and typing.
@0 prepend : ∀ {Γ : Context α} {Ξ : Context β} {Λ : Context γ}
  {Δ : Context δ} {Ω : Context ε}
  {e : TelescopicEq α r} {f : TelescopicEq β s}
  {d : TelescopicEq δ r′} {b : TelescopicEq ε s′}
  {p : UnificationSteps Γ e Ξ f} {σ : α ⇒ δ} {ρ : β ⇒ ε} →
  Replay p σ Δ d ρ Ω b →
  (q : UnificationSteps Ξ f Λ (TelEq TSNil TSNil EmptyTel)) →
  Square ρ (induced q) Λ Ω b → Square σ (induced (appendSteps p q)) Λ Δ d
prepend h q sq =
  let joined = chain {q = q} h (replay (Square.steps sq) (Square.commutes sq))
  in square (Square.scope sq) (Square.target sq) (Replay.target joined)
       (Square.factor sq) (Square.typed sq) (Replay.exact joined)
