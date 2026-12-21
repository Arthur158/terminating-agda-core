{-# OPTIONS --erasure #-}

-- Reconstruct the original substitution one step at a time.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Unification
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
  using (_≈S_; lookupSubst-cons-there-c; lookup-composeSubst; substTerm-comp; substTerm-weaken-gen)
open import Agda.Core.Metatheory.CoreTypingMetatheory
  using (sing-eq; coerce-subBindDrop)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subBindDrop-subRefl)
open import Agda.Core.Metatheory.CoreSubjectReduction using (lookup-idSubst; substTerm-weaken-drop)
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.TCM.Instances
import Agda.Core.Metatheory.UnificationReplay as UR
import Agda.Core.Metatheory.GuardedCase as GC

module Agda.Core.Metatheory.TraceFactor
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β γ : Scope Name
  @0 r s : RScope Name
  @0 x y : Name

-- The residual may mention variables in an arbitrary target context.
-- Only evaluation of guards below requires a closed substitution.
module Open (@0 ω : Scope Name) where
  opaque
    unfolding _≈S_ ScopeThings RScope UR.shrink UR.swap swapPosSubst swapPosSubst2 swapTopSubst

    @0 ext : (σ τ : α ⇒ β) → σ ≈S τ → σ ≡ τ
    ext SNil SNil h = refl
    ext (SCons {x = x} σ u) (SCons τ v) h =
      cong₂ SCons (ext σ τ (λ w k →
        trans (sym (lookupSubst-cons-there-c {y = x} σ u w k))
          (trans (h w (inThere k)) (lookupSubst-cons-there-c {y = x} τ v w k)))) (h x inHere)

    @0 identity : (a : Singleton α) (θ : α ⇒ ω) → composeSubst (idSubst a) θ ≡ θ
    identity a θ = ext _ θ (λ w k → trans (lookup-composeSubst (idSubst a) θ w k)
      (cong (substTerm θ) (lookup-idSubst a w k)))

    @0 assoc : (σ : α ⇒ β) (τ : β ⇒ γ) (θ : γ ⇒ ω)
      → composeSubst (composeSubst σ τ) θ ≡ composeSubst σ (composeSubst τ θ)
    assoc SNil τ θ = refl
    assoc (SCons σ u) τ θ = cong₂ SCons (assoc σ τ θ) (substTerm-comp τ θ u)

    @0 drop-one : (σ : α ⇒ β) (θ : β ⇒ ω) (u : Term ω)
      → composeSubst (weakenSubst (subBindDrop subRefl) σ) (θ ▹ x ↦ u) ≡ composeSubst σ θ
    drop-one SNil θ u = refl
    drop-one {x = x} (SCons σ t) θ u = cong₂ SCons (drop-one {x = x} σ θ u)
      (substTerm-weaken-drop {x = x} θ u t)

    @0 drop-two : (σ : α ⇒ β) (θ : β ⇒ ω) (u v : Term ω)
      → composeSubst (weakenSubst (subBindDrop (subBindDrop subRefl)) σ)
          ((θ ▹ x ↦ u) ▹ y ↦ v) ≡ composeSubst σ θ
    drop-two SNil θ u v = refl
    drop-two {x = x} {y} (SCons σ t) θ u v =
      cong₂ SCons (drop-two {x = x} {y} σ θ u v)
        (substTerm-weaken-gen {p = subBindDrop {y = y} (subBindDrop {y = x} subRefl)}
          {σ = (θ ▹ x ↦ u) ▹ y ↦ v} {τ = θ}
          (λ w k → trans (cong (lookupSubst ((θ ▹ x ↦ u) ▹ y ↦ v) w)
            (trans (coerce-subBindDrop {y = y} (subBindDrop {y = x} subRefl) k) (cong (inThere {y = y}) (coerce-subBindDrop-subRefl {y = x} k))))
            (trans (lookupSubst-cons-there-c {y = y} (θ ▹ x ↦ u) v w (inThere k))
              (lookupSubst-cons-there-c {y = x} θ u w k))) t)

    @0 swap-factor : (a : Singleton α) (p : SwapPos α β) (θ : α ⇒ ω)
      → composeSubst (swapPosSubst a p) (UR.swap p θ) ≡ θ
    swap-factor (sing (Erased x ∷ Erased y ∷ a)) SPTop (SCons (SCons θ u) v) =
      cong (λ ρ → (ρ ▹ y ↦ u) ▹ x ↦ v)
        (trans (drop-two {x = x} {y} (idSubst (sing a)) θ v u) (identity (sing a) θ))
    swap-factor (sing (Erased z ∷ Erased x ∷ a)) (SPBind p) (SCons θ u) =
      cong (λ ρ → ρ ▹ z ↦ u)
        (trans (drop-one {x = z} (swapPosSubst (sing (Erased x ∷ a)) p) (UR.swap p θ) u)
          (swap-factor (sing (Erased x ∷ a)) p θ))

    -- Kept variables are already present with exactly the right syntax.
    -- Each removed variable must agree with its reconstructed value.
    @0 Solved : ShrinkSubst α β → α ⇒ ω → Set
    Solved RNil SNil = ⊤
    Solved (RKeep h) (SCons θ _) = Solved h θ
    Solved (RCons u h) (SCons θ v) = (substTerm (UR.shrink h θ) u ≡ v) × Solved h θ

    @0 check-solved : (h : ShrinkSubst α β) (θ : α ⇒ ω) → TCM (Solved h θ)
    check-solved RNil SNil = return tt
    check-solved (RKeep h) (SCons θ _) = check-solved h θ
    check-solved (RCons u h) (SCons θ v) with synEqTerm (substTerm (UR.shrink h θ) u) v
    ... | Nothing = tcError "Actual field disagrees with unification solution"
    ... | Just (Erased eq) = (λ p → eq , p) <$> check-solved h θ

    @0 shrink-factor : (h : ShrinkSubst α β) (θ : α ⇒ ω) → Solved h θ
      → composeSubst (shrinkSubstToSubst h) (UR.shrink h θ) ≡ θ
    shrink-factor RNil SNil _ = refl
    shrink-factor (RKeep {x = x} h) (SCons θ u) p =
      cong (λ ρ → SCons ρ u) (trans (drop-one {x = x} (shrinkSubstToSubst h) (UR.shrink h θ) u)
        (shrink-factor h θ p))
    shrink-factor (RCons u h) (SCons θ v) (eq , p) = cong₂ SCons (shrink-factor h θ p) eq

    @0 shrink-cancel : (h : ShrinkSubst α β) (ψ : β ⇒ ω)
      → UR.shrink h (composeSubst (shrinkSubstToSubst h) ψ) ≡ ψ
    shrink-cancel RNil SNil = refl
    shrink-cancel (RKeep {x = x} h) (SCons ψ u) =
      cong (λ ρ → SCons ρ u) (trans (cong (UR.shrink h)
        (drop-one {x = x} (shrinkSubstToSubst h) ψ u)) (shrink-cancel h ψ))
    shrink-cancel (RCons u h) ψ = shrink-cancel h ψ

    @0 swap-cancel : (a : Singleton α) (p : SwapPos α β) (ψ : β ⇒ ω)
      → UR.swap p (composeSubst (swapPosSubst a p) ψ) ≡ ψ
    swap-cancel (sing (Erased x ∷ Erased y ∷ a)) SPTop (SCons (SCons ψ u) v) =
      cong (λ ρ → (ρ ▹ x ↦ u) ▹ y ↦ v)
        (trans (drop-two {x = x} {y} (idSubst (sing a)) ψ u v) (identity (sing a) ψ))
    swap-cancel (sing (Erased z ∷ Erased x ∷ a)) (SPBind p) (SCons ψ u) =
      cong (λ ρ → ρ ▹ z ↦ u) (trans (cong (UR.swap p)
        (drop-one {x = z} (swapPosSubst (sing (Erased x ∷ a)) p) ψ u))
        (swap-cancel (sing (Erased x ∷ a)) p ψ))

    @0 solved-image : (h : ShrinkSubst α β) (ψ : β ⇒ ω)
      → Solved h (composeSubst (shrinkSubstToSubst h) ψ)
    solved-image RNil SNil = tt
    solved-image (RKeep {x = x} h) (SCons ψ u) =
      transport (Solved h) (sym (drop-one {x = x} (shrinkSubstToSubst h) ψ u)) (solved-image h ψ)
    solved-image (RCons u h) ψ =
      cong (λ ρ → substTerm ρ u) (shrink-cancel h ψ) , solved-image h ψ


  -- The residual is a left inverse on every instance. Exact characterizes
  -- its image by local equations at the eliminated variables.
  record Plan (σ : α ⇒ β) (project : α ⇒ ω → β ⇒ ω) : Set₁ where
    constructor plan
    field
      @0 Exact : α ⇒ ω → Set
      @0 check : (θ : α ⇒ ω) → TCM (Exact θ)
      @0 factor : (θ : α ⇒ ω) → Exact θ → composeSubst σ (project θ) ≡ θ
      @0 cancel : (ψ : β ⇒ ω) → project (composeSubst σ ψ) ≡ ψ
      @0 image : (ψ : β ⇒ ω) → Exact (composeSubst σ ψ)

    @0 necessary : ∀ {θ ψ} → composeSubst σ ψ ≡ θ → Exact θ
    necessary {ψ = ψ} eq = transport Exact eq (image ψ)

    @0 unique : ∀ {θ ψ} → composeSubst σ ψ ≡ θ → project θ ≡ ψ
    unique {ψ = ψ} eq = trans (cong project (sym eq)) (cancel ψ)

  private
    open Plan

    @0 keep : (a : Singleton α) → Plan (idSubst a) (λ θ → θ)
    keep a = plan (λ _ → ⊤) (λ _ → return tt) (λ θ _ → identity a θ) (identity a) (λ _ → tt)

    @0 permute : (a : Singleton α) (p : SwapPos α β) → Plan (swapPosSubst a p) (UR.swap p)
    permute a p = plan (λ _ → ⊤) (λ _ → return tt) (λ θ _ → swap-factor a p θ)
      (swap-cancel a p) (λ _ → tt)

    @0 solve : (h : ShrinkSubst α β) → Plan (shrinkSubstToSubst h) (UR.shrink h)
    solve h = plan (Solved h) (check-solved h) (shrink-factor h) (shrink-cancel h) (solved-image h)

    @0 combine : ∀ {σ : α ⇒ β} {τ : β ⇒ γ} {ρ : α ⇒ γ} {p q}
      → Plan σ p → Plan τ q → composeSubst σ τ ≡ ρ → Plan ρ (λ θ → q (p θ))
    combine {σ = σ} {τ} {ρ} {p} {q} l k eq = plan
      (λ θ → Exact l θ × Exact k (p θ))
      (λ θ → do h ← check l θ
                rest ← check k (p θ)
                return (h , rest))
      (λ θ h → trans (expand (q (p θ)))
        (trans (cong (composeSubst σ) (factor k (p θ) (snd h))) (factor l θ (fst h))))
      (λ ψ → trans (cong q (strip ψ)) (cancel k ψ))
      (λ ψ → transport (Exact l) (sym (expand ψ)) (image l (composeSubst τ ψ)) ,
              transport (Exact k) (sym (strip ψ)) (image k ψ))
      where
        @0 expand : ∀ ψ → composeSubst ρ ψ ≡ composeSubst σ (composeSubst τ ψ)
        expand ψ = trans (cong (λ ξ → composeSubst ξ ψ) (sym eq)) (assoc σ τ ψ)

        @0 strip : ∀ ψ → p (composeSubst ρ ψ) ≡ composeSubst τ ψ
        strip ψ = trans (cong p (expand ψ)) (cancel l (composeSubst τ ψ))

    @0 align : ∀ {Γ : Context β} {Δ : Context γ}
      {e : TelescopicEq β r} {e' : TelescopicEq γ s}
      (σ : α ⇒ β) (k : UnificationSteps Γ e Δ e') (b : Singleton β)
      → composeSubst σ (unifStepsSubst (singScope Γ) k) ≡ composeSubst σ (unifStepsSubst b k)
    align {Γ = Γ} σ k b = cong (λ a → composeSubst σ (unifStepsSubst a k)) (sing-eq (singScope Γ) b)

  -- Follow the fast paths in unifStepsSubst. Steps that leave the
  -- context unchanged have no reconstruction obligations.
  private
    @0 prepend : ∀ {Γ : Context α} {Δ : Context β} {Ξ : Context γ}
      {e : TelescopicEq α r} {e' : TelescopicEq β s} {@0 t} {e'' : TelescopicEq γ t}
      (st : UnificationStep Γ e Δ e') (k : UnificationSteps Δ e' Ξ e'')
      → Plan (unifStepsSubst (singScope Δ) k) (UR.residual k)
      → Plan (unifStepsSubst (singScope Γ) (UStepsCons st k)) (UR.residual (UStepsCons st k))
    prepend (UDeletion _) k rest = rest
    prepend (URedL _) k rest = rest
    prepend (URedR _) k rest = rest
    prepend (UTyRed _) k rest = rest
    prepend (UInjectivity _ _ _) k rest = rest
    prepend (UInjectivityRec _ _) k rest = rest
    prepend {Γ = Γ} (USwap p _) UStepsNil _ = permute (singScope Γ) p
    prepend {Γ = Γ} (USolutionL i _ u _ _) UStepsNil _ = solve (shrinkFromCut (singScope Γ) i u)
    prepend {Γ = Γ} (USolutionR i _ u _ _) UStepsNil _ = solve (shrinkFromCut (singScope Γ) i u)
    prepend {Γ = Γ} (USwap p _) k@(UStepsCons _ _) rest =
      combine (permute (singScope Γ) p) rest
        (align (swapPosSubst (singScope Γ) p) k (swapPosSing (singScope Γ) p))
    prepend {Γ = Γ} (USolutionL i _ u _ _) k@(UStepsCons _ _) rest =
      let h = shrinkFromCut (singScope Γ) i u
      in combine (solve h) rest (align (shrinkSubstToSubst h) k (cutSing (singScope Γ) i))
    prepend {Γ = Γ} (USolutionR i _ u _ _) k@(UStepsCons _ _) rest =
      let h = shrinkFromCut (singScope Γ) i u
      in combine (solve h) rest (align (shrinkSubstToSubst h) k (cutSing (singScope Γ) i))

  @0 trace : ∀ {Γ : Context α} {Δ : Context β}
    {e : TelescopicEq α r} {e' : TelescopicEq β s}
    (k : UnificationSteps Γ e Δ e')
    → Plan (unifStepsSubst (singScope Γ) k) (UR.residual k)
  trace {Γ = Γ} UStepsNil = keep (singScope Γ)
  trace (UStepsCons st k) = prepend st k (trace k)

open Open mempty public

@0 verify-guarded : ∀ {Γ : Context α} {Δ : Context β} {e : TelescopicEq α r}
  (k : UnificationSteps Γ e Δ (TelEq TSNil TSNil EmptyTel)) (θ : α ⇒ mempty)
  → GC.Satisfied θ (UR.guards (singScope Γ) e)
  → TCM (UR.Trace.Realization k θ)
verify-guarded k θ eqs = do
  h ← Plan.check (trace k) θ
  return (UR.Trace.verified eqs (Plan.factor (trace k) θ h))

@0 verify : ∀ {Γ : Context α} {Δ : Context β} {e : TelescopicEq α r}
  (k : UnificationSteps Γ e Δ (TelEq TSNil TSNil EmptyTel)) (θ : α ⇒ mempty)
  → TCM (UR.Trace.Realization k θ)
verify {Γ = Γ} {e = e} k θ = do
  eqs ← GC.solve θ (UR.guards (singScope Γ) e)
  verify-guarded k θ eqs
