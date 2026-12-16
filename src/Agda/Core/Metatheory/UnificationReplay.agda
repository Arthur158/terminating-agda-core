{-# OPTIONS --erasure #-}

-- Reuse a refined branch derivation only when the actual fields are an
-- instance of the unifier. The trace proposes an instance, never proves it.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-comp; substType-comp)
open import Agda.Core.Metatheory.CoreSubjectReduction
import Agda.Core.Metatheory.GuardedCase as GC
import Agda.Core.Metatheory.PersistentTyping as P

module Agda.Core.Metatheory.UnificationReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 r s : RScope Name

opaque
  unfolding ScopeThings RScope

  -- A dependent tail is checked at the constructor index to its left.
  @0 guards : Singleton α → TelescopicEq α r → GC.Guards α
  guards a (TelEq TSNil TSNil EmptyTel) = GC.done
  guards a (TelEq (TSCons u us) (TSCons v vs) tel@(ExtendTel _ _ t _)) =
    GC.require t u v (guards a (TelEq us vs (telescopeDrop a tel u)))

  @0 shrink : ShrinkSubst α β → α ⇒ mempty → β ⇒ mempty
  shrink RNil SNil = SNil
  shrink (RKeep h) (SCons θ u) = SCons (shrink h θ) u
  shrink (RCons _ h) (SCons θ _) = shrink h θ

  @0 swap : SwapPos α β → α ⇒ mempty → β ⇒ mempty
  swap SPTop (SCons (SCons θ u) v) = SCons (SCons θ v) u
  swap (SPBind p) (SCons θ u) = SCons (swap p θ) u

  @0 match : (θ ψ : α ⇒ mempty) → TCM (θ ≡ ψ)
  match SNil SNil = return refl
  match (SCons θ u) (SCons ψ v) with synEqTerm u v
  ... | Nothing = tcError "Actual field disagrees with unification solution"
  ... | Just (Erased refl) = cong (λ ξ → SCons ξ u) <$> match θ ψ

@0 residual : ∀ {Γ : Context α} {Δ : Context β}
  {eq : TelescopicEq α r} {eq' : TelescopicEq β s}
  → UnificationSteps Γ eq Δ eq' → α ⇒ mempty → β ⇒ mempty
residual UStepsNil θ = θ
residual (UStepsCons (UDeletion _) k) θ = residual k θ
residual (UStepsCons (URedL _) k) θ = residual k θ
residual (UStepsCons (URedR _) k) θ = residual k θ
residual (UStepsCons (UTyRed _) k) θ = residual k θ
residual (UStepsCons (UInjectivity _ _ _) k) θ = residual k θ
residual (UStepsCons (UInjectivityRec _ _) k) θ = residual k θ
residual (UStepsCons (USwap p _) k) θ = residual k (swap p θ)
residual {Γ = Γ} (UStepsCons (USolutionL i _ u _ _) k) θ =
  residual k (shrink (shrinkFromCut (singScope Γ) i u) θ)
residual {Γ = Γ} (UStepsCons (USolutionR i _ u _ _) k) θ =
  residual k (shrink (shrinkFromCut (singScope Γ) i u) θ)

-- Both checks concern the actual runtime substitution. Solving an index
-- equation alone does not justify replacing an arbitrary dependent body.
module Trace {@0 α β : Scope Name} {@0 r : RScope Name}
  {Γ : Context α} {Δ : Context β} {eq : TelescopicEq α r}
  (steps : UnificationSteps Γ eq Δ (TelEq TSNil TSNil EmptyTel))
  (θ : α ⇒ mempty) where

  @0 solution : α ⇒ β
  solution = unifStepsSubst (singScope Γ) steps

  @0 remaining : β ⇒ mempty
  remaining = residual steps θ

  record Realization : Set where
    constructor verified
    field
      @0 indices : GC.Satisfied θ (guards (singScope Γ) eq)
      @0 factor : composeSubst solution remaining ≡ θ
  open Realization public

  @0 verify : TCM Realization
  verify = do
    eqs ← GC.solve θ (guards (singScope Γ) eq)
    same ← match (composeSubst solution remaining) θ
    return (verified eqs same)

  -- Pointwise equality of the entire substitution suffices, even if the
  -- syntax of the body itself is unsupported by syntactic comparison.
  @0 specialize : (b : Term α) (a : Type α) → Realization
    → CtxEmpty ⊢ substTerm remaining (substTerm solution b) ∶ substType remaining (substType solution a)
    → CtxEmpty ⊢ substTerm θ b ∶ substType θ a
  specialize b a witness t =
    let step = transport (λ v → CtxEmpty ⊢ v ∶ substType remaining (substType solution a))
                 (trans (substTerm-comp solution remaining b) (cong (λ ξ → substTerm ξ b) (factor witness))) t
    in transport (λ ty → CtxEmpty ⊢ substTerm θ b ∶ ty)
         (trans (substType-comp solution remaining a) (cong (λ ξ → substType ξ a) (factor witness))) step

  @0 direct : (b : Term α) (a : Type α) → Realization
    → CtxSubst remaining Δ CtxEmpty
    → P.Valid Δ (P.has (substTerm solution b) (substType solution a))
    → CtxEmpty ⊢ substTerm θ b ∶ substType θ a
  direct b a witness cs p = specialize b a witness (P.later p cs)
