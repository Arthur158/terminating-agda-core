{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)

module Agda.Core.Metatheory.ProofIndices
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 r t : RScope Name

-- Every equation in the telescope compares proofs. The tail may depend
-- on earlier proofs. No assumption on the compared terms is necessary.
data ProofTel : ∀ {@0 α r} → Telescope α r → Set where
  done : ProofTel {α} EmptyTel
  more : ∀ {q x} {a : Type α} {tel : Telescope (α ▸ x) r}
       → isPropSort (typeSort a) ≡ True → ProofTel tel
       → ProofTel (ExtendTel q x a tel)

private
  @0 subst-prop : (σ : α ⇒ β) (a : Type α) → isPropSort (typeSort a) ≡ True
                → isPropSort (typeSort (substType σ a)) ≡ True
  subst-prop σ (El (SProp _) _) _ = refl
  subst-prop σ (El (SPropInf _) _) _ = refl
  subst-prop σ (El (STyp _) _) ()
  subst-prop σ (El (SInf _) _) ()
  subst-prop σ (El (SSSet _) _) ()
  subst-prop σ (El (SSSetInf _) _) ()

  @0 preserve : ∀ {tel : Telescope α r} (σ : α ⇒ β)
              → ProofTel tel → ProofTel (substTelescope σ tel)
  preserve σ done = done
  preserve σ (more {a = a} p ps) = more (subst-prop σ a p) (preserve (liftBindSubst σ) ps)

  opaque
    unfolding Scope RScope telescopeDrop
    @0 clash : ∀ {@0 x} {tel : Telescope α (x ◂ r)}
             → headProp tel ≡ False → ProofTel tel → ⊥
    clash eq (more p _) with trans (sym eq) p
    ... | ()

    @0 advance : ∀ {Γ : Context α} {Δ : Context β} {e : TelescopicEq α r} {f : TelescopicEq β t}
              → UnificationStep Γ e Δ f → ProofTel (telEqTel e) → ProofTel (telEqTel f)
    advance (UDeletion {Γ = Γ} {t₁ = u} _) (more {x = x} _ ps) =
      preserve (idSubst (singScope Γ) ▹ x ↦ u) ps
    advance (URedL _) ps = ps
    advance (URedR _) ps = ps
    advance (UTyRed _) (more p ps) = more p ps
    advance (USwap {Γ = Γ} {Ξ = TelEq _ _ _} pos _) ps = preserve (swapPosSubst (singScope Γ) pos) ps
    advance (USolutionL _ _ _ np _) ps = ⊥-elim (clash np ps)
    advance (USolutionR _ _ _ np _) ps = ⊥-elim (clash np ps)
    advance (UInjectivity _ _ np) ps = ⊥-elim (clash np ps)
    advance (UInjectivityRec _ np) ps = ⊥-elim (clash np ps)

    @0 impossible : ∀ {Γ : Context α} {e : TelescopicEq α r}
                  → UnificationStop Γ e → ProofTel (telEqTel e) → ⊥
    impossible (UConflictCon _ _ _ np _) = clash np
    impossible (UCycleL _ _ np _) = clash np
    impossible (UCycleR _ _ np _) = clash np

  @0 steps : ∀ {Γ : Context α} {Δ : Context β} {e : TelescopicEq α r} {f : TelescopicEq β t}
            → UnificationSteps Γ e Δ f → ProofTel (telEqTel e) → ProofTel (telEqTel f)
  steps UStepsNil ps = ps
  steps (UStepsCons st ss) ps = steps ss (advance st ps)

@0 proof-indices-cannot-conflict : ∀ {Γ : Context α} {e : TelescopicEq α r}
                                → ProofTel (telEqTel e) → UnificationStops Γ e → ⊥
proof-indices-cannot-conflict ps (UStop ss stop) = impossible stop (steps ss ps)
