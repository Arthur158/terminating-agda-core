{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (substTel-substTop; composeSubst-liftBind-cons)
open import Agda.Core.Metatheory.IntrinsicInversion using (Spine; cons)
open import Agda.Core.Metatheory.IntrinsicLets using (Env; Stable; extend)

module Agda.Core.Metatheory.IntrinsicSpines
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 r : RScope Name

-- Each tail uses the telescope instantiated with the actual preceding
-- argument. No uniformity, closedness or bound on the arity is required.
@0 Each : ∀ {Γ : Context α} {us : TermS α r} {tel} → Γ ⊢ˢ us ∶ tel → Set
Each TyNil = ⊤
Each {Γ = Γ} {us = TSCons u _} {ExtendTel _ _ a _} (TyCons _ ds) =
  Stable Γ u a × Each ds

@0 Ready : (Γ : Context α) → TermS α r → Telescope α r → Set
Ready Γ us tel = Σ[ d ∈ (Γ ⊢ˢ us ∶ tel) ] Each d

@0 transport-spine : ∀ {Γ : Context α} {Δ : Context β} {σ : α ⇒ β}
  {us : TermS α r} {tel} → Env σ Γ Δ → Ready Γ us tel →
  Spine Δ (substTermS σ us) (substTelescope σ tel)
transport-spine e (TyNil , _) = TyNil , 0 , tt
transport-spine {Γ = Γ} {Δ} {σ} {TSCons u us} {ExtendTel q x a tel} e (TyCons t ds , p , ps) =
  cons {x = x} {Γ = Δ} {q} {u = substTerm σ u} {a = substType σ a}
    {us = substTermS σ us} {tel = substTelescope (liftBindSubst {x = x} {y = x} σ) tel}
    (p e) (transport (Spine Δ (substTermS σ us))
      (substTel-substTop {x = x} σ (singScope Γ) (singScope Δ) u tel)
      (transport-spine {Γ = Γ} {Δ} {σ} e (ds , ps)))

opaque
  unfolding ScopeThings _≈S_
  -- Substituting into a lifted telescope and then consuming its head
  -- agrees with directly extending the original substitution.
  @0 tail-type : ∀ {@0 x} (σ : α ⇒ β) (Δ : Context β) (t : Term β)
    (tel : Telescope (α ▸ x) r) →
    substTelescope (idSubst (singScope Δ) ▹ x ↦ t)
      (substTelescope (liftBindSubst {x = x} {y = x} σ) tel) ≡
    substTelescope (σ ▹ x ↦ t) tel
  tail-type {x = x} σ Δ t tel =
    trans (substTelescope-comp (liftBindSubst {x = x} {y = x} σ) (idSubst (singScope Δ) ▹ x ↦ t) tel)
      (substTelescope-ext agree tel)
    where
    @0 agree : ∀ (@0 w) (k : w ∈ (_ ▸ x)) →
      lookupSubst (composeSubst (liftBindSubst {x = x} {y = x} σ) (idSubst (singScope Δ) ▹ x ↦ t)) w k
      ≡ lookupSubst (σ ▹ x ↦ t) w k
    agree _ (Zero ⟨ IsZero refl ⟩) = refl
    agree w (Suc n ⟨ IsSuc k ⟩) =
      trans (composeSubst-liftBind-cons {y = x} σ (idSubst (singScope Δ)) t w (inThere (n ⟨ k ⟩)))
        (trans (lookupSubst-cons-there-c {y = x} (composeSubst σ (idSubst (singScope Δ))) t w (n ⟨ k ⟩))
          (trans (lookup-composeSubst σ (idSubst (singScope Δ)) w (n ⟨ k ⟩))
            (trans (substTerm-id (singScope Δ) (lookupSubst σ w (n ⟨ k ⟩)))
              (sym (lookupSubst-cons-there-c {y = x} σ t w (n ⟨ k ⟩))))))

-- The target spine needs finite intrinsic evidence only. None of its
-- arguments must be stable under future substitutions.
opaque
  unfolding ScopeThings RScope extScope
  @0 instantiate : ∀ {Γ : Context α} {Δ : Context β} {σ : α ⇒ β}
    {us : TermS β r} {tel : Telescope α r} → Env σ Γ Δ →
    Spine Δ us (substTelescope σ tel) → Env (extSubst σ us) (addContextTel Γ tel) Δ
  instantiate {tel = EmptyTel} e (TyNil , _) = e
  instantiate {Γ = Γ} {Δ} {σ} {TSCons u us} {ExtendTel q x a tel} e (TyCons t ts , n , p , ps) =
    instantiate {Γ = Γ , x ∶ a} {Δ} {σ ▹ x ↦ u} {us} {tel}
      (extend {x = x} {σ} {Γ} {Δ} {a} e (t , n , p))
      (transport (Spine Δ us) (tail-type {x = x} σ Δ u tel) (ts , n , ps))

@0 specialize-body : ∀ {Γ : Context α} {Δ : Context β} {σ : α ⇒ β}
  {us : TermS β r} {tel : Telescope α r} {u a} → Env σ Γ Δ →
  Spine Δ us (substTelescope σ tel) → Stable (addContextTel Γ tel) u a →
  Δ ⊢ⁱ substTerm (extSubst σ us) u ∶ substType (extSubst σ us) a
specialize-body {Γ = Γ} {Δ} {σ} {us} {tel} e args p =
  p (instantiate {Γ = Γ} {Δ} {σ} {us} {tel} e args)
