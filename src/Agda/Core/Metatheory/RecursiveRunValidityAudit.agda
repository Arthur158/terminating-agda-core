{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.RecursiveRunValidity
open import Agda.Core.Metatheory.PublicRunValidity using (module Runs)
import Agda.Core.Metatheory.LevelFamilies as L
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.RecursiveRunValidityAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst
  private
    @0 Γ : Context (mempty ▸ "i")
    Γ = CtxExtend CtxEmpty "i" levelType
    @0 i : Term (mempty ▸ "i")
    i = TVar (⟨ "i" ⟩ inHere)
    @0 j : Term (mempty ▸ "i" ▸ "j")
    j = TVar (⟨ "j" ⟩ inHere)
    @0 k : Term (mempty ▸ "i" ▸ "j" ▸ "k")
    k = TVar (⟨ "k" ⟩ inHere)
    @0 goal : Type (mempty ▸ "i")
    goal = sortType (STyp (TLSuc i))
    @0 term : Term (mempty ▸ "i")
    term = TLet "j" (TAnn i levelType)
      (TApp (TAnn (TLam "k" (TSort (STyp k)))
        (L.arrow {x = "k"} QOmega (sortType (STyp (TLSuc k))))) j)
    @0 ρ : TCEnv
    ρ = MkTCEnv (sing sig) (fuel 48)
    @0 shape : Check Γ term goal
    shape = let-level (L.var L.top) (L.end (L.up (L.var (L.skip-let L.top))))
      (convert (apply (L.end (L.up (L.var L.top)))
        (lam (L.end (L.up (L.var L.top))) (convert (set-at (L.var L.top)))) (L.var L.local)))

  @0 returned : Γ ⊢ term ∶ goal
  returned = extract (runTCM (checkType Γ term goal) ρ) tt

  @0 exact : Runs.Check ρ returned × Certified returned
  exact = refl , certify (L.end (L.up (L.var L.top))) shape ρ returned refl

  private
    @0 valid : I.ContextOK Γ
    valid (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = level-type
    valid (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

  -- Use this very run as the newest image in beta substitution.
  @0 substituted : Γ ⊢ⁱ term ∶ goal
  substituted = I.beta {x = "z"} {σ = idSubst (singScope Γ)} {Γ} {Γ} {goal}
    {TVar (⟨ "z" ⟩ inHere)} {weakenType (subBindDrop subRefl) goal} {term}
    (I.identity Γ valid) (returned , snd exact) (I.var-stable {Γ = CtxExtend Γ "z" goal} (⟨ "z" ⟩ inHere))
