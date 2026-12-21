{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Unification
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.BranchAudit using
  (branch-globals; sig; B; no; yes; ff; bool; test; good; D; only; ix; nil)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ctxSubst-empty)
open import Agda.Core.Metatheory.LocalSubstitution
import Agda.Core.Metatheory.LocalContraction as L
import Agda.Core.Metatheory.BranchAudit as B0

open import Agda.Core.Metatheory.ProofAutomation
import Agda.Core.Metatheory.SubstitutionImages as S
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ctxWk-extend; DirectTy)
import Agda.Core.Metatheory.WeakeningImages as W
import Agda.Core.Metatheory.LocalSubstitutionAudit as A

module Agda.Core.Metatheory.WeakeningImagesAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig B D no yes ff bool
    B0.wrap B0.box B0.safe-case B0.branches B0.unified B0.field-var only ix nil test good
    telescopeDrop shrinkFromCut shrinkContext idShrinkSubst A.indexed A.arrow S.Fits
    substExtScopeKeep extScope subExtScope subToSubst

  -- Replay the solution f = no under every ambient weakening. The
  -- only nontrivial equality reads back the newest solved variable.
  @0 replay : ∀ {@0 β} (Δ : Context β) → NeedsTerm SNil Δ A.indexed
  replay Δ = auto , (tt , (square _ _ (UStepsCons (USolutionL inHere IsVarHere ff refl refl)
    UStepsNil) SNil ctxSubst-empty
      (cong (λ v → SNil ▹ "f" ↦ v) (sym (W.solved-top (singScope (CtxExtend Δ "f" bool)) ff))) , auto) , tt) , auto

  @0 stable-case : W.Stable CtxEmpty B0.safe-case bool
  stable-case = W.local A.indexed (λ {Δ = Δ} _ → replay Δ)

  private
    instance
      @0 registered : Build (W.Stable CtxEmpty B0.safe-case bool)
      registered = supply stable-case

  @0 substituted : CtxEmpty ⊢ B0.safe-case ∶ bool
  substituted = instantiate CtxEmpty (SNil ▹ "x" ↦ B0.safe-case)
    (TyTVar {Γ = CtxExtend CtxEmpty "x" bool} {x = ⟨ "x" ⟩ inHere})

  @0 substituted-let : CtxEmpty ⊢ B0.safe-case ∶ bool
  substituted-let = instantiate CtxEmpty (SNil ▹ "x" ↦ B0.safe-case)
    (TyTVar {Γ = CtxLet CtxEmpty "x" B0.safe-case bool} {x = ⟨ "x" ⟩ inHere})

  @0 beta-case : CtxEmpty ⊢ B0.safe-case ∶ bool
  beta-case = L.beta-stable stable-case (TyTVar {x = ⟨ "x" ⟩ inHere}) auto

  @0 zeta-case : CtxEmpty ⊢ B0.safe-case ∶ bool
  zeta-case = L.zeta-stable stable-case (TyTVar {x = ⟨ "x" ⟩ inHere}) auto

  @0 lifted : W.Stable (CtxExtend CtxEmpty "y" bool)
    (weakenTerm (subBindDrop subRefl) B0.safe-case) bool
  lifted = W.push (ctxWk-extend {x = "y"} CtxEmpty bool) stable-case

  @0 outside-direct : DirectTy A.indexed → ⊥
  outside-direct (_ , (_ , () , _) , _)

  -- The argument goes under a new binder, forcing actual weakening.
  @0 beneath : CtxEmpty , "x" ∶ bool ⊢
    TLam "a" (TVar (⟨ "x" ⟩ inThere inHere)) ∶ A.arrow
  beneath = TyLam {a = bool} {b = bool} TyTVar

  @0 beneath-result : CtxEmpty ⊢
    TLam "a" (weakenTerm (subBindDrop subRefl) B0.safe-case) ∶ A.arrow
  beneath-result = L.beta-stable stable-case beneath auto
