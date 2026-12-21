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
open import Agda.Core.Metatheory.CoreSubjectReduction using (CtxSubst; ctxSubst-empty)
open import Agda.Core.Metatheory.LocalSubstitution
import Agda.Core.Metatheory.LocalContraction as L
import Agda.Core.Metatheory.BranchAudit as B0

open import Agda.Core.Metatheory.ProofAutomation
import Agda.Core.Metatheory.SubstitutionImages as S
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ctxWk-extend; DirectTy)
import Agda.Core.Metatheory.WeakeningImages as W
import Agda.Core.Metatheory.FreshSolution as F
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

  -- The theorem supplies the trace, typed factor and exact equation.
  @0 replay : ∀ {@0 β} (Δ : Context β) → NeedsTerm SNil Δ A.indexed
  replay Δ = auto , (tt , (F.replay F.lhs ff ctxSubst-empty refl , auto) , tt) , auto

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

  -- The right-hand variable x is solved by the older variable y.
  -- Weakening through z must skip z as well as the new field x.
  @0 prefix : Context (mempty ▸ "y")
  prefix = CtxExtend CtxEmpty "y" bool

  @0 ordinary : ∀ {@0 α} → isPropSort (typeSort (bool {α})) ≡ False
  ordinary = refl

  module @0 Open = F.Field F.rhs prefix "x" "i" QOmega bool bool (TVar (⟨ "y" ⟩ inHere)) ordinary

  @0 under-z : Open.Target (subToSubst (singScope prefix) (subBindDrop subRefl))
    (CtxExtend prefix "z" bool)
  under-z = Open.weakening (ctxWk-extend prefix bool)

  @0 specialize : Open.Target (SNil ▹ "y" ↦ ff) CtxEmpty
  specialize = Open.substitute (L.bind-var {u = ff} (TyDataCon TyNil) tt)

  -- The target solution for x reads y past the inserted z.
  @0 skips-z : unifStepsSubst (singScope (CtxExtend (CtxExtend prefix "z" bool) "x" bool))
    (Square.steps (Open.weakening (ctxWk-extend {x = "z"} prefix bool))) ≡
      (idSubst (singScope (CtxExtend prefix "z" bool)) ▹ "x" ↦ TVar (⟨ "y" ⟩ inThere inHere))
  skips-z = F.Run.exact (Open.target-run (subToSubst (singScope prefix) (subBindDrop subRefl)) (CtxExtend prefix "z" bool))

  @0 retains-prefix : ∀ {@0 β} {σ : (mempty ▸ "y") ⇒ β} {Δ} (cs : CtxSubst σ prefix Δ) →
    Square.factor (Open.substitute cs) ≡ σ
  retains-prefix cs = refl
