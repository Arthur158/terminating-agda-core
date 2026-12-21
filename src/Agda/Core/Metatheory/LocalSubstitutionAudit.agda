{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Unification
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.BranchAudit using
  (branch-globals; sig; B; no; yes; ff; tt'; bool; test; good; reduced; D; only; ix; nil; scr; impossible)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-DataCon; SubstDirectTy; ctxSubst-empty)
open import Agda.Core.Metatheory.IntrinsicLets using (alias-conversion)
open import Agda.Core.Metatheory.LocalSubstitution
import Agda.Core.Metatheory.LocalContraction as L

open import Agda.Core.Metatheory.LocalEvidence
import Agda.Core.Metatheory.PersistentTyping as P
module Agda.Core.Metatheory.LocalSubstitutionAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig B no yes ff tt' bool
    D only ix nil scr telescopeDrop shrinkFromCut shrinkContext idShrinkSubst
    substExtScopeKeep test good reduced extScope subExtScope subToSubst

  @0 old-excludes-case : SubstDirectTy good → ⊥
  old-excludes-case ()

  @0 regular : CtxEmpty ⊢ test ff ∶ bool
  regular = substitute ctxSubst-empty good

  @0 forced : CtxEmpty ⊢ test ff ∶ bool
  forced = substitute ctxSubst-empty reduced

  -- The branch body, unlike the scrutinee, really changes.
  @0 select : ∀ {@0 α} → Term α → Term α
  select t = TCase {x = "z"} B (sing (dataIxScope B)) ff
    (BsCons (BBranch (sing no) (sing (dataFieldScope {d = B} no)) t)
      (BsCons (BAbsurd (sing yes) (sing (dataFieldScope {d = B} yes))) BsNil)) bool

  @0 source : CtxEmpty , "x" ∶ bool ⊢ select (TVar (⟨ "x" ⟩ inHere)) ∶ bool
  source = TyCase {d = B} {pars = TSNil} {ixs = TSNil} refl
    (TyData TyNil TyNil)
    (TyBsCons (TyBBranch no _ TyTVar)
      (TyBsCons (TyBAbsurdRed yes no ReducesTo-refl-DataCon (λ ())) TyBsNil))
    (TyDataCon TyNil)

  @0 changed : CtxEmpty ⊢ select tt' ∶ bool
  changed = L.beta {u = tt'} (TyDataCon TyNil) source tt auto

  -- Inlining a type alias removes the only cast obligation, even
  -- when the term being cast is an ambient variable.
  @0 outer : Context (mempty ▸ "y")
  outer = CtxEmpty , "y" ∶ levelType

  @0 local : CtxLet outer "A" TLevel (sortType levelSort) ⊢
    TVar (⟨ "y" ⟩ inThere inHere) ∶ El levelSort (TVar (⟨ "A" ⟩ inHere))
  local = TyConv TyTVar (alias-conversion inHere refl tt)

  @0 open-zeta : outer ⊢ TVar (⟨ "y" ⟩ inHere) ∶ levelType
  open-zeta = L.zeta TyLevel local tt (tt , same refl)

  -- The open branch from BranchAudit.open-unify-refuted. Its source
  -- solution fixes x to no. Substituting no changes solution to deletion.
  @0 xvar : Term (mempty ▸ "x")
  xvar = TVar (⟨ "x" ⟩ inHere)

  @0 pars : TermS (mempty ▸ "x") (dataParScope D)
  pars = TSNil
  @0 obj : Term (mempty ▸ "x")
  obj = TDataCon {d = D} only TSNil
  @0 body : Branch (mempty ▸ "x") only
  body = BBranch (sing only) (sing (dataFieldScope {d = D} only)) (test xvar)
  @0 result : Branch mempty only
  result = BBranch (sing only) (sing (dataFieldScope {d = D} only)) (test ff)

  @0 branch : TyBranch {x = "y"} (CtxExtend CtxEmpty "x" bool) (sigData sig D)
    pars (ix xvar) obj bool {c = only}
    body
  branch = TyBBranchUnify only (test xvar)
    (UStepsCons (USolutionR inHere IsVarHere ff refl refl) UStepsNil) good

  @0 compatible : NeedsBranch (SNil ▹ "x" ↦ ff) CtxEmpty branch
  compatible = square (mempty {{iMonoidScope}}) CtxEmpty (UStepsCons (UDeletion CRefl) UStepsNil)
    SNil ctxSubst-empty refl , auto

  @0 transported : TyBranch {x = "y"} CtxEmpty (sigData sig D)
    nil (ix ff) scr bool {c = only}
    result
  transported = TyBranch-local (L.bind-var {u = ff} (TyDataCon TyNil) tt) branch compatible

  -- Both variable images have the right type. Only one respects the solution.
  @0 incompatible : NeedsBranch (SNil ▹ "x" ↦ tt') CtxEmpty branch → ⊥
  incompatible h = impossible (TyBranch-local
    (L.bind-var {u = tt'} (TyDataCon TyNil) tt) branch h)

  @0 absurd-source : TyBranch {x = "y"} (CtxExtend CtxEmpty "x" bool) (sigData sig D)
    pars (ix tt') obj bool {c = only}
    (BAbsurd (sing only) (sing (dataFieldScope {d = D} only)))
  absurd-source = TyBAbsurd only (UStop UStepsNil (UConflictCon B no yes refl (λ ())))

  @0 absurd-target : TyBranch {x = "y"} CtxEmpty (sigData sig D)
    nil (ix tt') scr bool {c = only}
    (BAbsurd (sing only) (sing (dataFieldScope {d = D} only)))
  absurd-target = TyBranch-local (L.bind-var {u = ff} (TyDataCon TyNil) tt) absurd-source
    (UStop UStepsNil (UConflictCon B no yes refl (λ ())))

  @0 reusable : P.Valid (CtxExtend CtxEmpty "x" bool) (P.has (select xvar) bool)
  reusable = persistent source (λ _ → auto)

  @0 reusable-cast : P.Valid (CtxLet outer "A" TLevel (sortType levelSort))
    (P.has (TVar (⟨ "y" ⟩ inThere inHere)) (El levelSort (TVar (⟨ "A" ⟩ inHere))))
  reusable-cast = persistent local (λ _ → auto)

  -- No new transport lemma for a case underneath a lambda and let.
  @0 nested : Term (mempty ▸ "x")
  nested = TLam "a" (TLet "b" (TVar (⟨ "x" ⟩ inThere inHere))
    (select (TVar (⟨ "b" ⟩ inHere))))

  @0 arrow : ∀ {@0 α} → Type α
  arrow = El (piSort {x = "a"} levelSort levelSort) (TPi QOmega "a" bool bool)

  @0 nested-typing : CtxEmpty , "x" ∶ bool ⊢ nested ∶ arrow
  nested-typing = TyLam {a = bool} {b = bool} (TyLet {a = bool} {b = bool} TyTVar
    (TyCase {d = B} {pars = TSNil} {ixs = TSNil} refl (TyData TyNil TyNil)
      (TyBsCons (TyBBranch no _ TyTVar)
        (TyBsCons (TyBAbsurdRed yes no ReducesTo-refl-DataCon (λ ())) TyBsNil))
      (TyDataCon TyNil)))

  @0 nested-valid : P.Valid (CtxExtend CtxEmpty "x" bool) (P.has nested arrow)
  nested-valid = persistent nested-typing (λ _ → auto)
