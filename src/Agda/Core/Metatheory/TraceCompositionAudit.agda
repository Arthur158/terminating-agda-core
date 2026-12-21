{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.ComputedIndexAudit
open import Agda.Core.Metatheory.CoreSubjectReduction using (ctxSubst-empty)
open import Agda.Core.Metatheory.LocalSubstitution using (NeedsTerm; TyTerm-local; Square)
open import Agda.Core.Metatheory.ProofAutomation using (auto; trivial; both; identical; conversion)
import Agda.Core.Metatheory.TraceComposition as C
import Agda.Core.Metatheory.FreshSolution as F
import Agda.Core.Metatheory.DependentReplay as R

module Agda.Core.Metatheory.TraceCompositionAudit where

private
  instance
    @0 ig : Globals
    ig = audit-globals
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig B U D wrap noC yesC
    no bool boolTy target goal level frame branches motive choose source unpack rhs
    telescopeDrop shrinkFromCut shrinkContext idShrinkSubst
    substExtScopeKeep extScope subExtScope subToSubst

  @0 zero-tag : ∀ {@0 α} → Term α
  zero-tag = TDataCon {d = B} noC TSNil

  @0 payload : ∀ {@0 α} → Type α
  payload = El (STyp TLZero) (unFrame frame zero-tag)

  @0 fields : ∀ {@0 α} → Context α → Context (α ◂▸ dataFieldScope {d = D} wrap)
  fields Γ = branchCtx Γ (sigCons sig D wrap) TSNil

  @0 equations : ∀ {@0 α} → Context α →
    TelescopicEq (α ◂▸ dataFieldScope {d = D} wrap) (dataIxScope D)
  equations Γ = branchIndexEq Γ {d = D} {c = wrap} (sigData sig D) (sigCons sig D wrap)
    (sing (dataFieldScope {d = D} wrap)) TSNil (TSCons zero-tag (TSCons zero-tag TSNil))

  @0 remaining : ∀ {@0 α} → TelescopicEq (α ▸ "f") ("i" ◂ mempty)
  remaining = F.equation F.lhs "f" "i" QOmega payload zero-tag

  @0 first : UnificationSteps (fields CtxEmpty) (equations CtxEmpty)
    (CtxExtend CtxEmpty "f" payload) remaining
  first = UStepsCons (USolutionL (inThere inHere) (IsVarThereExt IsVarHere)
    zero-tag refl refl) UStepsNil

  @0 last-step : UnificationSteps (CtxExtend CtxEmpty "f" payload) remaining
    CtxEmpty (TelEq TSNil TSNil EmptyTel)
  last-step = UStepsCons (USolutionL inHere IsVarHere no refl refl) UStepsNil

  @0 larger : Context (mempty ▸ "z")
  larger = CtxExtend CtxEmpty "z" boolTy

  @0 across : C.Replay first (substExtScopeKeep (sing (dataFieldScope {d = D} wrap)) SNil)
    (fields larger) (equations larger) (liftBindSubst SNil)
    (CtxExtend larger "f" payload) remaining
  across = C.replay (UStepsCons (USolutionL (inThere inHere) (IsVarThereExt IsVarHere)
    zero-tag refl refl) UStepsNil) refl

  -- Reuse the payload proof after the selector specializes its type.
  @0 replay-case : ∀ {v} (t : CtxEmpty ⊢ v ∶ target) → NeedsTerm SNil larger t →
    NeedsTerm SNil larger (source t)
  replay-case t h = (tt , tt) ,
    ((C.prepend across last-step (F.replay F.lhs no ctxSubst-empty refl) , tt) , tt) , h

  @0 transported : ∀ {v} (t : CtxEmpty ⊢ v ∶ target) → NeedsTerm SNil larger t →
    larger ⊢ substTerm SNil (unpack v) ∶ boolTy
  transported t h = TyTerm-local ctxSubst-empty (source t) (replay-case t h)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig B U D wrap noC yesC
    no bool boolTy target goal level frame branches motive choose source unpack rhs
    telescopeDrop shrinkFromCut shrinkContext idShrinkSubst accepted wrapped selector argument
    substExtScopeKeep extScope subExtScope subToSubst larger
  @0 concrete : larger ⊢ substTerm SNil (unpack (wrapped selector argument)) ∶ boolTy
  concrete = transported accepted auto

  -- Reverse the binder order so the head solves the newest field.
  -- The second equation's type branches on the first index.
  @0 family : Telescope (mempty ▸ "y" ▸ "x" ▸ "i") ("j" ◂ mempty)
  family = ExtendTel QOmega "j"
    (El (STyp TLZero) (unFrame frame (TVar (⟨ "i" ⟩ inHere)))) EmptyTel

  @0 ordinary : ∀ {@0 α} → isPropSort (typeSort (boolTy {α})) ≡ False
  ordinary = refl

  @0 ordinary-payload : ∀ {@0 α} → isPropSort (typeSort (payload {α})) ≡ False
  ordinary-payload = refl

  module @0 Select = R.Head F.lhs (CtxExtend CtxEmpty "y" boolTy) "x" "i"
    QOmega boolTy boolTy zero-tag ordinary
    (TSCons (TVar (⟨ "y" ⟩ inThere inHere)) TSNil) (TSCons zero-tag TSNil) family
  module @0 Value = F.Field F.lhs CtxEmpty "y" "j" QOmega boolTy payload no ordinary-payload

  @0 specializes : Select.rest ≡ Value.problem
  specializes = refl

  @0 suffix : UnificationSteps (CtxExtend CtxEmpty "y" boolTy) Select.rest CtxEmpty
    (TelEq TSNil TSNil EmptyTel)
  suffix = F.Run.steps Value.source

  @0 all-contexts : ∀ {@0 β} (Δ : Context β) →
    Square (liftBindSubst (liftBindSubst SNil))
      (C.induced (appendSteps Select.source suffix)) CtxEmpty
      (CtxExtend (CtxExtend Δ "y" boolTy) "x" boolTy)
      (substTelescopicEq (liftBindSubst (liftBindSubst SNil)) Select.problem)
  all-contexts Δ = Select.At.continue (liftBindSubst SNil) (CtxExtend Δ "y" boolTy)
    suffix (Value.substitute ctxSubst-empty)

  -- A client can read the final factor even for an opaque suffix.
  @0 keeps-factor :
    (sq : Square (liftBindSubst {x = "f"} {y = "f"} SNil)
      (C.induced last-step) CtxEmpty (CtxExtend larger "f" payload) remaining) →
    Square.factor (C.prepend across last-step sq) ≡ Square.factor sq
  keeps-factor sq = refl
