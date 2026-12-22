{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreSubjectReduction using (composeSubst-liftBind-cons)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (lookup-composeSubst; lookupSubst-cons-there-c)
import Agda.Core.Metatheory.LevelTree as T
import Agda.Core.Metatheory.OpenLevelRecovery as Recovery
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOkGen)
open import Agda.Core.Metatheory.TypedOpenLevels
open import Agda.Core.Metatheory.TypedLevelEvaluation using (local-kind)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substTerm-ext; substTerm-comp)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl; coerce-subBindKeep-id)
open import Agda.Core.Metatheory.SubstitutionCongruence using (consume-agree)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Checkers.Converter using (convertTermCheck)
import Agda.Core.Metatheory.AuditSupport as Test
import Agda.Core.Metatheory.OpenLevels as O

module Agda.Core.Metatheory.TypedOpenLevelsAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 Result : ∀ {P Q : Set} → Either P Q → Set
  Result {P} (Left _) = P
  Result {_} {Q} (Right _) = Q

  @0 witness-of : ∀ {P Q : Set} (d : Either P Q) → Result d
  witness-of (Left p) = p
  witness-of (Right q) = q

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst local-kind
    coerce-subRefl coerce-subBindKeep-id substTerm-ext substTerm-id substTerm-comp
    composeSubst-liftBind-cons lookup-composeSubst lookupSubst-cons-there-c consume-agree slot In.extend O.decide

  @0 ctx : Context ((mempty ▸ "i") ▸ "j")
  ctx = CtxExtend (CtxExtend CtxEmpty "i" levelType) "j" levelType

  @0 i j program target : Term ((mempty ▸ "i") ▸ "j")
  @0 fn : Type ((mempty ▸ "i") ▸ "j")
  fn = El (STyp (TLMax TLZero TLZero)) (TPi QOmega "x" levelType levelType)

  i = TVar (⟨ "i" ⟩ inThere inHere)
  j = TVar (⟨ "j" ⟩ inHere)
  -- A free variable under a higher-order binder, and a distinct one
  -- under a local definition. The target reverses the maximum.
  program = TLMax
    (TApp (TAnn (TLam "f" (TApp (TVar (⟨ "f" ⟩ inHere)) (TVar (⟨ "i" ⟩ inThere (inThere inHere)))))
      (El (piSort {x = "f"} (typeSort fn) levelSort) (TPi QOmega "f" fn levelType)))
      (TLam "x" (TLSuc (TVar (⟨ "x" ⟩ inHere)))))
    (TLet "y" j (TVar (⟨ "y" ⟩ inHere)))
  target = TLMax j (TLSuc i)

  @0 checked : ctx ⊢ program ∶ levelType
  checked = Test.extract (runTCM (checkType ctx program levelType)
    (MkTCEnv (sing sig) (Test.fuel 48))) tt

  @0 computed : T.Tree ctx program (TLMax (TLSuc i) j)
  computed = snd (evaluate (refl , refl , tt) checked tt)

  @0 equal : EventuallyOkGen (sing sig)
    (λ fl → convertTermCheck {{fl = fl}} ctx program target levelType)
  equal = witness-of (decide (sing sig) (refl , refl , tt) checked
    (TyLMax (TyTVar {x = ⟨ "j" ⟩ inHere}) (TyLSuc (TyTVar {x = ⟨ "i" ⟩ inThere inHere}))) tt tt)

  @0 distinct : ctx ⊢ program ≅ TLSuc i ∶ levelType → ⊥
  distinct = witness-of (decide (sing sig) (refl , refl , tt) checked
    (TyLSuc (TyTVar {x = ⟨ "i" ⟩ inThere inHere})) tt tt)

  -- A failed residual comparison refutes the unreduced applications.
  @0 ident : Term ((mempty ▸ "i") ▸ "j")
  ident = TLam "x" (TVar (⟨ "x" ⟩ inHere))
  @0 typed-id : ctx ⊢ ident ∶ fn
  typed-id = TyLam {a = levelType} {b = levelType} TyTVar
  @0 apart : ctx ⊢ TApp ident i ≅ TApp ident j ∶ levelType → ⊥
  apart = witness-of (Recovery.frames
    (application {Γ = ctx} {u = i} (refl , refl , tt) (TyApp typed-id TyTVar) tt)
    (application {Γ = ctx} {u = j} (refl , refl , tt) (TyApp typed-id TyTVar) tt))
