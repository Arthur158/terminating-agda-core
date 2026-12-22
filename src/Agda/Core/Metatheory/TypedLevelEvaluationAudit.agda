{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk; EventuallyOkGen)
open import Agda.Core.Metatheory.TypedLevelEvaluation
import Agda.Core.Metatheory.ComputingApplication as A
import Agda.Core.Metatheory.ComputingApplicationAudit as C
import Agda.Core.Metatheory.ResumedConversionAudit as R
import Agda.Core.Metatheory.NeutralTransportAudit as N
open import Agda.Core.Metatheory.Normalization using (substTerm-SNil-id; substTop-liftBind)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-ext; substTerm-id; substTerm-comp)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl; coerce-subBindKeep-id)
open import Agda.Core.Metatheory.LevelTermination using (module Model)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Checkers.Converter using (convertTermCheck)
import Agda.Core.Metatheory.AuditSupport as Test

module Agda.Core.Metatheory.TypedLevelEvaluationAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 positive : ∀ {P Q : Set} → Either P Q → Set
  positive (Left _) = ⊤
  positive (Right _) = ⊥

  @0 obtain : ∀ {P Q : Set} (d : Either P Q) → positive d → P
  obtain (Left x) _ = x
  obtain (Right _) ()

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst local-kind
    coerce-subRefl coerce-subBindKeep-id
    substTerm-SNil-id substTop-liftBind substTerm-ext substTerm-id substTerm-comp Model.extend
    R.fn R.f R.law R.inst R.ctx R.ident R.image-typed N.nested C.twice C.z

  @0 twice-typed : ∀ {t} → CtxEmpty ⊢ t ∶ levelType → CtxEmpty ⊢ C.twice R.ident t ∶ levelType
  twice-typed d = TyApp R.image-typed (TyApp R.image-typed d)

  @0 recovered : EventuallyOk (sing sig) (λ _ → A.recover R.law N.nested)
  recovered = obtain (At.recover R.law (sing sig) N.nested refl
    (twice-typed (TyLMax TyLZero TyLZero)) (twice-typed TyLZero) tt tt) tt

  -- The checker supplies the typing tree, including its inserted casts.
  @0 higher : Term mempty
  higher = TApp (TAnn (TLam "f" (C.twice (TVar (⟨ "f" ⟩ inHere)) TLZero))
    (El (piSort {x = "f"} (typeSort R.fn) levelSort) (TPi QOmega "f" R.fn levelType)))
    (TLam "x" (TLSuc (TVar (⟨ "x" ⟩ inHere))))

  @0 checked : CtxEmpty ⊢ higher ∶ levelType
  checked = Test.extract (runTCM (checkType CtxEmpty higher levelType)
    (MkTCEnv (sing sig) (Test.fuel 48))) tt

  @0 higher-bound : EventuallyOkGen (sing sig)
    (λ i → convertTermCheck {{fl = i}} CtxEmpty higher (TLSuc (TLSuc TLZero)) levelType)
  higher-bound = obtain (decide (sing sig) checked (TyLSuc (TyLSuc TyLZero)) tt tt) tt

  @0 unequal : CtxEmpty ⊢ higher ≅ TLSuc TLZero ∶ levelType → ⊥
  unequal = negative (classify (sing sig) checked (TyLSuc TyLZero)) tt
    where
    @0 rejected : ∀ {P Q : Set} → Maybe (Either P Q) → Set
    rejected (Just (Right _)) = ⊤
    rejected _ = ⊥

    @0 negative : ∀ {P Q : Set} (r : Maybe (Either P Q)) → rejected r → Q
    negative (Just (Right bad)) _ = bad

  @0 local-level : Term mempty
  local-level = TLet "n" TLZero (TLSuc (TVar (⟨ "n" ⟩ inHere)))

  @0 local-typing : CtxEmpty ⊢ local-level ∶ levelType
  local-typing = TyLet TyLZero (TyLSuc TyTVar)

  @0 local-decision : Accept (classify (sing sig) local-typing (TyLSuc TyLZero))
  local-decision = tt

-- A global requires separate evidence even if it is itself a level.
private open module @0 G = Globals globals

@0 unsupported : (f : NameIn defScope) →
  (cv : CtxEmpty ⊢ getType sig f ≅ᵀ levelType) →
  classify (sing sig) (TyConv (TyDef {f = f}) cv) TyLZero ≡ Nothing
unsupported f cv = refl
