{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.PolyRecognition
open import Agda.Core.Metatheory.CheckPath using (Accepted)
open import Agda.Core.Metatheory.PolyIdentity using (id-type; poly-id; endo)
open import Agda.Core.Metatheory.PolyApply using (apply-type; poly-apply)
open import Agda.Core.Metatheory.PolyCompose using (compose-type; compose-term)
open import Agda.Core.Metatheory.PolyHigherRank using (rank-type; rank-term)

module Agda.Core.Metatheory.PolyRecognitionAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open import Agda.Core.Metatheory.PolyAuditSupport using (ρ)

private
  @0 passes : ∀ {A : Set} → Maybe (Either TCError A) → Set
  passes (Just (Right _)) = ⊤
  passes _ = ⊥

  @0 obtain : ∀ {A : Set} (r : Maybe (Either TCError A)) → passes r → A
  obtain (Just (Right h)) _ = h

  @0 fails : ∀ {A : Set} → Maybe (Either TCError A) → Set
  fails (Just (Left _)) = ⊤
  fails _ = ⊥

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst id-type poly-id
    apply-type poly-apply compose-type compose-term rank-type rank-term

  @0 application : Inferred ρ CtxEmpty poly-apply
  application = obtain (infer ρ CtxEmpty poly-apply) tt

  @0 composition : Inferred ρ CtxEmpty compose-term
  composition = obtain (infer ρ CtxEmpty compose-term) tt

  @0 higher-rank : Inferred ρ CtxEmpty rank-term
  higher-rank = obtain (infer ρ CtxEmpty rank-term) tt

  @0 ident : Term mempty
  ident = TLam "x" (TVar (⟨ "x" ⟩ inHere))

  @0 lambda-check : Accepted ρ CtxEmpty ident (endo levelType)
  lambda-check = obtain (check ρ CtxEmpty ident (endo levelType)) tt

  @0 returned : Term mempty
  returned = TApp (TApp (TApp poly-id (TLMax TLZero TLZero)) (unType (endo levelType))) ident

  @0 extra-arrow : Accepted ρ CtxEmpty (TApp returned TLZero) levelType
  extra-arrow = obtain (check ρ CtxEmpty (TApp returned TLZero) levelType) tt

  @0 exhausted : fails (infer (MkTCEnv (sing sig) None) CtxEmpty poly-id)
  exhausted = tt

  @0 bad-input : infer-body CtxEmpty (TApp returned TLevel) ≡ Nothing
  bad-input = refl

  @0 bad-sort : family CtxEmpty (El (STyp (TLSuc TLZero)) TLevel) ≡ Nothing
  bad-sort = refl

  @0 computed : Term mempty
  computed = TApp poly-id (TLet "k" TLZero (TVar (⟨ "k" ⟩ inHere)))

  @0 raw-ok : ok (runTCM (inferType CtxEmpty computed) ρ)
  raw-ok = tt

  @0 outside-body : infer-body CtxEmpty computed ≡ Nothing
  outside-body = refl

  @0 automatic : Inferred ρ CtxEmpty computed
  automatic = obtain (infer ρ CtxEmpty computed) tt

  -- This check compares complete Pi types, including the inner binder.
  @0 open-Γ : Context (mempty ▸ "f")
  open-Γ = CtxExtend CtxEmpty "f" (endo levelType)

  @0 open-f : Term (mempty ▸ "f")
  open-f = TVar (⟨ "f" ⟩ inHere)

  @0 open-check : Accepted ρ open-Γ open-f (endo levelType)
  open-check = obtain (check ρ open-Γ open-f (endo levelType)) tt

  @0 needs-annotation : infer-body CtxEmpty (TApp ident TLZero) ≡ Nothing
  needs-annotation = refl

  @0 restored : Inferred ρ CtxEmpty (TApp (TAnn ident (endo levelType)) TLZero)
  restored = obtain (infer ρ CtxEmpty (TApp (TAnn ident (endo levelType)) TLZero)) tt
