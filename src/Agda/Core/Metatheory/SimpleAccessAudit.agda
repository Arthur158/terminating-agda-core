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
open import Agda.Core.Metatheory.CheckPath using (Accepted)
open import Agda.Core.Metatheory.SimpleRecognition
import Agda.Core.Metatheory.PolyRecognition as P
open import Agda.Core.Metatheory.PolyIdentity using (id-type; endo)

module Agda.Core.Metatheory.SimpleAccessAudit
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
  unfolding ScopeThings RScope extScope subExtScope subToSubst id-type

  -- Two entries with identical names. Only the older entry is simple.
  @0 Γ : Context ((mempty ▸ "i") ▸ "i")
  Γ = CtxExtend (CtxExtend CtxEmpty "i" levelType) "i" id-type

  @0 whole-context : context Γ ≡ Nothing
  whole-context = refl

  @0 older : Term ((mempty ▸ "i") ▸ "i")
  older = TVar (⟨ "i" ⟩ inThere inHere)

  @0 free : Inferred ρ Γ older
  free = obtain (infer ρ Γ older) tt

  @0 blocked : input Γ (TVar (⟨ "i" ⟩ inHere)) ≡ Nothing
  blocked = refl

  -- Read the free level below both a lambda and a let. Also use both
  -- new binders, which the worker checks at their actual simple types.
  @0 nested : Term ((mempty ▸ "i") ▸ "i")
  nested = TApp (TAnn (TLam "i" (TLet "i" (TVar (⟨ "i" ⟩ inHere))
    (TLMax (TVar (⟨ "i" ⟩ inHere))
      (TVar (⟨ "i" ⟩ inThere (inThere (inThere inHere))))))) (endo levelType)) older

  @0 nested-infer : Inferred ρ Γ nested
  nested-infer = obtain (infer ρ Γ nested) tt

  @0 nested-check : Accepted ρ Γ nested levelType
  nested-check = obtain (check ρ Γ nested levelType) tt

  @0 applied : Term ((mempty ▸ "i") ▸ "i")
  applied = TApp (TVar (⟨ "i" ⟩ inHere)) nested

  @0 poly-result : P.Inferred ρ Γ applied
  poly-result = obtain (P.infer ρ Γ applied) tt

  @0 exhausted : fails (P.infer (MkTCEnv (sing sig) None) Γ applied)
  exhausted = tt

  @0 bad-value : fails (check ρ Γ nested (sortType levelSort))
  bad-value = tt

  -- A same-named local must not hide an unsupported outer reference.
  @0 skip-local : input Γ (TLet "i" TLZero (TVar (⟨ "i" ⟩ inThere inHere))) ≡ Nothing
  skip-local = refl

  @0 local-only : Inferred ρ Γ (TLet "i" TLZero (TVar (⟨ "i" ⟩ inHere)))
  local-only = obtain (infer ρ Γ (TLet "i" TLZero (TVar (⟨ "i" ⟩ inHere)))) tt
