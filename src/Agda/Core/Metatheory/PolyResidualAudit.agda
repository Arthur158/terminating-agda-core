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
open import Agda.Core.Metatheory.PolyIdentity using (id-type; poly-id; after-level)

module Agda.Core.Metatheory.PolyResidualAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open import Agda.Core.Metatheory.PolyMovingComplete using (Moves)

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

  @0 budget : TCEnv
  budget = MkTCEnv (sing sig) (fuel 48)

  @0 k : Term mempty
  k = TLet "t" TLZero (TVar (⟨ "t" ⟩ inHere))

  @0 partial-id : Term mempty
  partial-id = TLet "l" k (TApp poly-id (TVar (⟨ "l" ⟩ inHere)))

  @0 full : Term mempty
  full = TApp (TApp partial-id TLevel) TLZero

  @0 raw : ok (runTCM (inferType CtxEmpty full) budget)
  raw = tt

  @0 outside : family CtxEmpty (after-level k) ≡ Nothing
  outside = refl

  @0 partial-result : Inferred budget CtxEmpty partial-id
  partial-result = obtain (infer budget CtxEmpty partial-id) tt

  @0 exact-type : fst (fst partial-result) ≡ after-level k
  exact-type = refl

  @0 closed-mobile : Moves CtxEmpty partial-id (after-level k)
  closed-mobile = _ , refl

  @0 direct-mobile : Moves CtxEmpty (TApp poly-id k) (after-level k)
  direct-mobile = _ , refl

  @0 inferred : Inferred budget CtxEmpty full
  inferred = obtain (infer budget CtxEmpty full) tt

  @0 final-type : fst (fst inferred) ≡ El (STyp k) TLevel
  final-type = refl

  @0 checked : Accepted budget CtxEmpty full levelType
  checked = obtain (check budget CtxEmpty full levelType) tt

  @0 low : fails (infer (MkTCEnv (sing sig) None) CtxEmpty full)
  low = tt

  @0 wrong : fails (infer budget CtxEmpty (TApp (TApp partial-id TLevel) TLevel))
  wrong = tt
