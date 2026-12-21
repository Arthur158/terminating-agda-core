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

module Agda.Core.Metatheory.PolyRunLetAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where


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

  @0 rebound : Term mempty
  rebound = TLet "r" full (TVar (⟨ "r" ⟩ inHere))

  @0 outer : Term mempty
  outer = TApp poly-id rebound

  @0 raw : ok (runTCM (inferType CtxEmpty outer) budget)
  raw = tt

  @0 type-arg : Term mempty
  type-arg = TApp (TApp (TApp poly-id (TLSuc TLZero)) (TSort (STyp TLZero))) TLevel

  @0 by-type : Term mempty
  by-type = TApp (TApp poly-id TLZero) type-arg

  @0 raw-type : ok (runTCM (inferType CtxEmpty by-type) budget)
  raw-type = tt

  @0 recovered : Inferred budget CtxEmpty outer
  recovered = obtain (infer budget CtxEmpty outer) tt

  @0 exact-outer : fst (fst recovered) ≡ after-level rebound
  exact-outer = refl

  @0 variable-result : Inferred budget CtxEmpty rebound
  variable-result = obtain (infer budget CtxEmpty rebound) tt

  @0 stored : fst (fst variable-result) ≡ El (STyp k) TLevel
  stored = refl

  @0 variable-checked : Accepted budget CtxEmpty rebound levelType
  variable-checked = obtain (check budget CtxEmpty rebound levelType) tt

  @0 polymorphic : Inferred budget CtxEmpty by-type
  polymorphic = obtain (infer budget CtxEmpty by-type) tt

  @0 local-call : Term mempty
  local-call = TLet "f" partial-id
    (TApp (TApp (TVar (⟨ "f" ⟩ inHere)) TLevel) TLZero)

  @0 local-raw : ok (runTCM (inferType CtxEmpty (TApp poly-id local-call)) budget)
  local-raw = tt

  @0 local-result : Inferred budget CtxEmpty (TApp poly-id local-call)
  local-result = obtain (infer budget CtxEmpty (TApp poly-id local-call)) tt

  @0 local-checked : Accepted budget CtxEmpty local-call levelType
  local-checked = obtain (check budget CtxEmpty local-call levelType) tt

  @0 arithmetic : Term mempty
  arithmetic = TLet "r" full (TLMax TLZero (TLSuc (TVar (⟨ "r" ⟩ inHere))))

  @0 arithmetic-result : Inferred budget CtxEmpty (TApp poly-id arithmetic)
  arithmetic-result = obtain (infer budget CtxEmpty (TApp poly-id arithmetic)) tt

  @0 applied-code : Term mempty
  applied-code = TApp by-type TLZero

  @0 applied-code-result : Inferred budget CtxEmpty applied-code
  applied-code-result = obtain (infer budget CtxEmpty applied-code) tt

  @0 exact-applied-code : fst (fst applied-code-result) ≡ El levelSort type-arg
  exact-applied-code = refl

  @0 nested-applied-code : Inferred budget CtxEmpty (TApp poly-id applied-code)
  nested-applied-code = obtain (infer budget CtxEmpty (TApp poly-id applied-code)) tt

  @0 bad-local : Term mempty
  bad-local = TLet "f" partial-id
    (TApp (TApp (TVar (⟨ "f" ⟩ inHere)) TLevel) TLevel)

  @0 bad-local-error : fails (infer budget CtxEmpty (TApp poly-id bad-local))
  bad-local-error = tt

  @0 bad-domain : fails (infer budget CtxEmpty (TApp by-type TLevel))
  bad-domain = tt

  @0 no-fuel : fails (infer (MkTCEnv (sing sig) None) CtxEmpty outer)
  no-fuel = tt

  -- Infer the exact stored sort after the local function leaves scope.
  @0 local-infer-ok : ok (runTCM (inferType CtxEmpty local-call) budget)
  local-infer-ok = tt

  @0 local-inferred : Inferred budget CtxEmpty local-call
  local-inferred = obtain (infer budget CtxEmpty local-call) tt

  @0 local-stored : fst (fst local-inferred) ≡ El (STyp k) TLevel
  local-stored = refl
