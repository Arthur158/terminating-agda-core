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

open import Agda.Core.Metatheory.PolyMovingComplete using (Moves; Follows)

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

  @0 outer : Term mempty
  outer = TApp poly-id full

  @0 outer-ok : ok (runTCM (inferType CtxEmpty outer) budget)
  outer-ok = tt

  @0 outer-result : Inferred budget CtxEmpty outer
  outer-result = obtain (infer budget CtxEmpty outer) tt

  @0 outer-type : fst (fst outer-result) ≡ after-level full
  outer-type = refl

  @0 lifted : Term mempty
  lifted = TLMax (TLSuc full) TLZero

  @0 reused : Term mempty
  reused = TApp (TApp (TApp poly-id lifted) (TSort (STyp full))) TLevel

  @0 reused-result : Inferred budget CtxEmpty reused
  reused-result = obtain (infer budget CtxEmpty reused) tt

  @0 retained : fst (fst reused-result) ≡ El (STyp lifted) (TSort (STyp full))
  retained = refl

  @0 wrong-level : fails (infer budget CtxEmpty (TApp poly-id (TApp partial-id TLevel)))
  wrong-level = tt

  @0 no-fuel : fails (infer (MkTCEnv (sing sig) None) CtxEmpty outer)
  no-fuel = tt

  -- The residual route consumes two arguments without a new family
  -- witness. The second use depends on conversion of the first call.
  @0 two-left : Follows CtxEmpty partial-id (after-level k) 2
  two-left = _ , refl

  @0 consumed : Follows CtxEmpty full (El (STyp k) TLevel) 0
  consumed = _ , refl

  @0 nested : Term mempty
  nested = TApp (TApp outer TLevel) TLZero

  @0 nested-use : Inferred budget CtxEmpty (TApp poly-id nested)
  nested-use = obtain (infer budget CtxEmpty (TApp poly-id nested)) tt

  @0 nested-type : fst (fst nested-use) ≡ after-level nested
  nested-type = refl

  @0 bad-universe : Term mempty
  bad-universe = TApp (TApp (TApp poly-id (TLSuc full)) TLevel) TLZero

  @0 conversion-fails : fails (infer budget CtxEmpty (TApp poly-id bad-universe))
  conversion-fails = tt
