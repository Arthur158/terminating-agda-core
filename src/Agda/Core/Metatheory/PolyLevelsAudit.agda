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
open import Agda.Core.Metatheory.PolyIdentity using (id-type; poly-id)

module Agda.Core.Metatheory.PolyLevelsAudit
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

  -- Let binds an annotated universe-polymorphic lambda. The inner
  -- application returns a level that can be used again in a type.
  @0 k : Term mempty
  k = TLet "f" poly-id
    (TApp (TApp (TApp (TVar (⟨ "f" ⟩ inHere)) TLZero) TLevel) TLZero)

  @0 inferred : Inferred ρ CtxEmpty k
  inferred = obtain (infer ρ CtxEmpty k) tt

  @0 checked : Accepted ρ CtxEmpty k levelType
  checked = obtain (check ρ CtxEmpty k levelType) tt

  @0 call : Term mempty
  call = TApp (TApp (TApp poly-id (TLSuc k)) (TSort (STyp k))) TLevel

  @0 full : Inferred ρ CtxEmpty call
  full = obtain (infer ρ CtxEmpty call) tt

  @0 exact-level : fst (fst full) ≡ sortType (STyp k)
  exact-level = refl

  @0 at-target : Accepted ρ CtxEmpty call (sortType (STyp k))
  at-target = obtain (check ρ CtxEmpty call (sortType (STyp k))) tt

  @0 nested : Term mempty
  nested = TLet "f" k (TLMax (TVar (⟨ "f" ⟩ inHere))
    (TLet "f" poly-id (TApp (TApp (TApp (TVar (⟨ "f" ⟩ inHere)) TLZero) TLevel)
      (TVar (⟨ "f" ⟩ inThere inHere)))))

  @0 deeper : TCEnv
  deeper = MkTCEnv (sing sig) (fuel 48)

  @0 old-budget : fails (infer ρ CtxEmpty (TApp poly-id nested))
  old-budget = tt

  @0 shadowed : Inferred deeper CtxEmpty (TApp poly-id nested)
  shadowed = obtain (infer deeper CtxEmpty (TApp poly-id nested)) tt

  @0 exhausted : fails (infer (MkTCEnv (sing sig) None) CtxEmpty (TApp poly-id k))
  exhausted = tt

  @0 wrong-target : fails (check ρ CtxEmpty call levelType)
  wrong-target = tt

  @0 wrong-argument : Term mempty
  wrong-argument = TLet "f" poly-id
    (TApp (TApp (TApp (TVar (⟨ "f" ⟩ inHere)) TLZero) TLevel) TLevel)

  @0 no-witness : calculation CtxEmpty wrong-argument ≡ Nothing
  no-witness = refl

  @0 rejected : ok (runTCM (inferType CtxEmpty wrong-argument) ρ) → ⊥
  rejected ()

  -- After leaving the binder the identity retains all three parameters.
  @0 returned : Term mempty
  returned = TApp (TApp (TApp (TLet "f" poly-id (TVar (⟨ "f" ⟩ inHere)))
    TLZero) TLevel) TLZero

  @0 accepted-returned : ok (runTCM (inferType CtxEmpty returned) deeper)
  accepted-returned = tt

  @0 certified-returned : Inferred deeper CtxEmpty returned
  certified-returned = obtain (infer deeper CtxEmpty returned) tt

  @0 returned-type : fst (fst certified-returned) ≡ levelType
  returned-type = refl

  @0 checked-returned : Accepted deeper CtxEmpty returned levelType
  checked-returned = obtain (check deeper CtxEmpty returned levelType) tt

  -- A returned function can compute a level inside the outer type.
  @0 outer-ok : ok (runTCM (inferType CtxEmpty (TApp poly-id returned)) deeper)
  outer-ok = tt

  @0 outer : Inferred deeper CtxEmpty (TApp poly-id returned)
  outer = obtain (infer deeper CtxEmpty (TApp poly-id returned)) tt

  @0 reuse : Term mempty
  reuse = TApp (TApp (TApp poly-id (TLSuc returned)) (TSort (STyp returned))) TLevel

  @0 inferred-reuse : Inferred deeper CtxEmpty reuse
  inferred-reuse = obtain (infer deeper CtxEmpty reuse) tt

  @0 retained : fst (fst inferred-reuse) ≡ sortType (STyp returned)
  retained = refl

  @0 checked-reuse : Accepted deeper CtxEmpty reuse (sortType (STyp returned))
  checked-reuse = obtain (check deeper CtxEmpty reuse (sortType (STyp returned))) tt

  @0 rebound : Term mempty
  rebound = TLet "g" (TLet "f" poly-id (TVar (⟨ "f" ⟩ inHere)))
    (TApp (TApp (TApp (TVar (⟨ "g" ⟩ inHere)) TLZero) TLevel) TLZero)

  @0 rebound-ok : Inferred deeper CtxEmpty (TApp poly-id rebound)
  rebound-ok = obtain (infer deeper CtxEmpty (TApp poly-id rebound)) tt

  @0 low-fuel : fails (infer (MkTCEnv (sing sig) None) CtxEmpty reuse)
  low-fuel = tt
