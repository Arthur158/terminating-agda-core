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

module Agda.Core.Metatheory.PolyComputedAudit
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

  @0 k : Term mempty
  k = TLet "k" TLZero (TVar (⟨ "k" ⟩ inHere))

  @0 at-zero : Term mempty
  at-zero = TApp (TApp (TApp poly-id k) TLevel) TLZero

  @0 zero-result : Inferred ρ CtxEmpty at-zero
  zero-result = obtain (infer ρ CtxEmpty at-zero) tt

  @0 zero-check : Accepted ρ CtxEmpty at-zero levelType
  zero-check = obtain (check ρ CtxEmpty at-zero levelType) tt

  -- Both Set k and the argument Level need real checker conversions.
  @0 at-set : Term mempty
  at-set = TApp (TApp (TApp poly-id (TLSuc k)) (TSort (STyp k))) TLevel

  @0 set-result : Inferred ρ CtxEmpty at-set
  set-result = obtain (infer ρ CtxEmpty at-set) tt

  @0 set-check : Accepted ρ CtxEmpty at-set (sortType (STyp k))
  set-check = obtain (check ρ CtxEmpty at-set (sortType (STyp k))) tt

  @0 converted-check : Accepted ρ CtxEmpty at-set (sortType levelSort)
  converted-check = obtain (check ρ CtxEmpty at-set (sortType levelSort)) tt

  @0 bad-level : fails (infer ρ CtxEmpty (TApp poly-id (TLet "k" TLevel (TVar (⟨ "k" ⟩ inHere)))))
  bad-level = tt

  @0 bad-universe : fails (infer ρ CtxEmpty (TApp (TApp poly-id k) (TSort (STyp k))))
  bad-universe = tt

  @0 bad-target : fails (check ρ CtxEmpty at-zero (sortType (STyp k)))
  bad-target = tt

  @0 exhausted : fails (infer (MkTCEnv (sing sig) None) CtxEmpty at-set)
  exhausted = tt

  @0 open-Γ : Context (mempty ▸ "i")
  open-Γ = CtxExtend CtxEmpty "i" levelType

  @0 shadowed : Term (mempty ▸ "i")
  shadowed = TLet "i" (TVar (⟨ "i" ⟩ inHere)) (TVar (⟨ "i" ⟩ inHere))

  @0 open-result : Inferred ρ open-Γ (TApp poly-id shadowed)
  open-result = obtain (infer ρ open-Γ (TApp poly-id shadowed)) tt

  @0 beta : Term mempty
  beta = TApp (TAnn (TLam "x" (TVar (⟨ "x" ⟩ inHere))) (endo levelType)) TLZero

  @0 beta-result : Inferred ρ CtxEmpty (TApp (TApp (TApp poly-id beta) TLevel) TLZero)
  beta-result = obtain (infer ρ CtxEmpty (TApp (TApp (TApp poly-id beta) TLevel) TLZero)) tt

  -- Conversion at the argument does not normalize the reported type.
  @0 stored-level : fst (fst zero-result) ≡ El (STyp k) TLevel
  stored-level = refl

  @0 stored-set : fst (fst set-result) ≡ sortType (STyp k)
  stored-set = refl

  -- The function is polymorphic, but the argument uses only its own binder.
  @0 mixed : Context (mempty ▸ "f")
  mixed = CtxExtend CtxEmpty "f" id-type

  @0 mixed-call : Term (mempty ▸ "f")
  mixed-call = TApp (TVar (⟨ "f" ⟩ inHere)) (TLet "k" TLZero (TVar (⟨ "k" ⟩ inHere)))

  @0 raw-mixed : ok (runTCM (inferType mixed mixed-call) ρ)
  raw-mixed = tt

  @0 certified-mixed : Inferred ρ mixed mixed-call
  certified-mixed = obtain (infer ρ mixed mixed-call) tt

  @0 mixed-full : Accepted ρ mixed (TApp (TApp mixed-call TLevel) TLZero) levelType
  mixed-full = obtain (check ρ mixed (TApp (TApp mixed-call TLevel) TLZero) levelType) tt

  @0 mixed-k : Term (mempty ▸ "f")
  mixed-k = TLet "f" TLZero (TVar (⟨ "f" ⟩ inHere))

  @0 mixed-set : Term (mempty ▸ "f")
  mixed-set = TApp (TApp (TApp (TVar (⟨ "f" ⟩ inHere)) (TLSuc mixed-k))
    (TSort (STyp mixed-k))) TLevel

  @0 mixed-target : Accepted ρ mixed mixed-set (sortType (STyp mixed-k))
  mixed-target = obtain (check ρ mixed mixed-set (sortType (STyp mixed-k))) tt

  -- This time a polymorphic variable really occurs in the computation.
  @0 uses-f : Term (mempty ▸ "f")
  uses-f = TApp poly-id (TLet "f" TLZero
    (TApp (TApp (TApp (TVar (⟨ "f" ⟩ inThere inHere)) TLZero) TLevel)
      (TVar (⟨ "f" ⟩ inHere))))

  @0 raw-uses-f : ok (runTCM (inferType mixed uses-f) ρ)
  raw-uses-f = tt

  @0 nested-result : Inferred ρ mixed uses-f
  nested-result = obtain (infer ρ mixed uses-f) tt
