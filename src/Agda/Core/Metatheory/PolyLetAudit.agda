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
open import Agda.Core.Metatheory.PolyHigherRank using (rank-term; rank-type)

module Agda.Core.Metatheory.PolyLetAudit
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
  unfolding ScopeThings RScope extScope subExtScope subToSubst id-type poly-id rank-term rank-type

  @0 budget : TCEnv
  budget = MkTCEnv (sing sig) (fuel 48)

  @0 returned : Term mempty
  returned = TLet "f" poly-id (TVar (⟨ "f" ⟩ inHere))

  @0 inferred : Inferred budget CtxEmpty returned
  inferred = obtain (infer budget CtxEmpty returned) tt

  @0 retained : fst (fst inferred) ≡ id-type
  retained = refl

  @0 checked : Accepted budget CtxEmpty returned id-type
  checked = obtain (check budget CtxEmpty returned id-type) tt

  -- A occurs twice in the function type before leaving the binder.
  @0 dependent : Term mempty
  dependent = TLet "A" TLevel
    (TAnn (TLam "x" (TVar (⟨ "x" ⟩ inHere)))
      (endo (El levelSort (TVar (⟨ "A" ⟩ inHere)))))

  @0 dep-result : Inferred budget CtxEmpty dependent
  dep-result = obtain (infer budget CtxEmpty dependent) tt

  @0 substituted : fst (fst dep-result) ≡ endo levelType
  substituted = refl

  @0 dep-check : Accepted budget CtxEmpty dependent (endo levelType)
  dep-check = obtain (check budget CtxEmpty dependent (endo levelType)) tt

  @0 applied : Accepted budget CtxEmpty (TApp dependent TLZero) levelType
  applied = obtain (check budget CtxEmpty (TApp dependent TLZero) levelType) tt

  -- A let returning a bare lambda needs an expected type.
  @0 bare : Term mempty
  bare = TLet "f" poly-id (TLam "x" (TVar (⟨ "x" ⟩ inHere)))

  @0 bare-check : Accepted budget CtxEmpty bare (endo levelType)
  bare-check = obtain (check budget CtxEmpty bare (endo levelType)) tt

  @0 no-inference : infer budget CtxEmpty bare ≡ Nothing
  no-inference = refl

  @0 rank-call : Term mempty
  rank-call = TApp (TApp (TApp (TApp rank-term TLZero) TLevel)
    (TLet "f" (TApp poly-id TLZero) (TVar (⟨ "f" ⟩ inHere)))) TLZero

  @0 as-argument : Accepted budget CtxEmpty rank-call levelType
  as-argument = obtain (check budget CtxEmpty rank-call levelType) tt

  @0 bad-value : fails (infer budget CtxEmpty (TApp dependent TLevel))
  bad-value = tt

  @0 bad-target : fails (check budget CtxEmpty returned (endo levelType))
  bad-target = tt

  @0 exhausted : fails (infer (MkTCEnv (sing sig) None) CtxEmpty returned)
  exhausted = tt

  -- The body has one visible arrow. Substitution exposes a second.
  @0 grows : Term mempty
  grows = TLet "A" (unType (endo levelType))
    (TAnn (TLam "x" (TVar (⟨ "x" ⟩ inHere)))
      (endo (El (typeSort (endo levelType)) (TVar (⟨ "A" ⟩ inHere)))))

  @0 grows-ok : Inferred budget CtxEmpty grows
  grows-ok = obtain (infer budget CtxEmpty grows) tt

  @0 after : fst (fst grows-ok) ≡ endo (endo levelType)
  after = refl

  @0 twice : Term mempty
  twice = TApp (TApp grows (TLam "x" (TVar (⟨ "x" ⟩ inHere)))) TLZero

  @0 both : Accepted budget CtxEmpty twice levelType
  both = obtain (check budget CtxEmpty twice levelType) tt

  -- Substitution exposes a second arrow even when the result is used
  -- as a level argument. The first application checks a bare lambda.
  @0 twice-used : Inferred budget CtxEmpty (TApp poly-id twice)
  twice-used = obtain (infer budget CtxEmpty (TApp poly-id twice)) tt

  -- A let in higher-rank argument position also survives weakening.
  @0 rank-outer-ok : ok (runTCM (inferType CtxEmpty (TApp poly-id rank-call)) budget)
  rank-outer-ok = tt

  @0 rank-outer : Inferred budget CtxEmpty (TApp poly-id rank-call)
  rank-outer = obtain (infer budget CtxEmpty (TApp poly-id rank-call)) tt
