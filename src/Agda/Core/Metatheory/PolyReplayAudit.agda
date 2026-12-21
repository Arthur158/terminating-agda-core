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
open import Agda.Core.Metatheory.PolyIdentity using (id-type; poly-id; after-level; endo)

module Agda.Core.Metatheory.PolyReplayAudit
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

open import Agda.Core.Metatheory.PolyRunLetAudit using (budget; local-call; k; partial-id; bad-local)
open import Agda.Core.Metatheory.PolyMovingComplete using (Follows)
open import Agda.Core.Metatheory.PolyRecognitionComplete using (Hit)

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst id-type poly-id
    budget local-call k partial-id bad-local

  @0 one-left : Term mempty
  one-left = TLet "f" partial-id (TApp (TVar (⟨ "f" ⟩ inHere)) TLevel)

  @0 finish : Term mempty
  finish = TApp one-left TLZero

  @0 raw-ok : ok (runTCM (inferType CtxEmpty finish) budget)
  raw-ok = tt

  @0 remaining : Follows CtxEmpty one-left (endo (El (STyp k) TLevel)) 1
  remaining = _ , refl

  @0 intermediate : Inferred budget CtxEmpty one-left
  intermediate = obtain (infer budget CtxEmpty one-left) tt

  @0 exact-function : fst (fst intermediate) ≡ endo (El (STyp k) TLevel)
  exact-function = refl

  @0 finished : Inferred budget CtxEmpty finish
  finished = obtain (infer budget CtxEmpty finish) tt

  @0 exact-result : fst (fst finished) ≡ El (STyp k) TLevel
  exact-result = refl

  @0 wrong-value : fails (infer budget CtxEmpty (TApp one-left TLevel))
  wrong-value = tt

  @0 exhausted : fails (infer (MkTCEnv (sing sig) None) CtxEmpty finish)
  exhausted = tt

  @0 curried : Term mempty
  curried = TLet "id" poly-id (TApp (TVar (⟨ "id" ⟩ inHere))
    (TLet "t" TLZero (TVar (⟨ "t" ⟩ inHere))))

  @0 remaining-two : Follows CtxEmpty curried (after-level k) 2
  remaining-two = _ , refl

  @0 twice : Term mempty
  twice = TApp (TApp curried TLevel) TLZero

  @0 finished-two : Inferred budget CtxEmpty twice
  finished-two = obtain (infer budget CtxEmpty twice) tt

  @0 exact-two : fst (fst finished-two) ≡ El (STyp k) TLevel
  exact-two = refl

  @0 checked : Accepted budget CtxEmpty finish levelType
  checked = obtain (check budget CtxEmpty finish levelType) tt

  @0 wrong-universe : replay-body CtxEmpty "f" partial-id (after-level k) 2
    (TApp (TVar (⟨ "f" ⟩ inHere)) (TSort (STyp TLZero))) ≡ Nothing
  wrong-universe = refl

  -- Both applications happen inside the let. The second domain
  -- depends on the computed level consumed by the first application.
  @0 two-inside : Term mempty
  two-inside = TLet "id" poly-id (TApp (TApp (TVar (⟨ "id" ⟩ inHere))
    (TLet "t" TLZero (TVar (⟨ "t" ⟩ inHere)))) TLevel)

  @0 two-inside-count : Follows CtxEmpty two-inside (endo (El (STyp k) TLevel)) 1
  two-inside-count = _ , refl

  @0 last-outside : Inferred budget CtxEmpty (TApp two-inside TLZero)
  last-outside = obtain (infer budget CtxEmpty (TApp two-inside TLZero)) tt

  @0 same-result : fst (fst last-outside) ≡ fst (fst finished-two)
  same-result = refl

  @0 unrelated-head : replay-body CtxEmpty "f" partial-id (after-level k) 2
    (TApp poly-id TLZero) ≡ Nothing
  unrelated-head = refl
