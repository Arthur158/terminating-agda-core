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

module Agda.Core.Metatheory.PolyEscapeAudit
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

  @0 formed-outside : Follows CtxEmpty local-call (El (STyp k) TLevel) 0
  formed-outside = _ , refl

  @0 exhausted-worker : fails (infer (MkTCEnv (sing sig) None) CtxEmpty local-call)
  exhausted-worker = tt

  @0 bad-value : fails (infer budget CtxEmpty bad-local)
  bad-value = tt

  @0 closing : TCEnv → Maybe (Closing CtxEmpty partial-id
    (after-level k) (El (STyp k) TLevel))
  closing ρ = escape-result ρ CtxEmpty "f" partial-id (after-level k)
    (weakenType (subBindDrop subRefl) (El (STyp k) TLevel))

  @0 search-hit : Hit (closing budget)
  search-hit = _ , refl

  @0 exhausted-search : closing (MkTCEnv (sing sig) None) ≡ Nothing
  exhausted-search = refl

  @0 wrong-sort : escape-result budget CtxEmpty "f" partial-id (after-level k)
    (weakenType (subBindDrop subRefl) (El (STyp (TLSuc k)) TLevel)) ≡ Nothing
  wrong-sort = refl

  @0 returned : Term mempty
  returned = TLet "l" (TLSuc local-call) (TApp poly-id (TVar (⟨ "l" ⟩ inHere)))

  @0 two-more : Follows CtxEmpty returned (after-level (TLSuc local-call)) 2
  two-more = _ , refl

  @0 use-again : Term mempty
  use-again = TApp (TApp returned (TSort (STyp local-call))) TLevel

  @0 finished : Inferred budget CtxEmpty use-again
  finished = obtain (infer budget CtxEmpty use-again) tt

  @0 retained : fst (fst finished) ≡ sortType (STyp local-call)
  retained = refl
