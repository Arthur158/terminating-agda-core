{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; variable-at)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.SubstitutionRunValidity
open import Agda.Core.Metatheory.AuditSupport using (fuel)
open import Agda.Core.Metatheory.ReplayImages using (search)
import Agda.Core.Metatheory.BodyFamilies as B
import Agda.Core.Metatheory.IntrinsicLets as L

module Agda.Core.Metatheory.SubstitutionRunValidityAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 present : ∀ {P : Set} → Maybe P → Set
  present (Just _) = ⊤
  present Nothing = ⊥

  @0 require-present : ∀ {P : Set} (r : Maybe P) → present r → P
  require-present (Just p) _ = p

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst search
  private
    @0 Γ : Context (mempty ▸ "i")
    Γ = CtxExtend CtxEmpty "i" levelType
    @0 i : Term (mempty ▸ "i")
    i = TVar (⟨ "i" ⟩ inHere)
    @0 j : Term (mempty ▸ "i" ▸ "j")
    j = TVar (⟨ "j" ⟩ inHere)
    @0 c : Type (mempty ▸ "i" ▸ "j")
    c = sortType (STyp (TLSuc j))
    @0 applied bound : Frame Γ "j" levelType i c
    applied = app (TyLam {q = QOmega} (TyType TyTVar)) TyTVar
    bound = local TyTVar (TyType TyTVar)

  @0 first-app first-let : Formed Γ (sortType (STyp (TLSuc i)))
  first-app = require-present (now applied) tt (variable-at _ level-type)
  first-let = require-present (now bound) tt (variable-at _ level-type)

  private
    @0 closing : (mempty ▸ "i") ⇒ mempty
    closing = SNil ▹ "i" ↦ TLZero
    @0 close : Frame Γ "j" levelType i c → Maybe (B.Evidence CtxEmpty (sortType (STyp (TLSuc TLZero))))
    close p = do
      m ← search (fuel 12) CtxEmpty Γ closing
      resume p (fuel 12) closing CtxEmpty m

  @0 second-app second-let : Formed CtxEmpty (sortType (STyp (TLSuc TLZero)))
  second-app = B.Evidence.family (require-present (close applied) tt) L.empty
  second-let = B.Evidence.family (require-present (close bound) tt) L.empty
