{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (inferType; checkType)
import Agda.Core.Metatheory.DerivationJoin as D
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.TraceJoin
open import Agda.Core.Metatheory.StableConversion using (TypeEq; stable; symmetric)
open import Agda.Core.Metatheory.CoreSubjectReduction using (CastStable)
open import Agda.Core.Metatheory.CheckerAgreementAudit using (nested; ρ; present; from-just)
import Agda.Core.Metatheory.TypedCompletenessAudit as T

module Agda.Core.Metatheory.TraceJoinAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

@0 env₂ env₃ : TCEnv
env₂ = MkTCEnv (sing sig) (fuel 26)
env₃ = MkTCEnv (sing sig) (fuel 28)

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst nested

  @0 result : Maybe (TypeEq CtxEmpty T.alias levelType)
  result = check-check ρ env₂ env₃ CtxEmpty nested
    {extract (runTCM (inferType CtxEmpty nested) ρ) tt} {T.alias} {levelType}
    {extract (runTCM (checkType CtxEmpty nested T.alias) env₂) tt}
    {extract (runTCM (checkType CtxEmpty nested levelType) env₃) tt} refl refl refl

  @0 joined : TypeEq CtxEmpty T.alias levelType
  joined = from-just result tt

  @0 both : CastStable CtxEmpty T.alias levelType × CastStable CtxEmpty levelType T.alias
  both = stable joined , stable (symmetric joined)

-- Conversion accepts this target, but exact sort agreement fails.
@0 different : infer-check ρ env₂ CtxEmpty TLZero
  {extract (runTCM (inferType CtxEmpty TLZero) ρ) tt} {T.level-at-max}
  {extract (runTCM (checkType CtxEmpty TLZero T.level-at-max) env₂) tt} refl refl ≡ Nothing
different = refl

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst nested

  @0 distinct-paths : TypeEq CtxEmpty T.alias levelType
  distinct-paths = from-just (D.checks env₂ env₃ CtxEmpty nested TLZero
    {T.alias} {levelType}
    {extract (runTCM (checkType CtxEmpty nested T.alias) env₂) tt}
    {extract (runTCM (checkType CtxEmpty TLZero levelType) env₃) tt} refl refl) tt

  @0 ident : Term mempty
  ident = TLam "l" (TVar (⟨ "l" ⟩ inHere))

  @0 arrow : Type mempty
  arrow = El (STyp (TLMax TLZero TLZero)) (TPi QOmega "l" levelType levelType)

  @0 no-inference : ∀ {r} → runTCM (inferType CtxEmpty ident) ρ ≡ Right r → ⊥
  no-inference ()

  @0 lambda-checks : TypeEq CtxEmpty arrow arrow
  lambda-checks = from-just (D.checks env₂ env₃ CtxEmpty ident ident
    {arrow} {arrow}
    {extract (runTCM (checkType CtxEmpty ident arrow) env₂) tt}
    {extract (runTCM (checkType CtxEmpty ident arrow) env₃) tt} refl refl) tt
