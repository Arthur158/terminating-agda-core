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
open import Agda.Core.Metatheory.CoreSubjectReduction using (CastStable)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CheckerAgreement
open import Agda.Core.Metatheory.TraceConversion
import Agda.Core.Metatheory.TypedCompletenessAudit as T

open import Agda.Core.Metatheory.EquationInspection using (inspect-terms)
import Agda.Core.Metatheory.ResumedConversionAudit as R

module Agda.Core.Metatheory.CheckerAgreementAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

@0 present : ∀ {A : Set} → Maybe A → Set
present Nothing = ⊥
present (Just _) = ⊤

@0 from-just : ∀ {A : Set} (m : Maybe A) → present m → A
from-just (Just a) _ = a

@0 ρ : TCEnv
ρ = MkTCEnv (sing sig) (fuel 24)

-- The universe annotations differ syntactically. No sort equality or
-- join witness is supplied to the public theorem.
@0 changed : WfType CtxEmpty levelType ×
  ((CtxEmpty ⊢ levelType ≅ᵀ T.level-at-max) × WfType CtxEmpty T.level-at-max)
changed =
  let d = snd (extract (runTCM (inferType CtxEmpty TLZero) ρ) tt)
      e = extract (runTCM (checkType CtxEmpty TLZero T.level-at-max) ρ) tt
  in public-conversion ρ {Γ = CtxEmpty} {TLZero} {levelType} {T.level-at-max} {d} {e} tt refl refl

@0 distinct : typeSort levelType ≡ typeSort T.level-at-max → ⊥
distinct ()

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  -- Both definitions are used. The annotated body synthesizes B, then
  -- the two let substitutions recover A and finally Level.
  @0 nested : Term mempty
  nested = TLet "A" TLevel (TLet "B" (TVar (⟨ "A" ⟩ inHere))
    (TAnn TLZero (El levelSort (TVar (⟨ "B" ⟩ inHere)))))

  @0 inferred : CtxEmpty ⊢ nested ∶ levelType
  inferred = snd (extract (runTCM (inferType CtxEmpty nested) ρ) tt)

  @0 checked : CtxEmpty ⊢ nested ∶ T.alias
  checked = extract (runTCM (checkType CtxEmpty nested T.alias) ρ) tt

  @0 evidence : FormationRun ρ CtxEmpty T.alias × Trace ρ inferred checked
  evidence = explain ρ {Γ = CtxEmpty} {nested} {levelType} {T.alias} {inferred} {checked} refl refl

  @0 again : runTCM (checkType CtxEmpty nested T.alias) ρ ≡ Right checked
  again = reconstruct ρ refl evidence

  @0 accepted : Safe (snd evidence)
  accepted = from-just (inspect (snd evidence)) tt

  @0 converted : CtxEmpty ⊢ levelType ≅ᵀ T.alias
  converted = agreement (snd evidence) accepted

  @0 persistent : CastStable CtxEmpty levelType T.alias
  persistent = stable (snd evidence) accepted

  @0 automatic : present (certify (snd evidence))
  automatic = tt

-- An annotated neutral application can resume after substitution.
-- This recognizer must decline the unstable reduction step.
opaque
  unfolding R.plain
  @0 refused : inspect-terms (CRedL {a = levelType} R.old CRefl) ≡ Nothing
  refused = refl

@0 max-safe : present (certify (snd (explain ρ {Γ = CtxEmpty} {TLZero}
  {levelType} {T.level-at-max}
  {snd (extract (runTCM (inferType CtxEmpty TLZero) ρ) tt)}
  {extract (runTCM (checkType CtxEmpty TLZero T.level-at-max) ρ) tt} refl refl)))
max-safe = tt
