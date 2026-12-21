{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.LevelCut
open import Agda.Core.Metatheory.UniverseJoin
open import Agda.Core.Metatheory.CoreSubjectReduction using (CastStable)
open import Agda.Core.Metatheory.CheckerAgreementAudit using (nested; ρ; from-just)
open import Agda.Core.Metatheory.TraceJoinAudit using (env₂; env₃)
import Agda.Core.Metatheory.TypedCompletenessAudit as T

import Agda.Core.Metatheory.ResumedConversionAudit as R
import Agda.Core.Metatheory.ComputedLevelCut as C
module Agda.Core.Metatheory.UniverseJoinAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

-- The old exact-sort comparison declines this target.
@0 changed : Agreement CtxEmpty levelType T.level-at-max
changed = from-just (checks ρ env₂ CtxEmpty TLZero TLZero
  {levelType} {T.level-at-max}
  {extract (runTCM (checkType CtxEmpty TLZero levelType) ρ) tt}
  {extract (runTCM (checkType CtxEmpty TLZero T.level-at-max) env₂) tt} refl refl) tt

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst nested
  @0 across-lets : Agreement CtxEmpty T.alias T.level-at-max
  across-lets = from-just (checks env₃ env₂ CtxEmpty nested TLZero
    {T.alias} {T.level-at-max}
    {extract (runTCM (checkType CtxEmpty nested T.alias) env₃) tt}
    {extract (runTCM (checkType CtxEmpty TLZero T.level-at-max) env₂) tt} refl refl) tt

@0 back : CastStable CtxEmpty T.level-at-max T.alias
back = stable (symmetric across-lets)

@0 through-max : CtxEmpty ⊢ T.alias ≅ᵀ levelType
through-max = cast (transitive across-lets (symmetric changed))

-- Both sides of the cut have positive offsets.
@0 two : ∀ {@0 α} {Γ : Context α} (u : Term α) →
  Γ ⊢ u +[ Suc (Suc Zero) ]≤ˡ TLSuc (TLSuc u)
two u = emit (compose-bound (max₁ (both ident)) (split (both ident) (both bottom)))

@0 open-sort : ∀ {@0 α β} (σ : α ⇒ β) {Δ : Context β} (u : Term α) →
  Δ ⊢ STyp (substTerm σ (TLMax u TLZero)) ≅ˢ STyp (substTerm σ (TLMax TLZero u))
open-sort σ u = emit-sort (subst-related σ {s = STyp (TLMax u TLZero)}
  (compose-sort (typ (split ident bottom) (max₁ ident)) (typ (max₂ ident) (split bottom ident))))

@0 disjoint : ∀ {@0 α} {u v : Term α} → Related (STyp u) (SProp v) → ⊥
disjoint ()

@0 strict : ∀ {@0 α} → Related {α} (STyp (TLSuc TLZero)) (STyp TLZero) → ⊥
strict (typ (riseL (redL () _)) _)
strict (typ (riseL (redR () _)) _)
strict (typ (redL () _) _)
strict (typ (redR () _) _)

-- The left operand of max must reduce before it can compare with zero.
@0 hidden : Type mempty
hidden = El (STyp (TLMax (TAnn TLZero levelType) TLZero)) TLevel

@0 changed-head : Agreement CtxEmpty levelType hidden
changed-head = from-just (checks ρ env₂ CtxEmpty TLZero TLZero
  {levelType} {hidden}
  {extract (runTCM (checkType CtxEmpty TLZero levelType) ρ) tt}
  {extract (runTCM (checkType CtxEmpty TLZero hidden) env₂) tt} refl refl) tt

@0 roundtrip : CastStable CtxEmpty levelType levelType
roundtrip = stable (transitive changed-head (symmetric changed-head))

-- The annotated zero is computed below a level constructor.
@0 zero-step : ReducesTo CtxEmpty (TAnn TLZero levelType) TLZero
zero-step = ⟨ sing sig ⟩ (fuel 8 ⟨ refl ⟩)

@0 old-declines : inspect (LLRedL zero-step LLRefl) ≡ Nothing
old-declines = refl

@0 witnessed : C.Expr CtxEmpty (TLMax (TAnn TLZero levelType) TLZero)
witnessed = C.join (C.via zero-step tt C.base) C.base

@0 all-comparisons : (p : CtxEmpty ⊢ typeSort hidden ≅ˢ levelSort) →
  C.Hit (read-computed-sort p)
all-comparisons = C.complete-sort (C.set-level witnessed) (C.set-level C.base)

-- The annotated application can resume after substitution.
opaque
  unfolding R.annotated R.plain
  @0 decline-neutral : inspect-computed (LLRedL R.old LLRefl) ≡ Nothing
  decline-neutral = refl
