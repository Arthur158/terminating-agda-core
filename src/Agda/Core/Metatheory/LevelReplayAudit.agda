{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.LevelCut
import Agda.Core.Metatheory.ReductionReplay as P
import Agda.Core.Metatheory.LevelReplay as L
import Agda.Core.Metatheory.ResumedConversionAudit as R
open import Agda.Core.Metatheory.CheckerAgreementAudit using (from-just)
open import Agda.Core.Metatheory.CheckerCompleteness using (TCMOk; EventuallyOk)

module Agda.Core.Metatheory.LevelReplayAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

module Move = L.At R.law
module Replay = P.At R.law

@0 budget : Nat → TCEnv
budget n = MkTCEnv (sing sig) (fuel n)

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst
    R.old R.annotated R.plain R.ctx R.inst R.ident R.f R.law R.local₁

  -- A continuation can be recovered from the original reduction
  -- without the hand-written machine path used by ResumedConversionAudit.
  @0 automatic : ReducesTo CtxEmpty (substTerm R.inst R.annotated) TLZero
  automatic = from-just (P.extract R.old) tt R.law R.beta-run

  @0 local-old : ReducesTo R.ctx R.local₁ R.plain
  local-old = ⟨ sing sig ⟩ (fuel 12 ⟨ refl ⟩)

  @0 retained : P.extract local-old ≡ Nothing
  retained = refl

  @0 local-result : CtxEmpty ⊢ substTerm R.inst R.local₁ ≅ substTerm R.inst R.plain ∶ levelType
  local-result = P.terms (extract (runTCM (Replay.replay local-old) (budget 12)) tt)

  @0 original : R.ctx ⊢ STyp (TLSuc (TLMax R.annotated TLZero)) ≅ˢ STyp (TLSuc R.plain)
  original = CSortTyp
    (LLSucL (LLSucBoth (LLMaxL (LLRedL R.old LLRefl) LLZero)))
    (LLSucL (LLSucBoth (LLMaxR1 (LLRedR R.old LLRefl))))

  @0 not-uniform : read-computed-sort original ≡ Nothing
  not-uniform = refl

  @0 moved : CtxEmpty ⊢ STyp (TLSuc (TLMax (substTerm R.inst R.annotated) TLZero))
    ≅ˢ STyp (TLSuc (substTerm R.inst R.plain))
  moved = extract (runTCM (Move.transport-sort original) (budget 12)) tt

  @0 too-short : TCMOk (budget 0) (Move.transport-sort original) → ⊥
  too-short (_ , ())

  @0 eventually : EventuallyOk (sing sig) (λ _ → Replay.replay R.old)
  eventually = Replay.replay-ok (sing sig) R.old (_ , refl) R.beta-run

  -- Four steps suffice for the substituted answer, while the
  -- annotated source still needs another step at this same budget.
  @0 saved-step : TCMOk (budget 4) (Move.transport-sort original)
  saved-step = _ , refl

  @0 longer : reduce CtxEmpty (sing sig) (substTerm R.inst R.annotated) {{fuel 4}} ≡ Nothing
  longer = refl
