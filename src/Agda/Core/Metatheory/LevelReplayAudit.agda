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
open import Agda.Core.Metatheory.CheckerCompleteness using (TCMOk; EventuallyOk)

module Agda.Core.Metatheory.LevelReplayAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

module Move = L.At R.law
module Replay = P.At R.law

@0 budget : Nat → TCEnv
budget n = MkTCEnv (sing sig) (fuel n)

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst
    R.old R.annotated R.plain R.ctx R.inst R.ident R.f R.law R.local₁ R.local₂

  -- A continuation can be recovered from the original reduction
  -- without the hand-written machine path used by ResumedConversionAudit.
  @0 automatic : ReducesTo CtxEmpty (substTerm R.inst R.annotated) TLZero
  automatic = P.extract R.old R.law R.beta-run

  @0 local-old : ReducesTo R.ctx R.local₁ R.plain
  local-old = ⟨ sing sig ⟩ (fuel 12 ⟨ refl ⟩)

  @0 retained : ReducesTo CtxEmpty (substTerm R.inst R.local₁) TLZero
  retained = P.extract local-old R.law R.beta-run

  @0 retained-ok : EventuallyOk (sing sig) (λ _ → Replay.replay local-old)
  retained-ok = Replay.replay-source-ok (sing sig) local-old R.local-run

  @0 retained-budget : TCMOk (budget 4) (Replay.replay local-old)
  retained-budget = _ , refl

  @0 retained-longer : reduce CtxEmpty (sing sig) (substTerm R.inst R.local₁) {{fuel 4}} ≡ Nothing
  retained-longer = refl

  @0 across : CtxEmpty ⊢ substTerm R.inst R.local₁ ≅ substTerm R.inst R.annotated ∶ levelType
  across = P.terms (Replay.connected (P.chain (P.edge local-old) (P.reverse-edge (P.edge R.old))) R.local-run)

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
  eventually = Replay.replay-ok (sing sig) R.old R.beta-run

  -- Four steps suffice for the substituted answer, while the
  -- annotated source still needs another step at this same budget.
  @0 saved-step : TCMOk (budget 4) (Move.transport-sort original)
  saved-step = _ , refl

  @0 longer : reduce CtxEmpty (sing sig) (substTerm R.inst R.annotated) {{fuel 4}} ≡ Nothing
  longer = refl

  -- The pending argument follows two old bindings after the new beta
  -- step allocates a third binding in both machines.
  @0 nested : Term (mempty ▸ "f")
  nested = TLet "y" TLZero (TLet "z" (TVar (⟨ "y" ⟩ inHere))
    (TApp (TVar (⟨ "f" ⟩ (inThere (inThere inHere)))) (TVar (⟨ "z" ⟩ inHere))))

  @0 nested-old : ReducesTo R.ctx nested R.plain
  nested-old = ⟨ sing sig ⟩ (fuel 12 ⟨ refl ⟩)

  @0 nested-result : ReducesTo CtxEmpty (substTerm R.inst nested) TLZero
  nested-result = P.extract nested-old R.law R.beta-run

  @0 wrapped-old : ReducesTo R.ctx R.local₂ R.plain
  wrapped-old = ⟨ sing sig ⟩ (fuel 12 ⟨ refl ⟩)

  @0 mixed : P.Connected R.ctx nested R.expanded
  mixed = P.chain (P.edge nested-old)
    (P.chain (P.reverse-edge (P.edge wrapped-old)) (P.structural R.route))

  @0 transported : ReducesTo CtxEmpty (substTerm R.inst R.expanded) TLZero
  transported = fst (P.transfer mixed) R.law nested-result
