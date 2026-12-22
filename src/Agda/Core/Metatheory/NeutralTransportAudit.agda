{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations)
open import Agda.Core.Metatheory.NeutralTransport
import Agda.Core.Metatheory.ResumedConversionAudit as R
import Agda.Core.Metatheory.NeutralSearchBound as NB
import Agda.Core.Metatheory.ComputingApplication as Compute
open import Agda.Core.Metatheory.CheckerCompleteness using (_≤F_; TCMOk)
open import Agda.Core.Metatheory.CheckerAgreementAudit using (from-just)

module Agda.Core.Metatheory.NeutralTransportAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst
    R.fn R.f R.law R.inst R.ctx R.ident

  @0 family : ∀ {@0 α} → Type α
  family = El (SInf 0) (TPi QOmega "l" levelType
    (sortType (STyp (TVar (⟨ "l" ⟩ inHere)))))

  @0 Γ : Context (mempty ▸ "F" ▸ "n")
  Γ = CtxExtend (CtxExtend CtxEmpty "F" family) "n" levelType

  @0 Δ : Context (mempty ▸ "G")
  Δ = CtxExtend CtxEmpty "G" family

  @0 f n : Term (mempty ▸ "F" ▸ "n")
  f = TVar (⟨ "F" ⟩ (inThere inHere))
  n = TVar (⟨ "n" ⟩ inHere)

  @0 g : Term (mempty ▸ "G")
  g = TVar (⟨ "G" ⟩ inHere)

  @0 law : Equations ((SNil ▹ "F" ↦ g) ▹ "n" ↦ TLZero) Γ Δ
  law = equations λ where
    (Zero ⟨ IsZero refl ⟩) _ ()
    (Suc _ ⟨ IsSuc (IsZero refl) ⟩) _ ()
    (Suc _ ⟨ IsSuc (IsSuc ()) ⟩)

  @0 source : Γ ⊢ TApp f (TLMax n n) ~ TApp f n ∶ sortType (STyp (TLMax n n))
  source = CNApp (CNVar refl) ReducesTo-refl-Pi (CLevel (LLMaxL LLRefl LLRefl) (LLMaxR1 LLRefl))

  @0 testEnv : Nat → TCEnv
  testEnv i = MkTCEnv (sing sig) (fuel i)

  @0 target : Δ ⊢ TApp g (TLMax TLZero TLZero) ~ TApp g TLZero ∶ sortType (STyp (TLMax TLZero TLZero))
  target = extract (runTCM (At.transport-spine law source) (testEnv 0)) tt

  @0 nested : R.ctx ⊢ TApp R.f (TApp R.f (TLMax TLZero TLZero)) ~ TApp R.f (TApp R.f TLZero) ∶ levelType
  nested = CNApp (CNVar refl) ReducesTo-refl-Pi (CNeu
    (CNApp (CNVar refl) ReducesTo-refl-Pi (CLevel (LLMaxL LLZero LLZero) LLZero)))

  @0 rejects-lambda : ok (runTCM (At.transport-spine R.law nested) (testEnv 8)) → ⊥
  rejects-lambda ()

  @0 keep : Equations (SNil ▹ "f" ↦ R.f) R.ctx R.ctx
  keep = equations λ where
    (Zero ⟨ IsZero refl ⟩) _ ()
    (Suc _ ⟨ IsSuc () ⟩)

  @0 recursive : R.ctx ⊢ TApp R.f (TApp R.f (TLMax TLZero TLZero)) ~ TApp R.f (TApp R.f TLZero) ∶ levelType
  recursive = extract (runTCM (At.transport-spine keep nested) (testEnv 0)) tt

  -- A reduction to a variable cannot use stable WHNF transport.
  @0 wrap : ∀ {@0 α} → Term α → Term α
  wrap t = TLet "j" t (TVar (⟨ "j" ⟩ inHere))

  @0 saved : ReducesTo Γ (wrap n) n
  saved = ⟨ sing sig ⟩ (fuel 6 ⟨ refl ⟩)

  @0 delayed : Γ ⊢ TApp f (wrap n) ~ TApp f n ∶ sortType (STyp (wrap n))
  delayed = CNApp (CNVar refl) ReducesTo-refl-Pi (CRedL saved CRefl)

  @0 resumed : Δ ⊢ TApp g (wrap TLZero) ~ TApp g TLZero ∶ sortType (STyp (wrap TLZero))
  resumed = extract (runTCM (At.transport-spine law delayed) (testEnv 8)) tt

  @0 nested-bound : ∀ i → fuel 0 ≤F i →
    TCMOk (MkTCEnv (sing sig) i) (Compute.recover keep nested)
  nested-bound = snd (NB.At.Bound.recover-ok keep (sing sig) nested
    ((refl , tt) , Left ((refl , tt) , tt)))

  @0 delayed-bound : ∀ i → fuel 4 ≤F i →
    TCMOk (MkTCEnv (sing sig) i) (Compute.recover law delayed)
  delayed-bound = snd (NB.At.Bound.recover-ok law (sing sig) delayed
    ((refl , tt) , Right (tt , TLZero , (⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)))))

-- No image, redex or destination context is supplied to the recognizer.
private open module @0 G = Globals globals
module Global (d : NameIn defScope) (@0 stuck : getBody sig d ≡ Nothing)
  (@0 expose : ReducesTo CtxEmpty (unType (getType sig d))
    (TPi QOmega "l" levelType (sortType (STyp (TVar (⟨ "l" ⟩ inHere)))))) where

  opaque
    unfolding ScopeThings RScope extScope subExtScope subToSubst
    @0 spine : CtxEmpty ⊢ TApp (TDef d) TLZero ~ TApp (TDef d) (TLMax TLZero TLZero) ∶ sortType levelSort
    spine = CNApp (CNDef stuck) expose (CLevel LLZero (LLMaxL LLZero LLZero))

    @0 reusable : Uniform.Across spine
    reusable = from-just (Uniform.inspect spine) tt
