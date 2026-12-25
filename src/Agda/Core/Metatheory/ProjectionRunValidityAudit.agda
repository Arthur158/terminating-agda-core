{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.PublicRunValidity using (module Runs)
open import Agda.Core.Metatheory.ProjectionRunValidity
open import Agda.Core.Metatheory.IntroductionCoverage using (record-formation; cast)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)

module Agda.Core.Metatheory.ProjectionRunValidityAudit where

private
  -- Pack (i : Level) (A : Set i) (x : A)
  rs = MkRawSignature [] [] (MkRawRecEntry "Pack" (RSInf 0) False False []
    ((QOmega , REl (RSTyp RLZero) RLevel) ∷
     (QOmega , REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0)))) ∷
     (QOmega , REl (RSTyp (RVar 1)) (RVar 0)) ∷ []) ∷ [])
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope SC.lookupList SC.listToScope SC.singListRScope extScope subExtScope subToSubst
  private
    instance
      @0 sig : Signature
      sig = extract scopeCheckSignature tt
    @0 R : NameRec
    R = ⟨ "Pack" ⟩ (Zero ⟨ IsZero refl ⟩)
    @0 i A x : NameProj R
    i = ⟨ "f" ⟩ (Zero ⟨ IsZeroR refl ⟩)
    A = ⟨ "f" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
    x = ⟨ "f" ⟩ (Suc (Suc Zero) ⟨ IsSucR (IsSucR (IsZeroR refl)) ⟩)
opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope SC.lookupList SC.listToScope SC.singListRScope extScope subExtScope subToSubst sig R i A x
  private
    @0 Γ : Context (mempty ▸ "p")
    Γ = CtxExtend CtxEmpty "p" (El (SInf 0) (TRec R TSNil))
    @0 p : Term (mempty ▸ "p")
    p = TVar (⟨ "p" ⟩ inHere)
    @0 ρ : TCEnv
    ρ = MkTCEnv (sing sig) (fuel 48)
    @0 params : TermS (mempty ▸ "p") (recParScope R)
    params = TSNil
    @0 receiver : Γ ⊢ p ∶ El (SInf 0) (TRec R params)
    receiver = TyConv TyTVar (CType CSortRefl (CTRedL (⟨ sing sig ⟩ (fuel 48 ⟨ refl ⟩)) CTRefl))
    @0 tree : Certified receiver
    tree =
      let wf = record-formation {Γ = Γ} {r = R} {ps = TSNil} (TyNil , 0 , tt) (0 , tt)
      in cast {t = TyTVar} _ wf (attach TyTVar wf 0 tt)
    module @0 F = Fields Γ R (SInf 0) params p (singRecFieldScope R)

  @0 shape : F.Shape (F.field-type x)
  shape = F.element {k = STyp (TProj p i)} A refl refl (F.projected i refl refl)

  @0 projected : Γ ⊢ TProj p x ∶ El (STyp (TProj p i)) (TProj p A)
  projected = TyProj (singRecFieldScope R) refl receiver

  @0 exact : Runs.Infer ρ projected × Certified projected
  exact = refl , F.From.certify receiver tree x refl shape
