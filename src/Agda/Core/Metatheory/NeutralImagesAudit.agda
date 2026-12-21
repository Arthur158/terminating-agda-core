{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations)
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
import Agda.Core.Metatheory.ResumedConversionAudit as A
import Agda.Core.Metatheory.ReverseDomain as R
import Agda.Core.Metatheory.NeutralImages as N
import Agda.Core.Metatheory.EquationConversion as C

module Agda.Core.Metatheory.NeutralImagesAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst A.ctx A.local₁ A.fn A.plain A.f A.inst A.ident

  -- A local closure and an application frame remain at the stopping point.
  @0 source : ReducesTo A.ctx A.local₁ A.plain
  source = ⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)

  @0 change : (mempty ▸ "f") ⇒ (mempty ▸ "g")
  change = liftBindSubst SNil

  @0 target : Context (mempty ▸ "g")
  target = CtxExtend CtxEmpty "g" A.fn

  @0 renamed : ReducesTo target (substTerm change A.local₁) (substTerm change A.plain)
  renamed = N.preserve {σ = change} {Γ = A.ctx}
    (C.rebind A.fn A.fn (equations (R.unit-law CtxEmpty)))
    (N.lift A.fn A.fn (N.unit CtxEmpty)) source

  -- The earlier beta example has equation evidence but would make
  -- the pending application compute. It cannot satisfy the new premise.
  @0 excluded : N.Free A.inst A.ctx CtxEmpty → ⊥
  excluded h with N.image h inHere refl
  ... | ⟨ _ ⟩ ((_ ⟨ () ⟩) , _)

  -- Level reductions beneath a product obey the same transport rule.
  @0 l : Term (mempty ▸ "l")
  l = TVar (⟨ "l" ⟩ inHere)

  @0 run : ReducesTo (CtxExtend CtxEmpty "l" levelType) (TAnn l levelType) l
  run = ⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)

  @0 universe : Term (mempty ▸ "l") → Type mempty
  universe u = El (SInf 0) (TPi QOmega "l" levelType (sortType (STyp u)))

  @0 comparison : CtxEmpty ⊢ universe l ≅ᵀ universe (TAnn l levelType)
  comparison = CType CSortRefl (CTPi CTypeRefl (CType
    (CSortTyp (LLSucL (LLSucBoth (LLRedR run LLRefl))) (LLSucL (LLSucBoth (LLRedL run LLRefl))))
    (CTSort (CSortTyp (LLRedR run LLRefl) (LLRedL run LLRefl)))))

  @0 reversed : CtxEmpty ⊢ universe (TAnn l levelType) ≅ᵀ universe l
  reversed = extract (runTCM (R.backward comparison) (MkTCEnv (sing sig) (fuel 0))) tt
