{-# OPTIONS --erasure #-}

-- Constructor equality with a typed spine. The two constructor terms
-- can be distinct weak-head normal forms even when each field agrees.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreSubjectReduction using (CtxSubst; subst-instConIndTel)
import Agda.Core.Metatheory.DependentTransport as DT
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances

module Agda.Core.Metatheory.ConstructorEquality
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β : Scope Name

module At (Γ : Context α) (d : NameData) (c : NameDataCon d)
  (s : Sort α) (ps : TermS α (dataParScope d)) (js : TermS α (dataIxScope d))
  (us vs : TermS α (dataFieldScope c)) where

  @0 ty : Type α
  ty = El s (TData d ps js)

  record Equal : Set where
    constructor equal
    field
      @0 formed : Γ ⊢ TData d ps js ∶ sortType s
      @0 left : Γ ⊢ TDataCon c us ∶ ty
      @0 right : Γ ⊢ TDataCon c vs ∶ ty
      @0 fields : DT.Spine Γ us vs (instConIndTel (sigCons sig d c) ps)

    @0 conversion : Γ ⊢ TDataCon c us ≅ TDataCon c vs ∶ ty
    conversion = CDataCon c (DT.forget fields)

    @0 after : ∀ {σ : α ⇒ β} {Δ : Context β} → CtxSubst σ Γ Δ
      → Δ ⊢ substTerm σ (TDataCon c us) ≅ substTerm σ (TDataCon c vs) ∶ substType σ ty
    after {σ = σ} {Δ} cs = CDataCon c
      (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel)
        (subst-instConIndTel σ (sigCons sig d c) ps) (DT.push cs fields))

  @0 compare-fields : TCM Equal
  compare-fields = do
    ta ← checkType Γ (TData d ps js) (sortType s)
    tu ← checkType Γ (TDataCon c us) ty
    tv ← checkType Γ (TDataCon c vs) ty
    fs ← DT.compare-spine Γ us vs (instConIndTel (sigCons sig d c) ps)
    return (equal ta tu tv fs)
