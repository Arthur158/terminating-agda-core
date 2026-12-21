{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Metatheory.LocalSearch using (solver)
import Agda.Core.Metatheory.CastBeta as B

open import Agda.Core.Metatheory.ReverseDomain using (backward)
import Agda.Core.Metatheory.AuditSupport as Test
module Agda.Core.Metatheory.CastBetaAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

-- Apply the polymorphic identity to a free type B. The function passes
-- through an annotated product, then changes domain and binder name.
opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst
  @0 Γ : Context (mempty ▸ "B")
  Γ = CtxExtend CtxEmpty "B" (sortType levelSort)

  @0 arg : Term (mempty ▸ "B")
  arg = TVar (⟨ "B" ⟩ inHere)

  @0 endo : ∀ {@0 α} → Term α → Type α
  endo a = El (funSort levelSort levelSort)
    (TPi QOmega "z" (El levelSort a) (El levelSort (weakenTerm (subBindDrop subRefl) a)))

  @0 family : (x : Name) → Type (mempty ▸ "B" ▸ x)
  family x = endo (TVar (⟨ x ⟩ inHere))

  @0 body : Term (mempty ▸ "B" ▸ "A")
  body = TLam "z" (TVar (⟨ "z" ⟩ inHere))

  @0 dom : Type (mempty ▸ "B")
  dom = sortType levelSort

  @0 poly : (x : Name) → Type (mempty ▸ "B") → Type (mempty ▸ "B")
  poly x d = El (piSort (typeSort d) (typeSort (family x))) (TPi QOmega x d (family x))

  @0 wrap : Type (mempty ▸ "B") → Type (mempty ▸ "B")
  wrap (El s u) = El s (TAnn u (sortType s))

  @0 initial : Γ ⊢ TLam "A" body ∶ poly "A" dom
  initial = TyLam (TyLam TyTVar)

  @0 domain : Γ ⊢ dom ≅ᵀ wrap dom
  domain = CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl)

  @0 red : ReducesTo Γ (unType (wrap (poly "A" dom))) (unType (poly "A" dom))
  red = ⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)

  @0 casted : Γ ⊢ TLam "A" body ∶ poly "X" (wrap dom)
  casted = TyConv (TyConv {b = wrap (poly "A" dom)} initial
    (CType CSortRefl (CTRedR red CTRefl)))
    (CType CSortRefl (CTRedL red (CTPi domain CTypeRefl)))

  @0 input : Γ ⊢ TApp (TLam "A" body) arg ∶ wrap (endo arg)
  input = TyConv {a = endo arg}
    (TyApp {x = "X"} {c = family "X"} {q = QOmega} {b = wrap dom}
      casted (TyConv TyTVar domain))
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl))

  module @0 Run = B.At Γ body arg

  @0 contracted : Γ ⊢ TLam "z" (TVar (⟨ "z" ⟩ inHere)) ∶ wrap (endo arg)
  contracted = extract (runTCM (Run.contract solver input) (MkTCEnv (sing sig) (fuel 0))) tt

  -- A nested product with unequal domains must be checked in reverse.
  -- Running out of fuel here is inconclusive.
  @0 higher : Type (mempty ▸ "B") → Type (mempty ▸ "B")
  higher d = El (funSort levelSort levelSort) (TPi QOmega "l" d levelType)

  @0 inner : Γ ⊢ higher levelType ≅ᵀ higher (wrap levelType)
  inner = CType CSortRefl (CTPi
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl)) CTypeRefl)

  @0 insufficient : Test.ok (runTCM (backward inner) (MkTCEnv (sing sig) (fuel 0))) → ⊥
  insufficient ()

  @0 retried : Γ ⊢ higher (wrap levelType) ≅ᵀ higher levelType
  retried = extract (runTCM (backward inner) (MkTCEnv (sing sig) (fuel 24))) tt
