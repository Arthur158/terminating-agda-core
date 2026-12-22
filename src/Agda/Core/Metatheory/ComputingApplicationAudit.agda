{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.ComputingApplication
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations)
import Agda.Core.Metatheory.ResumedConversionAudit as R
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
import Agda.Core.Metatheory.NeutralTransportAudit as N
import Agda.Core.Metatheory.LambdaTransport as L

module Agda.Core.Metatheory.ComputingApplicationAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst
    R.fn R.f R.law R.inst R.ctx R.ident N.nested N.keep N.wrap N.testEnv L.Calls.argument L.Calls.returns

  @0 z : ∀ {@0 α} → Term α
  z = TLMax TLZero TLZero

  @0 twice : ∀ {@0 α} → Term α → Term α → Term α
  twice f u = TApp f (TApp f u)

  -- Exactly the inputs for which N.rejects-lambda excludes neutral search.
  @0 recovered : CtxEmpty ⊢ twice R.ident z ≅ twice R.ident TLZero ∶ levelType
  recovered = extract (runTCM (recover R.law N.nested) (N.testEnv 8)) tt

  @0 retained : R.ctx ⊢ twice R.f z ≅ twice R.f TLZero ∶ levelType
  retained = extract (runTCM (recover N.keep N.nested) (N.testEnv 0)) tt

  @0 delayed : Term mempty
  delayed = N.wrap (TLam "y" (N.wrap (TVar (⟨ "y" ⟩ inHere))))

  @0 install : (t : Term mempty) → Equations (SNil ▹ "f" ↦ t) R.ctx CtxEmpty
  install t = equations λ where
    (Zero ⟨ IsZero refl ⟩) _ ()
    (Suc _ ⟨ IsSuc () ⟩)

  @0 computed : CtxEmpty ⊢ twice delayed z ≅ twice delayed TLZero ∶ levelType
  computed = extract (runTCM (recover (install delayed) N.nested) (N.testEnv 16)) tt

  @0 insufficient : ok (runTCM (recover (install delayed) N.nested) (N.testEnv 0)) → ⊥
  insufficient ()

  @0 successor : Term mempty
  successor = TLam "y" (TLSuc (TVar (⟨ "y" ⟩ inHere)))

  @0 shifted : CtxEmpty ⊢ twice successor z ≅ twice successor TLZero ∶ levelType
  shifted = extract (runTCM (recover (install successor) N.nested) (N.testEnv 32)) tt

  -- The result type now depends on the left argument. The body keeps
  -- that argument suspended inside a universe, so the answers differ.
  @0 family : Type mempty
  family = El (SInf 0) (TPi QOmega "l" levelType
    (sortType (STyp (TLSuc (TVar (⟨ "l" ⟩ inHere))))))

  @0 ctx : Context (mempty ▸ "F")
  ctx = CtxExtend CtxEmpty "F" family

  @0 F : Term (mempty ▸ "F")
  F = TVar (⟨ "F" ⟩ inHere)

  @0 source : ctx ⊢ TApp F z ~ TApp F TLZero ∶ sortType (STyp (TLSuc z))
  source = CNApp (CNVar refl) ReducesTo-refl-Pi (CLevel (LLMaxL LLZero LLZero) LLZero)

  @0 universe : Term mempty
  universe = TLam "l" (TSort (STyp (TVar (⟨ "l" ⟩ inHere))))

  @0 law : Equations (SNil ▹ "F" ↦ universe) ctx CtxEmpty
  law = equations λ where
    (Zero ⟨ IsZero refl ⟩) _ ()
    (Suc _ ⟨ IsSuc () ⟩)

  @0 dependent : CtxEmpty ⊢ TApp universe z ≅ TApp universe TLZero ∶ sortType (STyp (TLSuc z))
  dependent = extract (runTCM (recover law source) (N.testEnv 32)) tt

  @0 typed-function : CtxEmpty ⊢ universe ∶ family
  typed-function = TyLam {a = levelType} (TyType TyTVar)

  @0 typed-left : CtxEmpty ⊢ TApp universe z ∶ sortType (STyp (TLSuc z))
  typed-left = TyApp typed-function (TyLMax TyLZero TyLZero)

  @0 typed-right : CtxEmpty ⊢ TApp universe TLZero ∶ sortType (STyp (TLSuc TLZero))
  typed-right = TyApp typed-function TyLZero

  -- Equation preservation alone does not ensure a functional image.
  @0 no-function : ok (runTCM (recover (install TLZero) N.nested) (N.testEnv 32)) → ⊥
  no-function ()

  -- Independent frame steps can expose equal answers from distinct
  -- functions. Both transitions must fire and their results must compare.
  @0 distinct : CtxEmpty ⊢ TApp R.ident z ≅ TApp delayed TLZero ∶ levelType
  distinct = extract (runTCM (frames CtxEmpty R.ident delayed
    (FApp z) (FApp TLZero) levelType) (N.testEnv 16)) tt

  @0 different-results : ok (runTCM (frames CtxEmpty R.ident successor
    (FApp z) (FApp TLZero) levelType) (N.testEnv 24)) → ⊥
  different-results ()
