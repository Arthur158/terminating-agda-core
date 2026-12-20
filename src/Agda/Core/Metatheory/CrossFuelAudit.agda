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
import Agda.Core.Metatheory.InferencePrincipality as I
import Agda.Core.Metatheory.CrossFuelAgreement as X
import Agda.Core.Metatheory.CheckerAgreementAudit as A
import Agda.Core.Metatheory.TypedCompletenessAudit as T
import Agda.Core.Metatheory.IntrinsicApplicationAudit as D

module Agda.Core.Metatheory.CrossFuelAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

@0 small large : TCEnv
small = MkTCEnv (sing sig) (fuel 12)
large = MkTCEnv (sing sig) (fuel 32)

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst D.ctx D.fn D.cod A.nested

  -- This application synthesizes a universe depending on the argument.
  @0 app : Term (mempty ▸ "f")
  app = TApp (TVar (⟨ "f" ⟩ inHere)) (TLSuc TLZero)

  @0 result : Type (mempty ▸ "f")
  result = sortType (STyp (TLSuc TLZero))

  @0 short-run long-run : Σ[ a ∈ Type (mempty ▸ "f") ] D.ctx ⊢ app ∶ a
  short-run = extract (runTCM (inferType D.ctx app) small) tt
  long-run = extract (runTCM (inferType D.ctx app) large) tt

  @0 same-type : fst short-run ≡ fst long-run
  same-type = I.agreement small large D.ctx app {short-run} {long-run} refl refl

  @0 precise : fst long-run ≡ result
  precise = refl

  -- Failure at insufficient fuel gives no type to compare.
  @0 exhausted : ok (runTCM (inferType D.ctx app) (MkTCEnv (sing sig) (fuel 1))) → ⊥
  exhausted ()

  -- Check with less fuel than inference, at a different universe annotation.
  @0 changed : WfType CtxEmpty levelType ×
    ((CtxEmpty ⊢ levelType ≅ᵀ T.level-at-max) × WfType CtxEmpty T.level-at-max)
  changed = X.agreement large small CtxEmpty TLZero
    {extract (runTCM (inferType CtxEmpty TLZero) large) tt} {T.level-at-max}
    {extract (runTCM (checkType CtxEmpty TLZero T.level-at-max) small) tt} tt refl refl

  -- Reverse the budgets and descend under two dependent definitions.
  @0 nested : (CtxEmpty ⊢ levelType ≅ᵀ T.alias) × CastStable CtxEmpty levelType T.alias
  nested = A.from-just (X.certify small large CtxEmpty A.nested
    {extract (runTCM (inferType CtxEmpty A.nested) small) tt} {T.alias}
    {extract (runTCM (checkType CtxEmpty A.nested T.alias) large) tt} refl refl) tt
