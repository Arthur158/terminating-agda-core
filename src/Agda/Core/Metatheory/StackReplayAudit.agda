{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations)
open import Agda.Core.Metatheory.ReductionReplay
open import Agda.Core.Metatheory.ContextualConversion
open import Agda.Core.Metatheory.CheckerAgreementAudit using (from-just)
import Agda.Core.Metatheory.ResumedConversionAudit as R

module Agda.Core.Metatheory.StackReplayAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst
    R.ctx R.inst R.ident R.f R.law R.plain

  -- A closure returns an unknown function. Its image is a lambda.
  @0 wrapped : Term (mempty ▸ "f")
  wrapped = TLet "g" R.f (TVar (⟨ "g" ⟩ inHere))

  @0 saved : ReducesTo R.ctx wrapped R.f
  saved = ⟨ sing sig ⟩ (fuel 6 ⟨ refl ⟩)

  @0 evidence : Connected R.ctx wrapped R.f
  evidence = from-just (inspect-terms (CRedL {a = R.fn} saved CRefl)) tt

  @0 applied : Connected R.ctx (TApp wrapped TLZero) R.plain
  applied = eliminate (FApp TLZero ∷ []) evidence

  @0 new-run : ReducesTo CtxEmpty (substTerm R.inst (TApp wrapped TLZero)) TLZero
  new-run = snd (transfer applied) R.law R.beta-run

  @0 nctx : Context (mempty ▸ "n")
  nctx = CtxExtend CtxEmpty "n" levelType

  @0 n : Term (mempty ▸ "n")
  n = TVar (⟨ "n" ⟩ inHere)

  @0 add : Equations SNil CtxEmpty nctx
  add = equations λ where (_ ⟨ () ⟩)

  @0 close : Equations (SNil ▹ "n" ↦ TLZero) nctx CtxEmpty
  close = equations λ where
    (Zero ⟨ IsZero refl ⟩) _ ()
    (Suc _ ⟨ IsSuc () ⟩)

  -- The argument n exists only in the destination. The initial proof
  -- passes through two substitutions before the application is built.
  @0 closed : Connected CtxEmpty (substTerm R.inst wrapped) R.ident
  closed = image R.law evidence

  @0 use-fresh : CtxExtend CtxEmpty "n" levelType ⊢ TApp (substTerm SNil (substTerm R.inst wrapped)) n
    ≅ TApp (substTerm SNil R.ident) n ∶ levelType
  use-fresh = terms (reverse-result (observe (reverse-edge closed) add (FApp n ∷ [])
    (⟨ sing sig ⟩ (fuel 6 ⟨ refl ⟩))))

  @0 open-call : Connected nctx (TApp (substTerm SNil (substTerm R.inst wrapped)) n)
    (TApp (substTerm SNil R.ident) n)
  open-call = eliminate (FApp n ∷ []) (image add closed)

  @0 reused : ReducesTo CtxEmpty (TApp (substTerm R.inst wrapped) TLZero) TLZero
  reused = snd (transfer open-call) close R.beta-run

  @0 body : Term ((mempty ▸ "f") ▸ "x")
  body = TApp (TVar (⟨ "f" ⟩ inThere inHere)) (TVar (⟨ "x" ⟩ inHere))

  -- Neither contraction requires a run of the body.
  @0 contracted : Connected R.ctx (TApp (TLam "x" body) TLZero) R.plain
  contracted = beta R.ctx TLZero body

  @0 binding : Connected R.ctx (TLet "x" TLZero body) R.plain
  binding = zeta R.ctx TLZero body
