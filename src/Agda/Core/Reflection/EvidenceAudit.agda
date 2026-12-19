{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low)
open import Agda.Core.Reflection using (metaFuel)
import Agda.Core.Metatheory.ProductionCorrectness as PC
open import Agda.Core.Metatheory.IntrinsicReduction using (collect)

open import Agda.Core.Metatheory.ConversionConfluence using (subId-nil; substType-renameTop-closed)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (weaken-dataConstructorType; weaken-instConIndTel)
open import Agda.Core.Metatheory.CoreSubjectReduction using (subst-caseReturnType; ctxSubst-cons-extend; substType-SNil-id; ctxSubst-empty)
open import Agda.Core.Metatheory.Examples using (getRight; isRight)
open import Agda.Core.Reflection.BatchAudit using (folded; budget)
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.Discover using (quoteProgram)
open import Agda.Core.Syntax.CoreHaskell using (HCon; lookupNameInByIdx)
import Agda.Core.Reflection.Evidence as Evidence
import Agda.Builtin.Reflection as R
open import Agda.Core.Reflection.Discover using (discover)

module Agda.Core.Reflection.EvidenceAudit where

sample : Bit
sample = low

macro
  compact : R.Name → R.Term → R.TC ⊤
  compact n hole = R.bindTC (discover 32 n) λ p →
    R.bindTC (R.quoteTC p) λ t → R.bindTC (R.normalise t) (R.unify hole)

simple = compact sample

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  acceptedSample : Batch simple (metaFuel 16) (λ _ → id)
  acceptedSample = require (recheckAll simple (metaFuel 16) (λ _ → id)) tt

module Source = Evidence (Batch.before acceptedSample)
module Target = Evidence (Batch.after folded)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope lookupNameInByIdx folded acceptedSample
    PC.WithRawSig.wfFullSig-defs PC.WithRawSig.lookupWfDefTab subId-nil substType-renameTop-closed
    subst-caseReturnType ctxSubst-cons-extend substType-SNil-id ctxSubst-empty collect
    weaken-dataConstructorType weaken-instConIndTel

  @0 original : Source.Entry 0
  original = getRight (Source.validate (metaFuel 16) 0) tt

  @0 missing : isRight (Target.validate budget 3) → ⊥
  missing ()

  emitted : Target.output (Suc (Suc Zero)) ≡ Just (HCon Zero Zero [])
  emitted = refl
