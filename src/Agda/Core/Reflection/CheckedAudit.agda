{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Checked
import Agda.Core.Reflection.Queries as Queries
open import Agda.Core.Reflection.Compare using (compareBodies)

module Agda.Core.Reflection.CheckedAudit where

open LiveMetaAgdaDemo
open ProgrammableMetaAgdaDemo

-- The quoted dependency occupies slot zero. The new function goes last.
initial : Library
initial = library demoEnv (MkRawSignature [] (rawDatas demoRawSig) [])

deps : Library
deps = quoteDependency initial topIdBool

base : RawSignature
base = raw deps

example : MBool
example = topIdBool mtrue

original : RawDefEntry
original = quoteDefMacro (names deps) example

quoted-call : rawDefBody original ≡ RFunctionDef (RApp (RDef 0) (RDataCon 0 0 []))
quoted-call = refl

inline-id : RawTerm → RawTerm
inline-id (RApp (RDef 0) arg) = arg
inline-id t = t

budget : Fuel
budget = metaFuel 10

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  change : Revision base budget inline-id original
  change = require (recheck base budget inline-id original) tt

  revised : RawDefEntry
  revised = result change

  transformed : rawDefBody revised ≡ RFunctionDef (RDataCon 0 0 [])
  transformed = refl

  retained : revised ≡ rewriteBody inline-id original
  retained = refl

  private
    invalid : RawTerm → RawTerm
    invalid _ = RLZero

    repaired : RawTerm → RawTerm
    repaired _ = RDataCon 0 0 []

    bad-source : RawDefEntry
    bad-source = rewriteBody invalid original

    rejected-source : ∀ {A : Set} → Either Failure A → Set
    rejected-source (Left (source _)) = ⊤
    rejected-source _ = ⊥

    rejected-target : ∀ {A : Set} → Either Failure A → Set
    rejected-target (Left (target _)) = ⊤
    rejected-target _ = ⊥

  -- A replacement at the wrong type fails even if the input checked.
  wrong-type : rejected-target (recheck base budget invalid original)
  wrong-type = tt

  -- A pass that could repair a bad input must not mask source failure.
  bad-input : rejected-source (recheck base budget repaired bad-source)
  bad-input = tt

  -- The new slot is 1. A well-scoped self-reference still has to terminate.
  loop : rejected-target (recheck base budget (λ _ → RDef 1) original)
  loop = tt

  no-axiom : recheck base budget inline-id
    (MkRawDefEntry "assumed" QOmega (rawDefType original) RAxiomDef) ≡ Left axiom
  no-axiom = refl

  executable : MBool
  executable = unquoteRevision demoUnqEnv change

  same-example : executable ≡ example
  same-example = refl

module Before = Queries (Revision.before change)
module After = Queries (Revision.after change)

private
  fails : ∀ {A : Set} → Either String A → Set
  fails (Left _) = ⊤
  fails (Right _) = ⊥

  bit = rawDefType original
  on = RDataCon 0 0 []
  off = RDataCon 0 1 []

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope change

  inferred : isRightM (Before.infer (RApp (RDef 0) on))
  inferred = tt

  checks : isRightM (After.check (RDef 1) bit)
  checks = tt

  -- Both are Booleans. Only the first is convertible to the old call.
  old-call : isRightM (Before.convert (RApp (RDef 0) on) on bit)
  old-call = tt

  different : fails (Before.convert (RApp (RDef 0) on) off bit)
  different = tt

  wrong-reflexivity : fails (Before.convert RLZero RLZero bit)
  wrong-reflexivity = tt

  bad-index : fails (After.infer (RDef 2))
  bad-index = tt

  preserves-example : isRightM (compareBodies change)
  preserves-example = tt

  changed-value : Revision base budget (λ _ → off) original
  changed-value = require (recheck base budget (λ _ → off) original) tt

  changes-example : fails (compareBodies changed-value)
  changes-example = tt
