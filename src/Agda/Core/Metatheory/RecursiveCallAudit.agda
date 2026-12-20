{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract; ok)
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Metatheory.CertifiedNumericCalls
  using (program; sig; checked; naturals; double-name; identity-name; nested; numeral;
    registry; literal; evaluate-nested; recognized; nested-depth; twice; omitted; module N)
import Agda.Core.Metatheory.RecursiveCallTable as Table
import Agda.Core.Metatheory.CallTableExtension as Ext
import Agda.Core.Metatheory.TypedSubstitution as TS
import Agda.Core.Metatheory.ReachableIndices as RI

module Agda.Core.Metatheory.RecursiveCallAudit where

private
  rs = program 0
  open SC.Scoped rs
  open module @0 Bad = SC.Scoped (program 1) using ()
  instance
    @0 ig : Globals
    ig = buildGlobals rs

opaque
  unfolding ScopeThings RScope ScopeCheckThings Bad.ScopeCheckThings sig checked
    RI.Computational RI.read-index
  @0 accepted : checkRawSignature (fuel 24) ≡ Right (sig , checked)
  accepted = refl

  -- Change only the de Bruijn index from the predecessor to the original input.
  @0 unchanged : Bad.checkRawSignature (fuel 24) ≡
    Left "termination check failed: non-terminating recursive call cycle detected"
  unchanged = refl

module @0 R = Table.Whole rs {{sig}} (fuel 24) checked accepted naturals
module @0 D = R.C.D
module @0 I = R.C.In double-name
module @0 E = Ext {{ig}} {{sig}} naturals

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked naturals
    double-name identity-name extScope extendSizeEnvR lookupSizeEnv rScopeVars
    D.lookupTag D.push D.infer D.inspect D.check-fields D.check-arms TS.run
    I.inspect I.children I.arms I.arguments R.H.collect
    Globals.AllNameCon rScopeToRScopeNameInR mapRScope

  @0 ready : ok (maybe (Left "no certified table") Right R.derive)
  ready = tt

  -- Keep the two witnesses opaque when reducing individual entries.
  -- This avoids normalizing the full graph certificate at every lookup.
  @0 closed : R.H.Closed
  closed = extract (maybe (Left "mixed fields") Right R.H.check) tt

  @0 total : R.C.Total
  total = extract (maybe (Left "unrecognized recursive body") Right R.C.certify) tt

@0 derived : N.Table
derived = R.entries closed total

module @0 Auto = N.WithCalls derived

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig naturals TS.run double-name identity-name
    nested omitted numeral

  @0 found : Σ[ p ∈ Auto.Expr nested ] Auto.inspect nested ≡ Just p
  found = _ , refl

  @0 both-names : Σ[ p ∈ Auto.Expr omitted ] Auto.inspect omitted ≡ Just p
  both-names = _ , refl

@0 execute : ∀ n → N.Value (substTerm (SNil ▹ "n" ↦ numeral n) nested)
execute n = Auto.close (SNil ▹ "n" ↦ numeral n) (N.extend {θ = SNil} {x = "n"}
  N.empty (n , literal n)) nested (fst found)

opaque
  unfolding evaluate-nested
  -- Compare with the independent induction proof only after derivation.
  @0 agreement : ∀ n → fst (execute n) ≡ twice (suc (twice n))
  agreement n = trans (E.agree derived registry (SNil ▹ "n" ↦ numeral n)
    (N.extend {θ = SNil} {x = "n"} N.empty (n , literal n))
    nested (fst found) (fst recognized)) (nested-depth n)

  @0 fourteen : fst (execute 3) ≡ 14
  fourteen = agreement 3
