{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion using (CTypeRefl)
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.PublicRunValidity
open import Agda.Core.Reflection.Checked using (Accepted; verify)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.CheckerAgreementAudit as A
import Agda.Core.Metatheory.TraceValidityAudit as T
import Agda.Core.Metatheory.ConversionValidityAudit as Bad
import Agda.Core.Metatheory.BranchAudit as B

module Agda.Core.Metatheory.PublicRunValidityAudit where

module Positive where
  private
    rs = MkRawSignature [] [] []
    instance
      @0 g : Globals
      g = SC.buildGlobals rs

  opaque
    unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToScope SC.singListScope
    @0 accepted : Accepted rs (fuel 24)
    accepted = extract (verify rs (fuel 24)) tt

  private
    instance
      @0 s : Signature
      s = Accepted.signature accepted
    open module @0 R = Runs A.ρ

  opaque
    unfolding A.inferred A.checked A.nested ScopeThings RScope extScope subExtScope subToSubst
    @0 synthesis : Synthesis A.inferred
    synthesis = split-infer A.inferred refl

    @0 checking : Checking A.checked
    checking = split-check A.checked refl

    @0 exact : (Infer A.inferred × Certified A.inferred) × (Check A.checked × Certified A.checked)
    exact = (replay-infer A.inferred synthesis , fst T.both) ,
            (replay-check A.checked checking , snd T.both)

module Counterexamples where
  private
    instance
      @0 g : Globals
      g = B.branch-globals

  @0 no-domain : Certified (fst Bad.hidden-domain) → ⊥
  no-domain = Bad.rejected-domain

  @0 no-infer : (ρ : TCEnv) → Runs.Infer ρ (fst Bad.hidden-cast) → ⊥
  no-infer ρ h = Bad.no-hidden-infer (tcFuel ρ) ρ (fst (Runs.split-infer ρ (fst Bad.hidden-cast) h))

  @0 no-check : (ρ : TCEnv) → Runs.Check ρ (TyConv (fst Bad.hidden-cast) CTypeRefl) → ⊥
  no-check ρ h = Bad.no-hidden-check (tcFuel ρ) ρ
    (snd (Runs.split-check ρ (TyConv (fst Bad.hidden-cast) CTypeRefl) h))
