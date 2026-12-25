{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.TCM
open import Agda.Core.Reflection.Checked using (verify)
open import Agda.Core.Metatheory.CheckerCompleteness
  using (BidirComplete; Sites; EventuallyOk; _≤F_)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
import Agda.Core.Metatheory.DependentCompleteness as D
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.ConversionElaboration
open import Agda.Core.Metatheory.DerivationElaboration
open import Agda.Core.Metatheory.ApplicationElaboration
open import Agda.Core.Metatheory.DependentApplicationElaboration
open import Agda.Core.Metatheory.LetElaboration
open import Agda.Core.Metatheory.ConstructorElaboration
open import Agda.Core.Metatheory.CaseElaboration
open import Agda.Core.Metatheory.AnnotationDiscovery
open import Agda.Core.Metatheory.ElaborationStability
open import Agda.Core.Metatheory.SignatureElaboration

-- | Parts XV & XVI: Consolidated Verified Elaboration Hierarchy.
--
-- Organizes C08's general elaboration completeness theorems into four
-- increasingly general levels, each with actual nontrivial inhabitants:
--
--   * LEVEL A — Unconditional syntactic/atomic fragment + zero-annotation
--               identity on `BidirComplete` + `Sites Fragment` and on
--               already-bidirectional `GenCheck` terms.
--   * LEVEL B — General derivation-directed elaboration over 19 `TyTerm` rules
--               (including `TyLam`, `TyApp`, `TyConv`) WITHOUT `BidirComplete`,
--               `Valid`, `Certified`, or global conversion transitivity.
--   * LEVEL C — Full 26-rule compositional elaboration including dependent
--               applications (`SubstCompatBridge`), stepwise conversion chains
--               (`SupportedStepChain`), nested lets, constructors, projections,
--               indexed cases, and executable `AnnotationPlan`s.
--   * LEVEL D — Whole-program raw signature elaboration into public `verify`.
module Agda.Core.Metatheory.VerifiedElaboration where

-- =========================================================================
-- Term-level hierarchy (parameterized by globals & sig)
-- =========================================================================

module TermLevel {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private open module @0 G = Globals globals
  private variable
    @0 x : Name
    @0 α : Scope Name
    @0 Γ : Context α
    @0 u v : Term α
    @0 a b : Type α

  -- Bundled verified elaboration output: gives elaborated term `u'`,
  -- structural annotation relation, stripped syntactic equality,
  -- GenCheck evidence, declarative typing of `u'`, AND eventual public
  -- `checkType` acceptance!
  record VerifiedElabOutput (rs : Singleton sig) (Γ : Context α) (u : Term α) (a : Type α) : Set where
    constructor mkVerifiedElab
    field
      veoTerm     : Term α
      @0 veoAnn   : AnnotatedTerm u veoTerm
      @0 veoStrip : stripTerm veoTerm ≡ stripTerm u
      @0 veoCheck : GenCheck Γ veoTerm a
      @0 veoSound : Γ ⊢ veoTerm ∶ a
      @0 veoOk    : EventuallyOk rs (λ _ → checkType Γ veoTerm a)

  open VerifiedElabOutput public

  @0 package-verified-elab : (rs : Singleton sig) →
    ElaboratedCheck Γ u a →
    GenForm Γ a → GenLevel Γ (typeSort a) →
    VerifiedElabOutput rs Γ u a
  package-verified-elab rs ec formA levA =
    mkVerifiedElab (ecTerm ec)
                   (ecAnn ec)
                   (elabCheck-strip ec)
                   (ecCheck ec)
                   (elabCheck-sound ec)
                   (elabCheck-public rs ec formA levA)

  -- LEVEL A: Unconditional zero-annotation identity on BidirComplete + Sites Fragment
  -- and on already-bidirectional GenCheck terms.
  @0 levelA-bidir-identity : (rs : Singleton sig)
    (d : Γ ⊢ u ∶ a) → BidirComplete d → Sites Fragment d →
    GenForm Γ a → GenLevel Γ (typeSort a) →
    Σ[ v ∈ VerifiedElabOutput rs Γ u a ] (veoTerm v ≡ u)
  levelA-bidir-identity rs d bd sites formA levA =
    package-verified-elab rs (bidirComplete-to-elaboratedCheck d bd sites) formA levA , refl

  @0 levelA-already-genCheck : (rs : Singleton sig) →
    GenCheck Γ u a → GenForm Γ a → GenLevel Γ (typeSort a) →
    Σ[ v ∈ VerifiedElabOutput rs Γ u a ] (veoTerm v ≡ u)
  levelA-already-genCheck rs chk formA levA =
    let ec , eq = already-genCheck-identity chk
    in package-verified-elab rs ec formA levA , eq

  -- LEVEL B: General derivation-directed elaboration over 19 TyTerm rules
  -- (NO BidirComplete, NO Valid, NO Certified, NO global conversion transitivity!)
  @0 levelB-verified-elaboration : (rs : Singleton sig)
    (d : Γ ⊢ u ∶ a) → ElabCond d →
    GenForm Γ a → GenLevel Γ (typeSort a) →
    VerifiedElabOutput rs Γ u a
  levelB-verified-elaboration rs d cond formA levA =
    package-verified-elab rs (elaborate-check d cond) formA levA

  -- LEVEL C: Stepwise conversion-chain elaboration (ZERO global transitivity!)
  @0 levelC-conversion-chain : (rs : Singleton sig) →
    ElaboratedCheck Γ u a →
    SupportedStepChain Γ a b →
    GenForm Γ b → GenLevel Γ (typeSort b) →
    VerifiedElabOutput rs Γ u b
  levelC-conversion-chain rs ec chain formB levB =
    package-verified-elab rs (elaborate-conversion-chain ec chain) formB levB

  -- LEVEL C: Dependent application at the EXACT ORIGINAL declarative result type!
  @0 levelC-dependent-app : (rs : Singleton sig) →
    ∀ {s t q} {@0 y : Name} {a : Type α} {b : Type (α ▸ y)} →
    ElaboratedSynth Γ u (El s t) →
    ReducesTo Γ t (TPi q y a b) →
    GenCheck Γ (TPi q y a b) (sortType s) →
    (ev : ElaboratedCheck Γ v a) →
    SubstCompatBridge Γ b v (ecTerm ev) →
    GenForm Γ (substTop {t = Type} (singScope Γ) v b) →
    GenLevel Γ (typeSort (substTop {t = Type} (singScope Γ) v b)) →
    VerifiedElabOutput rs Γ (TApp u v) (substTop {t = Type} (singScope Γ) v b)
  levelC-dependent-app rs esu redPi formPi ev bridge formRes levRes =
    package-verified-elab rs (elaborate-dependent-app esu redPi formPi ev bridge) formRes levRes

  -- LEVEL C: Executable AnnotationPlan verification!
  @0 levelC-executable-plan : (rs : Singleton sig)
    (p : AnnotationPlan {α = α}) →
    ValidAnnotationPlan Γ p u a →
    GenForm Γ a → GenLevel Γ (typeSort a) →
    Σ[ v ∈ VerifiedElabOutput rs Γ u a ] (veoTerm v ≡ applyPlan p u)
  levelC-executable-plan rs p valid formA levA =
    package-verified-elab rs (validPlan-to-elaboratedCheck p valid) formA levA , refl

-- =========================================================================
-- LEVEL D: Whole-program raw signature elaboration & public `verify`
-- =========================================================================

@0 levelD-verified-signature-elaboration : ∀ {rs : RawSignature} →
  ElaboratedRawSignature rs →
  Σ[ rs' ∈ RawSignature ]
    (AnnotatedRawSignature rs rs' × EventuallyDep (verify rs'))
levelD-verified-signature-elaboration = elaborated-signature-verify
