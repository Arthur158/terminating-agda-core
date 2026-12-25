{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.TypeCheck using (checkType)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked using (verify)
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk)
open import Agda.Core.Metatheory.SignatureEventual using (EventuallyEither)
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.DeclarativeSignatureBridge using (GenDependentSignature)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.SignatureElaboration using (AnnotatedRawSignature)
open import Agda.Core.Metatheory.HintDirectedElaboration
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan
open import Agda.Core.Metatheory.ExecutablePlanCoherence
open import Agda.Core.Metatheory.SourceHintAdmissibility
open import Agda.Core.Metatheory.CertifiedHintElaboration
open import Agda.Core.Metatheory.DefinitionOnlyCertification
open import Agda.Core.Metatheory.SourceDirectedSignatureCompleteness
open import Agda.Core.Metatheory.TerminationPreservationUnderAnnotations

-- | Part VII: Public Umbrella Interface for Certified Executable Elaboration (C10).
--
-- Connects two complete, certified pipelines:
--
--   1. Term-level pipeline (`CertifiedTermLevel`):
--        Declarative typing (`Γ ⊢ u ∶ a` + `DiscoveryCond`)
--          → proof-level admissible hints (`construct-admissible-hints`)
--          → executable binder-aware plan discovery (`discoverPlanComplete` / `applyDiscoveredPlan`)
--          → unconditional coherence (`discovery-coherence`) & fidelity (`AnnotatedTerm`)
--          → algorithmic typing (`discovered-plan-sound : GenCheck Γ (applyDiscoveredPlan h u) a`)
--          → eventual public checking (`discovered-plan-public : EventuallyOk rs (checkType ...)`)
--
--   2. Signature-level pipeline:
--        Source definition conditions (`SourceDefinitionConditions defs`)
--          → computed elaborated signature (`rs' = applyRawSigPlan sdcPlans rs`)
--          → automatic positivity, rank-bound, and scope certification (`DefOnlyCert`, `applyRawSigPlan-scoped`)
--          → constructed `GenDependentSignature rs'` certificate
--          → eventual public verification (`EventuallyDep (verify rs')`)
module Agda.Core.Metatheory.CertifiedExecutableElaboration where

-- =========================================================================
-- 1. Term-Level Certified Executable Elaboration API
-- =========================================================================

module CertifiedTermLevel {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private open module @0 G = Globals globals
  private variable
    @0 α : Scope Name

  -- Executable (non-`@0`) binder-aware discovery & plan application:
  discoverBinderPlan : ElabHints {α = α} → (u : Term α) → TermPlan u
  discoverBinderPlan = discoverPlanComplete

  elaborateByPlan : ElabHints {α = α} → Term α → Term α
  elaborateByPlan = applyDiscoveredPlan

  -- Unconditional coherence & source fidelity:
  @0 plan-coherence : (h : ElabHints {α = α}) (u : Term α) →
    elaborateByPlan h u ≡ elaborateWithHints h u
  plan-coherence = discovery-coherence

  @0 plan-annotated : (h : ElabHints {α = α}) (u : Term α) →
    AnnotatedTerm u (elaborateByPlan h u)
  plan-annotated = applyDiscoveredPlan-annotated

  @0 plan-strip : (h : ElabHints {α = α}) (u : Term α) →
    stripTerm (elaborateByPlan h u) ≡ stripTerm u
  plan-strip = applyDiscoveredPlan-strip

  -- Certified executable elaboration from independent `AdmissibleHints`:
  @0 certified-check : ∀ {Γ : Context α} {h : ElabHints {α = α}} {u : Term α} {a : Type α} →
    AdmissibleHints Γ h u a →
    GenCheck Γ (elaborateByPlan h u) a
  certified-check = discovered-plan-sound

  @0 certified-public-checkType : (rs : Singleton sig) →
    ∀ {Γ : Context α} {h : ElabHints {α = α}} {u : Term α} {a : Type α} →
    AdmissibleHints Γ h u a →
    GenForm Γ a → GenLevel Γ (typeSort a) →
    EventuallyOk rs (λ _ → checkType Γ (elaborateByPlan h u) a)
  certified-public-checkType = discovered-plan-public

  -- Full declarative-to-executable-discovery bridge (proof-level hint synthesis):
  @0 certified-declarative-discovery : ∀ {Γ : Context α} {u : Term α} {a : Type α}
    (d : Γ ⊢ u ∶ a) → DiscoveryCond d →
    Σ[ h ∈ ElabHints {α = α} ]
      (AnnotatedTerm u (elaborateByPlan h u) × GenCheck Γ (elaborateByPlan h u) a)
  certified-declarative-discovery = declarative-discovery-complete

  @0 certified-declarative-public : (rs : Singleton sig) →
    ∀ {Γ : Context α} {u : Term α} {a : Type α}
    (d : Γ ⊢ u ∶ a) → DiscoveryCond d →
    GenForm Γ a → GenLevel Γ (typeSort a) →
    Σ[ h ∈ ElabHints {α = α} ]
      (AnnotatedTerm u (elaborateByPlan h u) ×
       EventuallyOk rs (λ _ → checkType Γ (elaborateByPlan h u) a))
  certified-declarative-public = declarative-discovery-public

-- =========================================================================
-- 2. Signature-Level Source-Directed Completeness API
-- =========================================================================

@0 certified-source-definitions-verify : ∀ {defs : List RawDefEntry} →
  SourceDefinitionConditions defs →
  Σ[ rs' ∈ RawSignature ]
    (AnnotatedRawSignature (MkRawSignature defs [] []) rs' ×
     (GenDependentSignature rs' ×
      EventuallyDep (verify rs')))
certified-source-definitions-verify = source-definitions-complete

@0 certified-source-definitions-checkRaw : ∀ {defs : List RawDefEntry} →
  SourceDefinitionConditions defs →
  Σ[ rs' ∈ RawSignature ]
    (AnnotatedRawSignature (MkRawSignature defs [] []) rs' ×
     EventuallyEither (SC.Scoped.checkRawSignature rs'))
certified-source-definitions-checkRaw = source-definitions-checkRaw
