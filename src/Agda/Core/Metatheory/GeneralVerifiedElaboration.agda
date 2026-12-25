{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.Reflection.Checked using (verify)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk)
open import Agda.Core.Metatheory.SignatureEventual using (EventuallyEither)
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.ConversionElaboration
open import Agda.Core.Metatheory.AnnotationDiscovery
open import Agda.Core.Metatheory.SignatureElaboration
open import Agda.Core.Metatheory.VerifiedElaboration using (module TermLevel)
open import Agda.Core.Metatheory.TypedAnnotationCorrespondence
open import Agda.Core.Metatheory.AnnotationSubstitutionCompatibility
open import Agda.Core.Metatheory.AnnotationContextTransport
open import Agda.Core.Metatheory.GeneralDerivationElaboration
open import Agda.Core.Metatheory.AnnotationPlanConstruction
open import Agda.Core.Metatheory.HintDirectedElaboration
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.ConstructiveSignatureElaboration

-- | Part XVIII: Consolidated General Verified Elaboration API (C09).
--
-- Elevates C08's four-level hierarchy to resolve all six C08 review
-- limitations (A–F):
--
--   * LEVEL G1 — Unified 26/26-rule derivation-directed elaboration
--                (`general-verified-elaboration`), covering EVERY `TyTerm`
--                constructor (`TyTVar`..`TyConv`, including `TyData`, `TyRec`,
--                `TyDataCon`, `TyRecCon`, `TyProj`, `TyLet`, `TyCase`) without
--                `BidirComplete` and without universal `∀ {v'} → AnnotatedTerm`
--                assumptions (using `HeadTransparent`, `LC.Below`, and 7-family
--                `StableCodomain`).
--   * LEVEL G2 — Constructive `AnnotationPlan` generation (`general-plan-elaboration`,
--                Level P1) directly from declarative typing derivations.
--   * LEVEL G3 — Executable hint-directed runtime elaboration
--                (`general-hint-elaboration`, Level P3) using `requiresHeadAnnotation`
--                with unconditional `AnnotatedTerm` & zero-waste guarantees.
--   * LEVEL G4 — Constructive source-directed whole-signature elaboration
--                (`general-signature-elaborate-verify`), computing
--                `rs' = applyRawSigPlan sesPlans rs`, constructing
--                `AnnotatedRawSignature rs rs'`, `RawSignatureScoped rs'`,
--                `GenDependentSignature rs'`, and concluding `EventuallyDep (verify rs')`.
module Agda.Core.Metatheory.GeneralVerifiedElaboration where

module GeneralTermLevel {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private open module @0 G = Globals globals
  open TermLevel {{globals}} {{sig}}
  private variable
    @0 α : Scope Name
    @0 Γ : Context α
    @0 u : Term α
    @0 a : Type α

  -- LEVEL G1: Unified 26/26-rule derivation-directed verified elaboration!
  @0 general-verified-elaboration : (rs : Singleton sig)
    (d : Γ ⊢ u ∶ a) → GeneralElabCond d →
    GenForm Γ a → GenLevel Γ (typeSort a) →
    VerifiedElabOutput rs Γ u a
  general-verified-elaboration rs d cond formA levA =
    package-verified-elab rs (elaborate-general-check d cond) formA levA

  -- LEVEL G1 (head-transparent): also returns `HeadTransparent Γ u (veoTerm out)`!
  @0 general-ht-verified-elaboration : (rs : Singleton sig)
    (d : Γ ⊢ u ∶ a) → HTElabCond d →
    GenForm Γ a → GenLevel Γ (typeSort a) →
    Σ[ out ∈ VerifiedElabOutput rs Γ u a ] HeadTransparent Γ u (veoTerm out)
  general-ht-verified-elaboration rs d cond formA levA =
    let ht = elaborate-ht d cond
    in package-verified-elab rs (hteBase ht) formA levA , hteHead ht

  -- LEVEL G2 (P1): Constructive AnnotationPlan generation from declarative typing!
  @0 general-plan-elaboration : (rs : Singleton sig)
    (d : Γ ⊢ u ∶ a) → PlanCond d →
    GenForm Γ a → GenLevel Γ (typeSort a) →
    Σ[ p ∈ AnnotationPlan {α = α} ]
      (Σ[ out ∈ VerifiedElabOutput rs Γ u a ] (veoTerm out ≡ applyPlan p u))
  general-plan-elaboration rs d cond formA levA =
    let pe = construct-plan-check d cond
    in pecPlan pe , package-verified-elab rs (planElab-to-elabCheck pe) formA levA , refl

  -- LEVEL G3 (P3): Executable hint-directed runtime elaboration!
  @0 general-hint-elaboration : (rs : Singleton sig)
    (h : ElabHints {α = α}) →
    ValidHints Γ h u a →
    GenForm Γ a → GenLevel Γ (typeSort a) →
    Σ[ out ∈ VerifiedElabOutput rs Γ u a ] (veoTerm out ≡ elaborateWithHints h u)
  general-hint-elaboration rs h vh formA levA =
    package-verified-elab rs (elaborateWithHints-sound h vh) formA levA , refl

-- LEVEL G4: Constructive source-directed whole-signature elaboration into `verify`!
@0 general-signature-elaborate-checkRaw : ∀ {rs : RawSignature} →
  (ses : SourceElaboratedSignature rs) →
  AnnotatedRawSignature rs (sesTarget ses) ×
  EventuallyEither (SC.Scoped.checkRawSignature (sesTarget ses))
general-signature-elaborate-checkRaw = constructive-signature-checkRaw

@0 general-signature-elaborate-verify : ∀ {rs : RawSignature} →
  (ses : SourceElaboratedSignature rs) →
  AnnotatedRawSignature rs (sesTarget ses) ×
  EventuallyDep (verify (sesTarget ses))
general-signature-elaborate-verify = constructive-signature-verify
