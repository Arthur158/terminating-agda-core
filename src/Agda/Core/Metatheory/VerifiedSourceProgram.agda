{-# OPTIONS --erasure #-}
-- | Part XII (Umbrella): Public API for C11 Source-Directed Whole-Program
-- Certification and Termination-Preserving Elaboration.
--
-- Re-exports:
--   * Parts II–IV : Raw definition dependency analysis, executable acyclicity
--     checking, preservation under raw annotation plans, and the raw-to-scoped
--     acyclicity bridge (`rawCheckAcyclic`, `elaborated-signature-acyclic`).
--   * Part V      : Raw/scoped elaboration commuting diagram (`scope-elaboration-commutes`),
--     executable `scopeCheckPlan`, `SameDefTypes` preservation, and verified
--     source body certification (`applyRawSigPlan-defBody-eq`).
--   * Part VI     : Source-signature unfold-free bidirectional typing transport
--     across signatures (`UFCheck`, `transport-uf-check`, `transport-uf-synth`).
--   * Part VII    : General source-directed whole-program certification
--     (`SourceProgramConditions`, `elaborateSourceProgram`, `source-program-certified`,
--      `source-program-verify`, `source-program-checkRaw`, `source-program-complete`).
--   * Parts VIII–IX: Production termination call-extraction analysis under
--     annotations (`annotated-unary-matrix-conservative`, `annotated-call-head-loses-strict-descent`,
--      `annotated-call-head-loses-guardedness`, `annotation-type-adds-call-edge`)
--     and termination-safe elaboration (`SizeRowSafePlan`, `SpineSafePlan`,
--      `safe-plan-preserves-call-matrix`, `safe-plan-preserves-call-edge`).
--   * Part X      : Executable runtime bidirectional hint & plan inference
--     (`inferSynthType`, `inferTermPlan`, `elaborateByInference`,
--      `inferTermPlan-annotated`, `inferTermPlan-strip`).
module Agda.Core.Metatheory.VerifiedSourceProgram where

open import Agda.Core.Metatheory.RawDefinitionDependencies public
open import Agda.Core.Metatheory.RawAnnotationDependencyPreservation public
open import Agda.Core.Metatheory.RawScopedDependencyBridge public
open import Agda.Core.Metatheory.ScopedRawPlanCorrespondence public
open import Agda.Core.Metatheory.SourceBodyCertification public
open import Agda.Core.Metatheory.SourceDefinitionTypingTransport public
open import Agda.Core.Metatheory.SourceProgramCertification public
open import Agda.Core.Metatheory.AnnotatedCallExtraction public
open import Agda.Core.Metatheory.TerminationSafeElaboration public
open import Agda.Core.Metatheory.ExecutableHintInference public
