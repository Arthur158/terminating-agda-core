# C11 — Source-Directed Whole-Program Certification and Termination-Preserving Elaboration

## 1. Overview

Task C11 closes the remaining target-side assumptions in C10's whole-program certification pipeline and resolves the open termination-checker call-matrix question raised during C10 review.

Specifically, C11 delivers:

1. **Exact production termination call-extraction analysis under annotations (Parts VIII–IX, P0)**:
   - Proves that annotating a recursive call head `TApp (TAnn (TDef h) a) v` is **NOT a termination soundness flaw**: `Checkers.Termination.collectAppCallsF` dispatches via `isSpineHead (TAnn _ _) = True` into `collectSpineCallsF`, which peels `TAnn` and falls back to `collectTermCallsF ... OUn ... (TDef h)`, emitting a strictly more conservative call matrix (`MatWeaker`: all argument rows become `OUn`, guardedness becomes `OUn`, call edge `caller → h` is never concealed).
   - Proves **genuine incompleteness**: on a structurally decreasing call `TApp (TDef h) (TVar x)` with `OLt` in `SizeEnv`, annotating the call head loses `OLt` (`annotated-call-head-loses-strict-descent`), and on a guarded call (`gd = OLt`) it loses guardedness (`annotated-call-head-loses-guardedness`).
   - Proves that an annotation type referencing `TDef k` emits an additional call edge `caller → k` via `collectTypeCallsF` (`annotation-type-adds-call-edge`).
   - Defines independently checkable `SizeRowSafePlan` and `SpineSafePlan` predicates and proves exact preservation of `termSizeRow`, `definitionHead`, `unAppSpine`, `buildCallMat`, `addHeadCall`, `funArity`, and `CallsRespectOrder` when annotations appear on call arguments (not call heads or outer lambdas).
2. **Raw definition dependency analysis, preservation, and raw-to-scoped bridge (Parts II–IV, P1)**:
   - Inductive `RawAcyclicDefinitions` and executable `rawCheckAcyclic` / `rawCheckPlansOrder` with soundness and completeness proofs (`raw-acyclic-check-sound/complete`).
   - Proves `raw-acyclicity-preserved` and bridges raw acyclicity directly to scoped `DD.AcyclicDefinitions` on the elaborated target signature (`elaborated-signature-acyclic`), completely eliminating C10's target-side `sdcAcyc` assumption.
3. **Raw/scoped elaboration commuting diagram and verified source body certification (Part V, P1)**:
   - Proves `applyRawSigPlan-globals-eq` (`SC.buildGlobals (applyRawSigPlan ps rs) ≡ SC.buildGlobals rs`), `scope-elaboration-commutes` (`scopeCheckTerm (applyRawPlan p u) ≡ Right (applyTermPlan t q)`), and executable `scopeCheckPlan` + `scopeCheckPlan-sound`.
   - Proves whole-syntax scope-checking congruence (`ScopeCheckCong`), `applyRawSigPlan-same-defTypes` (`SameDefTypes` across source and elaborated signatures), and `applyRawSigPlan-defBody-eq` / `applyRawSigPlan-defAxiom-eq` tying `getDefinition sig₁ f'` directly to the scope-checked original raw body.
4. **Source-signature unfold-free bidirectional typing transport (Part VI, P2)**:
   - Defines `UFReduces`, `UFPath`, `UFBelow`, `UFSortPath`, `UFFragment`, `UFSynth`, and `UFCheck` parameterized **only** by the source signature `sig₀` (never mentioning target `sig₁`).
   - Proves `transport-uf-synth` and `transport-uf-check`: under `SameDefTypes sig₀ sig₁`, every unfold-free source-signature derivation transports unconditionally to `GenSynth`/`GenCheck` in `sig₁`.
5. **General source-program certification theorem (Part VII, P2)**:
   - Defines `SourceProgramConditions defs` with **zero target-side fields**.
   - Constructively derives `elaborateSourceProgram`, `source-program-certified` (`GenDependentSignature rs'`), `source-program-verify` (`EventuallyDep (verify rs')`), `source-program-checkRaw`, and `source-program-complete`.
6. **Executable runtime hint/plan inference (Part X, P3)**:
   - Implements non-`@0` `inferSynthType`, `inferTermPlan`, and `elaborateByInference`, automatically synthesizing missing Pi annotations on unannotated beta-redexes `(λ x → body) v` with zero user-supplied hints, with unconditional `inferTermPlan-annotated` and `inferTermPlan-strip` theorems.

---

## 2. Before-and-After Assumption Comparison (C10 vs C11)

| Obligation | C10 (`SourceDefinitionConditions`) | C11 (`SourceProgramConditions`) | Status |
|---|---|---|---|
| Target positivity & rank bounds | Derived automatically (`DefOnlyCert`) | Derived automatically (`DefOnlyCert`) | Eliminated (C10) |
| Target raw scope (`RawSignatureScoped rs'`) | Derived automatically (`applyRawSigPlan-scoped`) | Derived automatically (`applyRawSigPlan-scoped`) | Eliminated (C10) |
| Target `GenDependentSignature rs'` | Derived as conclusion | Derived as conclusion | Eliminated (C10) |
| Target definition ordering & acyclicity (`sdcOrd`, `sdcAcyc`) | **Supplied on target signature `sig₁`** | **Derived from raw source `RawAcyclicDefinitions rs ord` + `RawPlansRespectOrder ord 0 ps`** (`elaborated-signature-acyclic`) | **Eliminated in C11** |
| Target definition body identity (`applyDiscoveredPlan h u ≡ body'`) | **Supplied on target `sig₁` without proving `u` came from raw source** | **Derived from original raw body via `rawDefBody` + `scopeCheckTerm` + `CompatiblePlan` + `applyRawSigPlan-defBody-eq`** | **Eliminated in C11** |
| Target definition typing (`sdcDefs : SourceDefEntryCert {{sig₁}}`) | **Supplied in target signature `sig₁`** | **Derived from source-signature `UFCheck sig₀` via `applyRawSigPlan-same-defTypes` + `transport-uf-check`** | **Eliminated on unfold-free fragment in C11** |
| Target `SameDefTypes` across elaboration | Implicit / unproved | **Proved generally (`applyRawSigPlan-same-defTypes`)** | **Proved in C11** |
| Annotation plans (`spcPlans`) | Supplied by user | Supplied by user (runtime `inferTermPlan` available for scoped beta-redex fragment) | Remaining (partial runtime inference in Part X) |
| Raw source scope (`spcScoped`, `spcPlanOk`) | Supplied on raw source `rs` | Supplied on raw source `rs` (purely source-side) | Source-side premise |
| Unfolding-dependent conversion across modified `TDef` bodies | Handled in target `sig₁` | Outside `UFCheck` (requires signature-wide behavioral equivalence of unfolded bodies) | Remaining research frontier |
| Datatypes / records / recursive definitions in `SourceProgramConditions` | Definition-only acyclic | Definition-only acyclic (`TerminationSafeElaboration` covers call-matrix preservation for recursive calls separately) | Remaining research frontier |

---

## 3. Answers to C11 Research Questions

1. **What target-side dependencies remained in C10?**
   `sdcOrd`, `sdcAcyc` (referencing `scopedSigOf sc'`), and `sdcDefs` (requiring `SourceDefEntryCert` in the target signature `sig₁`, with no proof linking the body term `u` to the scope-checked raw source body).
2. **Can raw definition acyclicity be checked and proved preserved at the raw level?**
   Yes: `RawDefinitionDependencies.agda` defines `RawAcyclicDefinitions` and executable `rawCheckAcyclic` (sound and complete), and `RawAnnotationDependencyPreservation.agda` proves `raw-acyclicity-preserved` whenever each plan respects `ord` (`RawPlansRespectOrder`).
3. **Does raw acyclicity soundly imply scoped `DD.AcyclicDefinitions` on the elaborated signature?**
   Yes: `RawScopedDependencyBridge.agda` proves `scopeCheckTerm-preserves-order` and `elaborated-signature-acyclic`, completely eliminating `sdcAcyc`.
4. **Does raw elaboration commute with scope-checking?**
   Yes: `ScopedRawPlanCorrespondence.agda` proves `scope-elaboration-commutes` for every `CompatiblePlan`, plus executable `scopeCheckPlan` and `scopeCheckPlan-sound`.
5. **Does raw body elaboration preserve `Globals` and all definition types?**
   Yes: `applyRawSigPlan-globals-eq` proves `SC.buildGlobals (applyRawSigPlan ps rs) ≡ SC.buildGlobals rs`, and `SourceBodyCertification.agda` proves `applyRawSigPlan-same-defTypes` (`SameDefTypes`) and `applyRawSigPlan-defBody-eq`.
6. **Which source-signature typing derivations transport unconditionally to the elaborated signature?**
   Every derivation in the global-unfold-free fragment (`UFReduces`, `UFPath`, `UFBelow`, `UFSortPath`, `UFFragment`, `UFSynth`, `UFCheck`), proved by `transport-uf-synth` and `transport-uf-check` under `SameDefTypes`.
7. **Can `GenDependentSignature` and `EventuallyDep (verify rs')` be constructed from purely source-side conditions?**
   Yes: `SourceProgramCertification.agda` constructs both via `source-program-certified`, `source-program-verify`, and `source-program-complete` from `SourceProgramConditions defs`.
8. **Does annotating a recursive call head (`TApp (TAnn (TDef h) a) v`) cause a termination soundness flaw?**
   **No.** `AnnotatedCallExtraction.agda` proves `annotated-unary-matrix-conservative` (`MatWeaker`): `Checkers.Termination` still emits the call edge `caller → h`, replacing argument rows and guardedness with `OUn` (strictly more conservative; never conceals a call or fabricates `OLt`/`OLe`).
9. **Does annotating a recursive call head cause genuine termination-checker incompleteness?**
   **Yes.** `annotated-call-head-loses-strict-descent` and `annotated-call-head-loses-guardedness` mechanically prove that the call matrices are strictly unequal (`OLt` drops to `OUn`), and `annotation-type-adds-call-edge` proves that an annotation type mentioning `TDef k` adds a call edge to `k`.
10. **What class of annotations preserves exact call matrices and call edges?**
    `TerminationSafeElaboration.agda` proves that any `SpineSafePlan` (no `tpWrap` on `TDef h` call heads, `SizeRowSafePlan` on arguments, leveraging `termSizeRow ... (TAnn u _) ≡ termSizeRow ... u`) preserves exact `termSizeRow`, `definitionHead`, `unAppSpine`, `buildCallMat`, and `addHeadCall` (`safe-plan-preserves-call-matrix`, `safe-plan-preserves-call-edge`).
11. **Can missing annotations be inferred at runtime without user hints?**
    Yes on the bidirectional fragment implemented in `ExecutableHintInference.agda` (`inferSynthType`, `inferTermPlan`, `elaborateByInference`), which automatically infers missing Pi annotations on unannotated beta-redexes `(λ x → body) v` (`infer-beta-redex-automatic`) while cleanly returning `Nothing` on undetermined let-bound lambdas (`infer-let-lam-returns-nothing`).

---

## 4. Module Inventory

All 14 new C11 modules under `src/Agda/Core/Metatheory/` (purely additive; zero existing files modified):

| Module | Part | Key Exports |
|---|---|---|
| `AnnotatedCallExtraction.agda` | VIII (P0) | `unannotated-var-call-exact`, `annotated-var-call-exact`, `MatWeaker`, `annotated-unary-matrix-conservative`, `annotated-call-head-loses-strict-descent`, `annotated-call-head-loses-guardedness`, `annotation-type-adds-call-edge` |
| `TerminationSafeElaboration.agda` | IX (P0) | `SizeRowSafePlan`, `SpineSafePlan`, `safe-plan-preserves-size-row`, `safe-plan-preserves-definition-head`, `safe-plan-preserves-spine`, `safe-plan-preserves-call-matrix`, `safe-plan-preserves-call-edge`, `safe-plan-preserves-arity`, `safe-plan-preserves-acyclic-order` |
| `RawDefinitionDependencies.agda` | II (P1) | `RawCallsRespectOrder`, `RawAcyclicDefinitions`, `rawDefinitionDependencies`, `rawCheckOrder`, `rawCheckAcyclic`, `raw-acyclic-check-sound`, `raw-acyclic-check-complete` |
| `RawAnnotationDependencyPreservation.agda` | III (P1) | `RawPlanRespectsOrder`, `RawPlansRespectOrder`, `rawCheckPlansOrder`, `raw-plans-check-sound`, `raw-calls-preserved`, `raw-acyclicity-preserved`, `unsafe-annotation-breaks-raw-order` |
| `RawScopedDependencyBridge.agda` | IV (P1) | `scopeCheckNatIn-index`, `scopeCheckTerm-preserves-order`, `scopeCheckSignature-defEntry`, `raw-acyclic-to-scoped`, `elaborated-signature-acyclic` |
| `ScopedRawPlanCorrespondence.agda` | V 1/2 (P1) | `applyRawSigPlan-globals-eq`, `CompatiblePlan`, `scope-elaboration-commutes`, `scopeCheckPlan`, `scopeCheckPlan-sound` |
| `SourceBodyCertification.agda` | V 2/2 (P1) | `ScopeCheckCong`, `applyRawSigPlan-same-defTypes`, `applyRawSigPlan-defBody-eq`, `applyRawSigPlan-defAxiom-eq` |
| `SourceDefinitionTypingTransport.agda` | VI (P2) | `SameDefTypes`, `SyntacticWhnf`, `UFReduces`, `UFBelow`, `UFSortPath`, `UFFragment`, `UFSynth`, `UFCheck`, `transport-uf-synth`, `transport-uf-check` |
| `SourceProgramCertification.agda` | VII (P2) | `SourceBodySpec`, `SourceDefSpec`, `SourceProgramConditions`, `elaborateSourceProgram`, `source-program-certified`, `source-program-verify`, `source-program-checkRaw`, `source-program-complete` |
| `ExecutableHintInference.agda` | X (P3) | `inferSynthType`, `inferTermPlan`, `elaborateByInference`, `inferTermPlan-annotated`, `inferTermPlan-strip`, `infer-beta-redex-automatic`, `infer-let-lam-returns-nothing` |
| `VerifiedSourceProgram.agda` | XII | Public re-export umbrella for Parts II–X |
| `SourceProgramCertificationAudit.agda` | XI | End-to-end audits on `rsBeta`, `rsLetBeta`, 3-definition interacting `rsThree`, runtime `inferTermPlan`, and `scopeCheckPlan` |
| `SourceProgramCertificationBoundaryAudit.agda` | XI | 8 negative/boundary proofs (self-loop, mutual cycle, forward ref, unsafe annotation, ill-scoped plan, incompatible plan, let-lam `Nothing`, outer `TAnn` arity drop) |
| `AnnotatedCallExtractionAudit.agda` | XI | Executable call-extraction, `MatWeaker`, descent/guardedness loss, annotation edge, and safe-argument exact matrix/edge preservation |
