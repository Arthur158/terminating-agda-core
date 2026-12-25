# Certified Executable Elaboration and Source-Directed Signature Completeness (C10)

This document summarizes the **C10** mechanized development in `src/Agda/Core/Metatheory/`, connecting C09's conditional dependent elaboration layer to an executable, binder-aware, mathematically certified elaboration pipeline and closing the C09 audit certificate gap.

All new modules are purely additive, contain **zero postulates, zero holes, zero unsolved metavariables, and zero unsafe pragmas**, and leave the kernel, production checkers, unifier, foundational metatheory, and existing C01–C09 modules untouched.

---

## 1. Before-and-After Comparison (C09 vs C10)

| Property | C09 | C10 | Remaining assumptions |
|---|---|---|---|
| **Binder-aware discovery** | `discoverPlan` skipped `hLam` and `hLet` bodies (2 mechanized counterexamples in `BinderHintBoundary`) | `TermPlan u` (`BinderAwareAnnotationPlan`) + `discoverPlanComplete` (`ExecutablePlanCoherence`) handle all constructors including `TLam`, `TLet`, and nested binders | None (unconditional over all `ElabHints` and all `Term α`) |
| **Plan/direct elaborator agreement** | False under binders (`lambda-plan-skips-body`, `let-plan-skips-body`) | Proved unconditionally: `discovery-coherence : applyDiscoveredPlan h u ≡ elaborateWithHints h u` | None (unconditional) |
| **Independent hint admissibility** | Circular `ValidHints Γ h u a = GenCheck Γ (elaborateWithHints h u) a` | Inductive source-directed `AdmissibleHints` / `AdmissibleHTHints` / `AdmissibleSynthHints` + `admissible-hints-sound` & `discovered-plan-sound` | Local formation (`GenForm`/`GenLevel`), local conversion (`Fragment`), `StableCodomain`, `CtxInsensitiveCheck` |
| **Hint construction** | Not connected from declarative typing to `ElabHints` | Proof-level `construct-admissible-hints` & `declarative-discovery-complete` from `Γ ⊢ u ∶ a` + `DiscoveryCond d` | Erased typing derivation (`@0`) for proof-level synthesis; `ElabHints` must be retained/supplied at runtime |
| **Source-directed definition certification** | `mkDefOnlySourceElabSig` required target-side `PosRankEvidence`, `StructurallyBoundedDef`, `SourceDefElab` (allowing `sdbDirect`), `GeneralTermEvidence` | `DefOnlyCert` automatically constructs `PosRankEvidence`, `defRank ≡ 0`, `StructurallyBoundedDef`, and empty data/rec tables for arbitrary `MkRawSignature defs [] []`; `SourceDefinitionConditions` forbids `sdbDirect` | Source scope + plan scope, acyclic order on target, independent `SourceDefEntryCert` (`sbcAxiom`/`sbcAdmissible`/`sbcGeneral`/`sbcPlan`) |
| **Whole-signature completeness** | `GeneralElaborationAudit` proved scope/annotation/concrete `verify`, but never instantiated `SourceElaboratedSignature` or `GenDependentSignature` | `ConstructiveSignatureWitnesses` instantiates `SourceElaboratedSignature`, `GenDependentSignature`, and `general-signature-elaborate-verify` for both `rsBeta` (`rsBetaAnn` & `rsBetaPiAnn`) and `rsLetBeta` (`rsLetBetaAnn`); `source-definitions-complete` generalizes to arbitrary-sized definition-only signatures | Arbitrary recursive datatype signatures still need general positivity/termination transport under body annotations |
| **Termination preservation** | `TopLamPreserving` proved `funArity` preservation; outer `TAnn` on `TLam` broke `funArity` | Proved `callsRespectOrder-preserved-by-annotation` & `TerminationTransparentPlan` (preserves both `funArity` and `CallsRespectOrder`); proved minimal counterexample `tann-on-call-head-breaks-unApps` | Call-head `TAnn` on `TDef g` breaks `unAppsAcc` spine head extraction even when `funArity` is preserved |
| **Public verification** | Concrete `verify` outcomes on `rsBetaAnn` / `rsLetBetaAnn` | Derived through `general-signature-elaborate-verify` and `certified-source-definitions-verify` (including multi-definition signatures) | Fuel existence (`EventuallyDep (verify rs')`) from C01–C07 completeness |

---

## 2. Explicit Answers to the Seven Research Questions

1. **Can executable discovery and direct elaboration now be proved equivalent?**
   - **Yes — unconditionally.** `ExecutablePlanCoherence.discovery-coherence` proves `∀ (h : ElabHints) (u : Term α) → applyDiscoveredPlan h u ≡ elaborateWithHints h u` across all 20 `Term` constructors, including `TLam`, `TLet`, nested binders, bound variables, mismatched hints, and existing `TAnn`, with zero postulates, zero function extensionality, and zero erased runtime access. C09's original `BinderHintBoundary` counterexamples remain preserved as regression tests for the old `discoverPlan`.

2. **Can successful elaboration be established without assuming the target `GenCheck` judgment?**
   - **Yes.** `SourceHintAdmissibility` defines mutual inductive judgments `AdmissibleHTHints`, `AdmissibleSynthHints`, and `AdmissibleHints` purely from source syntax, local type hints, formation/level/comparison premises, `StableCodomain`, and `CtxInsensitiveCheck` — with no constructor demanding `GenCheck` of the elaborated term. `admissible-hints-sound` and `discovered-plan-sound` then *derive* `GenCheck Γ (applyDiscoveredPlan h u) a` and `EventuallyOk rs (λ _ → checkType ...)`.

3. **Can the C09 example signatures actually instantiate the constructive certificate theorem?**
   - **Yes.** `ConstructiveSignatureWitnesses` constructs actual `SourceElaboratedSignature rsBeta` and `SourceElaboratedSignature rsLetBeta` witnesses, applies `constructive-build-genDependent` to obtain actual `GenDependentSignature rsBetaAnn` and `GenDependentSignature rsLetBetaAnn` certificates, and invokes `general-signature-elaborate-verify` to derive `EventuallyDep (verify rsBetaAnn)` and `EventuallyDep (verify rsLetBetaAnn)`.
   - **Sort distinction discovered during Part I**: C09's `rsBetaAnn` and `rsLetBetaAnn` annotate the lambda with `rawLevelIdType` (`RSTyp RLZero`), whereas declarative `TyLam` has sort `piSort (STyp TLZero) (STyp TLZero) = STyp (TLMax TLZero TLZero)`. Accordingly, `ConstructiveSignatureWitnesses` certifies the exact `rsBetaAnn`/`rsLetBetaAnn` targets via `sdbHints` (executable `elaborateWithHints` on the source body) AND certifies the `piSort`-typed target `rsBetaPiAnn` via both `sdbGeneral` (26-rule `GeneralDerivationElaboration`) and `sdbPlan` (Level P1 `AnnotationPlanConstruction`) — with zero uses of `sdbDirect` or concrete-fuel `verify` shortcuts.

4. **Which target-side assumptions have been eliminated?**
   - Target `PosRankEvidence rs' sig'` (constructed automatically by `DefOnlyCert.defOnly-posRankEvidence` via `preGeneral` for every `MkRawSignature defs [] []`).
   - Target `StructurallyBoundedDef pr f` (constructed automatically by `DefOnlyCert.defOnly-defRanks` using `defOnly-defRank-zero`).
   - Target `StructuralIndexedDatatype`, `StructuralIndexedCon`, `StructuralRecord` (discharged automatically for definition-only signatures).
   - Target `RawSignatureScoped rs'` (constructed from source scope + plan scope via `applyRawSigPlan-scoped`).
   - Target `GenDependentSignature rs'` and `SourceElaboratedSignature rs` (constructed as conclusions of `source-definitions-complete`).
   - Circular `ValidHints` (`GenCheck` of target) and `sdbDirect` (replaced by `AdmissibleHints` / `sbcAdmissible` / `sbcGeneral` / `sbcPlan`).

5. **Which conditions does this proof still use?**
   - **Local formation (`GenForm`/`GenLevel`) and local conversion (`Fragment`)**: needed at every annotation and conversion boundary because the production checker checks inserted annotation types and compares types via algorithmic conversion.
   - **Structural dependent codomain stability (`StableCodomain`)**: needed when substituting an annotated argument into a dependent codomain (general conversion congruence under substitution belongs to the parallel foundational metatheory track).
   - **Context insensitivity (`CtxInsensitiveCheck`)** for let-bodies checked in the original source context without unfolding `lookupLet`.
   - **Target-side conditions.** The caller supplies raw plans. Both the acyclic order and the per-definition formation and body certificates refer to the computed target signature. The body witnesses relate a scoped term to each target body. The interface does not require that term to be the scoped original raw body. Deriving these witnesses directly from the raw source is still open.
   - **Termination.** The order theorem transports a term property when inserted types respect the order. The new `direct-head-dispatch` and `annotated-head-dispatch` audits prove that `collectAppCallsF` selects different branches. For an annotated definition head, `collectSpineCallsF` visits the underlying term and annotation type. This leaves equality of final call matrices open. The outer-lambda counterexample separately establishes a change in arity.

6. **Which components remain proof-level (`@0`) rather than executable?**
   - **Executable (non-`@0`)**: `ElabHints`, `TermPlan`, `applyTermPlan`, `termPlanInsertCount`, `embedAnnotationPlan`, `discoverPlanComplete`, `applyDiscoveredPlan`, `elaborateWithHints`, `requiresHeadAnnotation`, `RawAnnotationPlan`, `applyRawPlan`, `applyRawSigPlan`.
   - **Proof-level (`@0`)**: `construct-admissible-hints` and `declarative-discovery-complete` (inspect erased `@0 Γ ⊢ u ∶ a` derivations), `AdmissibleHints` soundness proofs, `DefOnlyCert`, `source-definitions-complete`, and all `EventuallyOk`/`EventuallyDep` completeness proofs.

7. **What prevents general declarative checker completeness?**
   - Unrestricted declarative typing (`Γ ⊢ u ∶ a`) includes unannotated check-only eliminations (`(λ x → ...) v`, `let f = λ x → ... in ...`), arbitrary conversion chains without intermediate annotations, general dependent codomain conversion congruence under `TAnn` substitution, and general semantic normalization (termination of arbitrary WHNF conversion queries). Closing the remaining gap requires both the parallel foundational conversion/subject-reduction/normalization workstream and runtime type-hint synthesis (e.g., an executable bidirectional elaborator with retained type annotations).
