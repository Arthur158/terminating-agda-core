# C02 — Structural Whole-Program Completeness and Elimination of Checker Assumptions

This document describes the C02 mechanized metatheory on branch `feat/structural-signature-completeness`, built on top of C01 (`docs/signature-checker-completeness.md`).

C01 combined evidence about the individual stages of the checker into an eventual acceptance theorem. C02 supplies structural proofs for scoping and definition ranks, and discharges positivity and termination obligations on restricted fragments. It also connects `SupportedRawSignature` directly to eventual success of the executable `verify` function.

The whole-program theorem requires C01 declaration coverage, syntactically supported positivity with a sufficient rank bound, and definitions that generate no call edges. The acyclic graph theorem treats a graph supplied separately. Connecting general nonempty graphs to the production termination checker remains open.

- `structural-signature-complete : StructuralSignature rs → EventuallyEither (checkRawSignature rs)`
- `structural-verify-complete : StructuralSignature rs → EventuallyDep (verify rs)`
- `structural-defOnly-verify-complete : StructuralDefOnlySignature ds → EventuallyDep (verify (MkRawSignature ds [] []))`
- `signatureBudget-sufficient` and `signatureBudget-verify-sufficient` (explicit reusable fuel bounds)

All 13 new modules check with `scripts/agda-limited` with zero postulates, zero holes, zero unsafe pragmas, and zero disabled termination or positivity checks.

---

## 1. Assumption-Elimination Table (C01 vs. C02)

| # | C01 Assumption / Obligation | C01 Requirement (Operational) | C02 Replacement (Structural / Declarative) | Eliminating Module & Key Theorem |
|---|---|---|---|---|
| 1 | `srsScoped` | `scopeCheckSignature rs ≡ Right sig` | Independent inductive `RawSignatureScoped rs` (all 20 `RawTerm` forms) + pure recognizer `recognizeRawSignatureScoped` | `RawScopeCompleteness.agda`: `scopeCheckSignature-complete` |
| 2 | `srsPosRanksOk` | `EventuallyValue (computePosRanks sig) pr` | `StructuralPositivity rs sig` (syntactic SP telescopes + valid rank bound within `allZerosList` sum budget), or completely unconditional for definition-only signatures | `PositivityRelaxation.agda`, `PositivityGraph.agda`, `PositivityRankCompleteness.agda`: `computePosRanks-structural-val`, `computePosRanks-nonStrict-val`, `computePosRanks-defOnly-val` |
| 3 | `srsDefRanks` | `∀ f → EvTCM rs (checkWfDefRank pr f)` | Independent inductive `RankBoundedTerm pr r t` (all 20 `Term` forms) + `StructurallyBoundedDef pr f` + fuel independence | `DefinitionRankCompleteness.agda`: `checkWfDefRank-structural-complete`, `structurallyBounded-to-coveredDefRank`, `checkWfDefRank-fuel-independent` |
| 4 | `srsTerm` | `EvTCM rs (checkWfTermination)` | `EdgeFreeDef rs sig f` (`NoFunCallsTerm` for bodies / axioms) + general acyclic call-graph termination (`AcyclicGraph`) | `AcyclicTerminationCompleteness.agda`: `checkWfTermination-edgeFree-complete`, `acyclic-isTerminatingGraph`, `checkTerminatingGraph-acyclic` |
| 5 | `CoveredDefRank` | `EvTCM rs (checkWfDefRank pr f)` (forwarded execution) | `StructurallyBoundedDef pr f` (pure syntactic rank bound on body) + pure decidable `recognizeRankBounded` | `DefinitionRankCompleteness.agda`: `rankBoundedTerm-sound`, `rankBoundedTerm-complete`, `recognizeRankBounded` |
| 6 | `CoveredSPType` (`cspGeneral`) | `EvTCM rs (checkSPType pr r Γ A)` for general types | `NoOccStruct pr r Γ t` (17 fast-path forms) + structural `evSPCheck-noOcc`, `evSPCheck-data`, `evSPCheck-rec`, `evSPCheck-pi` | `StructuralPositivity.agda`: `checkNoOccFast-sound`, `checkSPType-noOcc-complete`, `evSPCheck-noOcc` |
| 7 | `CoveredDataConstructor` (return indices) | Raw `ConC.Spine` / index checking obligation | `CoveredConIndices rs Γ args tel` with reusable `nonIndexed-conIndices-covered` & `coveredConIndices-to-spine` bridge | `ConstructorIndexCompleteness.agda`: `coveredConIndices-to-spine`, `nonIndexed-conIndices-covered` |
| 8 | Public `verify` / `recheck` / `checkPipeline` | Separate operational `EventuallyDep (verify rs)` assumptions | Derived unconditionally from `SupportedRawSignature rs` (hence from `StructuralSignature rs` / `StructuralDefOnlySignature ds`) | `PublicVerifierCompleteness.agda`: `verify-complete`, `recheck-complete-supported`, `checkSteps-complete-supported`, `checkPipeline-complete-supported` |
| 9 | Fuel budget extraction | Existential fuel witness only (`EventuallyEither`) | Proof-level `@0 signatureBudget` / `signatureBudgetNat` with sufficiency theorems for both `checkRawSignature` and `verify` | `StructuralSignature.agda`: `signatureBudget-sufficient`, `signatureBudget-verify-sufficient` |

---

## 2. Module Inventory & Exact Theorem Signatures

### A. Isolated Behavior-Preserving Production Refactorings

Three minimal, behavior-preserving helper extractions were made to bypass Agda's `Haskell.Prim.case_of_` erased-equality trap without altering any production semantics:

- `src/Agda/Core/Checkers/ScopeCheck.agda`: promoted `scopeCheckNatInGo`, `scopeCheckNatInRGo`, and `scopeCheckDefBody`.
- `src/Agda/Core/Checkers/Positivity.agda`: promoted `checkSPTypeCheckFast`, `checkWfDefRankBody`, `relaxPosRanksStep`, and `collectDefPosEdgesBody`.
- `src/Agda/Core/Reflection/Checked.agda`: promoted `verifyFrom`.

### B. New C02 Metatheory Modules (`src/Agda/Core/Metatheory/`)

| Module | Lines | Core Predicates & Theorems |
|---|---:|---|
| `RawScopeCompleteness.agda` | 1,116 | `RawTermScoped`, `RawTypeScoped`, `RawTelScoped`, `RawSignatureScoped`, `scopeCheckTerm-complete`, `scopeCheckType-complete`, `scopeCheckSignature-complete`, `recognizeRawSignatureScoped`, `scopeCheckNatIn-rejects-oob` |
| `DefinitionRankCompleteness.agda` | 401 | `RankBoundedTerm`, `RankBoundedType`, `RankBoundedTermS`, `RankBoundedBranch`, `StructurallyBoundedDef`, `rankBoundedTerm-sound`, `rankBoundedTerm-complete`, `recognizeRankBounded`, `checkWfDefRank-structural-complete`, `structurallyBounded-to-coveredDefRank`, `checkWfDefRank-fuel-independent`, `checkWfDefRank-rejects-unbounded` |
| `PositivityRelaxation.agda` | 826 | `ValidEdge`, `ValidRanks`, `RanksLe`, `BoundedEdge`, `PosPath`, `relaxOnce-mono`, `relaxOnce-false-id`, `relaxOnce-false-valid`, `relaxPosRanks-sound`, `relaxOnce-true-sum-lt`, `relaxOnce-preserves-bound`, `relaxPosRanks-converges-sum`, `relaxPosRanks-minimal`, `strict-cycle-no-valid-ranks`, `relaxPosRanks-rejects-strict-cycle` |
| `PositivityGraph.agda` | 759 | `EvTCMValIndep`, `AtomicNoOccTerm`, `SynSPTerm`, `SynSPTel`, `AllBounded`, `AllNonStrict`, `posIdxToNat-lt-scopeZeros`, `collectAllDefPosEdges-val`, `collectAllDataSynPosEdges-val`, `collectAllRecSynPosEdges-val`, `collectSPEdges-syn`, `collectAllDataPosEdges-syn`, `collectAllRecPosEdges-syn` |
| `PositivityRankCompleteness.agda` | 233 | `StructuralPositivity`, `extractedEdges`, `computePosRanks-structural-val`, `structuralPositivity-nonStrict`, `computePosRanks-nonStrict-val`, `computePosRanks-defOnly-val` |
| `StructuralPositivity.agda` | 437 | `NoOccStruct`, `checkNoOccFast-sound`, `checkSPType-noOcc-complete`, `evSPCheck-noOcc`, `evSPCheck-data`, `evSPCheck-rec`, `evSPCheck-pi`, `checkSPTypeWhnf-rejects-data-rank`, `checkSPTypeWhnf-rejects-rec-rank` |
| `ConstructorIndexCompleteness.agda` | 76 | `CoveredConIndices`, `coveredConIndices-to-spine`, `nonIndexed-conIndices-covered` |
| `AcyclicTerminationCompleteness.agda` | 712 | `AcyclicEdge`, `AcyclicGraph`, `compEdge-preserves-acyclic`, `closeWithOne-preserves-acyclic`, `closeStepGo-preserves-acyclic`, `closeGraphF-preserves-acyclic`, `acyclic-edge-not-idempotent`, `acyclic-isTerminatingGraph`, `checkTerminatingGraph-acyclic`, `NoFunCallsTerm`, `EdgeFreeDef`, `edgeFreeDef-axiom`, `edgeFreeDef-fun`, `checkWfTermination-edgeFree-complete` |
| `PublicVerifierCompleteness.agda` | 97 | `verify-complete`, `verify-complete-nat`, `recheck-complete-supported`, `SupportedPipeline`, `checkSteps-complete-supported`, `checkPipeline-complete-supported`, `checkPipeline-complete-supported-nat` |
| `StructuralSignature.agda` | 236 | `StructuralSignature`, `StructuralDefOnlySignature`, `structural-to-supported`, `structuralDefOnly-to-supported`, `structural-signature-complete`, `structural-signature-complete-nat`, `structural-verify-complete`, `structural-verify-complete-nat`, `structural-recheck-complete`, `structural-defOnly-complete`, `structural-defOnly-verify-complete`, `signatureBudget`, `signatureBudgetNat`, `signatureBudget-sufficient`, `signatureBudget-verify-sufficient` |
| `StructuralSignatureCoverage.agda` | 185 | Pure decidable recognizers: `recognizeRawSignatureScoped`, `recognizeRankBounded`, `recognizeNoFunCallsTerm`, `recognizeAtomicNoOccTerm`, `recognizeSynSPTerm`, `recognizeSynSPTel`, `recognizeNoOccStruct` |
| `RawScopeCompletenessAudit.agda` | 370 | 20 positive + 15 negative mechanized scope-checking examples |
| `StructuralSignatureAudit.agda` | 710 | 25 positive (4 nonempty `StructuralDefOnlySignature` witnesses, 5 full `StructuralSignature` witnesses, relaxation, ranks, SP, termination, verifier, pipelines, budgets, recognizers) + 12 negative regression examples |

**Total**: 6,158 lines across 13 new modules.

### C. Key Unified Theorem Signatures

```agda
-- Raw scope checking (RawScopeCompleteness.agda)
scopeCheckSignature-complete :
  (rs : RawSignature) →
  RawSignatureScoped rs →
  Σ[ sig ∈ Signature {{SC.buildGlobals rs}} ]
    (SC.Scoped.scopeCheckSignature rs ≡ Right sig)

-- Definition rank checking (DefinitionRankCompleteness.agda)
checkWfDefRank-structural-complete :
  (pr : PosRanks) (f : NameDef) →
  StructurallyBoundedDef pr f →
  ∀ fl → Σ[ w ∈ WfDefRank pr f ]
    (runTCM (checkWfDefRank pr f) (MkTCEnv rs fl) ≡ Right w)

-- Positivity rank fixpoint convergence & strict-cycle rejection (PositivityRelaxation.agda)
relaxPosRanks-converges-sum :
  ∀ fuel edges pr bound →
  AllBounded pr edges → ValidRanks edges bound → SameLengths pr bound →
  RanksLe pr bound → (sumRanks bound <= (sumRanks pr + listLen fuel)) ≡ True →
  Σ[ pr' ∈ PosRanks ]
    (relaxPosRanks fuel edges pr ≡ Right pr' × (ValidRanks edges pr' × RanksLe pr' bound))

relaxPosRanks-rejects-strict-cycle :
  ∀ {edges n} → PosPath edges n n True →
  ∀ fuel pr → Σ[ err ∈ String ] (relaxPosRanks fuel edges pr ≡ Left err)

-- Positivity graph extraction & computePosRanks (PositivityRankCompleteness.agda)
computePosRanks-structural-val :
  (sp : StructuralPositivity) →
  Σ[ pr ∈ PosRanks ]
    (EventuallyValue (computePosRanks sig) pr
     × (ValidRanks (extractedEdges (spDataCons sp) (spRecs sp)) pr
        × RanksLe pr (spBound sp)))

computePosRanks-defOnly-val :
  (∀ (d : NameData) → ⊥) → (∀ (rn : NameRec) → ⊥) →
  Σ[ pr ∈ PosRanks ] (EventuallyValue (computePosRanks sig) pr)

-- Acyclic & edge-free termination (AcyclicTerminationCompleteness.agda)
acyclic-isTerminatingGraph :
  (rank : Nat → Nat) (g : CallGraph) → AcyclicGraph rank g →
  isTerminatingGraph g ≡ True

checkWfTermination-edgeFree-complete :
  (∀ (f : NameDef) → EdgeFreeDef f) →
  EvTCM rs checkWfTermination

-- Public verifier & pipeline completeness (PublicVerifierCompleteness.agda)
verify-complete :
  (rs : RawSignature) → SupportedRawSignature rs → EventuallyDep (verify rs)

checkPipeline-complete-supported :
  (s : RawSignature) (ps : List VerifiedPass) →
  SupportedRawSignature s → SupportedPipeline s ps →
  EventuallyDep (λ fl → checkPipeline s fl ps)

-- Structural whole-program completeness & explicit budgets (StructuralSignature.agda)
structural-to-supported :
  {rs : RawSignature} → StructuralSignature rs → SupportedRawSignature rs

structural-signature-complete :
  {rs : RawSignature} → StructuralSignature rs →
  EventuallyEither (SC.Scoped.checkRawSignature rs)

structural-verify-complete :
  {rs : RawSignature} → StructuralSignature rs →
  EventuallyDep (verify rs)

signatureBudget-sufficient :
  {rs : RawSignature} (ss : StructuralSignature rs) →
  ∀ fl → signatureBudget ss ≤Fuel fl →
  SucceedsAt (SC.Scoped.checkRawSignature rs) fl

signatureBudget-verify-sufficient :
  {rs : RawSignature} (ss : StructuralSignature rs) →
  ∀ fl → signatureBudget ss ≤Fuel fl →
  Σ[ a ∈ Accepted rs fl ] (verify rs fl ≡ Right a)
```

---

## 3. Supported Fragments vs. Remaining Obligations

### What is Completely Discharged Structurally (Zero Checker-Execution Premises)

1. **Raw scope checking**: Complete for ALL 20 `RawTerm` constructors, raw types, telescopes, branches, datatypes, constructors, records, and definitions (`RawSignatureScoped`). Out-of-bounds references are permanently rejected.
2. **Definition positivity ranks**: Complete for ALL 20 `Term` constructors via `RankBoundedTerm` (sound, complete, decidable, and fuel-independent). Unbounded definitions are permanently rejected at every fuel.
3. **Positivity rank relaxation**: Soundness, monotonicity, minimality, finite convergence under explicit sum bound (`sumRanks bound <= sumRanks pr + listLen fuel`), and permanent rejection of strict cycles of arbitrary length.
4. **Positivity graph extraction & `computePosRanks`**:
   - Completely unconditional for arbitrary definition-only signatures (`computePosRanks-defOnly-val`).
   - Completely structural for arbitrary signatures whose constructor/record field telescopes lie in the syntactic strict-positivity fragment (`SynSPTel`) and whose extracted graph admits a valid rank bound within the `allZerosList` sum budget (`computePosRanks-structural-val`, `computePosRanks-nonStrict-val`).
5. **Strict positivity checks**: All 17 `NoOccStruct` fast-path forms (`checkNoOccFast-sound` / `checkSPType-noOcc-complete`), plus datatype/record/Pi structural cases and permanent rejection of rank-violating occurrences.
6. **Termination checking**:
   - Arbitrary finite acyclic call graphs (`acyclic-isTerminatingGraph`, `checkTerminatingGraph-acyclic`).
   - Complete `checkWfTermination` for edge-free signatures (`EdgeFreeDef` / `NoFunCallsTerm`), covering axioms and non-applying bodies (literals, variables, lambdas, constructors, types, sorts, levels, projections).
7. **Public verification & pipelines**: `verify`, `recheck`, `checkSteps`, and `checkPipeline` are derived unconditionally from `SupportedRawSignature` (and thus from `StructuralSignature` / `StructuralDefOnlySignature`).

### Remaining Honest Limitations (Future Work)

1. **Declarative typing & formation coverage (`CoveredDef`, `CoveredDatatype`, `CoveredDataConstructor`, `CoveredRecord`)**: Still inherited from C01's term-level completeness infrastructure (`DependentCompleteness`, `ConstructorCompleteness`, `EliminationCompleteness`). Eliminating these requires full declarative-to-algorithmic conversion completeness (especially η-equality and proof irrelevance).
2. **Reduction-dependent positivity edges (`collectSPEdges` beyond `SynSPTel`)**: Constructor or record field types that must be reduced via WHNF to expose a datatype/record head (e.g., through type synonyms) are not yet covered by `SynSPTel`.
3. **Non-edge-free terminating call graphs in `checkWfTermination`**: `AcyclicTerminationCompleteness` proves `isTerminatingGraph g ≡ True` for *any* acyclic call graph `g`, and connects `checkWfTermination` end-to-end for edge-free bodies (`NoFunCallsTerm`). Connecting call-graph extraction (`collectTermCallsF` / `collectPeelCallsF`) for recursive functions with structurally decreasing calls (`TApp` + `TCase` patterns) to `AcyclicGraph` / `SizeChange` remains open.
4. **Indexed constructor return-index substitution**: `ConstructorIndexCompleteness` covers non-indexed constructors unconditionally (`nonIndexed-conIndices-covered`) and bridges `CoveredConIndices` to `ConC.Spine`, while general dependent return-index checking with complex index expressions still relies on C01's `ConC.Spine` coverage.
5. **Relaxation fuel budget bound**: `relaxPosRanks-converges-sum` uses the tight sum bound `sumRanks bound <= sumRanks pr + listLen fuel`, which is sufficient for all non-strict graphs (sum 0) and strict chains whose total rank sum is at most `N` (number of nodes), whereas worst-case strict chains of length `N` have rank sum `N(N-1)/2` and would need a per-round-progress (Bellman-Ford `N`-pass) bound rather than a single-step sum bound.

---

## 4. Mechanized Audit Summary (45 Positive + 27 Negative = 72 Examples)

### `RawScopeCompletenessAudit.agda` — 20 Positive + 15 Negative

- **Positive (P01–P20)**: Empty signature, axioms, literals, lambdas, applications, Pi types, lets, universes (`Set₀`, `Set₁`, `Level`, `lzero`, `lsuc`, `⊔`), annotations, datatypes (nullary, parameterized, indexed), constructors, records, projections, case expressions, multi-definition signatures, and `recognizeRawSignatureScoped` round-trip proofs.
- **Negative (N01–N15)**: Out-of-bounds local variables (`RVar`), out-of-bounds definitions (`RDef`), datatypes (`RData`), constructors (`RDataCon`), records (`RRec`), projections (`RProj`), case branches, and mismatched arities permanently rejected by `scopeCheckSignature` and `recognizeRawSignatureScoped`.

### `StructuralSignatureAudit.agda` — 25 Positive + 12 Negative

- **Positive (P01–P25)**:
  - **P01–P08 (4 nonempty `StructuralDefOnlySignature` witnesses)**:
    1. Single axiom `A : Set₀` (`sdo-ax`, `checkRawSignature`, `verify`).
    2. Constant definition `c : Word64 = 42` (`sdo-c`, `verify`).
    3. Identity function `id : Word64 → Word64 = λ x → x` (`sdo-id`, `verify`).
    4. Two-definition signature `A : Set₀, c : Word64 = 7` (`sdo-two`, `verify`).
  - **Full nonempty witnesses**. `defOnly-to-structural` lifts any `StructuralDefOnlySignature` to `StructuralSignature`. The two rank computations must agree because both give stable results for the same worker at a common fuel budget. The lift supplies `ss-ax`, `ss-c`, `ss-id` and `ss-two`. The two-definition example passes through `structural-to-supported` and the public verifier. `two-at-bound` checks the exact threshold supplied by the proof. This threshold is erased and has no extracted runtime API.
  - **P09–P14**: Full `StructuralSignature` witness (`ss-empty`), `signatureBudget-sufficient`, `signatureBudget-verify-sufficient`, `recheck-complete-supported`, `checkPipeline-complete-supported`, `checkPipeline-complete-supported-nat`.
  - **P15–P25**: `relaxPosRanks-converges-sum` (1-step & 2-step strict chains, non-strict mutual cycle), `relaxPosRanks-minimal`, `rankBoundedTerm-sound`, `checkWfDefRank-fuel-independent`, `checkNoOccFast-sound` on `TPi`, `acyclic-isTerminatingGraph`, `compEdge-preserves-acyclic`, `nonIndexed-conIndices-covered`, `recognizeNoFunCallsTerm`.
- **Negative (N01–N12)**:
  - **N01–N04**: 1-node strict self-cycle unsolvability + permanent rejection of 1-, 2-, and 3-node strict cycles by `relaxPosRanks`.
  - **N05**: Permanent rejection of rank-violating definition by `checkWfDefRank`.
  - **N06–N07**: Permanent rejection of higher-rank datatype and record occurrences by `checkSPTypeWhnf`.
  - **N08**: Permanent rejection of coinductive+eta record by `checkWfRecord`.
  - **N09–N11**: Pure recognizer rejection (`recognizeNoFunCallsTerm` on `TApp`, `recognizeNoOccStruct` on `TLam` and `TLet`).
  - **N12**: Permanent rejection of axiom entry by `recheck`.

---

## 5. Verification

Every C02 module and C01 regression audit is verified with memory-limited Agda checking (`scripts/agda-limited`):

```bash
scripts/agda-limited -i src src/Agda/Core/Metatheory/RawScopeCompletenessAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/StructuralSignatureAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/DeclarationCompletenessAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/SignatureCompletenessAudit.agda
```
