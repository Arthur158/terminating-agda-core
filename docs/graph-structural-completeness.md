# C03 — General Positivity Convergence & Call-Graph Completeness

- **Branch:** `feat/graph-checker-completeness`
- **Base commit:** `0a30dde` (`proofs/termination-spines`, containing merged C01 + C02 `76729db`)
- **Scope:** 14 new mechanized metatheory modules (**6,824 lines**) + 1 isolated behavior-preserving refactoring in `src/Agda/Core/Checkers/Termination.agda` (+52/-31 lines), verified with `scripts/agda-limited` (zero postulates, zero holes, zero unsafe pragmas, zero warnings).

---

## 1. Overview & Research Objective

C01 established modular eventual-success completeness for Agda Core's production signature checker, and C02 eliminated several operational checker assumptions (raw scope checking, definition rank checking, positivity graph extraction, structural strict positivity, edge-free termination, and public verifier completeness). However, C02 left two major structural restrictions:

1. **Artificial positivity rank-sum bound (`spBoundSum`):** C02's `relaxPosRanks-converges-sum` required `(sumRanks spBound <= listLen allZerosList) ≡ True`, rejecting even simple strict dependency chains of length 6 (where the least satisfying ranks `[5, 4, 3, 2, 1, 0]` have sum `15 > 6`).
2. **Edge-free termination restriction (`EdgeFreeDef`):** C02's `checkWfTermination-edgeFree-complete` only covered definitions that make **zero** calls to any other definition.

C03 eliminates both restrictions through general graph-theoretic proofs over the actual production checkers (`Checkers/Positivity.agda` and `Checkers/Termination.agda`), adds support for single-function and mutually recursive structural recursion, introduces proof-level recognizers and executable certified fuel budgets, and demonstrates full nonempty datatype, record, acyclic multi-function, and mixed-signature witnesses flowing end-to-end through `GraphStructuralSignature → checkRawSignature → verify`.

---

## 2. Assumption Elimination: C02 vs. C03

| # | Requirement / Stage | C02 Status | C03 Status | Key C03 Module(s) |
|---|---|---|---|---|
| 1 | Raw signature scope checking | Independent `RawSignatureScoped` | Preserved unchanged | `RawScopeCompleteness` |
| 2 | Definition positivity-rank checking | Independent `StructurallyBoundedDef` | Preserved unchanged | `DefinitionRankCompleteness` |
| 3 | Positivity rank relaxation convergence | Required artificial `sumRanks spBound <= N` (`spBoundSum`) | **Eliminated:** general Bellman–Ford convergence from `NoStrictCycle` (or any valid bound, regardless of rank sum) | `PositivityPaths`, `PositivityPathBound`, `PositivityConvergence` |
| 4 | Positivity cycle / solvability characterization | Only one-way soundness (`ValidRanks → NoStrictCycle`) | **Exact iff equivalences:** `relax` succeeds ⇔ `NoStrictCycle` ⇔ `∃ ValidRanks`; `relax` rejects ⇔ `StrictCycle`; propositional uniqueness of least ranks without funext | `PositivityCharacterization` |
| 5 | `computePosRanks` integration | Required `StructuralPositivity` with `spBoundSum` | **Unrestricted** `GeneralStructuralPositivity` (`computePosRanks-general-val`, `computePosRanks-general-from-bound`) + C02 compatibility bridge | `GeneralPositivityRank` |
| 6 | Inter-definition calls in termination | Forbidden (`EdgeFreeDef`: zero calls to any `TDef`) | **Eliminated:** arbitrary acyclic call graphs (`AcyclicDefinitions ord`) via independent ordering + unconditional call extraction & extraction-coverage duality | `DefinitionDependencies`, `CallExtractionCompleteness`, `AcyclicSignatureTermination` |
| 7 | Call-graph transitive closure (`closeGraphF`) | Only empty graph `[]` | **General finite saturation:** terminates for ANY well-dimensioned call graph (acyclic OR cyclic) via finite `3^(h*w)` matrix universe | `CallClosureCompleteness` |
| 8 | Recursive definitions in termination | Unsupported | **Added:** `StructRecGraph` for single-function and mutually recursive groups with a designated strictly decreasing (`OLt`) argument | `StructuralRecursionCompleteness` |
| 9 | Nonempty datatype / record / mixed witnesses | Only def-only witnesses (plus empty full signature) | **Full nonempty witnesses** (`Empty`, `Unit`, `Bool`, `Nat`, `Wrap`, `Mixed`, 3-fn chain, 4-fn diamond) through `GraphStructuralSignature → verify` | `GraphStructuralSignature`, `GraphStructuralSignatureAudit` |
| 10 | Fuel budget usability | Erased `@0` existential fuel only | **Executable `CertifiedBudget`** pairing non-erased runtime `cbBudget : Fuel` with `@0` sufficiency proof, plus pure structural estimator | `ExecutableSignatureBudget` |

---

## 3. Module Inventory

| Module | Lines | Role |
|---|---:|---|
| `src/Agda/Core/Metatheory/PositivityPaths.agda` | 248 | Decidable node equality, weighted path algebra, concatenation, `SimplePath`, cycle extraction (`simplifyOrCycle`, `simplifyPath`) |
| `src/Agda/Core/Metatheory/PositivityPathBound.agda` | 251 | Finite node enumeration `allNodes`, constructive pigeonhole `noDup-subset-len`, `simplePath-len-bound`, `bounded-simple-equivalent` |
| `src/Agda/Core/Metatheory/PositivityConvergence.agda` | 439 | Sequential relaxation path invariant (`PathWitnessed`, `DominatesUpTo`), `relaxPosRanks-bellman-ford`, `relaxPosRanks-converges-noCycle`, `relaxPosRanks-converges` |
| `src/Agda/Core/Metatheory/PositivityCharacterization.agda` | 199 | Exact iff theorems (`relax-succeeds-iff-no-strict-cycle`, `valid-exists-iff-no-strict-cycle`, `relax-rejects-iff-strict-cycle`), `relaxPosRanks-is-least`, `least-ranks-unique-eq` |
| `src/Agda/Core/Metatheory/GeneralPositivityRank.agda` | 363 | `GeneralStructuralPositivity` (no sum bound), `extractedEdges-endpoints`, `computePosRanks-general-val`, `computePosRanks-general-from-bound`, `structuralPositivity-to-general` |
| `src/Agda/Core/Metatheory/DefinitionDependencies.agda` | 214 | `DefOrder`, `CallsRespectOrder` (all 20 `Term` forms), `AcyclicDefinitions`, `AcyclicEdge`, `unAppSpine-respectsOrder`, `noFunCalls-respectsOrder` |
| `src/Agda/Core/Metatheory/CallClosureCompleteness.agda` | 709 | `MatDim`, `WellDimEdge`, `compEdge-preserves-wellDim`, finite `edgeUniverse`, `missing` measure, `closeGraphF-converges` |
| `src/Agda/Core/Metatheory/CallExtractionCompleteness.agda` | 1,870 | `SizeEnvWidth`, `buildCallMat-dim`, AST `termSize`, unconditional `collectAllDefCalls-complete` (all 20 `Term` forms + extraction-coverage duality) |
| `src/Agda/Core/Metatheory/AcyclicSignatureTermination.agda` | 221 | `extractedCallGraph`, generic `checkWfTermination-from-invariant`, `checkWfTermination-acyclic-complete`, `edgeFreeDefs-to-acyclic` |
| `src/Agda/Core/Metatheory/StructuralRecursionCompleteness.agda` | 265 | `matEntry`, `matEntry-mulMat-OLt`, `hasStrictDiag-from-diag-OLt`, `StructRecGraph`, `checkWfTermination-structRec-complete`, `checkWfTermination-singleRec-complete` |
| `src/Agda/Core/Metatheory/GraphStructuralSignature.agda` | 229 | `GraphTermEvidence`, `GraphStructuralSignature`, `GraphStructuralDefOnlySignature`, `graphStructural-signature-complete`, `graphStructural-verify-complete`, `graphStructural-recheck-complete` |
| `src/Agda/Core/Metatheory/GraphStructuralCoverage.agda` | 254 | Proof-level recognizers: `recognizeValidRanks` (+ completeness), `recognizeNoStrictCycle`, `recognizeAllEndpointsInBounds`, `recognizeCallsTerm`, `recognizeAcyclicDefinitions`, `recognizeStructRecEdge`, `recognizeStructRecGraph` |
| `src/Agda/Core/Metatheory/ExecutableSignatureBudget.agda` | 160 | `CertifiedBudget`, `estimateRawSignatureBudget`, `estimateRawSignatureFuel`, `certifyFromGraphStructural`, `certifyFromGraphDefOnly`, `certifyEstimatedBudget` |
| `src/Agda/Core/Metatheory/GraphStructuralSignatureAudit.agda` | 1,402 | **68 mechanized regression examples** (42 positive + 26 negative), covering all 12 distinguishing C03 scenarios |
| **Total (14 new modules)** | **6,824** | **Zero postulates, zero holes, zero unsafe pragmas, zero warnings** |

Plus 1 isolated behavior-preserving refactoring:
- `src/Agda/Core/Checkers/Termination.agda` (`1e9709a`, +52/-31 lines): extracted named helpers `checkDefHeadCallFBody`, `checkAppCallsF`, `checkDefCallsBody` with `{-# COMPILE AGDA2HS ... #-}` pragmas to eliminate Agda's `Haskell.Prim.case_of_` erased-equality unification trap during call-extraction proofs.

---

## 4. Part I — Bellman–Ford Positivity Convergence & Exact Characterization

### Edge Orientation & Path Algebra (`PositivityPaths.agda`)
In `Checkers/Positivity.agda`, an edge `MkPosEdge u v b` enforces:
- If `b = True` (strict, weight `1`): `rank(u) ≥ rank(v) + 1`.
- If `b = False` (non-strict, weight `0`): `rank(u) ≥ rank(v)`.

`PosPath edges u v w` represents a directed path from `u` to `v` of total weight `w`, with:
- `pathConcat : PosPath edges u v w₁ → PosPath edges v z w₂ → PosPath edges u z (w₁ + w₂)`
- `pathLen-concat : pathLen (pathConcat p q) ≡ pathLen p + pathLen q`
- `simplifyOrCycle : PosPath edges u v w → Either (StrictCycle edges) (Σ[ p' ∈ PosPath edges u v w ] SimplePath p')`
- `simplifyPath : NoStrictCycle edges → PosPath edges u v w → Σ[ p' ∈ PosPath edges u v w ] SimplePath p'`

### Finite Simple-Path Bound (`PositivityPathBound.agda`)
For any `PosRanks` with `totalNodes pr = listLen (dataRanks pr) + listLen (recRanks pr) + listLen (defRanks pr)`, `allNodes pr` enumerates every in-bounds `PosNode`. Using a constructive pigeonhole lemma (`noDup-subset-len`), every `SimplePath p` whose vertices lie in `allNodes pr` satisfies:
```agda
simplePath-len-bound :
  AllEndpointsInBounds pr edges →
  (p : PosPath edges u v w) → SimplePath p →
  (pathLen p <= predNat (totalNodes pr)) ≡ True
```
Combined with `simplifyPath`, any path in a graph without strict cycles can be replaced by a simple path of equal weight and length `≤ totalNodes pr - 1` (`bounded-simple-equivalent`).

### Sequential In-Place Relaxation Invariant (`PositivityConvergence.agda`)
`relaxOnce` updates rank tables sequentially in a single pass. Rather than assuming synchronous Bellman–Ford, we exploit monotonicity:
- `PathWitnessed edges init pr`: every node rank in `pr` is witnessed by some path from `init` (ensuring `pr` never overshoots the least solution).
- `DominatesUpTo edges init k pr`: for every path `p : PosPath edges u v w` of length `≤ k`, `getNodeRank init v + w ≤ getNodeRank pr u`.
- `relaxOnce-step-dominates`: one sequential pass of `relaxOnce` advances `DominatesUpTo ... k` to `DominatesUpTo ... (suc k)` regardless of edge ordering, duplicates, or self-loops.
- **Main Convergence Theorems (NO rank-sum bound):**
```agda
relaxPosRanks-converges-noCycle :
  ∀ fuel edges init →
  AllEndpointsInBounds init edges →
  NoStrictCycle edges →
  (totalNodes init <= listLen fuel) ≡ True →
  Σ[ res ∈ PosRanks ]
    (relaxPosRanks fuel edges init ≡ Right res
     × (ValidRanks edges res × RanksLe init res))

relaxPosRanks-converges :
  ∀ fuel edges init bound →
  AllEndpointsInBounds init edges →
  ValidRanks edges bound →
  (totalNodes init <= listLen fuel) ≡ True →
  Σ[ res ∈ PosRanks ]
    (relaxPosRanks fuel edges init ≡ Right res
     × (ValidRanks edges res × RanksLe init res))
```

### Exact Characterization & Propositional Uniqueness (`PositivityCharacterization.agda`)
When `AllEndpointsInBounds init edges` and `(totalNodes init <= listLen fuel) ≡ True`:
- `relax-succeeds-iff-no-strict-cycle`: `(Σ[ res ] relaxPosRanks fuel edges init ≡ Right res) ⇔ NoStrictCycle edges`
- `relax-succeeds-iff-valid-exists`: `(Σ[ res ] relaxPosRanks fuel edges init ≡ Right res) ⇔ (Σ[ b ] ValidRanks edges b)`
- `valid-exists-iff-no-strict-cycle`: `(Σ[ b ] ValidRanks edges b) ⇔ NoStrictCycle edges`
- `relax-rejects-iff-strict-cycle`: `(Σ[ err ] relaxPosRanks fuel edges init ≡ Left err) ⇔ StrictCycle edges`
- `relaxPosRanks-is-least`: any `Right res` is the least valid rank assignment `≥ init`.
- `least-ranks-unique-eq`: any two least valid rank assignments with `SameLengths r₁ r₂` are **propositionally equal (`r₁ ≡ r₂`)** without function extensionality.

### Integration with `computePosRanks` (`GeneralPositivityRank.agda`)
`GeneralStructuralPositivity rs sig` requires only:
1. Syntactic strict positivity of constructor and record field telescopes (`gspData`, `gspRec`).
2. `NoStrictCycle (extractedEdges gspData gspRec)` (no `spBoundSum`!).

`computePosRanks-general-val` proves `EventuallyValue (computePosRanks sig) pr` with `ValidRanks` and `RanksLe initPosRanks pr`. `computePosRanks-general-from-bound` constructs `GeneralStructuralPositivity` from any valid rank witness `b` (even when `sumRanks b > totalNodes`), and `structuralPositivity-to-general` preserves full backward compatibility with C02.

---

## 5. Part II — Independent Definition Ordering, Unconditional Call Extraction & General Closure

### Independent Definition Ordering (`DefinitionDependencies.agda`)
`DefOrder = Nat → Nat` assigns a stratum to each definition index. `CallsRespectOrder ord c t` is a purely syntactic inductive predicate over all 20 `Term` constructors (plus `Type`, `Sort`, `TermS`, `Branch`, `Branches`) requiring every `TDef f` reachable in `c`'s body to satisfy `ord (idxToNat f) < ord c`. `AcyclicDefinitions ord` asserts this for every `FunctionDef` in the signature (vacuously true for axioms). `noFunCalls-respectsOrder` embeds C02's `EdgeFreeDef` directly.

### General Call-Graph Closure Convergence (`CallClosureCompleteness.agda`)
`closeGraphF` iteratively composes call edges until no new edge is added. For any finite matrix dimensions `(maxN, maxH, maxW)`:
- `WellDimEdge maxN maxH maxW e` bounds source/destination indices (`< maxN`) and matrix dimensions (`≤ maxH`, `≤ maxW`), and `compEdge-preserves-wellDim` proves closure under composition.
- `edgeUniverse maxN maxH maxW` explicitly enumerates all well-dimensioned call edges (using `3^w` rows and `3^(h*w)` matrices over `{OLt, OLe, OUn}`).
- `missing U g` counts edges in `U` not yet present in `g`, strictly decreasing on every `chg = True` step of `closeStepGo`.
- **`closeGraphF-converges`:** terminates for **ANY** well-dimensioned call graph (acyclic OR cyclic), producing a closed superset `g*` (`isClosedGraph g* ≡ True`, `EdgeSub g g*`) preserving any `compEdge`-closed edge invariant `Inv`.

### Unconditional Call Extraction & Extraction-Coverage Duality (`CallExtractionCompleteness.agda`)
To prove `collectAllDefCalls` succeeds and matches `checkAllDefCalls` without circular operational assumptions, we refactored three `case_of_` expressions in `Checkers/Termination.agda` into named helpers (`checkDefHeadCallFBody`, `checkAppCallsF`, `checkDefCallsBody`, commit `1e9709a`) so Agda's elaborator can rewrite under `with`/congruence without hitting erased-equality blockers.

`collectAllDefCalls-complete` is then proved **unconditionally** for every signature `rs` and scoped `sig` across all 20 `Term` constructors (using AST `termSize` induction and `unAppSpine-app-bounds`):
```agda
collectAllDefCalls-complete :
  ∀ (ord : DefOrder) →
  Σ[ g0 ∈ List CallEdge ]
    (EventuallyValue (λ fl → collectAllDefCalls sig fl singDefScope id []) g0
     × (WellDimGraph maxDefN maxDefDim maxDefDim g0
        × ((AcyclicDefinitions ord → AcyclicGraph ord g0)
           × (∀ g* → EdgeSub g0 g* →
              EventuallyEither (λ fl → checkAllDefCalls sig fl g* singDefScope id)))))
```
Notice the **extraction-coverage duality**: for **any** superset `g*` of the extracted graph `g0`, `checkAllDefCalls` eventually succeeds on `g*`!

### Acyclic Signature Termination (`AcyclicSignatureTermination.agda`)
Combining `collectAllDefCalls-complete`, `closeGraphF-converges`, `ev-checkClosedGraph`, and `ev-checkTerminatingGraph` yields a generic termination engine `checkWfTermination-from-invariant` parameterized by any `compEdge`-closed terminating invariant `Inv`, and instantiating it with `AcyclicEdge ord` gives:
```agda
checkWfTermination-acyclic-complete :
  ∀ (ord : DefOrder) →
  AcyclicDefinitions ord →
  EventuallyEither (checkWfTermination sig)
```

---

## 6. Part III — Structural Recursion Completeness (`StructuralRecursionCompleteness.agda`)

Instantiating `checkWfTermination-from-invariant` with `StructRecEdge strat decArg`:
- Every call either strictly descends in stratum (`strat dst < strat src`), or stays in the same stratum (`strat dst ≡ strat src`) with `matEntry (callMat e) (decArg dst) (decArg src) ≡ OLt`.
- `compEdge-preserves-structRec` proves `StructRecEdge` is closed under matrix composition (using `matEntry-mulMat-OLt`: `OLt ∘ OLt = OLt`, and `joinOrder OLt _ = OLt`).
- `structRec-isTerminatingGraph` proves every self-loop in a `StructRecGraph` has a strict diagonal entry (`hasStrictDiag-from-diag-OLt`), so `isTerminatingGraph g* ≡ True`.
- `checkWfTermination-structRec-complete` proves `EventuallyEither (checkWfTermination sig)` whenever the extracted call graph satisfies `StructRecGraph strat decArg` (covering both single-function recursion `checkWfTermination-singleRec-complete` and mutually recursive groups sharing a stratum).

---

## 7. Part IV — Unified Graph-Structural Signatures, Recognizers & Executable Budgets

### Unified Certificate (`GraphStructuralSignature.agda`)
```agda
data GraphTermEvidence (rs : RawSignature) (sig : Signature {{SC.buildGlobals rs}}) : Set where
  gteAcyclic   : (ord : DefOrder) → DD.AcyclicDefinitions rs sig ord → GraphTermEvidence rs sig
  gteStructRec : (strat : DefOrder) (decArg : Nat → Index) →
                 SRC.StructRecGraph rs sig strat decArg (AST.extractedCallGraph rs sig) →
                 GraphTermEvidence rs sig
```
`GraphStructuralSignature rs` replaces C02's `StructuralPositivity` (sum-bounded) and `EdgeFreeDef` with `GeneralStructuralPositivity` (unrestricted Bellman–Ford) and `GraphTermEvidence` (acyclic OR structural recursion). It compiles directly to `SupportedRawSignature` (`graphStructural-to-supported`), yielding:
- `graphStructural-signature-complete : GraphStructuralSignature rs → EventuallyEither (checkRawSignature rs)`
- `graphStructural-verify-complete : GraphStructuralSignature rs → EventuallyDep (verify rs)`
- `graphStructural-recheck-complete` (for axiom-free signatures)
- `GraphStructuralDefOnlySignature ds` (for definition-only signatures with arbitrary acyclic or structurally recursive call graphs)

### Proof-Level Recognizers (`GraphStructuralCoverage.agda`)
Pure, non-operational recognizers that never run the checker:
- `recognizeValidRanks` + completeness `recognizeValidRanks-complete`
- `recognizeNoStrictCycle` checks a supplied ranking. Failure leaves cycle existence undecided, as N11 demonstrates on an acyclic chain.
- `recognizeAllEndpointsInBounds`
- `recognizeCallsTerm` (all 20 `Term` forms) + `recognizeAcyclicDefinitions`
- `recognizeStructRecEdge` + `recognizeStructRecGraph`

### Executable Certified Fuel Budgets (`ExecutableSignatureBudget.agda`)
```agda
record CertifiedBudget (rs : RawSignature) : Set where
  constructor mkCertifiedBudget
  field
    cbBudget       : Fuel
    @0 cbSufficient : ∀ fl → cbBudget ≤Fuel fl →
                        Σ[ a ∈ Accepted rs fl ] (verify rs fl ≡ Right a)
```
`cbBudget` is a non-erased runtime `Fuel` value; `cbSufficient` is an erased `@0` proof of acceptance at every `fl ≥ cbBudget`. `estimateRawSignatureBudget` / `estimateRawSignatureFuel` compute pure structural estimates, and `certifyFromGraphStructural` / `certifyFromGraphDefOnly` / `certifyEstimatedBudget` require a separate proof that the proposed fuel reaches the threshold derived from structural evidence.

---

## 8. Audit Coverage (`GraphStructuralSignatureAudit.agda`)

**68 mechanized regression examples (42 positive + 26 negative)**, all verified with `scripts/agda-limited` (exit code 0, 0 warnings):

- **Part A (P01–P12):** 6-node strict chain (`sum = 15 > 6`: proves C02's `sumRanks <= 6` fails AND C03's Bellman–Ford succeeds with `[5,4,3,2,1,0]`), zero-weight cycle (`D0 ↔ D1`), adversarial reverse edge order, duplicate edges, mixed strict/non-strict graph + propositional uniqueness `least-ranks-unique-eq`, exact iff characterizations, path concatenation, `simplifyPath`, `simplePath-len-bound`.
- **Part B (P13–P22):** 3-function acyclic chain (`id ← helper ← root`) and 4-function diamond (`base ← left, right ← top`) flowing end-to-end through `GraphStructuralDefOnlySignature → checkRawSignature → verify`; extraction via `collectAllDefCalls-complete` with both chain edges checked at fuel 10 and closure via `closeGraphF-converges`; single-function (`add`-shape) and mutual (`even`/`odd`-shape) structural recursion on hand-built call graphs. P21 and P22 do not run recursive source programs through `verify`.
- **Part C (P23–P35):** Full nonempty `GraphStructuralSignature → verify` witnesses for `Empty`, `Unit`, `Bool`, recursive `Nat`, record `Wrap`, and a mixed signature (`Bool` + `bTrue` + `bAlias` with inter-definition call).
- **Part D (P36–P42):** Pure recognizers (`recognizeValidRanks`, `recognizeNoStrictCycle`, `recognizeAcyclicDefinitions`, `recognizeStructRecGraph`), executable `estimateRawSignatureBudget`, and executable `CertifiedBudget rs-Empty`.
- **Part E (N01–N26):** Strict cycles of lengths 1–4 (unsolvability + permanent rejection at every fuel), mixed data/record strict cycle, insufficient fuel, recognizer rejections (low ranks, invalid bound, OOB data/rec/def endpoints, `OLe`/`OUn`/upward edges, reversed ordering on `rs-chain3`), non-decreasing self-loops rejected by `isTerminatingGraph` and permanently by `checkTerminatingGraph`, non-closed graph rejected by `checkClosedGraph`, and self-recursive `loop` rejected by both `recognizeAcyclicDefinitions` and production `checkWfTermination`.

---

## 9. Remaining Limitations & Future Directions (C04+)

1. **Syntactic characterization of structural recursion:** `gteStructRec` currently states `StructRecGraph` on `AST.extractedCallGraph rs sig` (the pure extracted call graph). Connecting `StructRecGraph` directly to a purely syntactic pattern-matching decreasing-argument predicate on `TCase` bodies (including lexicographic / multi-argument size-change graphs) is a natural C04 extension.
2. **Term-level `CoveredDef` / `CoveredWfType` / `CoveredSPType`:** Individual declaration body/type coverage (`CoveredDef`, `CoveredDatatype`, `CoveredDataConstructor`, `CoveredRecord`) still uses C01/C02's term-level completeness predicates (`DependentCompleteness`, `StructuralPositivity`). Broadening automatic term-level coverage (e.g., to arbitrary `TCase` eliminations and higher-order polymorphic bodies) remains orthogonal to C03's graph-level proofs.
3. **Indexed datatypes & parameterized records in witnesses:** C03's full nonempty witnesses cover nullary, recursive, record, and mixed signatures; extending the witness suite to parameterized/indexed datatypes (e.g., `Vec`, `Fin`) builds directly on `ConstructorIndexCompleteness` + `GraphStructuralSignature`.
4. **Tighter executable fuel estimators:** `estimateRawSignatureBudget` is a simple structural heuristic; deriving a proved-sufficient computable fuel function directly from AST size + graph size would remove the need for per-signature `≤Fuel` comparison proofs in `certifyEstimatedBudget`.

---

## 10. Verification & Integration Instructions

All checks were run in `/home/arthurj/github/terminating-agda-core-c03` on branch `feat/graph-checker-completeness` using `scripts/agda-limited`:

```bash
scripts/agda-limited -i src src/Agda/Core/Metatheory/GraphStructuralSignatureAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/StructuralSignatureAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/RawScopeCompletenessAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/SignatureCompletenessAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/DeclarationCompletenessAudit.agda
```

To integrate onto `proofs/termination-spines`:
1. Fast-forward or merge `feat/graph-checker-completeness` (base `0a30dde`).
2. Note the single isolated refactoring commit `1e9709a` in `src/Agda/Core/Checkers/Termination.agda`; regenerate Haskell extraction (`agda2hs`) if downstream Haskell sources are tracked.
3. Optionally register `GraphStructuralSignatureAudit` in CI / shared audit aggregators and update `docs/progress.md` in a separate integration commit.
