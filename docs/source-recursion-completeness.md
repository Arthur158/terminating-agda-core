# C04 — Source-Level Structural Recursion and End-to-End Recursive Signature Completeness

## 1. Overview & Mechanized Pipeline

Task **C04** closes the gap between C03's call-graph-level termination completeness and actual recursive Agda Core source programs. Every arrow in the full pipeline from raw recursive declarations to the public verifier is now justified by mechanized, postulate-free Agda proofs against the **unmodified** production checker:

```text
Raw recursive declarations (RawSignature)
        ↓  RawScopeCompleteness (C02)
Scoped recursive definitions (Signature)
        ↓  SourceStructuralDescent / CaseStructuralDescent / SourceStructuralRecursion (C04 I–III)
Independent purely syntactic structural recursion evidence (SourceRecDefs)
        ↓  StructuralCallExtraction (C04 IV)
Actual production call extraction (collectAllDefCalls → extractedCallGraph)
        ↓  sourceRecDefs-to-structRecGraph (C04 IV–V)
Structural call graph invariant (StructRecGraph)
        ↓  CallClosureCompleteness / StructuralRecursionCompleteness (C03)
Call closure & production termination checking (checkWfTermination)
        ↓  SourceRecursiveSignature (C04 VII)
GraphStructuralSignature → SupportedRawSignature
        ↓  SignatureCompleteness / PublicVerifierCompleteness (C01–C03)
checkRawSignature → verify / recheck
```

Zero production files (`Checkers/Termination.agda`, `Rules/Termination.agda`, `Checkers/ScopeCheck.agda`, `Checkers/TypeCheck.agda`, `Raw.agda`, `Syntax.agda`) were modified. Zero postulates, holes, unsafe pragmas, or circular checker assumptions are used anywhere in the development.

---

## 2. Module Architecture

All new modules live under `src/Agda/Core/Metatheory/`:

| Module | Part | Role |
|---|---|---|
| `SourceStructuralDescent.agda` | I | Independent `DescentStatus`, `DescentCtx`, `StrictSubterm`, `WeakSubterm`, `SizeEnvSound`, `PatEqsAligned`, and soundness against `termSizeRow`. |
| `CaseStructuralDescent.agda` | II | Exact `SizeEnvSound` & `PatEqsAligned` preservation across every production environment transformation (`peel`, `motive`, `let`, `branch`, `branch-weak`, `branch-fields-all-strict`). |
| `SourceStructuralRecursion.agda` | III | Purely syntactic `SourceRecCall`, `SourceRecTerm` (all 20 `Term` constructors), `SourceRecPeel`, `SourceRecDef`, `SourceRecDefs`, and `acyclicDefs-to-sourceRecDefs`. |
| `StructuralCallExtraction.agda` | IV | Invariant-preserving production call extraction across all `collect*` functions, `matEntry-buildCallMat`, and `sourceRecDefs-to-structRecGraph`. |
| `SourceTerminationCompleteness.agda` | V | `sourceStructural-to-graph`, `sourceStructural-termination-complete`, plus single, mutual, stratified, and acyclic corollaries. |
| `SourceRecursiveSignature.agda` | VII | `SourceRecursiveSignature`, `SourceRecursiveDefOnlySignature`, and compilation to `GraphStructuralSignature`, `checkRawSignature`, `verify`, and `recheck`. |
| `SourceRecursionCoverage.agda` | VIII | Genuine `Dec` procedures (`decIdxEq`, `decDescentStatus`, `decHasStrictInDC`), pure `Maybe` recognizers, and automatic decreasing-argument discovery (`discoverSingleRecArg`, `discoverSharedRecArg`, `discoverPairRecArgs`). |
| `ExtendedStructuralRecursion.agda` | X | Extended size-change fragments beyond single-position recursion: 2-component lexicographic (`LexStructRecGraph`) and weak-then-strict mutual recursion (`PhaseRecGraph`). |
| `TerminationFuelBound.agda` | XI | Computable proved-sufficient `closureBudget`, `closedGraph-budget-one`, zero-fuel certification bounds, and executable `CertifiedTerminationBudget`. |
| `RecursiveProgramAudit.agda` | VI | Core audit of 8 actual recursive source programs (`countdown`, `add`, `addRight`, `even`/`odd`, `mul`, `doubleRec`, `half`, `helperRec`), P01–P20. |
| `RecursiveExtendedAudit.agda` | VI/X/XI | Extended audit of 5 more recursive programs (`length`, `treeSize`, `altMutual`, `lexRec`, `weakStrict`) + `CertifiedTerminationBudget` for `countdown`, P21–P36. |
| `RecursiveVerifyAudit.agda` | VI/VII | End-to-end `SourceRecursiveSignature → checkRawSignature → verify` for `countdown`, `add`, `addRight`, P37–P45. |
| `RecursiveVerifyAudit2.agda` | VI/VII | End-to-end `SourceRecursiveSignature → checkRawSignature → verify` for mutual `even`/`odd` and multi-stratum `mul`, P46–P51. |
| `RecursiveRejectionAudit.agda` | IX | 33 negative & adversarial source-level examples (N01–N33) covering all 15 required scenarios + 2 positive boundary counterexamples + 12 permanent `checkWfTermination` rejections. |

---

## 3. Source-Level Structural Descent (Part I)

`SourceStructuralDescent.agda` defines an independent syntactic abstraction of argument-size relationships without referencing `termSizeRow`, `SizeEnv`, or `CallMat`:

- `DescentStatus`: `DSUnknown` (no known relation), `DSParam p` (non-increasing alias of top-level parameter `p`), `DSStrict p` (strict structural subterm of top-level parameter `p`).
- `DescentCtx α`: scope-indexed syntactic context tracking `DescentStatus` for each local variable in `α`.
- `StrictSubterm ctx als t p` / `WeakSubterm ctx als t p`: inductive syntactic judgments stating when term `t` is strictly smaller than (or non-increasing relative to) top-level parameter `p`, accounting for direct variables, constructor-field descent, and pattern-equation aliases (`SourcePatAlias` / `SourceTermAlias`).
- `SizeEnvSound ar ctx env` & `PatEqsAligned ar als eqs`: bridge invariants linking the independent syntactic context/aliases to the production `SizeEnv` and `List (PatEq α)`.

### Key Theorems
```agda
strictSubterm-sound :
  SizeEnvSound ar ctx env → PatEqsAligned ar als eqs →
  StrictSubterm ctx als t p →
  rowNth p (termSizeRow ar env eqs t) ≡ OLt

weakSubterm-sound :
  SizeEnvSound ar ctx env → PatEqsAligned ar als eqs →
  WeakSubterm ctx als t p →
  NonIncreasing (rowNth p (termSizeRow ar env eqs t))
```

---

## 4. Case Analysis & Branch Environments (Part II)

`CaseStructuralDescent.agda` establishes exact preservation of `SizeEnvSound` and `PatEqsAligned` across every binder and case-branch transformation performed by `Checkers/Termination.agda`:

- `sizeEnvSound-peel`: peeling top-level function lambdas assigns `DSParam p` to parameter `p`, matching `SEExtend (unitRow ar p OLe) env`.
- `sizeEnvSound-branch`: matching on a scrutinee `u` with status `DSParam p` or `DSStrict p` extends the branch context with `DSStrict p` for every constructor field (via `branch-fields-all-strict`), matching `extendSizeEnvR fields (decreaseRow srow) env`.
- `sizeEnvSound-branch-weak`: matching on an arbitrary scrutinee extends with `DSUnknown`, matching `extendSizeEnvR`.
- `sizeEnvSound-let`, `sizeEnvSound-motive`, `sizeEnvSound-unknown`: exact preservation for `TLet`, `TCase` motives, and inner `TLam`/`TPi` binders.
- `patEqsAligned-weaken` & `patEqsAligned-branch`: preservation of pattern equations under de Bruijn weakening and branch pattern-equation extension `x = c f₁ … fₖ`.

Note on the production checker's model: `Checkers/Termination.agda` marks all constructor fields introduced by matching on a scrutinee of size `srow` with `decreaseRow srow` (which turns `OLe` and `OLt` into `OLt`, and leaves `OUn` as `OUn`). In `CaseStructuralDescent.agda`, `branch-fields-all-strict` characterizes this exact behavior faithfully without assuming soundness beyond what the checker implements.

---

## 5. Purely Syntactic Structural Recursion (Part III)

`SourceStructuralRecursion.agda` defines a purely syntactic family of predicates covering all 20 `Term` constructors, sorts, types, spines, branches, lambda-peeling, definitions, and whole signatures:

- `SourceRecCall ord decArg caller ctx als callee args`:
  - `srcAcyclic`: `ord (nameInNat callee) < ord caller` (strictly lower stratum; arbitrary arguments), OR
  - `srcSameStratum`: `ord (nameInNat callee) == ord caller` AND `StrictSubterm ctx als arg_target (decArg caller)` where `arg_target` is at position `decArg (nameInNat callee)` in `args`.
- `SourceRecTerm`, `SourceRecSort`, `SourceRecType`, `SourceRecTermS`, `SourceRecList`, `SourceRecBranches`, `SourceRecSpine`, `SourceRecBranchesSpine`, `SourceRecApp`, `SourceRecPeel`, `SourceRecDef`, `SourceRecDefs`.

Crucially, `SourceRecDefs` contains **zero references** to `StructRecGraph`, `extractedCallGraph`, `collectAllDefCalls`, `closeGraphF`, or `checkWfTermination`. It is strictly more general than C03's acyclic fragment, proved via:
```agda
acyclicDefs-to-sourceRecDefs :
  ∀ {ord decArg} → AcyclicDefinitions ord → SourceRecDefs ord decArg
```

---

## 6. Production Call Extraction & Termination Completeness (Parts IV–V)

`StructuralCallExtraction.agda` proves by induction on the fuel parameter of `Checkers/Termination.agda` that every production `collect*CallsF` function preserves `StructRecGraph ord decArg`:

- `matEntry-buildCallMat`: exact correspondence between `rowNth p (termSizeRow ar env eqs arg_q)` and `matEntry (Suc q) (Suc p) (buildCallMat ...)`.
- `addHeadCall-preserves-structRec`: any `SourceRecCall` produces a `CallEdge` satisfying `StructRecEdge ord decArg`.
- `sourceRecDefs-to-structRecGraph : SourceRecDefs ord decArg → StructRecGraph ord decArg extractedCallGraph`.

`SourceTerminationCompleteness.agda` composes this with C03's `checkWfTermination-structRec-complete`:

```agda
sourceStructural-termination-complete :
  ∀ {ord : DefOrder} {decArg : Nat → Index} →
  SourceRecDefs ord decArg →
  EventuallyEither (checkWfTermination sig)
```
with specialized corollaries `singleRec-termination-complete`, `mutualRec-termination-complete`, `stratifiedRec-termination-complete`, and `acyclic-via-sourceRec-complete`.

---

## 7. Whole-Signature Integration (Part VII)

`SourceRecursiveSignature.agda` replaces C03's graph-level `GraphTermEvidence` with purely syntactic `SourceRecDefs`:

```agda
sourceRecursive-to-graphStructural : SourceRecursiveSignature rs → GraphStructuralSignature rs
sourceRecursive-to-supported       : SourceRecursiveSignature rs → SupportedRawSignature rs
sourceRecursive-signature-complete : SourceRecursiveSignature rs → EventuallyEither (checkRawSignature rs)
sourceRecursive-verify-complete    : SourceRecursiveSignature rs → EventuallyDep (verify rs)
sourceRecursive-recheck-complete   : ... → EventuallyDep (λ fl → recheck base fl f entry)
```

---

## 8. Proof-Level Coverage & Automatic Discovery (Part VIII)

Source-level search runs during proof checking. The discovery functions are erased (`@0`). Failure of a positive recognizer alone leaves witness existence open.

`SourceRecursionCoverage.agda` provides:
- Genuine `Dec` decision procedures: `decIdxEq`, `decDescentStatus`, `decHasStrictInDC`.
- Pure positive recognizers (`Maybe`): `recognizeStrictSubterm`, `recognizeWeakSubterm`, `recognizeSourceRecCall`, `recognizeSourceRecTerm`, `recognizeSourceRecPeel`, `recognizeSourceRecDef`, `recognizeSourceRecDefs`.
- Automatic decreasing-argument discovery by bounded finite search (no manual `decArg` needed for supported functions):
  - `discoverSingleRecArg`: searches `0 .. arity - 1` for a single recursive function.
  - `discoverSharedRecArg`: searches for a shared decreasing argument across a mutual group.
  - `discoverPairRecArgs`: searches pairs `(p₀, p₁)` for 2-function mutual recursion with *different* decreasing argument positions (e.g. `altMutual` automatically discovers `(0, 1)`).

---

## 9. Extended Size-Change Recursion (Part X)

`ExtendedStructuralRecursion.agda` extends graph-level termination completeness beyond single-position `StructRecGraph`:

1. **Fragment A — 2-Component Lexicographic & Alternating-Position Recursion (`LexStructRecGraph`)**:
   - Each edge either drops stratum, strictly decreases primary component `p1`, or preserves `p1` (`NonIncreasing`) while strictly decreasing secondary component `p2`.
   - Proved closed under `compEdge` (`compEdge-preserves-lexStructRec`), terminating (`lexStructRec-isTerminatingGraph`), accepted by `checkWfTermination` (`checkWfTermination-lexStructRec-complete`), and generalizing `StructRecGraph` (`structRec-to-lexStructRec`).
   - Instantiated on Ackermann-style `lexRec`.

2. **Fragment B — Weak-then-Strict Mutual Recursion (`PhaseRecGraph`)**:
   - Assigns each function a finite `phase : Nat → Nat`; same-stratum calls either strictly decrease `decArg`, or keep `decArg` non-increasing while strictly decreasing `phase`.
   - Proved closed under `compEdge` (`compEdge-preserves-phaseRec`), terminating (`phaseRec-isTerminatingGraph`), and accepted by `checkWfTermination` (`checkWfTermination-phaseRec-complete`).
   - Instantiated on `weakStrict` (`f x = g x; g (suc n) = f n`).

---

## 10. Computable Proved-Sufficient Termination Fuel Bounds (Part XI)

`TerminationFuelBound.agda` proves a general closure bound. Whole-checker certification still requires extraction and coverage bounds. In particular, `certifyFromSourceRec` takes a proof that the proposed fuel reaches the eventual threshold.

- `missing-le-len`: `missing U g ≤ listLen U`.
- `closureBudget maxN maxH maxW = natToFuel (suc (listLen (edgeUniverse maxN maxH maxW)))` with `closureBudget-sufficient` proved for ANY well-dimensioned graph (acyclic or cyclic).
- `closedGraph-budget-one`: `fuelOfNat 1` suffices whenever `closeStepGo g g (g , False) ≡ (g , False)`.
- `checkClosedGraph-budget-zero` & `checkTerminatingGraph-budget-zero`: `None` (`fuelOfNat 0`) suffices for both certification stages.
- `CertifiedTerminationBudget` & `combineTerminationBudgets`: packages a runtime `Fuel` with a mechanized proof that `checkWfTermination sig fl` succeeds at EVERY `fl ≥ ctbBudget`. Instantiated concretely for `countdown` with sufficient fuel `fuelOfNat 6` (`pos36-countdown-at-six`). This erased witness makes no minimality claim.

---

## 11. Actual Recursive Source Programs Matrix (13 Programs, 51 Positive Properties)

| # | Program | Recursion Pattern | Scoped | `SourceRecDefs` / Extended | Auto-Discovery | Concrete `extractedCallGraph` | `checkWfTermination` | Full `verify` | Certified Budget |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `countdown` | Single (`Nat`, arg 0) | ✅ | `SourceRecDefs` | `discoverSingleRecArg` → `0` | ✅ (P02) | ✅ (P03) | ✅ (P37–P39) | ✅ `fuelOfNat 6` (P33–P36) |
| 2 | `add` | Single (`Nat`, arg 0 of 2) | ✅ | `SourceRecDefs` | `discoverSingleRecArg` → `0` | ✅ (P05) | ✅ (P06) | ✅ (P40–P42) | — |
| 3 | `addRight` | Single (`Nat`, arg 1 of 2) | ✅ | `SourceRecDefs` | `discoverSingleRecArg` → `1` | ✅ (P08) | ✅ (P09) | ✅ (P43–P45) | — |
| 4 | `even` / `odd` | Mutual (`Nat` & `Bool`, arg 0) | ✅ | `SourceRecDefs` | `discoverSharedRecArg` → `0` | ✅ (P11) | ✅ (P12) | ✅ (P46–P48) | — |
| 5 | `mul` (`add`+`mul`) | Multi-stratum (0 < 1) | ✅ | `SourceRecDefs` | — | ✅ (P13) | ✅ (P14) | ✅ (P49–P51) | — |
| 6 | `doubleRec` | Two rec calls in one branch | ✅ | `SourceRecDefs` | — | ✅ (P15) | ✅ (P16) | — | — |
| 7 | `half` | Nested `RCase` descent | ✅ | `SourceRecDefs` | — | ✅ (P17) | ✅ (P18) | — | — |
| 8 | `addWithHelper` | Rec calling nonrec `bump` | ✅ | `SourceRecDefs` | — | ✅ (P19) | ✅ (P20) | — | — |
| 9 | `length` | List (`NatList`, arg 0) | ✅ | `SourceRecDefs` | `discoverSingleRecArg` → `0` | ✅ (P22) | ✅ (P23) | — | — |
| 10 | `treeSize` | Binary `Tree` calling `add` | ✅ | `SourceRecDefs` | — | ✅ (P24) | ✅ (P25) | — | — |
| 11 | `altMutual` | Mutual, differing args `(0, 1)` | ✅ | `SourceRecDefs` | `discoverPairRecArgs` → `(0, 1)` | ✅ (P27) | ✅ (P28) | — | — |
| 12 | `lexRec` | Ackermann 2-comp lexicographic | ✅ | `LexStructRecGraph` | Rejected by `SourceRec` (N33) | ✅ (P29) | ✅ (P30) | — | — |
| 13 | `weakStrict` | Weak-then-strict mutual | ✅ | `PhaseRecGraph` | Rejected by `SourceRec` (N32) | ✅ (P31) | ✅ (P32) | — | — |

---

## 12. Negative & Adversarial Rejection Audit (33 Examples, N01–N33)

`RecursiveRejectionAudit.agda` mechanizes 33 negative and adversarial examples across all 15 scenarios, cleanly separating four distinct failure modes:

1. **Permanent production `checkWfTermination` rejection (`∀ fl → fl₀ ≤Fuel fl → checkWfTermination sig fl ≡ Left "..."`)**:
   Proved for **12** genuinely non-terminating programs via `permanent-reject-via-g0` (which separates unfolded `collectAllDefCalls` from abstract-`sig` `closeGraphF`/`isClosedGraph`/`isTerminatingGraph`):
   - Direct self-loop (`loop x = loop x`, N02)
   - Growing recursion (`grow x = grow (suc x)`, N05)
   - Ignoring smaller pattern variable (`ign (suc n) = ign (suc n)`, N08)
   - Mutual non-decreasing loop (`f x = g x; g x = f x`, N13)
   - Mutual decreasing + growing (`f (suc n) = g n; g x = f (suc x)`, N15)
   - Mixed valid + invalid calls in one branch (`bad (suc n) = add (bad n) (bad (suc n))`, N17)
   - Invalid call hidden inside application (`f (suc n) = bump (f (suc n))`, N19)
   - Non-decreasing call in non-selected `zero` branch (`f zero = f zero`, N21)
   - Shadowed lambda binder (`f (suc n) = (λ n → f n) (suc n)`, N23 — interestingly, the production checker's `collectSpineCallsF` beta-tracks this redex to `OLe`, still non-decreasing and permanently rejected!)
   - Wrong variable after branch extension (`addWrong (suc n) m = addWrong m m`, N25)
   - Partial application loop (`part (suc n) = part (suc n)`, N28)
   - 3-function non-decreasing cycle (`f → g → h → f`, N30)
2. **Witness impossibility (`SourceRecDefs ... → ⊥`)**: Proved unconditionally for `selfLoop` (N03), `grow` (N06), `ignoreSmaller` (N09), and wrong-`decArg` on `add` (N11).
3. **Pure recognizer / discovery rejection (`≡ Nothing`)**: Proved for all 15 scenarios.
4. **Fragment exclusion vs. checker acceptance**:
   - Wrong `decArg` on `add` (N10–N11), OOB `decArg` on `countdown` (N26), and wrong stratum ordering on `mul` (N31) are rejected by `SourceRecDefs` / `recognizeSourceRecDefs`, while `checkWfTermination` accepts the programs under the valid choice.
   - Independent matrix proofs (`neg32-weakStrict-no-witness` and `neg33-lexRec-no-witness`) exclude every ordering and argument choice. The examples `weakStrict` (N32) and `lexRec` (N33) are provably outside `SourceRecDefs`, yet provably accepted by `checkWfTermination` via Part X (`PhaseRecGraph` and `LexStructRecGraph`).

---

## 13. Foundational Distinctions

To avoid any ambiguity about what C04 proves:

1. **Termination checker completeness (proved in C04)**: If a scoped signature satisfies `SourceRecDefs` (or `LexStructRecGraph` / `PhaseRecGraph`), then the production `checkWfTermination` eventually returns `Right (MkWfTermination ...)`.
2. **Termination checker soundness (NOT proved in C04)**: That every signature accepted by `checkWfTermination` actually terminates under Agda Core's operational semantics.
3. **Semantic termination / strong normalization (NOT proved in C04)**: Global normalization of well-typed Core terms (a separate foundational metatheory track).
4. **Whole-signature type checking completeness**: `SourceRecursiveSignature` removes the graph-level termination assumption from C03's `GraphStructuralSignature`, while still taking modular typing/positivity coverage (`CoveredDatatype`, `CoveredDataConstructor`, `CoveredRecord`, `CoveredDef`, `GeneralStructuralPositivity`, `StructurallyBoundedDef`). Those obligations are discharged completely for all 5 end-to-end `verify` witnesses (`countdown`, `add`, `addRight`, `even`/`odd`, `mul`).

---

## 14. Remaining Limitations & Next Steps

- **Source-level recognizers for Part X**: `LexStructRecGraph` and `PhaseRecGraph` are currently proved at the call-graph level and connected to concrete source programs via `extractedGraph-eq-concrete`; lifting `SourceRecDefs` itself to lexicographic/phase source predicates is a natural follow-up.
- **Guarded corecursion**: `SourceRecCall` currently targets structural recursion (`OLt` in argument columns); coinductive guardedness (`OLt` in the guard column 0 via `guardStep`) can be added symmetrically.
- **Typing coverage (`CoveredDef`)**: Eliminating the per-definition `DC.Checks` obligations in `SourceRecursiveSignature` via declarative typing completeness for `TCase` and recursive `TDef` belongs to the foundational typing/conversion track.
