# Conditional completeness of whole-program signature checking (C01)

This document summarizes the mechanized completeness development lifting Agda Core's term-level completeness results (`CheckerCompleteness`, `TypedCheckerCompleteness`, `DependentCompleteness`, `LevelComparison`) to the actual production whole-program signature checker `Checkers.ScopeCheck.Scoped.checkRawSignature` and the public reflection verification API (`checkCore`, `verify`, `Accepted`, `Revision`, `CheckedPipeline`).

All modules check under `scripts/agda-limited` with `--erasure`, **zero postulates, zero holes, zero unsafe pragmas, and zero modifications to existing kernel, checker, reflection, or metatheory files**.

---

## What the proof establishes

For a signature carrying `SupportedRawSignature` evidence, the proof constructs a fuel threshold above which the production checker always succeeds. The record assumes successful scope checking, eventual stability of the computed positivity ranks, eventual success of each definition-rank check and eventual termination-checker acceptance. Additional coverage is required at declaration sites. In particular, `CoveredDefRank` is defined as eventual success of `checkWfDefRank`. The rank lemma forwards this assumption.

The empty signature has an unconditional witness for the whole record. The nonempty examples below exercise the actual checker directly. They do not construct the general coverage record.

## 1. Architecture & Module Map

```text
SignatureEventual.agda
  ├── Signature-independent `_≤Fuel_`, `maxF`, `fuelOfNat` ↔ `fuelToNat`, `_≤ℕ_`
  ├── Explicit separation: `SucceedsAt`, `EventuallyEither`, `EventuallyNat`,
  │     `EventuallyValue`, `MonotoneEither`, `PermanentFailure`
  ├── `Either` combinators (`ev-const`, `ev-map`, `ev-ap`, `ev-seq`, `ev-bind-val`, `ev-bind-static`)
  └── `InSig` bridge (`to≤F`, `from≤F`, `EvTCM`, `evTCM-return/map/ap/bind/ifDec`)
        │
        ▼
ContextCompleteness.agda
  ├── `checkWfType` (both `DependentCompleteness` & `Certified` outputs)
  ├── `checkWfSort`, `checkLevelLeq`, `checkSortLeq` (+ 3 permanent sort rejections)
  ├── `checkWfContext`, `checkWfTelescope`, `checkWfTelescopeBounded` (+ Prop-record rejection)
  └── `checkWfDef` (axioms & function bodies, including `Certified` recursive derivations)
        │
        ▼
DeclarationCompleteness.agda
  ├── `checkSPType` & `checkSPTelescope` (syntactic atomic/var/sort fragments + modular `cspGeneral`)
  ├── `checkWfDefRank` (modular `CoveredDefRank` + fuel-free helper)
  ├── `checkWfDatatype`, `checkWfDataConstructor`, `checkWfRecord`
  └── Permanent rejection: `checkWfRecord-rejects-coinductive-eta`
        │
        ▼
DeclarationTableCompleteness.agda
  ├── Scope-preserving table traversals over arbitrary `Singleton α`/`Singleton rα` & embeddings `f`:
  │     `checkAllDatas`, `checkAllDefRanks`, `checkDataCons`, `checkAllCons`,
  │     `checkAllRecs`, `checkAllDefs`, `checkAllDefCalls`
  └── Unconditional empty-signature fragments:
        `computePosRanks-empty-val` (`EventuallyValue`), `checkWfTermination-empty-complete`
        │
        ▼
SignatureCompleteness.agda                SignatureCoverage.agda
  ├── Level A (Modular): `SupportedRawSignature`,      ├── Pure syntax-directed recognizers (no checker calls!):
  │     `checkRawSignature-complete`, `...-nat`        │     `recognizeSimpleSort`, `recognizeSimpleWfType`,
  ├── Level B (Structural): `emptyRawSignature-complete`, │     `recognizeSimpleContext`, `recognizeSimpleTelescope`,
  │     `defOnlyRawSignature-supported`                │     `recognizeSimpleSPType`, `recognizeSimpleSPTelescope`
  ├── Public API: `checkCore-complete`, `accepted-complete`, └── Soundness by construction + fragment completeness
  │     `revision-complete`, `checkedPipeline-complete`,         (`IsSimpleSort`, `IsSimpleSPType`)
  │     `recheck-complete`, `checkSteps-complete`, `checkPipeline-complete`
  └── Failure metatheory: `FailureClass`, `scopeCheck-failure-permanent`,
        `supported-not-permanent-failure`, `recheck-axiom-permanent`
        │
        ▼
DeclarationCompletenessAudit.agda    [15 positive, 10 negative + non-vacuity witnesses]
SignatureCompletenessAudit.agda      [20 positive, 12 negative + non-vacuity witnesses]
```

---

## 2. Stage-by-Stage Verification Status

| # | Production Stage | Function | Status | Main Theorem(s) | Remaining Assumptions / Notes |
|---|---|---|---|---|---|
| 1 | Raw scope checking | `scopeCheckSignature` | Modular + Unconditional empty | `emptyRawSignature-scoped`, `scopeCheck-failure-permanent` | Fuel-independent; general raw scope-checking completeness requires raw well-scopedness predicate |
| 2 | Sort & level subtyping | `checkWfSort`, `checkSortLeq` | Proved + Rejections | `checkWfSort-complete`, `checkSortLeq-complete`, `checkSortLeq-rejects-*` | Uses `DependentCompleteness` & `LevelComparison.Below`; permanent rejections proved unconditionally |
| 3 | Types, contexts & telescopes | `checkWfType`, `checkWfContext`, `checkWfTelescope`, `checkWfTelescopeBounded` | Proved (general + `Certified`) | `checkWfType-complete`, `checkWfType-complete-certified`, `checkWfContext-complete`, `checkWfTelescope-complete`, `checkWfTelescopeBounded-complete` | Covers empty, extend, dependent, let-bound contexts, bounded telescopes, and permanent `Prop`-record `Set`-field rejection |
| 4 | Top-level definitions | `checkWfDef` | Proved (general + `Certified`) | `checkWfDef-complete`, `checkWfDef-complete-certified` | Covers axioms and function bodies; certified variant returns `Certified` derivations via `TypedCheckerCompleteness.Solve.check` |
| 5 | Datatypes | `checkWfDatatype` | Proved | `checkWfDatatype-complete` | Composes parameter telescope, sort, and index telescope completeness |
| 6 | Strict positivity | `checkSPType`, `checkSPTelescope` | Fragment + Modular | `checkSPType-complete`, `checkSPTelescope-complete` | Syntactic atomic/var/sort fragments proved directly; arbitrary reducible/inductive types exposed via `cspGeneral` (see Section 8 on `agda2hs` `case_of_`) |
| 7 | Constructors | `checkWfDataConstructor` | Proved (modular positivity & indices) | `checkWfDataConstructor-complete` | Composes parameter telescope, bounded field telescope, strict positivity, and return-index spine checking |
| 8 | Records | `checkWfRecord` | Proved + Rejection | `checkWfRecord-complete`, `checkWfRecord-rejects-coinductive-eta` | Permanent rejection of coinductive + η-equality records proved unconditionally |
| 9 | Positivity ranks & def ranks | `computePosRanks`, `checkWfDefRank` | Unconditional empty + Modular | `computePosRanks-empty-val`, `checkWfDefRank-complete`, `checkWfDefRank-fuel-free` | Dependent sequencing requires `EventuallyValue` (value constancy across fuel); general rank-computation constancy left as modular interface |
| 10 | Dependent table traversals | `checkAllDatas`, `checkAllDefRanks`, `checkDataCons`, `checkAllCons`, `checkAllRecs`, `checkAllDefs`, `checkAllDefCalls` | Proved (full scope-indexed induction) | `checkAllDatas-complete`, `checkAllDefRanks-complete`, `checkDataCons-complete`, `checkAllCons-complete`, `checkAllRecs-complete`, `checkAllDefs-complete`, `checkAllDefCalls-complete` | Preserves exact `Singleton α` / `Singleton rα` scopes and arbitrary name embeddings `f` (no untyped list conversion) |
| 11 | Size-change termination | `checkWfTermination` | Unconditional empty + Modular | `checkWfTermination-empty-complete`, `checkAllDefCalls-complete` | General SCT graph closure & matrix validity exposed via modular `srsTerm` field; concrete terminating & non-terminating programs verified in audit |
| 12 | Whole-signature & public API | `checkRawSignature`, `checkCore`, `verify`, `Accepted`, `Revision`, `CheckedPipeline` | Modular + Unconditional empty | `checkRawSignature-complete`, `checkRawSignature-complete-nat`, `emptyRawSignature-complete`, `checkCore-complete`, `accepted-complete`, `revision-complete`, `checkedPipeline-complete`, `recheck-complete`, `checkPipeline-complete` | `accepted-complete` builds `Accepted rs fl` directly for all `fl ≥ fl₀`; see Section 8 on `Checked.verify`'s `with ... in eq` |

---

## 3. Eventual-Success & Fuel Composition Model

In `SignatureEventual.agda`, we separate five distinct notions that are NOT interchangeable:

1. **`SucceedsAt m fl`**: `Σ[ v ∈ A ] (m fl ≡ Right v)` — success at one particular fuel budget `fl`.
2. **`EventuallyEither m`**: `Σ[ fl₀ ∈ Fuel ] (∀ fl → fl₀ ≤Fuel fl → SucceedsAt m fl)` — eventual success at every sufficiently large fuel budget.
3. **`EventuallyNat m`**: `Σ[ n ∈ Nat ] (∀ k → n ≤ℕ k → IsRightE (m (fuelOfNat k)))` — explicit natural-number fuel threshold formulation, bridged via `eventuallyEither-to-nat`.
4. **`EventuallyValue m v`**: `Σ[ fl₀ ∈ Fuel ] (∀ fl → fl₀ ≤Fuel fl → m fl ≡ Right v)` — eventual success returning the **exact same computational value `v`** at every `fl ≥ fl₀`.
5. **`MonotoneEither m`** vs **`PermanentFailure m`**: monotonicity across larger budgets (`fl₁ ≤Fuel fl₂ → SucceedsAt m fl₁ → SucceedsAt m fl₂`) versus failure at every fuel budget (`∀ fl → Σ[ err ∈ String ] (m fl ≡ Left err)`).

**Why `EventuallyValue` is required for `checkRawSignature`**:
In `ScopeCheck.checkRawSignature`, `pr ← computePosRanks sig fl` produces a computational value `pr : PosRanks` that is passed into `checkAllDefRanks`, `checkAllCons`, and `checkAllRecs`. If `pr` varied with `fl`, the fuel threshold of the downstream stages could depend on `fl`. We prove formally in `SignatureEventual.agda` (`fuelStamp-eventually` and `fuelStamp-not-constant`) that `EventuallyEither` does **not** imply `EventuallyValue`. Dependent sequencing (`ev-bind-val`) therefore requires `EventuallyValue`, while fuel-independent prefixes (`scopeCheckSignature`) use `ev-bind-static` and non-value-propagating stages compose via `maxF`.

---

## 4. Whole-Signature Completeness Theorems

### Level A — Modular Whole-Signature Completeness

`SupportedRawSignature rs` packages independently meaningful coverage evidence for every declaration in `rs` without assuming `checkRawSignature rs` succeeds:
- `srsSig` & `srsScoped : SC.Scoped.scopeCheckSignature rs ≡ Right srsSig`
- `srsPosRanks` & `srsPosRanksOk : EventuallyValue (computePosRanks rs srsSig) srsPosRanks`
- Per-declaration coverage: `srsDatas` (`CoveredDatatype`), `srsDefRanks` (`CoveredDefRank`), `srsCons` (`CoveredDataConstructor`), `srsRecs` (`CoveredRecord`), `srsDefs` (`CoveredDef`)
- `srsTerm : EventuallyEither (checkWfTermination rs srsSig)`

Main theorems:
```agda
checkRawSignature-complete :
  ∀ {rs : RawSignature} →
  SupportedRawSignature rs →
  EventuallyEither (SC.Scoped.checkRawSignature rs)

checkRawSignature-complete-nat :
  ∀ {rs : RawSignature} →
  SupportedRawSignature rs →
  EventuallyNat (SC.Scoped.checkRawSignature rs)
```

### Level B — Structural Fragments

- **Unconditional empty signature** (zero hypotheses):
  ```agda
  emptyRawSignature-complete :
    EventuallyEither (SC.Scoped.checkRawSignature EmptyRaw.emptyRS)
  emptyRawSignature-complete-nat :
    EventuallyNat (SC.Scoped.checkRawSignature EmptyRaw.emptyRS)
  ```
- **Definition-only signatures** (`defOnlyRawSignature-supported`): automatically discharges `srsDatas`, `srsCons`, and `srsRecs` vacuously over empty scopes.

---

## 5. Public API Completeness (`Reflection.Checked` & `CheckedPipeline`)

- `checkCore-complete` / `checkCore-complete-nat`: direct completeness for `Reflection.checkCore`.
- `accepted-complete` / `accepted-complete-nat`: constructs `Accepted rs fl` for all `fl ≥ fl₀` (and `fuelOfNat k` for all `k ≥ n`).
- `revision-complete`: constructs `Revision base fl pass entry` for all `fl ≥ maxF fl₁ fl₂` whenever original and transformed signatures are supported.
- `steps-complete` & `checkedPipeline-complete`: constructs `Steps fl s fs` and `CheckedPipeline s fl fs` (and hence `Batch` via `toBatch`) whenever `s` and every intermediate `transform f s` along `fs` are supported.
- `recheck-complete`, `checkSteps-complete`, `checkPipeline-complete`: executable API completeness for `recheck`, `checkSteps`, and `checkPipeline` from `EventuallyDep (verify ...)`.

---

## 6. Failure Classification & Permanent Rejection

`FailureClass` lists diagnostic categories. No general classifier of production error strings is proved. The constructors distinguish `ScopeFailure`, `DeclarationFailure`, `PositivityFailure`, `TerminationFailure`, and transient `FuelExhaustion`.

Mechanized permanent-rejection theorems (holding for **all** `fl : Fuel`):
- `scopeCheck-failure-permanent`: `scopeCheckSignature rs ≡ Left err → PermanentFailure (checkRawSignature rs)`
- `supported-not-permanent-failure`: `SupportedRawSignature rs → PermanentFailure (checkRawSignature rs) → ⊥`
- `recheck-axiom-permanent`: `PermanentFailureDep (λ fl → recheck base fl pass (MkRawDefEntry n q a RAxiomDef)) axiom`
- `checkSortLeq-rejects-sset-in-typ`, `checkSortLeq-rejects-inf-in-typ`, `checkSortLeq-rejects-inf-gt`
- `checkWfTelescopeBounded-rejects-set-in-prop-rec`
- `checkWfRecord-rejects-coinductive-eta`

---

## 7. Automatic Syntax-Directed Coverage Generation

`SignatureCoverage.agda` implements pure, decidable, syntax-directed recognizers that **never invoke any production checker** and return `Maybe (Covered...)` evidence directly:
- `recognizeSimpleSort` + completeness `recognizeSimpleSort-complete` on `IsSimpleSort` + `recognized-sort-complete`
- `recognizeSimpleWfType` + `recognized-type-complete`
- `recognizeSimpleContext` + `recognized-context-complete`
- `recognizeSimpleTelescope` + `recognized-telescope-complete`
- `recognizeSimpleSPType` + completeness `recognizeSimpleSPType-complete` on `IsSimpleSPType`
- `recognizeSimpleSPTelescope` + `recognized-spTelescope-complete`

---

## 8. Technical Findings from Read-Only Production Boundaries

Because all existing production checker and reflection files were treated as strictly read-only, we uncovered and documented two concrete Agda 2.8 / `agda2hs` proof-ergonomics findings:

1. **`Haskell.Prim.case_of_` erased equality in `Checkers/Positivity.agda`**:
   `agda2hs`'s `case_of_` has type `(a' : a) → ((a'' : a) → @0 {{ a' ≡ a'' }} → b) → b`. When `Positivity.checkSPTypeCheck` and `Positivity.checkWfDefRank` dispatch on a non-variable expression (`checkNoOccFast pr r ctx u`, `singCong (λ s → getBody s f) rsig`) via `case_of_`, `with`-abstraction fails on abstract terms/signatures because `a'` appears in the extended lambda's erased equality type.
   *Suggested future 2-line cleanup in `Positivity.agda`*: bind `mb` via a `tcmGetBody f` helper (just as `WellFormed.checkWfDef` binds `defn ⟨ defe ⟩ ← tcmGetDefinition f`), which immediately enables abstract-signature `checkWfDefRank-complete` without changing runtime behavior.
2. **`with ... in eq` in `Reflection/Checked.verify`**:
   `Checked.verify` is defined via `with checkCore rs fl in eq`. In Agda 2.8, abstracting `checkCore rs fl` inside a lemma about `verify` cannot simultaneously rewrite the generated `refl` proof argument. We therefore provide direct certificate constructors (`accepted-complete`, `revision-complete`, `checkedPipeline-complete`) directly from `SupportedRawSignature`, plus executable `recheck-complete` / `checkPipeline-complete` parameterized by `EventuallyDep (verify ...)`.
   *Suggested future 2-line cleanup in `Checked.agda`*: factor `verify` through a named `verifyAux` helper to make `verify-complete` directly provable for abstract `rs`.

---

## 9. Audit suites and witnesses

Four additional proofs in `SignatureCompletenessAudit.agda` establish `EventuallyDep (verify rs)` for nonempty signatures. Each proof reduces the executable verifier with a fixed prefix of fuel and an arbitrary remaining budget. The helper `above` uses induction on the prefix to cover every larger budget. These are sufficient bounds. Minimality is open.

| Signature | Sufficient fuel |
|---|---:|
| String constant | 8 |
| Polymorphic identity | 12 |
| Indexed vector datatype | 64 |
| Recursive addition | 64 |

The following numbered audits include checks at specific budgets.

- **`DeclarationCompletenessAudit.agda`** (15 positive, 10 negative):
  - Positive (`P01–P15` + `P15b`): automatic recognition & completeness for `STyp 0`, `SProp 0`, `SSSet 0`, `SInf 0`, `SPropInf 0`, `SSSetInf 0`, `Set₀`, `Prop₀`, `SSet₀`, `Level`, `PTString`, empty & extended contexts, empty & multi-field telescopes, strict-positivity telescopes, `checkSortLeq-complete`, `fuelOfNat`/`fuelToNat` round-trip, and the `fuelStamp` separation witness.
  - Negative (`N01–N10`): permanent rejections for `SSet₀ ≤ Set₀`, `Setω₀ ≤ Set₀`, `Setω₂ ≤ Setω₁`, `Set₀` field in `Prop` record, coinductive + η record (on an actual scope-checked signature), plus `Nothing` rejections in `SignatureCoverage` for non-canonical sorts, `Set₀ : Set₀`, mismatched `Setω`, `CtxLet`, and `TApp`.
- **`SignatureCompletenessAudit.agda`** (20 positive, 12 negative):
  - Positive (`P16–P35`): unconditional `emptyRawSignature-complete` / `accepted-complete`, axiom, constant, monomorphic `idStr`, polymorphic `id`/`const`/`compose`, `let`-expression, multi-definition reference, `Bool` + `not` (`RCase`), recursive `Nat`, parameterized `Option`, 2-parameter `Pair`, indexed `Vec`, indexed `Fin`, ordinary `Box` & dependent `Sigma` records, universe-polymorphic `uId`, computed universe `uMax` (`a ⊔ b`), terminating recursive `add`, and public API (`verify`, `recheck`, `checkPipeline`, multiple fuel budgets `32` and `80`).
  - Negative (`N11–N22`): permanent scope failures (`RVar 5`, `RDef 99`, `RData 7`) via `scopeCheck-failure-permanent`, Type-in-Type, wrong function body, invalid universe level, wrong constructor return index, coinductive + η record, `Prop` record with `Set₀` field, non-strictly-positive datatype, non-terminating `loop`, and transient fuel exhaustion (`fuelOfNat 0` vs `budget32`) + `recheck-axiom-permanent`.

---

## 10. Next Research Directions

1. **General `computePosRanks` constancy (`EventuallyValue`)**: prove that for acyclic or bounded-rank signatures, `computePosRanks` returns a fuel-independent `PosRanks` once `fl` exceeds the reduction depth of constructor/record field types.
2. **General SCT termination completeness**: connect `SignatureTermination.agda` to `checkWfTermination` to discharge `srsTerm` structurally for non-recursive and structurally recursive definitions.
3. **Raw scope-checking completeness**: define a raw well-scopedness predicate `RawWellScoped rs` and prove `RawWellScoped rs → IsRight (scopeCheckSignature rs)`.
4. **Expanded automatic coverage**: extend `SignatureCoverage` from atomic types to dependent Pis, lambdas, applications, and simple inductive datatypes.
5. **Production cleanups (optional, on main branch)**: apply the two 2-line refactors in `Positivity.agda` (`tcmGetBody`) and `Checked.agda` (`verifyAux`) noted in Section 8.
