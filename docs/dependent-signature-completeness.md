# Dependent Datatype, Indexed Family, and Recursive Program Verification Completeness (C05)

This document summarizes **Task C05** on branch `feat/dependent-signature-completeness` in `terminating-agda-core`.
Building on C01 (modular signature checker completeness), C02 (structural signature completeness), C03 (general positivity convergence and call-graph completeness), and C04 (source-level structural recursion completeness), C05 replaces manually constructed declaration-level coverage evidence with reusable structural metatheory for **parameterized datatypes, indexed families, dependent constructors, dependent case/branch elimination, parameterized and dependent records, and recursive dependent programs**, culminating in mechanized completeness all the way through `checkRawSignature` and the public `verify` function.

---

## 1. End-to-End Verification Pipeline

```text
  Raw dependent declarations (RawSignature)
               │
               ▼  RawScopeCompleteness (C02)
  Scoped dependent signature (Signature)
               │
               ▼  DependentTelescopeCompleteness (Part I)
  StructuralTel / StructuralBoundedTel → CoveredTelescope / CoveredTelescopeBounded
               │
               ▼  ParameterizedDatatypeCompleteness (Part II) & IndexedDatatypeCompleteness (Part IV)
  StructuralParDatatype / StructuralIndexedDatatype → CoveredDatatype
               │
               ▼  ParameterizedPositivityCompleteness (Part III)
  NoOccStruct / SPStruct / NestedSPStruct → CoveredSPType / CoveredSPTelescope (zero cspGeneral!)
               │
               ▼  DependentConstructorCompleteness (Part V) & IndexedDatatypeCompleteness (Part IV)
  StructuralParCon / StructuralIndexedCon + CoveredConIndices → CoveredDataConstructor
               │
               ▼  DependentRecordCompleteness (Part VII)
  StructuralRecord → CoveredRecord + checkProj-same
               │
               ▼  DependentCaseCompleteness (Part VI)
  branch-nonIndexed / branch-indexed-solved / branch-absurd-unify
               │
               ▼  GeneralTermEvidence (Part VIII: Acyclic | SourceRec | StructRec | LexRec | PhaseRec)
  DependentStructuralSignature / DependentRecursiveSignature
               │
               ▼  dependent-signature-complete
  EventuallyEither (SC.Scoped.checkRawSignature rs)
               │
               ▼  dependent-verify-complete / dependentRecursive-verify-complete
  EventuallyDep (verify rs)

  Separate recheck theorem, given coverage for both extensions
  (original entry and rewritten entry)
  EventuallyDep (λ fl → recheck base fl f entry)
```

---

## 2. Minimal Production Checker Refactor (`Checkers/Positivity.agda`)

One minimal, behavior-preserving refactor was made to `src/Agda/Core/Checkers/Positivity.agda` (+9/-5 lines):
- Extracted `checkNoOccCheckFast` from `checkNoOcc` (an exact mirror of C02's `checkSPTypeCheckFast` in the same file).
- **Why**: `checkNoOcc` previously used `case checkNoOccFast ... of`, whose `agda2hs` erased equality `{{@0 x ≡ y}}` blocked `with`-abstraction in metatheory proofs. Extracting `checkNoOccCheckFast` preserves exact runtime behavior and `agda2hs` Haskell extraction while enabling `checkNoOcc-noOccStruct-complete` in 3 lines — completely eliminating the operational `cspGeneral` escape hatch for all `NoOccStruct`, `SPStruct`, and `NestedSPStruct` constructor fields.

No changes were made to `Checkers/TypeCheck.agda`, `Checkers/Unifier.agda`, foundational typing, conversion, substitution, reduction, normalization, compiler, reflection, or C01–C04 proof modules.

---

## 3. Reusable Metatheory Modules (Parts I–VIII, XI, XIII)

| Module | Part | Key Theorems & Definitions |
|---|---|---|
| `DependentTelescopeCompleteness.agda` | I | Atomic `Infers`/`Checks` combinators; `CoveredSort` & `CoveredWfType` combinators (`covWfSet0/1/L`, `covWfVarSet0/L`, `covWfData0/L`, `covWfRec0`, `covWfPi00/01/10/11`); `CoveredSortLeq` combinators; `StructuralTel → CoveredTelescope` (`checkWfTelescope-structural-complete`); `StructuralBoundedTel → CoveredTelescopeBounded` (`checkWfTelescopeBounded-structural-complete`); reusable parameter templates (`parTel-oneSet0`, `parTel-twoSet0`, `parTel-set0AndEl`, `parTel-set0AndFamily`). |
| `ParameterizedDatatypeCompleteness.agda` | II | `StructuralParDatatype`, `structuralParDatatype-to-covered`, `checkWfDatatype-par-complete`; `StructuralParCon`, `structuralParCon-to-covered`, `checkWfDataConstructor-par-complete`. |
| `ParameterizedPositivityCompleteness.agda` | III | `checkNoOcc-noOccStruct-complete`, `checkNoOccTermS-noOccStructS-complete`; `spStruct-to-evSPCheck`, `spStruct-to-covered`, `spStructTel-to-covered`; `NestedSPStruct` / `NestedSPParStruct` / `NestedSPStructTel` (`nspsDataNested`, `nspsRecNested`, `nspsPi`) + `nestedSPStruct-to-covered` + `nestedSPStructTel-to-covered` (covers `Rose A = rose A (List (Rose A))`); permanent negative rejection `checkNoOccWhnf-rejects-negative-data`. |
| `IndexedDatatypeCompleteness.agda` | IV | `StructuralIndexedDatatype`, `structuralIndexedDatatype-to-covered`, `checkWfDatatype-indexed-complete`; return-index combinators (`ixStep-var`, `ixStep-dataCon`, `ixStep-lit`, `two-conIndices-covered`); `StructuralIndexedCon`, `structuralIndexedCon-to-covered`, `checkWfDataConstructor-indexed-complete`. |
| `DependentConstructorCompleteness.agda` | V | `checkDataCon-same`, `checkDataCon-conv`, `checkDataCon-nullary`, `checkRecCon-same`, `checkRecCon-conv`; spine combinators (`spine-var`, `spine-set0`, `spine-data0`). |
| `DependentCaseCompleteness.agda` | VI | `NotDataCon` + `var-reduces-self` for neutral scrutinees; `branch-nonIndexed` (parameterized `BBranch`), `branch-indexed-solved` (indexed `BBranch` via `UnifySolved`), `branch-absurd-unify` (indexed impossible `BAbsurd` via `UnifyAbsurd`). |
| `DependentRecordCompleteness.agda` | VII | `StructuralRecord`, `structuralRecord-to-covered`, `checkWfRecord-structural-complete`; `checkProj-same`. |
| `DependentSignatureCompleteness.agda` | VIII | `PosRankEvidence` (`preGeneral` \| `preValue`); `GeneralTermEvidence` (`dteAcyclic`, `dteSourceRec`, `dteStructRec`, `dteLexRec`, `dtePhaseRec`) + `generalTermEvidence-complete`; `DependentStructuralSignature`, `dependent-to-supported`, `dependent-signature-complete`, `dependent-verify-complete`, `dependent-recheck-complete`; `DependentRecursiveSignature`, `dependentRecursive-to-sourceRecursive`, `dependentRecursive-to-graphStructural`, `dependentRecursive-to-dependent`, `dependentRecursive-verify-complete`. |
| `DependentSignatureCoverage.agda` | XI | Sound **and complete** proof-producing recognizers `recognizeNoOccStruct` (`-complete`), `recognizeSPStruct` (`-complete`), `recognizeSPStructTel` (`-complete`), `recognizeNestedSPStruct` (`-complete`), `recognizeNestedSPStructTel` (`-complete`); positive-fragment recognizers `recognizeCoveredSort`, `recognizeSimpleStructuralTel`, `recognizeSimpleIndexedDatatype`. |
| `DependentFuelBound.agda` | XIII | Constant fuel bound `fuelOfNat 1` for `checkNoOcc` (`checkNoOcc-fuel-one`) and `checkNoOccTermS` (`checkNoOccTermS-fuel-one`) on all `NoOccStruct`/`NoOccStructS`; syntactic depth bounds `spStructDepth` (`checkSPType-fuel-bound`) and `nestedSPDepth` (`checkNestedSP-fuel-bound`); `CertifiedDependentBudget` (`certifiedDependentBudget-from-dss`, `certifiedDependentBudget-from-drs`, `certifiedDependentBudget-mono`). |

---

## 4. Audit Suites & Program Coverage (Parts IX, X, XII)

### Positive Regression Suites (72 verified properties across 11 audit modules)

1. **`ParameterizedProgramAudit.agda`** (P01–P18 — **6 parameterized datatypes** through `verify`):
   - `Maybe A` + `maybeElim` (higher-order eliminator)
   - `Either A B` (2 parameters)
   - `Pair A B` + `pairFst` + `pairSnd`
   - `List A` + `polyId` + `singletonList`
   - `Tree A` (binary branching recursive datatype)
   - `Rose A = rose A (List (Rose A))` (nested strictly positive datatype via `nspsDataNested`, zero `cspGeneral`!)
2. **`DependentRecordAudit.agda`** (P19–P30 — **4 parameterized & dependent records** through `verify`):
   - `Wrap A` + `mkWrap` + `unWrap` (parameterized record with projection)
   - `Product A B` (2-parameter record)
   - **`Sigma (A : Set₀) (B : A → Set₀)`** + `mkSigma` + `sigFst` + `sigSnd` (genuinely dependent record with dependent second projection `sigSnd : ... → B (sigFst p)`)
   - `Endo A` (record with function-valued field `A → A`)
3. **Indexed Datatype Families** (P31–P45 — **5 indexed datatype families** through `verify`, sharing raw builders and `chkLam00/10/11` combinators in **`IndexedRawBuilders.agda`**):
   - **`IndexedProgramAudit.agda`** (P31–P33): `Fin : Nat → Set₀` + recursive `finToNat : (n : Nat) → Fin n → Nat` (through `DependentRecursiveSignature → verify`)
   - **`IndexedVecAudit.agda`** (P34–P36): `Vec (A : Set₀) : Nat → Set₀` + `vhead : (A : Set₀) → (n : Nat) → Vec A (suc n) → A` with impossible `RBAbsurd 0` branch (through `DependentStructuralSignature → verify`)
   - **`IndexedEqAudit.agda`** (P37–P39): `Eq (A : Set₀) (x : A) : A → Set₀` + `eqRefl` + dependent `eqSym : (A : Set₀) → (x y : A) → Eq A x y → Eq A y x` (through `DependentStructuralSignature → verify`)
   - **`IndexedFamilyAudit.agda`** (P40–P45): Multi-index `Le : Nat → Nat → Set₀` (`leZero`, `leSuc`) and dependent-index `DepIx (A : Set₀) : (n : Nat) → Vec A n → Set₀` (`depNil : DepIx A zero vnil`)
4. **Polymorphic Recursive Programs** (P55–P66 — **4 polymorphic recursive programs** through `DependentRecursiveSignature → verify`):
   - **`DependentRecursiveAudit.agda`** (P55–P60): `polyLength : (A : Set₀) → List A → Nat` and compositional `append : (A : Set₀) → List A → List A → List A`
   - **`DependentRecursiveAudit2.agda`** (P61–P63): `mapList : (A B : Set₀) → (A → B) → List A → List B`
   - **`DependentRecursiveAudit3.agda`** (P64–P66): `add` + `treeSizePoly : (A : Set₀) → Tree A → Nat` (multi-def recursive signature with helper call and two recursive calls)
5. **C04 Termination-Only Promotions** (P67–P81 — **5 C04 programs promoted to full public `verify`**):
   - **`C04PromotionAudit.agda`** (P67–P75): `length` (over `NatList`, via `dteSourceRec`), `treeSize` (calling `add`, via `dteSourceRec`), `altMutual` (alternating decreasing args `(0, 1)`, via `dteSourceRec`)
   - **`C04PromotionAudit2.agda`** (P76–P81): **`lexRec`** (Ackermann-style 2-component lexicographic recursion, via `dteLexRec`!) and **`weakStrict`** (weak-then-strict mutual recursion, via `dtePhaseRec`!)

### Negative & Adversarial Regression Suite (`DependentRejectionAudit.agda`, 36 properties, N01–N36)

The concrete column tests `Left` at a chosen fuel. This alone leaves the cause of failure open, including fuel exhaustion. N33–N35 also check the precise cycle error.

| Category | Range | Permanent Scope Rejection | Concrete `verify` Rejection | Witness Impossibility / Recognizer Rejection |
|---|---|---|---|---|
| A. Parameters | N01–N06 | N01–N04 (arity, out-of-scope) | N05–N06 (ill-typed arg, sort mismatch) | — |
| B. Indices | N07–N14 | N07–N10 (arity, out-of-scope) | N11–N14 (ill-typed ix, dep ix mismatch, body mismatch) | — |
| C. Positivity | N15–N19 | — | N15–N18 (direct, parameterized, double, nested negative) | N19 (`¬ NoOccStruct` & `recognizeNoOccStruct ≡ Nothing`) |
| D. Case & Branches | N20–N28 | N20–N24 (unknown data, dup/missing branch, out-of-scope) | N25–N28 (bad `RBAbsurd`, branch/scrutinee type mismatch) | — |
| E. Records | N29–N32 | N29–N31 (unknown rec/proj, arity) | N32 (record field sort exceeds declared sort) | — |
| F. Recursion | N33–N36 | — | N33–N35 (non-decreasing `Nat`, increasing `Nat`, non-decreasing `Vec`) | N36 (`recognizeSourceRecDefs ≡ Nothing` on `badVec`) |

---

## 5. Capability Matrix & Distinction of Formal Guarantees

| Feature | Structural Metatheory | Recognizer | Fuel evidence | End-to-End `verify` Audit |
|---|---|---|---|---|
| Parameterized datatypes | `StructuralParDatatype`, `StructuralParCon` | `recognizeSimpleIndexedDatatype` | Positivity stages only | 6 families (`Maybe`, `Either`, `Pair`, `List`, `Tree`, `Rose`) |
| Indexed families & dependent indices | `StructuralIndexedDatatype`, `StructuralIndexedCon`, `CoveredConIndices` | `recognizeSimpleIndexedDatatype` | Positivity stages only | 5 families (`Fin`, `Vec`, `Eq`, `Le`, `DepIx`) |
| Strict & nested positivity | `NoOccStruct`, `SPStruct`, `NestedSPStruct` (zero `cspGeneral`) | Complete (`-complete`) | `1`, `spStructDepth`, `nestedSPDepth` | All 11 datatypes incl. `Rose` |
| Dependent records & projections | `StructuralRecord`, `checkProj-same` | — | Erased certificate | 4 records incl. dependent `Sigma` |
| Dependent case & impossible branches | `branch-nonIndexed`, `branch-indexed-solved`, `branch-absurd-unify` | — | Erased certificate | `vhead` (`RBAbsurd 0`), `eqSym`, `finToNat` |
| Source/Lex/Phase recursion | `GeneralTermEvidence` (`dteAcyclic`, `dteSourceRec`, `dteLexRec`, `dtePhaseRec`) | `recognizeSourceRecDefs` (C04 source fragment only) | Erased certificate | 10 recursive programs through `verify` (`finToNat`, `polyLength`, `append`, `mapList`, `add`+`treeSizePoly`, `length`, `treeSize`, `altMutual`, `lexRec`, `weakStrict`) |

The depth bounds apply to the supported positivity checks. The two whole-signature budget constructors in `DependentFuelBound` are erased and use eventual success. C05 does not derive a runtime estimator for complete signatures.

### Scope of the proofs

- **Checker completeness (proved here)**: If a `RawSignature` satisfies `DependentStructuralSignature` (or `DependentRecursiveSignature`), there exists a finite fuel budget `fl₀` such that for every `fl ≥ fl₀`, `SC.Scoped.checkRawSignature rs fl` and `verify rs fl` succeed. The latter produces `Accepted rs fl`.
- **Checker soundness (existing kernel metatheory)**: A successful `checkRawSignature` returns a signature with a `WfFullSignature` derivation. The public verifier packages this evidence in `Accepted`. These are intrinsic `WfFullSignature` derivations in Agda Core's typing, positivity, and termination rules.
- **Remaining limitations**:
  - C05 does not prove semantic strong normalization, logical consistency, or completeness for arbitrary conversion/unification problems outside the structurally covered fragment.
  - Per-definition body typing (`CoveredDef`) on complex dependent case bodies is discharged either compositionally via `DependentCaseCompleteness` / `NeutralCompleteness` or by open-fuel monotonicity witnesses (`chkLam00/10/11` + `EC.eliminate`).
  - The committed vector audit covers `vhead`. There are no committed witnesses here for `vtail`, `vecToList`, `vmap` or `vlookup`. Future work can test concrete fuel first, then investigate whether explicit context swaps (`RSwapSeq`) help construct `IndexSolution` evidence for general fuel.
