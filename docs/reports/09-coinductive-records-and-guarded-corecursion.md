# Report 09 — Coinductive Records & Unified Size-Change Guarded Corecursion (Iteration 10)

## 1. Motivation & MetaRocq Alignment

In **MetaRocq**, coinductive types and productive corecursion are represented via `CoInductive` blocks and `CoFix` terms with a syntactic guardedness condition. In **Agda**, coinductive types are idiomatically formulated via **`coinductive` records and copattern matching** (Abel–Pientka–Thibodeau–Setzer, POPL 2013), paired with **Agda's unified Size-Change Principle + Guardedness checker** (Abel–Altenkirch / Wahlstedt).

Iteration 10 brings full, formally certified coinductive records and guarded corecursion into **Agda Core** across all three verification tiers, while keeping the Trusted Theory Base (TTB) remarkably small and unified.

---

## 2. Theory & TTB Formalization

### 2.1 Coinductive Records & Decidability of Conversion (`recCoinductive`)

In [`Syntax/Signature.agda`](../../src/Agda/Core/Syntax/Signature.agda) and [`Raw.agda`](../../src/Agda/Core/Raw.agda), `Record rn` and `RawRecEntry` gain a boolean flag `recCoinductive : Bool` (`rawRecCoinductive : Bool`).

**No-η Soundness Rule** ([`Rules/WellFormed.agda`](../../src/Agda/Core/Rules/WellFormed.agda), `WfRecord`):
```agda
@0 (not (recCoinductive rt && recEta rt)) ≡ True
```
If a coinductive record (e.g., `Stream A`) were permitted η-equality (`CRecEta`), comparing two neutral streams `s1 ≅ s2 : Stream A` would recursively η-expand `tail s1 ≅ tail s2 : Stream A` ad infinitum, breaking decidability of conversion. Enforcing `not (recCoinductive && recEta)` inside `WfRecord` (checked in Tier 1 `Checkers/WellFormed.agda`, Tier 2 `Verify.hs`, and Tier 3 native Agda) eliminates this soundness/decidability hazard permanently.

Note that **mutual strict positivity** (`PosRanks` + `SPRec` + `SPData`, Iteration 9) already handles both self-referential coinductive records (`Stream A`) and mixed inductive-coinductive blocks (`Colist A` / `Colist' A`), while still rejecting negative coinductive records (`record BadCo where coinductive; field f : BadCo → Bool`).

### 2.2 Unified Inductive + Coinductive Size-Change Principle (`Rules/Termination.agda`)

Rather than bolting on a separate ad-hoc syntactic productivity checker (which famously breaks on mixed inductive/coinductive recursion!), we unify **inductive termination** and **coinductive productivity** into our existing tropical Size-Change Principle (`Order = OLt | OLe | OUn`) by adding **one implicit guardedness coordinate (row 0 / column 0)** to every call matrix:

For a call from function $f$ (arity $a$) to function $g$ (arity $b$) occurring in a guard context `gd : Order` with argument size rows $r_1, \dots, r_b \in \text{Order}^a$, the augmented $(b + 1) \times (a + 1)$ call matrix is:
$$M = \begin{pmatrix} \text{gd} & \text{OUn} & \cdots & \text{OUn} \\ \text{OUn} & & r_1 & \\ \vdots & & \vdots & \\ \text{OUn} & & r_b & \end{pmatrix}$$

**Guardedness Order Semantics**:
- **`OLt` (guarded / productive)**: the call occurs under at least one `coinductive` record constructor `TRecCon rn` with NO destructor above it.
- **`OLe` (guard-preserving / neutral)**: the call occurs in tail/constructor position (`PLBody`, `TLam`, `TDataCon`, inductive `TRecCon`, `TCase` branches, `TLet` body, `TAnn` term), with neither a coinductive guard nor a destructor above it.
- **`OUn` (guard-destroyed / unguarded)**: the call occurs under a destructor (`TProj`, `TApp` head or argument, `TCase` scrutinee, `TLet` bound term, or type/sort expression).

**Crucial Guard-Step Rule (`guardStep`)**:
```agda
guardStep : Bool → Order → Order
guardStep True  OLe = OLt   -- guard-preserving context enters coinductive constructor -> GUARDED!
guardStep True  OLt = OLt   -- already guarded -> stays GUARDED!
guardStep True  OUn = OUn   -- under a destructor -> CANNOT rescue guard!
guardStep False g   = g     -- non-coinductive record preserves current guard!
```

### 2.3 Why This Unification Is Sound on Subtle Counterexamples

Because the guard coordinate composes under the **exact same** tropical semiring (`compOrder` / `mulMat` / `isClosedGraph` / `isTerminatingGraph`) with **zero changes** to graph closure or diagonal checking:

| Pattern | Call Matrix / Composition | Diagonal Check | Result |
| --- | --- | --- | --- |
| `zeros = { 0, zeros }` (0-arity guarded) | `[[OLt]]` | `M[0][0] = OLt` | **ACCEPTED** ✅ |
| `loop0 = loop0` (0-arity unguarded) | `[[OLe]]` | `M[0][0] = OLe` | **REJECTED** ✅ |
| `natsFrom n = { n, natsFrom (suc n) }` | `[[OLt, OUn], [OUn, OUn]]` | `M[0][0] = OLt` | **ACCEPTED** ✅ |
| `alt01 → alt10 → alt01` (mutual guarded) | `[[OLt]] ∘ [[OLt]] = [[OLt]]` | `M[0][0] = OLt` | **ACCEPTED** ✅ |
| `dropAndRepeat` (inductive `suc n → n` + guarded `zero → zero`) | `M1=[OLe,OLt]`, `M2=[OLt,OLe]`, `M1∘M2=[OLt,OLt]` | All idempotents have `OLt` | **ACCEPTED** ✅ |
| `badTail = { 0, tail badTail }` (projection kills guard) | `TProj` sets `gd = OUn` → `[[OUn]]` | No `OLt` | **REJECTED** ✅ |
| `badInd = { 0, badInd }` (`IndStream` non-coinductive) | `guardStep False OLe = OLe` → `[[OLe]]` | No `OLt` | **REJECTED** ✅ |
| `evil 0 = { 0, evil 1 }; evil (suc n) = tail (evil n)` | `M2=[OLt,OUn]`, `M1=[OUn,OLt]`, **`M1∘M2=[OUn,OUn]`** | `M1∘M2` has NO `OLt`! | **REJECTED** ✅ |
| `evilUnbox = { unbox { evilUnbox } }` | `TProj` sets `OUn`; inner `guardStep True OUn = OUn`! | `[[OUn]]`, no `OLt` | **REJECTED** ✅ |

Notice especially `evil` and `evilUnbox`:
- `evil` is the classic mixed-induction/destruction trap (`tail (evil 0) → evil 1 → tail (evil 0) → ...`), automatically refuted by `M1 ∘ M2 = [[OUn, OUn], [OUn, OUn]]` in the transitive closure!
- `evilUnbox` attempts to smuggle an inner coinductive constructor beneath a destructor `TProj`, refuted because `guardStep True OUn = OUn` never rescues a destroyed guard!

---

## 3. Haskell Front-End (`ToCore.hs`) Copattern Upgrades

Testing real Agda copattern definitions uncovered two important `ToCore.hs` improvements:

1. **Leading Value-Argument Counting (`getClauseArgCount` / `isProjPat`)**:
   In Agda copattern clauses such as `head (repeat {A} x) = x` and `head zeros = 0`, `I.namedClausePats` includes trailing `I.ProjP` copatterns alongside value patterns. Counting only leading non-`ProjP` patterns fixes `unnestPiWithTypes` for all copattern functions (including 0-argument corecursive definitions like `zeros`, `alt01`, `alt10`), while `CC.Done xs body` handles any post-copattern lambda arguments (`extra = max 0 (length xs - lhsCount)`).
2. **Exact Instantiated Field Motives in Copattern Branches (`CC.projPatterns`)**:
   Previously, `clauseToCore` passed the enclosing record type `ty` (e.g. `Colist a A`) into every copattern branch. When a copattern branch contained a `TCase` (such as `force (fromList xs) = case xs of ...`), the `TCase` received `Colist a A` as its motive instead of the field's true type `Colist' a A`! We now store `recFullTel :: I.Telescope` in `RecInfo`, instantiate the record's field telescope with `parsTermS` (and substitute earlier field terms via `Core.substTop` for dependent record copatterns!), passing each field's exact `fieldTy` into `clauseToCore`.

---

## 4. Verification Results

1. **Agda & `agda2hs` Build**:
   - **37/37** Agda modules checked and compiled cleanly via `make clean-lib && make lib`.
   - `cabal build --constraint="Agda -debug" all` succeeded with **0 errors, 0 warnings**.
2. **Expanded Cabal Test Suite (`test-hs/Main.hs`) — 52/52 PASS** (8 new coinduction/guardedness tests):
   - `[PASS] positive: coinductive Stream + zeros, natsFrom, mutual alt01/alt10`
   - `[PASS] negative T1: coinductive record with eta=True rejected`
   - `[PASS] negative T1: unguarded corecursion bad = bad rejected`
   - `[PASS] negative T1: projection-destroyed guard badTail rejected`
   - `[PASS] negative T1: inductive record cannot guard corecursion`
   - `[PASS] negative T1: mixed induction/destruction counterexample evil rejected`
   - `[PASS] negative T1: destructor-above-coinductive-ctor evilUnbox rejected`
   - `[PASS] forged T2: badTail claiming guarded [[OLt]]`
3. **Formal Agda Unit Tests — 6/6 PASS**:
   - `Tests.agda`, `TestEtaRecordsUnit.agda`, `TestProjection.agda`, `TestProjectionNeutral.agda`, `TestWellFormed.agda`, `TestScopeCheck.agda`.
4. **End-to-End `test/Coinduction.agda` (27 defs, 5 datatypes, 2 coinductive records)**:
   - Covers universe-polymorphic `Stream`, `zeros`, `repeat`, `natsFrom`, `mapStream`, `zipWith`, mutual `alt01`/`alt10`, `take`, mixed inductive-coinductive `Colist`/`Colist'`, `fromList`, `repeatColist`, `takeColist` (`with force xs`), mixed `dropAndRepeat`, and 7 `refl` computational proofs (`testZeros`, `testNats`, `testZip`, `testAlt`, `testColist`, `testFromList`, `testDropRep`).
   - **Tier 1 (Agda-verified kernel)**: PASS.
   - **Tier 2 (Independent Haskell validator `Verify.hs`)**: PASS.
   - **Tier 3 (Zero-trust standalone native Agda certificate `/tmp/CertCoinduction.agda`)**: `verified = refl` verified directly by Agda in **9.27s**!
5. **Full `test/*.agda` Regression Sweep — 18/18 terminating/productive files PASS Tiers 1 & 2** (with `PatternMatch.agda` remaining properly rejected!).
