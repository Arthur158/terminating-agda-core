# Agda Core — External Corpus Compatibility Matrix, Differential Testing & Performance Benchmarks

All measurements below were collected on `x86_64-linux` (`ghc-9.10.3 -O1`, Agda 2.8.0 inside `nix develop`, `unset GHCRTS`, 45s per-module timeout) using `/usr/bin/time -f "TIME=%es RSS=%MKB"`.

---

## 1. Iteration 28 Performance Engineering: Proved Syntactic-Equality Fast Path

In [`src/Agda/Core/Checkers/Converter.agda`](../src/Agda/Core/Checkers/Converter.agda), we added a **100% proved, zero-postulate syntactic-equality fast path** (`synEqPrimType`, `synEqSort`, `synEqType`, `synEqTerm`, `synEqTermS : ... → Maybe (Erase (u ≡ v))`) wired into `checkLevelLeqF`, `convSortsF`, `convertTypeCheck`, `convertTypeTermCheck`, and `convertTermCheck` (directly emitting `LLRefl`, `CSortRefl`, `CTypeRefl`, `CTRefl`, `CRefl`), together with an `isNeutralHead` guard avoiding wasted `tryTCM (convertNeutral ...)` backtracking on non-neutral heads (`TPi`, `TData`, `TRec`, `TSort`, `TLevel`, `TPrimTy`, `TDataCon`, `TRecCon`).

### Before vs. After Optimization (`TypeTopology` + `agda-stdlib` + `PLFA`)

| Module | Defs / Data / Rec | Before Time | After Time | Speedup | Before Peak RSS | After Peak RSS | Memory Saved |
|---|---:|---:|---:|---:|---:|---:|---:|
| `TypeTopology/MLTT/Bool.lagda` | 184 / 6 / 3 | 29.25s | **28.75s** | 1.02× | 80.8 MB | **69.6 MB** | **-14%** |
| `TypeTopology/MLTT/Spartan.lagda` | 167 / 5 / 2 | 27.24s | **27.21s** | 1.00× | 69.0 MB | **63.1 MB** | **-9%** |
| `TypeTopology/UF/Base.lagda` | 289 / 5 / 2 | 43.63s | **31.86s** | **1.37× (-27%)** | 490.9 MB | **204.4 MB** | **-58% (2.4× less)** |
| `TypeTopology/UF/Subsingletons.lagda` | 394 / 5 / 2 | TIMEOUT (>45s) | **37.22s (PASS)** | **>1.21×** | — | **190.8 MB** | Unblocked! |
| `TypeTopology/UF/Hedberg.lagda` | 433 / 5 / 2 | TIMEOUT (>45s) | **40.86s (PASS)** | **>1.10×** | — | **194.4 MB** | Unblocked! |
| `agda-stdlib/Data/Unit/Base.agda` | 0 / 0 / 1 | 4.53s | **4.53s** | 1.00× | 51.7 MB | **51.8 MB** | ~0% |
| `agda-stdlib/Function/Base.agda` | 37 / 0 / 1 | 4.61s | **4.63s** | 1.00× | 59.2 MB | **58.2 MB** | -2% |
| `agda-stdlib/Data/Sum/Base.agda` | 49 / 1 / 1 | 6.14s | **6.11s** | 1.00× | 58.9 MB | **56.9 MB** | -3% |
| `agda-stdlib/Data/Product/Base.agda` | 67 / 0 / 2 | 7.67s | **7.65s** | 1.00× | 68.7 MB | **60.8 MB** | **-11%** |
| `PLFA/part1/Equality.lagda.md` | 43 / 5 / 1 | 4.64s | **4.61s** | 1.01× | 61.5 MB | **56.6 MB** | **-8%** |

---

## 2. External Corpus Compatibility Matrix (Stage-by-Stage)

| Corpus & Module | Frontend Translation | Tier 1 (Agda Kernel) | Tier 2 (Indep. Verifier) | Erasure (T1 + T2) | Failure Stage / Diagnosis |
|---|---|---|---|---|---|
| `TypeTopology/MLTT/Bool.lagda` | PASS | PASS (184 defs) | PASS | PASS | — |
| `TypeTopology/MLTT/Spartan.lagda` | PASS | PASS (167 defs) | PASS | PASS | — |
| `TypeTopology/UF/Base.lagda` | PASS | PASS (289 defs) | PASS | PASS | — |
| `TypeTopology/UF/Subsingletons.lagda` | PASS | PASS (394 defs) | PASS | PASS | — |
| `TypeTopology/UF/Hedberg.lagda` | PASS | PASS (433 defs) | PASS | PASS | — |
| `TypeTopology/UF/Equiv.lagda` | PASS | TIMEOUT (45s) | — | — | Needs larger timeout / sharing evaluator |
| `TypeTopology/UF/Univalence.lagda` | Partial | — | — | — | Translation failure on `Univalence-gives-PropExt` (higher-order axiom/postulate interaction) |
| `TypeTopology/CantorSchroederBernstein/CSB.lagda` | — | TIMEOUT (45s) | — | — | Large transitive import closure (>45s) |
| `agda-stdlib/Data/Unit/Base.agda` | PASS | PASS | PASS | PASS | — |
| `agda-stdlib/Function/Base.agda` | PASS | PASS (37 defs) | PASS | PASS | — |
| `agda-stdlib/Data/Sum/Base.agda` | PASS | PASS (49 defs) | PASS | PASS | — |
| `agda-stdlib/Data/Product/Base.agda` | PASS | PASS (67 defs) | PASS | PASS | — |
| `agda-stdlib/Data/Empty.agda` | Partial | — | — | — | `⊥-elim` / `⊥-elim-irr` (`@0` / `.` irrelevance modality in `Data.Empty.Polymorphic`) |
| `agda-stdlib/Data/Nat/Base.agda` | Partial | — | — | — | Pulls in `Data.Empty` (`⊥-elim-irr`) + `BUILTIN NATURAL` primitives |
| `PLFA/part1/Equality.lagda.md` | PASS | PASS (43 defs) | PASS | PASS | — |
| `PLFA/part1/Naturals.lagda.md` | Partial | — | — | — | Imports `agda-stdlib` `Data.Empty` (`⊥-elim-irr`) + `BUILTIN NATURAL` |

---

## 3. Differential Runtime Testing (Agda vs. Verified Extracted Haskell `--emit-haskell`)

Using `agda-core --emit-haskell`, we extracted `test/RealWorldSuite.agda`, `test/ErasedQty.agda`, and `test/IndexedDatatypes.agda` through the full verified pipeline (Tier 1 kernel → Tier 2 independent verifier → Tier 1 + Tier 2 erasure & `@0` verification → 3-pass `λ□` optimizer → Haskell emission), compiled with `ghc -O1`, and executed against Agda's expected values:

| Module & Function | Input | Agda Expected | Extracted Haskell Output | Status |
|---|---|---|---|---|
| `RealWorldSuite.sort` (verified insertion sort) | `[3, 1, 4, 1, 5]` | `[1, 1, 3, 4, 5]` | `[1, 1, 3, 4, 5]` | **PASS** |
| `RealWorldSuite.mconcat MonoidNat` (typeclasses) | `[2, 3, 5]` | `10` | `10` | **PASS** |
| `ErasedQty.const0` (`@0` stripped to 1-arg λ) | `true` | `true` | `true` | **PASS** |
| `IndexedDatatypes.vhead` (indexed `Vec` + absurd `vnil`) | `vcons 0 1 vnil` | `suc zero` (`1`) | `(suc zero)` | **PASS** |

**Differential runtime summary**: **4/4 PASS (100% agreement with Agda)**.

---

## 4. Milestone 2 — Expanded `agda-stdlib` Compatibility Sweep (**32 Modules Passing All 4 Tiers!**)

With transitive reachability pruning (`pruneReachable`), post-copattern `TPi` peeling, `no-eta-equality; pattern` record `TLet` desugaring, existential-record `CC.Fail` field unwrapping, and proved syntactic-equality fast paths, **32 real `agda-stdlib` modules** now pass **all 4 verification tiers** (Tier 1 Agda kernel + Tier 2 independent Haskell verifier + Erasure T1 + Erasure T2) — exceeding the Milestone 2 initial target of 25 modules!

| Status | Count | Modules |
|---|---:|---|
| **PASS (Tier 1 + Tier 2 + Erasure T1/T2)** | **32** | `Level`, `Data.Unit.Base`, `Data.Unit.NonEta`, `Data.Unit.Polymorphic.Base`, `Data.Empty` *(incl. `⊥-elim` & `⊥-elim-irr`)*, `Data.Empty.Polymorphic`, `Data.Empty.Irrelevant`, `Data.Irrelevant`, `Data.Irrelevant.Unsafe`, `Data.Bool.Base`, `Data.Maybe.Base` *(24 defs)*, `Data.Sum.Base`, `Data.Product.Base`, `Data.These.Base`, `Data.Word64.Primitive`, `Data.Universe`, `Data.Universe.Indexed`, `Function.Core`, `Function.Base`, `Function.Definitions`, `Function.Metric.Core`, `Relation.Nullary`, `Relation.Nullary.Negation.Core` *(75 defs)*, `Relation.Unary` *(77 defs)*, `Relation.Binary.Core`, `Relation.Binary.Definitions` *(83 defs)*, `Relation.Binary.PropositionalEquality.Core` *(39 defs)*, `Relation.Binary.Construct.Constant.Core`, `Relation.Binary.Morphism.Definitions` *(84 defs)*, `Algebra.Core`, `Algebra.Module.Core`, `Algebra.Module.Definitions` *(64 defs)* |
| **Diagnosed Kernel / Frontend Boundaries** | **2** | `Relation.Nullary.Decidable.Core` (`.absurdlambda` uncompiled dep), `Relation.Binary.HeterogeneousEquality.Core` (`names not equal`) |
| **TIMEOUT (25–45s)** | **15** | `Data.Sign.Base`, `Data.Digit`, `Data.Parity.Base`, `Data.Wrap`, `Data.Unit.Polymorphic`, `Data.Word.Base`, `Data.Word64.Base`, `Data.W`, `Data.W.Indexed`, `Data.Maybe.Properties`, `Data.Sum.Properties`, `Data.Bool.Properties`, `Function.Structures`, `Relation.Binary.Structures`, `Algebra.Definitions`, `Algebra.Consequences.Base` |
| **Hard Crashes** | **0** | None |

---

## 5. Tier 3 Zero-Trust Native Agda Certificate Benchmarks (`--emit-agda-cert`)

| Module | Defs / Data / Rec | Native Agda Check Time | Peak RSS | Status |
|---|---:|---:|---:|---|
| `test/TerminationPos.agda` | 15 / 3 / 0 | **2.09s** | 287 MB | **PASS (`verified = refl`)** |
| `test/PropIrrel.agda` | 14 / 8 / 2 | **4.03s** *(1.79× faster vs Report 07)* | 509 MB | **PASS (`verified = refl`)** |
| `test/IndexedDatatypes.agda` | 15 / 5 / 0 | **12.59s** | 3.17 GB | **PASS (`verified = refl`)** |
| `test/ErasedQty.agda` | 38 / 9 / 2 | **23.08s** *(1.44× faster vs Report 14)* | 1.89 GB | **PASS (`verified = refl`)** |
| `test/VerifiedSatSolver.agda` *(Milestone 3)* | 51 / 6 / 2 | **82.69s** | 5.14 GB | **PASS (`verified = refl`)** |

---

## 6. Milestone 1 — Self-Verification (`src/Agda/Core/*.agda` & `SelfVerifyKernelSyntax.agda`)

- **REAL `src/Agda/Core/*.agda` self-verification (`agda-core --erasure -i src src/Agda/Core/...`):**
  - **[`src/Agda/Core/Prelude.agda`](../src/Agda/Core/Prelude.agda)** *(6 defs, 3 datatypes, 5 records, importing full `agda2hs` `Haskell.Prelude` + `Haskell.Law.*`)*: **PASS — Tier 1 + Tier 2 + Erasure T1 + Erasure T2!**
  - **[`src/Agda/Core/GlobalScope.agda`](../src/Agda/Core/GlobalScope.agda)** *(26 defs, 5 datatypes, 5 records, importing `Agda.Core.Prelude` + `Agda.Core.Name` + `scope` library; checks `Globals`, `NameData`, `NameDataCon`, `NameRec`, `NameProj`, `AllNameCon`)*: **PASS — Tier 1 + Tier 2 + Erasure T1 + Erasure T2!**
  - **[`src/Agda/Core/Raw.agda`](../src/Agda/Core/Raw.agda)** *(1 def, 10 datatypes, 7 records — mutual `RawTerm`/`RawType`/`RawSort`/`RawBranch` with nested strictly-positive `List RawTerm` & `List RawBranch`!)*: **PASS — Tier 1 + Tier 2 + Erasure T1 + Erasure T2!**
  - Enabled by nested strictly-positive datatypes/records (`SPDataNested`/`SPRecNested` in `Rules/Positivity.agda`, `Checkers/Positivity.agda`, and independent Tier 2 `Verify.hs`), plus $O(\log n)$ binary Peano doubling (`mkBinaryPeanoNat`), post-copattern `TPi` peeling (`peelCorePis`), `no-eta-equality; pattern` record `TLet` projection desugaring, existential-record `CC.Fail` field unwrapping, known-constructor scrutinee dispatch, and transitive reachability pruning (`pruneReachable`).
- **Standalone kernel-syntax mirror ([`test/SelfVerifyKernelSyntax.agda`](../test/SelfVerifyKernelSyntax.agda))**: Checks Agda Core's own `Qty`, `PrimType`, `Fin`, `ETerm`, `RTerm`, `lowerToR`, and `optETerm` across **Tier 1 + Tier 2 + Erasure T1 + Erasure T2 in `3.07s` (`56.7 MB`)**.

---

## 7. Milestone 3 — Substantial Verified Application (`test/VerifiedSatSolver.agda`)

- **51 defs, 6 datatypes, 2 records**: Backtracking CNF SAT solver with `@0` proof-carrying `SatResult` (`solveCertified-sound : solveCertified n f ≡ just r → evalCNF (model r) f ≡ true`).
- Passes **Tier 1 + Tier 2 + Erasure T1/T2 + 3-pass `λ□` optimizer + `--emit-haskell` in `3.23s` (`72.4 MB`)**, **Tier 3 native Agda certification in `82.69s`**, and **GHC `-O1` execution** on both satisfiable 3-variable CNF (`evalMaybe satFormula runSat = true`) and unsatisfiable 2-variable CNF (`runUnsat = nothing`).

---

## 8. Internal Regression Suite (24/24 `test/*.agda` + 89/89 Haskell Tests)

- **Haskell test suite (`cabal test`)**: **89/89 PASS**
- **Example & application modules (`test/*.agda`)**: **24/24 PASS** (22 original + `VerifiedSatSolver.agda` + `SelfVerifyKernelSyntax.agda`).
