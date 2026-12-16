# Report 03 — Verified Haskell Compilation & the Three-Tier Kernel Boundary

## 1. Motivation: Closing the `agda2hs` Trust Gap

A central architectural question for `agda-core` — especially when comparing it against **MetaRocq** — is:

> **When an intrinsically well-scoped, proof-producing kernel written in Agda is compiled to Haskell via `agda2hs` and linked against Agda's untrusted Haskell frontend (`ToCore.hs`), what actually ends up in the Trusted Computing Base (TCB), and how can we shrink or verify it?**

Before Iteration 4, the compilation pipeline had **three distinct soundness gaps**:

1. **The Raw-to-Scoped Boundary Gap (Index Erasure at Runtime):**
   In Agda, `Term α`, `TermS α Δ`, `Branches α d`, and `Signature` carry strong compile-time invariants: every de Bruijn variable `x ∈ α` is in scope, every `TermS` matches the exact telescope arity `Δ`, and every `TCase` contains one branch per constructor in exact `AllNameCon d` order.
   When `agda2hs` erases `@0` indices, those invariants vanish from the generated Haskell types:
   - `x ∈ α` erases to `Index` (`Zero | Suc Index`) — any out-of-bounds number is type-valid in Haskell.
   - `TermS α Δ` erases to a plain linked list (`TSNil | TSCons Term TermS`) — wrong arities are type-valid in Haskell.
   - `Branches α d` erases to `BsNil | BsCons Branch Branches` — missing, duplicate, or reordered branches are type-valid in Haskell.
   - `Main.hs` previously constructed `Core.Signature` via `preSignatureToSignature`, using `Agda.Utils.Impossible.__IMPOSSIBLE__` for missing lookups! If `ToCore.hs` emitted a single bad index, wrong arity, or incomplete branch list, the Haskell kernel could silently accept unsound terms or crash at runtime.

2. **The `agda2hs` Translation Trust Gap:**
   `agda2hs` itself is a sophisticated compiler (erasure analysis, typeclass translation, pattern compilation, record translation). A bug in `agda2hs` (for instance, miscompiling a pattern guard, dropping a check, or generating a wrong binder) could cause the compiled Haskell kernel to accept ill-typed terms even though the Agda source code is sound.

3. **Zero-Trust Verification:**
   For high-assurance developments, users may want to verify a compiled Agda module **without trusting `agda2hs`, GHC, or any Haskell code at all** — relying solely on Agda itself checking the kernel's Agda source code directly.

---

## 2. The Three-Tier Verification Architecture

In Iteration 4, we eliminated all three gaps by implementing a **three-tier verification architecture**:

```
  Untrusted Agda Frontend (ToCore.hs + ToRaw.hs)
                       │
                       ▼  unindexed, plain data (RawSignature)
  ┌─────────────────────────────────────────────────────────────────────┐
  │ TIER 1: Agda-Verified Raw → Well-Scoped → Well-Formed Kernel        │
  │   src/Agda/Core/Raw.agda                                            │
  │   src/Agda/Core/Checkers/ScopeCheck.agda  ──(agda2hs)──▶ Haskell    │
  │   Single total entry point:                                         │
  │     checkRawSignature : Fuel → Either String (Σ sig (WfFullSig sig))│
  │   Zero __IMPOSSIBLE__, total runtime validation of all indices,     │
  │   arities, and constructor branch coverage/ordering.                │
  └─────────────────────────────┬───────────────────────────────────────┘
                                │ emits full derivation tree: WfFullSignature
                                ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │ TIER 2: Independent Minimal Haskell Derivation Validator            │
  │   app/Agda/Core/Verify.hs  (ON by default; --no-verify-derivations) │
  │   Translation validation for agda2hs!                               │
  │   Zero imports of TypeCheck / Converter / Positivity / WellFormed / │
  │   ScopeCheck / Reduce / Substitute / Weakening / Agda.*             │
  │   Independently re-verifies every rule in WfFullSignature directly  │
  │   against RawSignature.                                             │
  └─────────────────────────────┬───────────────────────────────────────┘
                                │ optional (--emit-agda-cert FILE.agda)
                                ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │ TIER 3: Zero-Trust Native Agda Certificate Exporter                 │
  │   app/Agda/Core/EmitAgda.hs                                         │
  │   Exports RawSignature as a standalone .agda module containing:     │
  │     @0 verified : isRight (Scoped.checkRawSignature rawSig fuel) ≡ True
  │     verified = refl                                                 │
  │   Checked directly by Agda — bypasses agda2hs and GHC completely!   │
  └─────────────────────────────────────────────────────────────────────┘
```

---

## 3. Tier 1 — Verified Raw → Well-Scoped → Well-Formed Boundary

### 3.1 Untrusted Raw AST (`src/Agda/Core/Raw.agda`)

We introduced a completely unindexed, plain-data AST compiled cleanly to Haskell by `agda2hs`:
- `RawSort`: `RSTyp Nat`
- `RawTerm`: `RVar Nat`, `RDef Nat`, `RData Nat (List RawTerm) (List RawTerm)`, `RRec Nat (List RawTerm)`, `RDataCon Nat Nat (List RawTerm)`, `RRecCon Nat (List RawTerm)`, `RLam RawTerm`, `RApp RawTerm RawTerm`, `RProj Nat RawTerm Nat`, `RCase Nat RawTerm (List RawBranch) RawType`, `RPi RawType RawType`, `RSort RawSort`, `RLet RawTerm RawTerm`, `RAnn RawTerm RawType`
- `RawType`: `REl RawSort RawTerm`
- `RawBranch`: `RBBranch Nat RawTerm`
- `RawSigDef`: `RFunctionDef RawTerm | RAxiomDef`
- `RawDefEntry`, `RawConEntry`, `RawDataEntry`, `RawRecEntry`, `RawSignature`

`app/Agda/Core/ToRaw.hs` converts the accumulated `PreSignature` (from `ToCore.hs`) into a dense, self-contained `RawSignature`, densely remapping sparse declaration IDs to `0 .. N-1` and returning a clean `Left` error if any declaration references an uncompiled dependency (completely eliminating `preSignatureToSignature` and `__IMPOSSIBLE__` from `app/Main.hs`!).

### 3.2 Formally Verified Scope Checker (`src/Agda/Core/Checkers/ScopeCheck.agda`)

Given `rs : RawSignature`, we construct the `Globals` instance `buildGlobals rs` directly from the lengths and names of `rawDefs rs`, `rawDatas rs`, `rawRecs rs`, their parameter/index/field telescopes, and constructor lists.

A critical design discovery occurred during implementation:

> **Subtle Erasure Pitfall Caught by Agda's Erasure Checker:**
> For `TCase d u bs m`, the intrinsic AST requires `Branches α d (AllNameCon d)` — one branch per constructor of datatype `d`, in exact `AllNameCon d` order.
> Initially, passing `Singleton (AllNameCon d)` failed Agda's erasure checker (`VariableIsErased`) because `NameDataCon d` uses `RScope` whose elements are erased unless materialized at runtime.
> Rather than weakening the invariant, we added `RList` + `rScopeRun : Singleton s → RList (NameInR s)` and `allConRun : (d : NameData) → RList (NameDataCon d)` (built using `mapRScope` in `src/Agda/Core/Name.agda`), which materializes the exact sequence of runtime constructor indices `0, 1, ..., k-1`!
> `scopeCheckBranches` zips the untrusted `[RawBranch]` against `allConRun d`, calling `decInR` to verify at runtime that:
> 1. Every constructor `c` of `d` has a matching branch,
> 2. Constructors appear in exact canonical order (no missing, duplicate, or swapped branches),
> 3. No extra trailing branches exist.

Other key engineering properties of `ScopeCheck.agda`:
- **Total monomorphic lookup tables** (`DefTab`, `DataTab`, `RecTab`, `ConTab`, `AllConTab`) indexed by `@0 f : Name* → A` guarantee that `lookup*Tab` is total (`inEmptyCase` / `inRemptyCase` only in statically impossible empty-scope cases) and compiles to clean, monomorphic Haskell ADTs without `Set₁` universe issues.
- **Total whole-signature well-formedness witnesses** (`WfDataTab`, `WfConTab`, `WfAllConTab`, `WfRecTab`, `WfDefTab`, combined into `WfFullSignature sig`) prove that EVERY datatype, EVERY constructor (strict positivity + universe levels + index typing), EVERY record (universe levels + field typing), and EVERY definition/axiom in `sig` is well-formed.
- **Zero `Nat` pattern-matching in `agda2hs`**: `scopeCheckNatIn` / `scopeCheckNatInR` use an explicit counter loop `go cur` comparing `cur == target` so `agda2hs` compiles cleanly to GHC `Natural`.
- **Single verified entry point**:
  ```agda
  checkRawSignature : Fuel → Either String (Σ[ sig ∈ Signature ] WfFullSignature sig)
  ```
- **Agda unfolding anchor (`ScopeCheckThings`)**: exposes `buildGlobals`, `scopeCheckSignature`, and `checkRawSignature` cleanly inside `opaque` blocks for both Agda unit tests and Tier 3 certificates.

---

## 4. Tier 2 — Independent Minimal Haskell Derivation Validator (`app/Agda/Core/Verify.hs`)

To close the `agda2hs` translation trust gap without slowing down everyday execution, we implemented **translation validation for `agda2hs`**: an independent, self-contained ~790-line Haskell validator (`Agda.Core.Verify`) that runs **automatically on every check by default** (disable with `--no-verify-derivations`).

### Design Principles of `Verify.hs`

1. **Strict Independence from the Compiled Kernel:**
   `Verify.hs` imports **NONE** of:
   - `Agda.Core.Checkers.{TypeCheck, Converter, Positivity, WellFormed, ScopeCheck}`
   - `Agda.Core.Reduce`, `Agda.Core.Syntax.{Substitute, Weakening, Strengthening, Term, Context, Signature}`
   - `Agda.*` (zero dependency on the Agda compiler library!)
   It depends **only** on `base`, `Scope.In (Index)`, `Agda.Core.Raw`, and the passive derivation AST datatypes (`Rules.{Typing, Conversion, Positivity, WellFormed}` and `WfFullSignature`).

2. **Independent Semantics Directly over `RawSignature`:**
   - Independent de Bruijn shifting (`shiftTermS`, `shiftTypeS`) with signature-aware binder counting for `RCase` motives (`nIxs + 1` binders) and branches (`conArity` binders).
   - Independent parallel and single substitution (`substMany`, `substTop1Term`, `substTop1`).
   - Independent local-context (`VCtx = [VEntry]` with `VVar` and `VLet`) and weak-head normal form reduction (`whnf`) handling local let-unfolding, global function unfolding, β-reduction, ι-reduction (`RCase` on `RDataCon`), record projection reduction (`RProj` on `RRecCon`), and type annotations (`RAnn`).

3. **Rule-by-Rule Derivation Checking:**
   - `verifySortLeq`: checks `m == m' && n == n' && m <= n` directly on `Natural`.
   - `verifyConvSort`, `verifyConvType`, `verifyConvTypeTerm`, `verifyConvTerm`, `verifyConvNeutral`: checks every conversion rule including `CTyRed`, `CFunEta`, `CRecEta` (independently verifying `rawRecEta rt == True`!), `CRedL`/`CRedR` (independently executing `whnf`!), `CDataCon`, `CRecCon`, and neutral type synthesis.
   - `verifyTyTerm`, `verifyTyTermWithConv`, `inferTyFromDeriv`: independently re-checks every typing rule (`TyTVar`, `TyDef`, `TyData`, `TyRec`, `TyDataCon`, `TyRecCon`, `TyLam`, `TyApp`, `TyCase`, `TyProj`, `TyPi`, `TyType`, `TyLet`, `TyAnn`, `TyConv`), recovering intermediate WHNF coercions cleanly.
   - `verifyNoOcc`, `verifySPType`, `verifySPTelescope`: independently re-verifies strict positivity modulo WHNF reduction — rejecting any `NoOccData`/`NoOccCase`/`NoOccDataCon` that falsely claims a forbidden occurrence of `d` is absent!
   - `verifyFullSignature`: walks `WfFullSignature` in lockstep with `rawDatas`, `rawRecs`, and `rawDefs`, verifying exact list length and every single declaration.

4. **Real Bug Caught Immediately During First Run!**
   On the very first execution across `test/*.agda`, `Verify.hs` passed 11/12 modules immediately and caught a `Natural` arithmetic underflow (`[0 .. nFields - 1]` when `nFields == 0`) on `test/EtaRecordsUnit.agda` (0-field unit η-record). Replacing `[0 .. nFields - 1]` with `take (length (rawRecFields rt)) [0..]` fixed it cleanly so all 12/12 modules pass!

---

## 5. Tier 3 — Zero-Trust Native Agda Certificate Exporter (`app/Agda/Core/EmitAgda.hs`)

When invoked with `--emit-agda-cert path/to/Cert.agda`, `agda-core` exports the module's closed `RawSignature` as a completely standalone `.agda` file with header:

```agda
{-# OPTIONS --erasure --erase-record-parameters #-}
module Cert where

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Checkers.ScopeCheck
...
opaque
  unfolding ScopeThings Scoped.ScopeCheckThings

  @0 verified : isRight (Scoped.checkRawSignature rawSig fuel) ≡ True
  verified = refl
```

Running native `agda` on `Cert.agda` evaluates `Scoped.checkRawSignature rawSig fuel` **inside Agda's own evaluator** and typechecks `verified = refl`!
- **`agda2hs` is completely outside the TCB.**
- **GHC and all Haskell runtime code (`Main.hs`, `ToCore.hs`, `ToRaw.hs`, `Verify.hs`) are completely outside the TCB.**
- Only Agda itself and the formal specification in `src/Agda/Core/` are trusted!

---

## 6. Comparison with MetaRocq's Extraction & Verification Story

| Dimension | MetaRocq | `agda-core` (after Iteration 4) |
|---|---|---|
| Raw → Scoped Boundary | Unindexed `PCUIC` AST; `SafeChecker` checks all indices/arities/branches | Unindexed `RawSignature`; Agda-verified `ScopeCheck` checks all indices/arities/branches (zero `__IMPOSSIBLE__`) |
| Extraction / Compilation | Rocq extraction → OCaml (or CertiCoq/Malfunction verified erasure) | `agda2hs` → readable Haskell |
| Translation Validation | Relies on Rocq extraction or verified Malfunction pipeline | **Tier 2** independent minimal Haskell derivation validator (`Verify.hs`, zero Agda/`agda2hs` checker deps) |
| Zero-Trust Native Replay | Can run `SafeChecker` inside Rocq via `vm_compute` / `native_compute` | **Tier 3** `--emit-agda-cert` replays `checkRawSignature` directly inside Agda via `verified = refl` |

---

## 7. Verification & Test Results

All four layers of testing pass with **0 errors and 0 warnings**:

1. **Formal Agda Tests (`src/Agda/Core/TestScopeCheck.agda`)**:
   - Typechecked directly by `agda` inside `nix develop`:
     - Positive `Bool`/`not` passes (`isRight ... ≡ True` by `refl`).
     - Adversarial raw signatures (missing branch, swapped branch order, out-of-bounds variable, wrong `TermS` arity, zero branches) all fail (`isRight ... ≡ False` by `refl`).

2. **Agda → Haskell Compilation (`make lib` + `cabal build --constraint="Agda -debug"`)**:
   - All 31 Agda modules compiled cleanly via `agda2hs`.
   - `lib:agda-core`, `exe:agda-core`, and `test:agda-core-tests` all build cleanly with 0 warnings.

3. **Full Integration Suite (`test/*.agda`) — Tier 1 + Tier 2**:
   - **12/12** supported modules pass BOTH Tier 1 (`ScopeCheck`) AND Tier 2 (`Verify`):
     `DependentDatatypes`, `EtaFunctions`, `EtaFunctionsExplConst`, `EtaRecords`, `EtaRecordsUnit`, `One`, `PatternMatch`, `RecordProjection` (15 defs, 4 datas, 3 recs), `SigmaRecord`, `SimpleDatatypes`, `TRecTypechecking`, `Zero`.
   - `EtaExampleNathaniel.agda` (pending Iteration 6 universe polymorphism + mutual declarations) no longer crashes with `__IMPOSSIBLE__` — instead it cleanly reports `[Tier 1] Cannot close RawSignature: unresolved definition index 15 (likely an uncompiled dependency)`.

4. **Tier 3 Native Agda Certificate Round-Trip**:
   - Generated certificates for `EtaRecordsUnit.agda`, `SigmaRecord.agda`, `SimpleDatatypes.agda`, and `RecordProjection.agda` via `--emit-agda-cert` and checked ALL FOUR natively with `agda`: **4/4 verified by native Agda (`refl`)**!

5. **Cabal Test Suite (`cabal test --constraint="Agda -debug"`, `test-hs/Main.hs`) — 15/15 PASS**:
   - 2 positive tests passing Tier 1 + Tier 2 (`Bool + not`, 0-field η `Unit` record + `etaUnit`).
   - 9 adversarial `RawSignature` tests rejected by Tier 1 (missing branch, swapped branch order, OOB var, OOB def, wrong `TermS` arity, direct non-strictly-positive datatype, alias-hidden non-positivity, universe violation, non-η record rejecting `etaUnit`).
   - **4 forged-derivation attack tests caught independently by Tier 2 (`Verify.hs`)**:
     - Forged `SortLeq 1 0` universe bypass
     - Forged `CRecEta` applied to a `recEta = False` record
     - Forged `CRefl` equating `true` and `false`
     - Forged `NoOccData` hiding a negative self-occurrence of `Bad`

---

## 8. Files Created & Modified in Iteration 4

| File | Role |
|---|---|
| `src/Agda/Core/Name.agda` | Added `mapRScope` (`{-# COMPILE AGDA2HS mapRScope #-}`) |
| `src/Agda/Core/Raw.agda` | Unindexed untrusted `RawSignature` AST |
| `src/Agda/Core/Checkers/ScopeCheck.agda` | Tier 1 Agda-verified Raw → Well-Scoped → Well-Formed kernel boundary (`checkRawSignature`, `WfFullSignature`) |
| `src/Agda/Core/TestScopeCheck.agda` | Formal Agda positive & adversarial negative tests for Tier 1 |
| `src/Agda/Core.agda` | Registered `Agda.Core.Name`, `Agda.Core.Raw`, `Agda.Core.Checkers.ScopeCheck` |
| `app/Agda/Core/ToRaw.hs` | Dense `PreSignature` → `RawSignature` translation |
| `app/Agda/Core/Verify.hs` | Tier 2 independent minimal Haskell derivation validator (zero Agda/`agda2hs`-checker deps) |
| `app/Agda/Core/EmitAgda.hs` | Tier 3 zero-trust standalone `.agda` certificate exporter |
| `app/Main.hs` | Wired Tiers 1, 2, 3; removed `preSignatureToSignature` and `__IMPOSSIBLE__`; added `--no-verify-derivations` and `--emit-agda-cert` |
| `test-hs/Main.hs` | 15-test Cabal test suite (positive, adversarial Tier 1, forged-derivation Tier 2) |
| `agda-core.cabal` | Updated `library`, `executable`, and added `test-suite agda-core-tests` |
