# Report 12 — Real-World Verified Agda Suite (`RealWorldSuite.agda`) & Four Deep Kernel / Positivity / Termination / Erasure Fixes

## Executive Summary

Iteration 13 stress-tested the entire **Agda Core** pipeline (`ToCore` → Tier 1 Agda-verified `ScopeCheck` → Tier 2 independent Haskell `Verify` → Tier 3 zero-trust native Agda `verified = refl` → Certified Erasure T1 & T2 → `Opt λ□` → Zero-`unsafeCoerce` GHC Haskell extraction & live execution) against a comprehensive, multi-paradigm real-world Agda module ([`test/RealWorldSuite.agda`](../../test/RealWorldSuite.agda), **54 definitions, 12 datatypes, 4 records**) combining:

1. **Stdlib-style Typeclass Hierarchy (`Semigroup`, `Monoid`, `Functor`, `Monad`)**: record inheritance (`open ... public`), Agda `instance` arguments (`{{_}}`), universe-polymorphic `mconcat`, and `do`-notation (`addMaybes`).
2. **Verified Insertion Sort with `Prop` Sortedness Proofs**: decidable comparison `_≤ᵇ_`, proof-irrelevant `_≤ᵖ_`, `AllLeq`, and `Sorted` in `Prop`, `with ... in eq` inspection patterns (`insert`, `insert-allLeq`, `insert-sorted`), and `sort-sorted : ∀ xs → Sorted (sort xs)` — with **all 7 proof functions erased completely to `□` (`HBox`)** at runtime while `sort` runs natively under GHC.
3. **Intrinsically Typed STLC GADT Interpreter**: de Bruijn-indexed `Var`, `Tm Γ τ`, recursive large-elimination type family `⟦_⟧ᵀ : Ty → Set`, heterogeneous environment `Env Γ`, `lookupEnv`, `eval : Tm Γ τ → Env Γ → ⟦ τ ⟧ᵀ`, Church numeral `twiceTm`, `incTm`, and `progIf`.
4. **Agda `rewrite` Arithmetic Commutativity Proofs**: `add-zero-r`, `add-suc-r`, and `add-comm` using nested `rewrite` abstractions.

Stress-testing these four real-world idioms together uncovered **four genuine, deep limitations** across strict positivity, dependent typing, Size-Change termination, and certified erasure — every single one of which was resolved cleanly inside the formal Trusted Theory Base (TTB) and independently validated across all three verification tiers.

---

## The Four Real-World Complications Uncovered & Fixed

### Fix 1 — Rank-Closed Function Positivity (`defRanks`, `NoOccDefRank`, `WfDefRank`)

**Problem uncovered (Part 3 — STLC `⟦_⟧ᵀ` inside `Env`)**:
`Env` has constructor `eCons : ∀ {Γ τ} → ⟦ τ ⟧ᵀ → Env Γ → Env (τ ∷ Γ)`. When checking strict positivity of `Env`, the previous positivity checker unfolded `⟦ τ ⟧ᵀ` through WHNF into `Case Ty τ { tNat => Nat | tBool => Bool | _⇒_ => ⟦ σ ⟧ᵀ → ⟦ ρ ⟧ᵀ }`, and then recursively unfolded `⟦ σ ⟧ᵀ` and `⟦ ρ ⟧ᵀ` inside the branches — causing an **exponential $2^{\text{fuel}}$ blowup** even though `⟦_⟧ᵀ` never mentions `Env` at all!

**Formal TTB solution**:
- Extended `PosRanks` (`src/Agda/Core/Name.agda`) with `defRanks : List Nat`, assigning every top-level definition `f` a natural-number positivity rank `defRank pr f`.
- Added **`NoOccDefRank`** (`defRank pr f < r ⟹ NoOcc pr r Γ (TDef f)`) and **`WfDefRank`** (`termRankBounded pr (defRank pr f) body ≡ True`) in `src/Agda/Core/Rules/Positivity.agda`. Because `termRankBounded` syntactically bounds every datatype, record, and definition referenced in `f`'s body by `defRank pr f`, `defRank pr f < r` guarantees `f` can *never* unfold to any datatype/record of rank `≥ r` — preserving 100% soundness against alias-hidden negative cycles (`badAlias = Bad → Bool`).
- Added fast syntactic short-circuiting (`checkNoOccFast`, `collectFastNoOccEdges`) in `src/Agda/Core/Checkers/Positivity.agda` backed by a **full syntactic dependency graph** (`PosDepEnv` collecting syntactic references across all definitions, datatype constructors, and record fields via `collectAllDefPosEdges` + `collectAllDataSynPosEdges` + `collectAllRecSynPosEdges` in `ScopeCheck.agda`).
  - Including datatype/record field edges in `PosDepEnv` was critical: without them, mutual record + large-elimination cycles like `Tms` → `Tms'` → `Tms▷` → `Tms` in `test/EtaExampleNathaniel.agda` would falsely appear acyclic to `nodeReaches` and emit spurious strict `<` edges. With full syntactic edges, `EtaExampleNathaniel.agda` unfolds cleanly while `⟦_⟧ᵀ` inside `Env` short-circuits in $O(1)$ milliseconds.
- Added independent Tier 2 verification (`termRankBoundedV`, `verifyWfDefRanks`, `NoOccDefRank`) in `app/Agda/Core/Verify.hs` and `WfDefRankTab` in `WfFullSignature`.

---

### Fix 2 — Forced / Lazy Constructor Splits (`CC.lazyMatch`, `TyBBranchRed`, `TyBAbsurdRed`)

**Problem uncovered (Part 2 — `≤ᵖ-trans`, `allLeq-weaken`, and Part 3 — `lookupEnv`, `eval`)**:
Agda 2.8.0's `CompiledClauses` marks forced splits on already-determined variables with `CC.lazyMatch c = True` (e.g., splitting on `m : Nat` after matching `s≤ᵖ : suc m ≤ᵖ suc n`, or splitting on `τ : Ty` after matching `tLam : Tm Γ (σ ⇒ ρ)`). When outer indexed unification substitutes the constructor into the forced split:
1. The scrutinee becomes an un-inferrable `TDataCon` (e.g. `suc m` or `σ ⇒ ρ`), failing `inferType` in `TyCase`.
2. Even on a 0-index datatype (`Nat`, `List`, `Ty`), the non-matching branches (e.g. `zero => absurd`, `tNat => absurd`) have no index equations for `UnifyTel` to refute!

**Formal TTB solution**:
- **`app/Agda/Core/ToCore.hs`**: Wraps `CC.lazyMatch` scrutinees in `TAnn (TVar idx) scrutTy` so substituting a constructor into the scrutinee remains inferrable via `TyAnn`.
- **`src/Agda/Core/Rules/Typing.agda`**, **`src/Agda/Core/Checkers/TypeCheck.agda`**, **`app/Agda/Core/Verify.hs`**:
  - Indexed `TyBranches`/`TyBranch` by the scrutinee `(@0 u : Term α)` and added two ι-subject-reduction TTB rules:
    - **`TyBBranchRed`**: When `u ⟶* TDataCon c args₀` (matching branch `c`), checks `rhs[args₀ / fields]` directly against `caseReturnType Γ u ixs return`.
    - **`TyBAbsurdRed`**: When `u ⟶* TDataCon c₀ args₀` with `c₀ ≠ c` (`decInR c₀ c ≡ False`), certifies `BAbsurd c` unreachable even on 0-index datatypes (`Nat`, `List`, `Ty`).

---

### Fix 3 — Dependent-Motive Application Spines in Size-Change Termination (`TCSpine`, `SpineCallsCovered`)

**Problem uncovered (Part 2 — `insert-allLeq`/`with-160`, `insert-sorted`/`with-212`, `≤ᵇ-sound`, `≤ᵇ-false-flip`)**:
When `ToCore.hs` compiles a pattern split on a parameter occurring *before* later dependent arguments (such as `with x ≤ᵇ y in eq` splitting on `Bool` before `(eq, ys, ays, sys)`), dependent motive generalization emits:
```text
(Case Bool b of {
   false => λ eq' ys' ays' sys'. ... (insert-sorted • x • ys' • sys')
 | true  => λ eq' ys' ays' sys'. ...
} : ∀ eq' ys' ays' sys'. Sorted ...) • eq • ys • ays • sys
```
Previously, `TCApp` checked the `TCase` and each argument separately, and `TCLam` bound `eq', ys', ays', sys'` to `unknownRow` — destroying the structural size bounds `ys' = ys < xs` and `sys' = sys < s`, causing termination checking to reject `insert-allLeq` and `insert-sorted`.

**Formal TTB solution**:
- Added **`TCSpine`** and mutually inductive **`SpineCallsCovered` / `BranchSpineCallsCovered` / `BranchesSpineCallsCovered`** (`SCSDone`, `SCSDrop`, `SCSLam`, `SCSAnn`, `SCSLet`, `SCSCaseVar`, `SCSCaseTerm`) to `src/Agda/Core/Rules/Termination.agda`, `src/Agda/Core/Checkers/Termination.agda`, and Tier 2 `app/Agda/Core/Verify.hs`.
- Given an application spine `t = h • a₁ • ... • aₖ` (where `h` is a `TLam`, `TCase`, `TAnn`, or `TLet`), `TCSpine` checks all arguments `aᵢ` in `OUn` guard context, computes their scope-invariant `SizeRow`s `rᵢ = termSizeRow callerAr env eqs aᵢ`, and threads `[r₁, ..., rₖ]` through `TCase` branches, `TAnn`, and `TLet` until consumed by `SCSLam` (binding each parameter to `rᵢ`).
- If any `argRows` remain unconsumed (e.g., an eta-contracted branch), `SCSDrop` conservatively drops `gd` to `OUn`, preserving full coinductive guardedness soundness.

---

### Fix 4 — Optional Type Hints in Certified Erasure Inside Un-Unified GADT Branches (`Checkers/Erasure.agda`, `Verify.hs`)

**Problem uncovered (Part 3 — `lookupEnv` and `eval`)**:
In `Rules/Erasure.agda`, `Erases Γ u e` keeps branches in their original de Bruijn scope (`branchCtx Γ con ps`) without applying outer index unification substitutions. Consequently, inside `lookupEnv`'s `eCons`/`_∷_`/`vs` branch (`tl ≠ Γ₀` without unification) and `eval`'s `tLam`/`_⇒_` branch (`retTy = ⟦ τ ⟧ᵀ` does not reduce to `TPi` without `τ ↦ σ ⇒ ρ`), calling total `inferType` / `reduceToPi` in `Checkers/Erasure.agda` failed.

**Solution (ZERO changes to `Rules/Erasure.agda` TTB!)**:
- Parameterized `eraseTermF` / `eraseRelevantF` in `src/Agda/Core/Checkers/Erasure.agda` and `verifyErases` in `app/Agda/Core/Verify.hs` by an optional expected type hint `Maybe (Type α)`.
- Whenever `reduceToPi` / `reduceToData` / `reduceToRec` / `inferType` fails inside an un-unified GADT branch, erasure safely falls back to structural traversal with `Nothing` and extends `Γ` for `ErLam`/`ErLet` using the conservative relevant inhabited placeholder `relevantFallbackTy = String : Set 0` (neither `Prop`, nor `TSort`, nor `TLevel`).
- **Soundness**: All three erasure-to-`EBox` rules (`ErBoxProp`, `ErBoxType`, `ErBoxLevel`) still strictly require a verified typing derivation `du : Γ ⊢ u ∶ ty` (checked by `verifyTyTermWithConv` in Tier 2), so no computationally relevant value can ever be erased to `EBox`. Every existing `Rules/Erasure.agda` proof obligation remains 100% intact.

---

## Verification Results

All checks passed with **zero warnings** and **zero failures**:

| Verification Layer | Result | Details |
|---|---|---|
| **`agda2hs` Compilation (`make lib`)** | **41/41 PASS** | All Agda kernel, checker, erasure, and optimization modules compile cleanly to Haskell |
| **Cabal Test Suite (`test-hs/Main.hs`)** | **73/73 PASS** | +8 new tests (3 `defRanks`/`NoOccDefRank`, 2 `TyBBranchRed`/`TyBAbsurdRed`, 3 `TCSpine` incl. forged T2 attacks) |
| **Formal Agda Unit Tests** | **6/6 PASS** | `Tests`, `TestEtaRecordsUnit`, `TestProjection`, `TestProjectionNeutral`, `TestWellFormed`, `TestScopeCheck` |
| **Tier 1 + Tier 2 on `RealWorldSuite.agda`** | **PASS** | 54 defs, 12 datatypes, 4 records verified end-to-end |
| **Tier 3 Native Agda Cert (`CertRealWorld.agda`)** | **PASS (44.72s)** | Zero-trust `verified = refl` inside Agda itself! |
| **Certified Erasure T1 + T2 + `Opt λ□` + GHC `-O1`** | **9/9 PASS** | `mconcat [1,2,3,4] == 10`, `addMaybes (just 3) (just 4) == just 7`, `addMaybes (just 3) nothing == nothing`, `sort [5,2,4,1,3] == [1,2,3,4,5]`, `sort-sorted`/`insert-sorted`/`≤ᵖ-trans == □`, `eval progTwice eNil == 5`, `eval progIf eNil == 4` |
| **Full `test/*.agda` Regression Sweep** | **21/21 PASS** | 20/20 terminating/productive modules pass Tier 1 + Tier 2 + Erasure T1/T2 + `Opt λ□` + `--emit-haskell`; `PatternMatch.agda` rejected |
