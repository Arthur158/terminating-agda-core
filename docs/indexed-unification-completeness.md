# C06 — Verified Indexed Unification, Context Reordering, and General Dependent Elimination Completeness

## 1. Executive Summary

Task C06 closes the indexed unification and context-reordering bottleneck identified during C05 (`vecToList`, `vmap`, and the flagship `vlookup`), establishing a reusable, mechanically verified pipeline from raw indexed Agda Core declarations through scope checking, indexed unification with multi-step context reordering, refined branch typing, structural recursion, and the complete production `verify` checker — with **zero postulates, zero holes, zero unsolved metas, and zero unsafe pragmas**.

Key achievements:

- **21 new mechanized Agda modules** covering context reordering, proof-producing swap discovery, swap-sequence substitution algebra, structural unification completeness, proof-producing plan discovery (`discoverIndexPlan`), injective bidirectional branch refinement (`IndexedBranchesOK`), exact reconstruction coverage, memory-efficient factorization (`checksAtCtx`), proof-level bounds on both unification fuel inputs, 16 indexed programs, and 40 adversarial/boundary properties.
- **All 3 C05 blockers closed at Level 3 (`DependentRecursiveSignature`) → Level 2 (`EventuallyDep (verify)`) plus independent concrete verification**:
  - `vecToList : (A : Set₀) → (n : Nat) → Vec A n → List A`
  - `vmap : (A B : Set₀) → (A → B) → (n : Nat) → Vec A n → Vec B n`
  - **FLAGSHIP** `vlookup : (A : Set₀) → (n : Nat) → Vec A n → Fin n → A` (nested dependent elimination with 3-step context reordering, 2 `RBAbsurd` impossible branches, constructor cancellation, and recursive call under refined branch context)
- **Additional Level 3 → Level 2 and Level 1 indexed audits**: `vtail`, `weakenFin`, `vecCast`.
- **16 indexed programs verified at Level 1 (`verify`)**: `vtail`, `vecToList`, `vmap`, `replicate`, `vappend`, `weakenFin`, `finCase`, `vzip`, `update`, `vlookup`, `eqTrans`, `eqCong`, `eqSubst`, `vecCast`, `eqElimInCase`, and the Part XIV stretch goal: an **intrinsically typed expression evaluator** `eval : (t : Ty) → Expr t → El t`.
- **40/40 adversarial & boundary properties** verified in `IndexedUnificationRejectionAudit.agda`.

---

## 2. Diagnosis of the C05 Blocker

Before implementing C06, we diagnosed why C05 could not construct manageable unification witnesses for `vecToList`, `vmap`, and `vlookup`:

1. **Postponed metas on `IndexSolution.swap-right` / `swap-left`**: `V.swap-right` and `V.swap-left` have implicit `{Θ}` and `{ss}` constrained only by `Just (MkRSwap Θ ss) ≡ swapVarTerm Γ xp val`. Agda postponed `?Θ` and `?ss` into branch body checking, causing constraint explosions.
   - **C06 Fix**: `IndexPlanDiscovery.discoverIndexPlan` evaluates `swapVarTerm` first and dispatches concrete swap chains (`RSNil` up to 6×`RSCons`) so `V.target (applyRSwapSeq ...)` reduces definitionally, paired with injective inductive `IndexedBranchOK` / `IndexedBranchesOK` wrappers (`IndexedBranchRefinement.agda`) so Agda solves `Γ, d, c, ps, ixs, rhs` before reducing `discoverIndexPlan`.
2. **Signature AST expansion under `go sig refl`**: Pattern matching `refl` on `SC.Scoped.scopeCheckSignature rs ≡ Right sig` substituted the entire ~37 KB `SC.Scoped.lookupAllConTab (MkRawSignature ...)` into every metavariable inside `discoverIndexPlan` and `infAppStep`.
   - **C06 Fix**: Keep `sig` as a 1-node top-level `opaque` constant (`sig = extract (SC.Scoped.scopeCheckSignature rs) ok`, matching `IndexSwapAudit`), and separate heavy `*Def.agda` modules from `*Audit.agda` assembly modules.
3. **Repeated reduction of `shrinkContext (swapPosSubst ...)`**: Inside a refined branch body with 20+ `chkVarFast` / `infAppStep` calls, `lookupVar Θ y` re-reduced the ~65 KB `shrinkContext (swapPosSubst ...)` context term on every variable check.
   - **C06 Fix**: `IndexedProofFactorization.checksAtCtx` transports `Checks (sing sig) Θ rhs goal` across `refl : Θ ≡ Θclean` to a clean normalized `CtxExtend` chain, cutting `IndexedVMapDef` peak RAM by **3x** (from >7.72 GB OOM down to **2.55–2.95 GB**, 27s) and enabling `vlookup` to verify in **1m47s** under 8 GiB.

---

## 3. Architecture and Module Inventory

| Part | Module (`src/Agda/Core/Metatheory/`) | Key Definitions & Theorems |
|---|---|---|
| I | `ContextReorderingCompleteness.agda` | `AdmissibleAdjacentSwap`, `AdmissibleStep`, `AdmissibleReordering`, `AdmissibleMoveLeft`, equivalence with `CtxSwap`/`RSwapSeq`, monoid laws (`rSwapSeqAppend-nilL/nilR/assoc`), renaming laws, `swapPosSubst-ren-agree` |
| II | `SwapSequenceDiscovery.agda` | `swapTwoLast-complete/sound`, `decAdjacentSwap`, `swapHighest-adj/direct/intermediary-complete`, `swapAcrossTwo`, `swapAcrossThree`, `swapVars-top-complete`, proof-producing `discoverAdjacentSwap`/`discoverSwapHighest`/`discoverSwapVars`/`discoverSwapVarList`/`discoverSwapVarTerm` |
| III | `SwapSequenceAlgebra.agda` | `composeSubst-assoc/idL-ext/idR/extL`, `substTelescopicEq-id/comp/ext`, `rSwapSeqSubst-reindex`, `rSwapSeqSubst-append`, `rSwapSeqSubst-ren-agree`, `swapThenCut-factor`, `applyRSwapSeq-eqs`, `unifStepsSubst-applyRSwapSeq` |
| IV | `StructuralIndexUnification.agda` | `StructuralOutcome` (`SO_Solved`/`SO_Conflict`/`SO_Stuck`), `StructuralIndexPlan`, `structuralSolved/Conflict/Stuck-unify-complete`, reusable combinators `sipDone`, `sipCutConLeft/Right`, `sipCancelDataCon`, `sipClashDataCon`, `sipDeleteSelfVar` |
| V | `IndexPlanDiscovery.agda` | `DiscoveredPlan`, proof-producing `discoverIndexPlan` (handling `done`, `cancel`, `clash`, `delete-var`, `cycle-left/right`, `cut-left/right`, and automatic `swap-left/right` for swap chains of length 0..6), `discovered-solved-complete`, `discovered-conflict-complete` |
| VI | `IndexedBranchRefinement.agda` | `branch-nonIndexed-var`, `branch-structural-solved/absurd`, `branch-discovered-solved/absurd`, `branch-auto-solved/absurd`, `branch-auto-solved-fuel/absurd-fuel`, injective `IndexedBranchOK`/`IndexedBranchesOK`, `toBranchOK`, `toBranchesOK` |
| VII | `IndexReconstructionCoverage.agda` | `OpenTrace`, `trace-exact-to-factor`, `trace-factor-to-exact`, `trace-factor-unique`, unconditional `rSwapSeq-exact-always`, `rSwapSeq-factor-exact`, `rSwapSeq-residual-cancel`, `rSwapSeq-residual-unique`, `NonEliminatingStep` + `nonEliminating-preserves-exact` |
| VIII | `IndexedProofFactorization.agda` | `redVarSelf`, `redPiSelf`, `infAppStep`, `checksAtCtx`, `caseVarElim`, explicit verification-level witness types `Level1Concrete`, `Level2Eventual`, `Level3Structural`, `Level3Recursive` |
| IX–X | `IndexedVectorPrograms.agda` | Raw signatures, `RawSignatureScoped`, and Level 1 concrete `verify` witnesses for all 10 priority vector/Fin programs |
| IX–X | `IndexedVTailAudit.agda` | Level 3 (`DependentStructuralSignature`) → Level 2 (`EventuallyDep (verify)`) for `vtail` |
| IX–X | `IndexedVecToListDef.agda`, `IndexedVecToListAudit.agda` | Level 3 (`DependentRecursiveSignature`) → Level 2 (`EventuallyDep (verify)`) for `vecToList` (C05 Blocker #1) |
| IX–X | `IndexedVMapDef.agda`, `IndexedVMapAudit.agda` | Level 3 (`DependentRecursiveSignature`) → Level 2 (`EventuallyDep (verify)`) for `vmap` (C05 Blocker #2) |
| IX–X | `IndexedVLookupDef.agda`, `IndexedVLookupAudit.agda` | **FLAGSHIP** Level 3 (`DependentRecursiveSignature`) → Level 2 (`EventuallyDep (verify)`) for `vlookup` (C05 Blocker #3) |
| IX–X | `IndexedWeakenFinAudit.agda` | Level 3 (`DependentRecursiveSignature`) → Level 2 (`EventuallyDep (verify)`) for `weakenFin` |
| XI | `DependentEqualityAudit.agda` | Level 1 for `eqTrans`, `eqCong`, `eqSubst`, `vecCast`, `eqElimInCase`; Level 3 → Level 2 for `vecCast` |
| XII | `IndexedUnificationFuel.agda` | `planRecDepth`, `planSwapCount`, `planRecDepth-step-law`, `done-zero-rec-fuel-stuck`, `done-one-rec-fuel-ok`, `planSufficientFuel`, `planSufficientNat`, `structuralSolved/Conflict/Stuck-fuel-sufficient`, `structuralSolved-nat-budget-ok`, `structuralSolved-fuel-monotone` |
| XIII | `IndexedUnificationRejectionAudit.agda` | 40 mechanized adversarial & boundary properties (Groups A–D: N01–N40) |
| XIV | `IndexedTypedEvalAudit.agda` | Stretch goal: intrinsically typed expression language `Ty`/`El`/`Expr` and tagless evaluator `eval : (t : Ty) → Expr t → El t` verified at Level 1 + `RawSignatureScoped` |

---

## 4. Verification Levels

The concrete fuel checks are separate from eventual acceptance. An eventual threshold may exceed the chosen concrete fuel. Level 4 below describes reusable lemmas, with the hypotheses of each lemma still required. The evaluator audit checks acceptance of its definition at fuel 30. Its behavior on input expressions remains a separate proof obligation.

We explicitly distinguish four verification levels throughout C06 (`IndexedProofFactorization.agda`):

- **Level 1 (`Level1Concrete rs k`)**: Concrete execution of the public verifier `verify rs (fuelOfNat k)` returns `Right`.
- **Level 2 (`Level2Eventual rs`)**: `EventuallyDep (verify rs)` — there exists a fuel threshold `n` such that `verify rs fl` succeeds for **all** `fl ≥ n`.
- **Level 3 (`Level3Structural rs` / `Level3Recursive rs`)**: `DependentStructuralSignature rs` or `DependentRecursiveSignature rs` — full structural evidence (independent `RawSignatureScoped`, positivity ranks, indexed datatype/constructor coverage, definition typing with verified unification plans, and acyclic/source-level structural recursion), which implies Level 2 via `dependent-verify-complete` / `dependentRecursive-verify-complete`.
- **Level 4 (General Metatheory)**: Universal theorems quantified over arbitrary contexts, swap sequences, unification plans, and fuel budgets (Parts I–VII, XII).

---

## 5. Complete Capability Matrix

| Program | Type | Raw & Scope | Positivity | Unification / Swaps | Branch Typing | Termination | Level 1 (`verify`) | Level 2 (`EventuallyDep`) | Level 3 (Structural / Rec) | Fuel (Level 1) |
|---|---|---|---|---|---|---|---|---|---|---|
| `vtail` | `(A : Set₀) → (n : Nat) → Vec A (suc n) → Vec A n` | ✅ | ✅ | Clash + cancel + cut | `ibAutoAbsurd` + `ibAutoSolved` | Acyclic ✅ | ✅ | ✅ | ✅ Structural | 20 |
| `vecToList` | `(A : Set₀) → (n : Nat) → Vec A n → List A` | ✅ | ✅ | Cut + 2-swap + cut | `ibAutoSolved` × 2 | SourceRec ✅ | ✅ | ✅ | ✅ Recursive | 20 |
| `vmap` | `(A B : Set₀) → (A → B) → (n : Nat) → Vec A n → Vec B n` | ✅ | ✅ | Cut + 2-swap + cut | `ibAutoSolved` × 2 + `CF.pi-types` | SourceRec ✅ | ✅ | ✅ | ✅ Recursive | 20 |
| `replicate` | `(A : Set₀) → (n : Nat) → A → Vec A n` | ✅ | ✅ | Non-indexed `Nat` elim | Production | Production checker | ✅ | — | — | 20 |
| `vappend` | `(A : Set₀) → (n m : Nat) → Vec A n → Vec A m → Vec A (add n m)` | ✅ | ✅ | Computed index `add n m`, 3-swap + cut | Production | Production checker | ✅ | — | — | 30 (fails at 20!) |
| `weakenFin` | `(n : Nat) → Fin n → Fin (suc n)` | ✅ | ✅ | 1-swap + cut (`fzero`/`fsuc`) | `ibAutoSolved` × 2 | SourceRec ✅ | ✅ | ✅ | ✅ Recursive | 20 |
| `finCase` | Dependent eliminator for `Fin` | ✅ | ✅ | 1-swap + cut, higher-order motive | Production | Production checker | ✅ | — | — | 20 |
| `vzip` | `(A B : Set₀) → (n : Nat) → Vec A n → Vec B n → Vec (Pair A B) n` | ✅ | ✅ | Nested `RCase` + 2 `RBAbsurd`s | Production | Production checker | ✅ | — | — | 30 |
| `update` | `(A : Set₀) → (n : Nat) → Vec A n → Fin n → A → Vec A n` | ✅ | ✅ | Nested `RCase` + 2 `RBAbsurd`s | Production | Production checker | ✅ | — | — | 30 |
| **`vlookup`** | `(A : Set₀) → (n : Nat) → Vec A n → Fin n → A` | ✅ | ✅ | Nested `RCase`, 3-swap + cut, 2 `RBAbsurd`s, cancel + cut | `ibAutoSolved` × 4 + `ibAutoAbsurd` × 2 | SourceRec ✅ | ✅ | ✅ | ✅ Recursive | 30 |
| `eqTrans` | `(A : Set₀) → (x y z : A) → Eq A x y → Eq A y z → Eq A x z` | ✅ | ✅ | Cut `z := y` | Production | Production checker | ✅ | — | — | 20 |
| `eqCong` | `(A B : Set₀) → (f : A → B) → (x y : A) → Eq A x y → Eq B (f x) (f y)` | ✅ | ✅ | Cut `y := x` | Production | Production checker | ✅ | — | — | 20 |
| `eqSubst` | `(A : Set₀) → (P : A → Set₀) → (x y : A) → Eq A x y → P x → P y` | ✅ | ✅ | Cut `y := x` (dependent transport) | Production | Production checker | ✅ | — | — | 20 |
| `vecCast` | `(A : Set₀) → (m n : Nat) → Eq Nat m n → Vec A m → Vec A n` | ✅ | ✅ | Cut `n := m` (length transport) | `ibAutoSolved` | Acyclic ✅ | ✅ | ✅ | ✅ Structural | 20 |
| `eqElimInCase` | Equality elim inside `Nat` case with retained context vars | ✅ | ✅ | Cut inside nested branch | Production | Production checker | ✅ | — | — | 20 |
| `eval` (Stretch) | `(t : Ty) → Expr t → El t` (`natLit`, `boolLit`, `plus`, `ifThen`) | ✅ | ✅ | Computed return type `El t`, 4 constructors | Production | Production checker | ✅ | — | — | 30 |

---

## 6. Two-Dimensional Unification Fuel Analysis

`IndexedUnificationFuel.agda` formalizes the two independent fuel dimensions of `Checkers.Unifier.unify`:

The erased function `planSufficientFuel` takes the threshold from `V.run`. Applying it as a lower bound to both inputs proves sufficiency. It gives no runtime estimator or minimality guarantee.

1. **Internal recursion fuel (`flRec`)**: Decremented once per `unify` step. Crucially, `planRecDepth-step-law` proves that `V.swap-left` and `V.swap-right` consume only **1** recursion step regardless of swap-chain length `rSwapLen ss`, because `applyRSwapSeq` executes atomically inside a single `unify` call.
2. **Ambient evaluation fuel (`flEnv`)**: Passed via `MkTCEnv (sing sig) flEnv` to `reduceTo`.
3. **Exact separation**: `done-zero-rec-fuel-stuck` proves `unify {{fl = None}}` returns `Right (UnifyStuck "unify: out of fuel")` even on empty equations for any `flEnv`, whereas `done-one-rec-fuel-ok` proves `unify {{fl = More {{fl}}}}` succeeds with `Right (UnifySolved Γ UStepsNil)` even at `flEnv = None`.
4. **Observed real-world fuel boundary (N40)**: `verify rs-VAppend (fuelOfNat 20)` returns `Left "typechecker out of fuel"`, whereas `verify rs-VAppend (fuelOfNat 30)` succeeds (`Right`).

---

## 7. Exact Reconstruction Coverage vs Typed Conversion Boundary

`IndexReconstructionCoverage.agda` clarifies the boundary established by `BranchAudit.not-exact`:

- **Unconditionally exact**: Every `RSwapSeq` (`rSwapSeq-exact-always`, `rSwapSeq-factor-exact`, `rSwapSeq-residual-cancel`, `rSwapSeq-residual-unique`) and every `NonEliminatingStep` (`UDeletion`, `URedL`, `URedR`, `UTyRed`, `UInjectivity`, `UInjectivityRec`, via `nonEliminating-preserves-exact`) preserves literal syntactic exact reconstruction.
- **Not literally exact in general**: When a unification step eliminates a variable using a typed conversion (e.g. `eta` or `delta` reduction on a non-syntactically-identical term), the reconstructed term is **convertible** (`ConvTerm`) rather than literally syntactically identical (`≡`), matching `BranchAudit.not-exact`.

---

N35–N37 check the exact cycle-detection error for non-decreasing versions of `vecToList`, `vlookup`, and `weakenFin` at fixed fuel. Tests that only check `isLeft` leave the cause of failure open.

## 8. Remaining Limitations and Future Work

1. **`discoverIndexPlan` swap-chain depth**: Currently dispatches swap chains of length 0..6 (`RSNil` through 6×`RSCons`) to avoid exposing private `IndexSolution.target` while keeping `V.target (applyRSwapSeq ...)` definitionally reduced. Longer chains can be added linearly or handled by exposing `V.target` in a future refactor of `IndexSolution`.
2. **`swapVars` lifting under `CtxExtend`/`CtxLet`**: `Unifier.swapVars` uses `Haskell.Prelude.case_of_` with an extended lambda, which Agda cannot abstract via `with` without refactoring `Unifier.agda` (kept untouched per C06 constraints). Top-level `swapVars-top-complete` and proof-producing `discoverSwapVars` are proved cleanly.
3. **Level 3 audits for `vappend`, `vzip`, `update`, and `eval`**: All four are verified at Level 1 (`verify`) with `RawSignatureScoped`; lifting `vappend` and `eval` to Level 3 requires conversion-fragment (`CF`) witnesses for `add (suc k) m ≡ suc (add k m)` and `El tyNat ≡ Nat`, which could be investigated using `ConversionFragment` and `checksAtCtx`.
4. **Foundational typing / conversion metatheory**: Kept independent of the parallel foundational metatheory track; no production checkers or C01–C05 proof modules were modified.
