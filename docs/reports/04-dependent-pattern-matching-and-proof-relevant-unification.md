# Report 04 — Dependent Pattern Matching on Indexed Datatypes & Proof-Relevant Unification

## 1. Theoretical Motivation & Design Space

In a dependently typed core language, there are two canonical ways to support pattern matching on **indexed datatypes** (such as identity `_≡_`, length-indexed vectors `Vec A n`, bounded naturals `Fin n`, and the empty type `⊥`):

1. **Rocq / MetaRocq Convoy-Motive Elaboration:**
   The core `match` construct has no unification; instead, the surface elaborator compiles every dependent match into large-elimination motives (e.g., computing `True` in impossible branches and transporting proofs via convoy functions).
2. **Cockx–Devriese Proof-Relevant Unification (Agda's Native Semantics):**
   Agda's elaborator (`CompiledClauses`) directly emits case trees in which impossible constructor branches are omitted and index equalities are solved by unification (variable solution, constructor injectivity, conflict, cycle, deletion, and context reordering). Rather than forcing an untrusted frontend (`ToCore.hs`) to reconstruct fragile convoy encodings, **formalizing proof-relevant unification directly in the Trusted Theory Base (TTB)** matches Agda's native elaboration 1-to-1 while keeping every single unification step formally witnessed and independently verifiable.

In Iteration 5, we adopted the **Proof-Relevant Unification TTB** design while preserving full compatibility with standard Martin-Löf dependent-motive elimination (`TyBBranch`) and keeping the runtime reduction semantics (`Reduce.agda`) untouched for reachable branches!

---

## 2. Soundness Audit & Fixes to the Pre-Existing `Rules/Unification.agda`

Before implementing unification, we audited the pre-existing `src/Agda/Core/Rules/Unification.agda` and `src/Agda/Core/Checkers/Unifier.agda` (which was previously incomplete with commented-out holes and not compiled by `agda2hs`) and identified **six soundness and completeness gaps**:

1. **`CtxLet` Unsoundness in `SolutionL` / `SolutionR` and `CycleL` / `CycleR`:**
   Previously, `SolutionL`/`SolutionR` allowed solving *any* variable `xp : x ∈ α` by deleting it from the context and substituting `x := u₀`. With local let-definitions (`CtxLet Γ x t A`, added in Iteration 1), solving a `CtxLet` variable (e.g., `let x = zero` in `x ≟ suc zero`) would silently delete `x = zero` and derive `zero ≡ suc zero`!
   - **Fix**: Introduced the inductive witness `IsCtxVar Γ xp` (`IsVarHere`, `IsVarThereExt`, `IsVarThereLet`) proving that `xp` points strictly to a free assumption (`CtxExtend`), never a `CtxLet`. `USolutionL`, `USolutionR`, `UCycleL`, and `UCycleR` all require an `IsCtxVar` proof; `CtxLet` bindings are unfolded instead by `URedL` / `URedR`.

2. **Overly Permissive `Strengthened` Predicate:**
   Previously, `Strengthened u u₀` existed as `∃[ p ∈ α₀ ⊆ α ] Just u₀ ≡ strengthen p u` for an *arbitrary* thinning `p`.
   - **Fix**: Required `@0 Just u₀ ≡ strengthenTerm subCutDrop u`, pinning `u₀ : Term (cutDrop xp)` specifically to the exact prefix of `Γ` strictly *before* `x`.

3. **Missing Reduction Rules in Unification (`URedL`, `URedR`, `UTyRed`):**
   Without WHNF reduction in unification, index equations involving definitions or type aliases (e.g., `myPrivateNum ≟ zero` where `myPrivateNum = suc (suc zero)`) could not reduce to detect `UConflictCon` or `UInjectivity`.
   - **Fix**: Added `URedL`, `URedR`, and `UTyRed` witnessing WHNF reduction via `ReducesTo Γ`.

4. **Missing Context Reordering Rule (`USwap` / `CtxSwap`):**
   The old `Unifier.agda` computed bare unverified renamings `Swap` without any rule in `Rules/Unification.agda` to witness that reordering preserved context well-formedness.
   - **Fix**: Introduced a clean, non-mutually-recursive 2-layer representation:
     - `SwapPos α α'` (`SPTop`, `SPBind`): depth of an adjacent transposition, with `swapPosSubst`, `swapPosRen`, `swapPosSing`.
     - `CtxSwap pos Γ Γ'` (`SwapTop`, `SwapExt`, `SwapLet`): formal proof that the two adjacent entries at `pos` are `CtxExtend` assumptions and the second type strengthens past the first (`Just ax' ≡ strengthenType (subBindDrop subRefl) ax`).
     - `USwap pos sw`: single-step unification rule transforming both context and equations by `swapPosSubst`.

5. **Syntactic-Only `Deletion` and Missing Record Injectivity:**
   - Upgraded `UDeletion` to accept a full type-directed `ConvTerm` proof (`Γ ⊢ t₁ ≅ t₂ ∶ a`), handling both identical terms (`CRefl`) and definitionally equal terms (β/ι/η).
   - Added `UInjectivityRec` for record-indexed datatypes (`TRecCon rn σ₁ ≟ TRecCon rn σ₂`).

6. **Preserving Subject Reduction Without Changing Runtime Reduction (`BBranch` vs `BAbsurd`):**
   - Added `BAbsurd : Singleton c → Singleton (dataFieldScope c) → Branch α c` to `Term.agda` (and `RBAbsurd : Nat → RawBranch` to `Raw.agda`).
   - Every `TCase` still covers **all** constructors of `d` in exact `AllNameCon d` order, so an untrusted frontend can never silently drop a branch — it must explicitly mark impossible branches `RBAbsurd c`, which the kernel only accepts with a formal `UnificationStops` proof!
   - For reachable branches `BBranch c body`, `body` keeps its standard unshrunk scope `α ◂▸ dataFieldScope c` (so `Reduce.agda` needs zero changes for ι-reduction!). Inside `TyBBranchUnify`, the unifying substitution `τ = unifStepsSubst (singScope Γ₀) steps : α₀ ⇒ α'` is applied to both `body` and `branchReturnType`, checking `Γ' ⊢ subst τ body ∶ subst τ brRet`. By soundness of `τ`, substituting runtime constructor arguments into `body` is definitionally equal to substituting into `subst τ body`!

---

## 3. Core Typing & Checker Architecture

### 3.1 Three-Way `TyBranch` (`src/Agda/Core/Rules/Typing.agda`)

`TyBranches` and `TyBranch` now receive the scrutinee's actual indices `ixs : TermS α (dataIxScope d)` and expose three clean rules:

- **`TyBBranch`**: Standard Martin-Löf branch rule (fast path for all non-indexed datatypes, and automatic fallback for dependent-motive eliminations on stuck neutral indices like `f a : x ≡ g a`).
- **`TyBBranchUnify c rhs steps crhs`**: Proof-relevant unification succeeds with `steps : UnificationSteps Γ₀ (branchIndexEq ...) Γ' (TelEq ⌈⌉ ⌈⌉ EmptyTel)`, and `crhs : Γ' ⊢ subst τ rhs ∶ subst τ brRet` where `τ = unifStepsSubst (singScope Γ₀) steps`.
- **`TyBAbsurd c stops`**: Proves constructor `c` is impossible via `stops : UnificationStops Γ₀ (branchIndexEq ...)`, witnessing `BAbsurd (sing c) r`.

### 3.2 Complete, Total, `agda2hs`-Compiled Unifier (`src/Agda/Core/Checkers/Unifier.agda`)

We completely implemented `Checkers/Unifier.agda` (489 lines, 100% Agda-termination-checked, 0 `{-# TERMINATING #-}`, 100% compiled by `agda2hs`):
- `checkIsCtxVar`: verifies `IsCtxVar` (rejects `CtxLet`).
- `RSwapSeq` / `swapTwoLast` / `swapHighest` / `swapVars` / `swapVarListGo` / `swapVarTerm`: structurally recursive context reordering (using a composed renaming `ren` so `swapVarListGo` terminates structurally on the variable list without `Nat` fuel!) that emits genuine `USwap` proof steps.
- `findCycle` / `findCycleInTermS`: detects strictly positive constructor cycles (`BasicCycle`, `SubCycle`).
- `unify`: reduces `(u, v, ta)` to WHNF, then dispatches on:
  1. `TDataCon` vs `TDataCon` → `UInjectivity` (same constructor) or `UConflictCon` → `UnifyAbsurd` (distinct constructors).
  2. `TRecCon` vs `TRecCon` → `UInjectivityRec`.
  3. `TVar x` vs `TVar y` → `UDeletion CRefl` if equal, else eliminates the later-bound variable (`indexLt`, requiring 0 swaps!) first.
  4. `TVar x` vs `v` (and symmetric) → checks `checkIsCtxVar`, then `findCycle` (`UCycleL`/`UCycleR`), then direct `strengthenTerm subCutDrop`, then `swapVarTerm` + `USwap` + retry.
  5. Fallback → `convertTermCheck` → `UDeletion conv`, else `UnifyStuck`.

### 3.3 Fuel-Indexed Termination of `Checkers/TypeCheck.agda`

Because `TyBBranchUnify` recursively typechecks `subst tau rhs` (which is not a syntactic subterm of `rhs`), we threaded `{{fl : Fuel}}` through internal `checkTypeF` / `inferTypeF` / `checkBranchF` while keeping the exact same public signatures `checkType`, `inferType`, `inferSort`, `checkTermS` (pulling fuel from `TCEnv`). The entire typechecker remains **100% total and Agda-termination-checked**.

---

## 4. Critical Engineering Discoveries (Performance & Native Agda Replay)

During Tier 3 native Agda verification (`--emit-agda-cert`) on `IndexedDatatypes.agda`, we uncovered and fixed **two major performance/opacity bottlenecks**:

1. **Exponential `composeSubst (idSubst _)` Blowup in `unifStepsSubst`:**
   Initially, `unifStepsSubst` unconditionally called `composeSubst (unifStepSubst r st) (unifStepsSubst ... rest)` for every step, including identity steps (`URedL`, `URedR`, `UTyRed`, `UDeletion`, `UInjectivity`, `UInjectivityRec`). In Agda's unshared call-by-name evaluator, composing `k` copies of `idSubst r` caused `O(|r|^k)` blowup!
   - **Fix**: Fast-pathed all identity steps and tail `UStepsNil` directly in `unifStepsSubst`, reducing identity-step overhead from `O(|r|^k)` to `O(1)` in both Agda and Haskell!

2. **Missing `opaque` Symbols in `ScopeCheckThings`:**
   `Scope.Cut`'s `cut` and `cutSplit` were not included in `Scope.ScopeThings`, and `substExtScope`, `extendEnvironment`, `AllNameCon` were missing from `ScopeCheckThings`. Because `strengthenTerm subCutDrop` got stuck on `cutSplit` inside `caseMaybe`, Agda's conversion checker tried normalizing *both* branches of the stuck `caseMaybe`!
   - **Fix**: Added `cut`, `cutSplit`, `substExtScope`, `extendEnvironment`, `AllNameCon`, and all unification/swap opaque symbols to `ScopeCheckThings`.
   - **Result**: Native Agda verification (`verified = refl`) of ALL **15** indexed functions in `test/IndexedDatatypes.agda` dropped from timeout to **6.2 seconds**!

---

## 5. End-to-End Frontend (`ToCore.hs`) & Independent Tier 2 Verifier (`Verify.hs`)

- **`app/Agda/Core/ToCore.hs`**:
  - Enabled indexed datatype case translation (`idcs > 0`), emitting `Core.BAbsurd` for omitted branches.
  - Added `unnestPiWithHeads`, `findAbsurdPatPos` (`I.PatOAbsurd`), and `buildAbsurdCase` to translate `CC.Fail` and empty `conBranches` (supporting `exfalso : ⊥ → A`, `finZero : Fin zero → A`, `noConfusion : zero ≡ suc n → ⊥`, `cycleAbsurd : n ≡ suc n → ⊥`).
- **`app/Agda/Core/Verify.hs` (Tier 2 Translation Validation)**:
  - Added ~300 lines of completely independent Haskell verification directly over `RawSignature` for `strengthenDropV`, `swapPosTermV`, `shrinkTermV`, `shrinkVCtx`, `verifyIsCtxVar`, `verifyCtxSwap`, `verifyInTermS`, `verifyCycleProof`, `verifyUnifStep`, `verifyUnifSteps`, `verifyUnifStop`, `verifyUnifStops`, `TyBBranchUnify`, `TyBAbsurd`, `CBAbsurd`, and `NoOccBAbsurd` — still with **zero** imports of `agda2hs`-compiled checkers or `Agda.*`!

---

## 6. Verification Results

1. **New Integration Benchmark `test/IndexedDatatypes.agda` (15 definitions, 5 datatypes):**
   - `exfalso` (`⊥`), `subst`, `sym`, `trans`, `cong` (`_≡_`), `noConfusion` (`UConflictCon`), `sucInj` (`UInjectivity` + `USolutionR`), `cycleAbsurd` (`UCycleL`), `vhead`, `vtail`, `vmap`, `vzip` (`USwap` + `USolutionR` + `UInjectivity` + `USolutionL` + `UConflictCon`), `finZero` (all-absurd `Fin`), `finToNat`, `vlookup` (simultaneous indexed splits on `Fin n` and `Vec A n`).
   - **Tier 1 (`ScopeCheck`)**: PASS (15 defs, 5 datatypes).
   - **Tier 2 (`Verify.hs`)**: PASS.
   - **Tier 3 (`--emit-agda-cert` verified natively by `agda` via `refl`)**: PASS in **6.2s**!

2. **Full Regression & Adversarial Suite:**
   - **35/35** Agda modules compiled cleanly via `agda2hs` (`make lib`), 0 GHC warnings in `app/` and `test-hs/`.
   - **6/6** formal Agda test modules pass (`Tests.agda`, `TestEtaRecordsUnit.agda`, `TestProjection.agda`, `TestProjectionNeutral.agda`, `TestWellFormed.agda`, `TestScopeCheck.agda`).
   - **13/13** supported `test/*.agda` integration modules pass Tier 1 + Tier 2.
   - **19/19** Cabal tests (`test-hs/Main.hs`) pass — including positive `cycleAbsurd`, adversarial Tier 1 rejection of bogus `RBAbsurd` on reachable `Bool.true` and `Eq true true`, and Tier 2 independent rejection of a forged `UConflictCon` claiming `true ≠ true`.
