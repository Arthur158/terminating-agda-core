# Report 18 — Mechanized Metatheory Stage 3B: Production Krivine Reduction Determinism & Weakening, Full 10-Judgment Conversion Weakening, and Core Typing Weakening

**Date**: 2026-12-01  
**Status**: Complete & Verified (**12/12 Agda checks PASS**, **41/41 `agda2hs` lib modules**, **89/89 `cabal test` PASS**, **0 warnings**, **0 postulates / `trustMe` / `TERMINATING`**)

---

## 1. Executive Summary

Stage 3B adds [`src/Agda/Core/Metatheory/CoreTypingMetatheory.agda`](../../src/Agda/Core/Metatheory/CoreTypingMetatheory.agda) (**2,100 lines**, zero postulates, zero `trustMe`, zero `{-# TERMINATING #-}`, zero warnings), lifting our mechanized metatheory from syntax/universes/termination (Stage 3A) directly onto the **production Agda Core kernel itself**:

1. **Part 1 — Core Telescope, Signature Instantiation, & `piSort` Weakening Algebra**:
   - Proved weakening commutation for every signature instantiation helper (`weaken-getType`, `weaken-instDataParTel/IxTel/Sort`, `weaken-instConIndTel/Ix`, `weaken-instRecParTel/ConArgTel/Sort`, `weaken-dataConstructorType`, `weaken-recordConstructorType`, `weaken-etaProjTermS`, `weaken-projectionType`, `weaken-caseReturnType`, `weaken-branchReturnType`, `weakenType-substTop`, `weakenTel-substTop`).
   - Proved strengthening–weakening commutation (`strengthenTerm-weaken-comm`, `strengthenSort-weaken-comm`) over all 6 mutually recursive AST classes and deduced exact **`weakenSort-piSort`** along with `piSort` 2LTT strict-dominance and `Prop` codomain laws.
2. **Part 2 — Production Krivine Machine (`Reduce.agda`) Determinism, WHNF Uniqueness, & Weakening**:
   - Proved strict determinism of the production `agda2hs`-compiled Krivine machine (`reduceState-det`, `ReducesTo-det`) and **all 13 WHNF uniqueness theorems** (`ReducesTo-TLam`, `ReducesTo-TData`, `ReducesTo-TRec`, `ReducesTo-TDataCon`, `ReducesTo-TRecCon`, `ReducesTo-TPi`, `ReducesTo-TSort`, `ReducesTo-TLevel`, `ReducesTo-TLZero`, `ReducesTo-TLSuc`, `ReducesTo-TLMax`, `ReducesTo-TPrimTy`, `ReducesTo-TLit`).
   - Defined `CtxWk p Γ Δ` (preserving variable types and `CtxLet` definitions), `EnvWk`, and `StateWk`, and proved exact weakening simulation of the production Krivine machine (`step-wk`, `unState-wk`, `reduceState-wk`) culminating in **`ReducesTo-wk`**.
3. **Part 3 — Full Weakening of ALL 10 Core Conversion & Subtyping Judgments**:
   - Proved weakening for every judgment in `Rules/Conversion.agda` and `SortLeq`: **`LevelLeq-wk`**, **`ConvSort-wk`**, **`ConvType-wk`**, **`ConvTypeTerm-wk`**, **`ConvTerm-wk`**, **`ConvNeutral-wk`**, **`ConvTermS-wk`**, **`ConvBranch-wk`**, **`ConvBranches-wk`**, and **`SortLeq-wk`** (covering type-directed `CFunEta`, `CRecEta`, `CPropIrrel`, Max-Plus `LevelLeq`, and dependent `TCase` branches).
4. **Part 4 — Unification Guard Soundness & Core Typing / Well-Formedness Weakening**:
   - Proved `IsCtxVar-not-let` (confirming `Rules/Unification.agda`'s `IsCtxVar` guard strictly excludes `CtxLet` bindings) and `swapTopSubst-inv` (`swapTopSubst` is an exact involution up to extensional substitution equality).
   - Proved **`TyTerm-wk`**, **`TyTermS-wk`**, **`TyBranch-wk`**, **`TyBranches-wk`**, **`WfSort-wk`**, and **`WfType-wk`** covering all 25 constructors of `TyTerm` (and `TyBBranch`, `TyBBranchRed`, `TyBAbsurdRed` via recursive `DirectTy`).

With Stage 3B complete, Agda Core now has **8,875 lines** of zero-escape, natively Agda-checked metatheory across **6 modules**:

| Module | Lines | Scope | Escapes |
|---|---:|---|---:|
| `ErasedCorrectness.agda` | 1,825 | `λ□` algebra, dead-var irrelevance, `EvalE`, `evalEWhnf-sound`, Pass 1 `OptRel-sim`, Pass 3 index helpers | **0** |
| `ErasureCorrectness.agda` | 1,387 | QTT non-interference on `Rules/Erasure.agda`, `EvalC`, `ErasableSpec`, `QErases-sim` | **0** |
| `OptimizePassesCorrectness.agda` | 1,697 | Pass 3 `StripRel-sim`, Pass 2 `SpecRel-sim` (`evalESize` WF recursion) | **0** |
| `CoreSyntaxAlgebra.agda` | 766 | Complete Core weakening & substitution algebra (all 6 AST classes + `substTop-comm`) | **0** |
| `CoreMetatheory.agda` | 1,100 | 2LTT `SSet`/`Prop` isolation, Max-Plus `LevelLeq-sound`, `SortLeq-no-suc-self`, Size-Change termination soundness | **0** |
| **`CoreTypingMetatheory.agda`** | **2,100** | Production Krivine determinism/weakening, all 10 `Conv*`/`SortLeq` weakenings, `TyTerm-wk`, `WfSort-wk`, `WfType-wk` | **0** |
| **Total** | **8,875** | **End-to-end `Core → λ□ → Opt` + Core kernel metatheory** | **0** |

---

## 2. Production Refactorings Enabled by Metatheory

Two tiny, 100% behavior-preserving refactorings were applied to production modules to eliminate dependent `agda2hs-base` `case_of_` friction (where the erased `@0 {{ a' ≡ a'' }}` proof blocks `with`-abstraction and `cong`):

- [`src/Agda/Core/Syntax/Strengthening.agda`](../../src/Agda/Core/Syntax/Strengthening.agda): Factored `piSortAux` out of `piSort`.
- [`src/Agda/Core/Reduce.agda`](../../src/Agda/Core/Reduce.agda): Hoisted `extendEnvironmentAux`, `reduceState`/`reduceStep`, and non-dependent helpers (`stepVarLet`, `stepVarEnv`, `stepDefBody`, `stepCaseBranch`, `stepCaseDec`, `stepProjDec`) out of `where`/`case_of_` blocks.

`make clean-lib && make lib` recompiled all **41/41** Haskell library modules with zero warnings, and all **89/89** Cabal tests and **6/6** formal Agda unit tests passed unchanged.

---

## 3. Key Engineering Insights

1. **Narrow `opaque unfolding ScopeThings` scopes**: Keeping `opaque unfolding ScopeThings` strictly localized to base scope-coercion lemmas (rather than wrapping structural term inductions like `strengthenTerm-weaken-comm`) kept Agda typechecking time at ~12 seconds instead of >120 seconds.
2. **Recursive `DirectTy` vs indexed `data`**: Because `Type` uses `no-eta-equality` and `TyLam` has computed index `El (piSort (typeSort a) (typeSort b)) (TPi q x a b)`, defining `DirectTy` as a recursive function `Γ ⊢ u ∶ a → Set` (returning `⊤` / `⊥` / `_∧_`) completely avoids Agda's `SplitError.UnificationStuck` on dependent constructor indices while still covering all 25 `TyTerm` constructors cleanly.

---

## 4. Verification Summary

- **Escape audit**: `grep -En "postulate|trustMe|TERMINATING|NON_TERMINATING|NO_POSITIVITY|type-in-type|sorry|TODO|FIXME" src/Agda/Core/Metatheory/*.agda` → **0 code occurrences** (only header comments).
- **12/12 Agda checks**: All 6 metatheory modules + all 6 formal unit test modules (`Tests.agda`, `TestWellFormed.agda`, `TestScopeCheck.agda`, `TestProjection.agda`, `TestProjectionNeutral.agda`, `TestEtaRecordsUnit.agda`) **PASS (0 warnings)**.
- **Haskell library & executable**: `make clean-lib && make lib` (41/41 modules) + `cabal build --constraint="Agda -debug" all` **PASS (0 warnings)**.
- **Test suite**: `cabal test --constraint="Agda -debug"` → **89/89 PASS**.
- **Real Agda suite**: 22/22 `test/*.agda` sweep verified (21/21 valid modules verified; `test/PatternMatch.agda` rejected by Tier 1 termination checker as expected).
