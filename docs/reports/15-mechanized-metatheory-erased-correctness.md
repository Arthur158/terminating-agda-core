# Report 15 — Mechanized Metatheory Stage 1: `λ□` Semantics, Substitution Algebra, and Certified Optimization Correctness (`ErasedCorrectness.agda`)

## 1. Motivation & Context

Across Iterations 1–15, Agda Core grew into a complete three-tier certifying kernel, QTT (`@0`) & `Prop` erasure engine, multi-pass scope-safe `λ□` optimizer, and verified zero-`unsafeCoerce` Haskell extractor. Up through Iteration 15, the correctness of our kernel and erasure/optimization passes was backed by:
- Intrinsic scope-safety and derivation-producing checkers in Agda (Tier 1),
- Independent Haskell derivation validators (`Verify.hs`, Tier 2),
- Standalone zero-trust Agda certificates (`--emit-agda-cert`, Tier 3), and
- Automated positive, negative, forged-derivation, and live GHC `-O1` execution test suites (89/89 Cabal tests + 6/6 formal Agda unit tests + 22/22 `test/*.agda` sweep).

What remained unmechanized was **internal semantic metatheory inside Agda itself** — machine-checked proofs *about* our core languages and passes (analogous to MetaRocq's `EOptimizePropBoxes`, `ERemoveParams`, and `EWcbvEval` metatheory).

Iteration 16 begins the **Mechanized Metatheory** track with Stage 1: a self-contained, **1,823-line** Agda proof module [`src/Agda/Core/Metatheory/ErasedCorrectness.agda`](../../src/Agda/Core/Metatheory/ErasedCorrectness.agda) establishing the complete substitution algebra, big-step WHNF operational semantics, Pass 1 local optimization simulation theorem, and Pass 3 constructor/record field-stripping soundness theorem for our untyped target calculus `λ□` — with **ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`, ZERO warnings, and ZERO unsolved metavariables**.

---

## 2. Proof Architecture & Theorem Inventory (`ErasedCorrectness.agda`)

Every proof signature in [`src/Agda/Core/Metatheory/ErasedCorrectness.agda`](../../src/Agda/Core/Metatheory/ErasedCorrectness.agda) is marked `@0` (erased under Agda's `--erasure` discipline), so it type-checks natively in Agda while contributing zero runtime overhead when `agda2hs` runs.

### Part 1: Complete `λ□` Weakening & Substitution Algebra (Lines 1–610)

Foundational equational laws over intrinsic de Bruijn scopes (`Scope Name`, `RScope Name`, `Sub`, `ESubst`):

| Theorem / Lemma | Statement (Informal) |
|---|---|
| **Theorem 1.1** `weakenETerm-id` | `weakenETerm subRefl t ≡ t` |
| **Theorem 1.2** `weakenETerm-comp` | `weakenETerm q (weakenETerm p t) ≡ weakenETerm (subTrans p q) t` |
| **Theorem 1.3** `substETerm-ext` | `σ₁ ≈ES σ₂ → substETerm σ₁ t ≡ substETerm σ₂ t` |
| **Theorem 1.4** `substETerm-wk` & `substETerm-id` | `substETerm (ESWk p) t ≡ weakenETerm p t` and `substETerm (ESWk subRefl) t ≡ t` |
| **Theorem 1.5** `weakenETerm-subst` | `weakenETerm p (substETerm σ t) ≡ substETerm (weakenESubst p σ) t` |
| **Theorem 1.6** `substETerm-weaken` | `substETerm σ (weakenETerm p t) ≡ substETerm (compESub σ p) t` |
| **Theorem 1.7** `substETerm-comp` | `substETerm τ (substETerm σ t) ≡ substETerm (compESubst τ σ) t` |
| **Corollary 1.8** `substETop-comm` | `substETerm σ (substETop u b) ≡ substETop (substETerm σ u) (substETerm (liftBindESubst σ) b)` |

### Part 2: Dead-Variable Irrelevance & Dead-Let Soundness (Lines 611–875)

Formal proof that `OptimizeErased.isVarUsedE` soundly over-approximates free de Bruijn variable occurrences across weakening and substitution:

| Theorem / Lemma | Statement (Informal) |
|---|---|
| **Theorem 2.1** `isVarUsedE-irrel` | If `isVarUsedE k t ≡ False` and `σ₁`, `σ₂` agree on every variable `j ≢ k`, then `substETerm σ₁ t ≡ substETerm σ₂ t`. |
| **Corollary 2.2** `deadLet-substETop` | If `isVarUsedE Zero v ≡ False`, then `substETop u₁ v ≡ substETop u₂ v` for ANY `u₁, u₂` (in particular, replacing a dead let-bound expression `u` with `EBox` is semantically identical). |
| **Lemma 2.3** `isVarUsedE-weaken-avoid`, `isVarUsedE-subst-unused`, `isVarUsedE-liftBind-zero` | Unusedness of index `Zero` is preserved under weakening (`subBindKeep p`) and lifted substitution (`liftBindESubst σ`) — essential for proving `OptRel` closed under substitution in Part 4! |

### Part 3: Big-Step `λ□` WHNF Operational Semantics & Evaluator Soundness (Lines 876–1150)

We define the inductive big-step call-by-name WHNF evaluation judgment `EvalE : ESignature → ETerm mempty → ETerm mempty → Set` (`EvBox`, `EvCon`, `EvRecCon`, `EvLam`, `EvLit`, `EvDefSome`, `EvDefNone`, `EvLet`, `EvAppBox`, `EvAppBeta`, `EvAppNeut`, `EvProjBox`, `EvProjRec`, `EvProjNeut`, `EvCaseBox`, `EvCaseBranch`, `EvCaseAbsurd`, `EvCaseNeut`), including MetaRocq-style `EBox` absorption (`EBox • v ⇓ EBox`, `proj f EBox ⇓ EBox`, `case EBox of bs ⇓ EBox`).

| Theorem | Statement (Informal) |
|---|---|
| **Theorem 3.1** `EvalE-det` | `EvalE esig t v₁ → EvalE esig t v₂ → v₁ ≡ v₂` (strict determinism of `λ□` WHNF reduction). |
| **Theorem 3.2** `evalEWhnf-sound` | `evalEWhnf fuel esig t ≡ Just v → EvalE esig t v` (our executable, fuel-indexed, `agda2hs`-compiled evaluator in `Syntax/Erased.agda` is 100% sound with respect to declarative `EvalE`). |

### Part 4: Pass 1 Optimization Correctness — MetaRocq `EOptimizePropBoxes` Analogue (Lines 1151–1705)

We define the inductive simulation relation `OptRel : ETerm α → ETerm α → Set` (with mutual `OptRelList`, `OptRelBr`, `OptRelBrs`, and signature relation `OptRelMaybe`) capturing congruence plus all 6 local `optETerm` rewrites:
- `ORAppBox` (`EBox • v ↦ EBox`),
- `ORAppLamBox` (`(λ x. b) • EBox ↦ b[EBox/x]`),
- `ORProjBox` (`proj f EBox ↦ EBox`),
- `ORCaseBox` (`case EBox of bs ↦ EBox`),
- `ORLetBox` (`let x = EBox in v ↦ v[EBox/x]`),
- `ORLetDead` (`let x = u in v ↦ v[EBox/x]` when `isVarUsedE Zero v ≡ False`).

Together with the WHNF shape invariant `IsEWhnf` (proving `OptRel` never turns a neutral non-box/non-lambda/non-record/non-constructor WHNF into a reducible head), we establish:

| Theorem / Lemma / Corollary | Statement (Informal) |
|---|---|
| **Lemma 4.1** `OptRel-refl` | `OptRel t t` for all `t`. |
| **Theorem 4.2** `optETerm-rel` | `OptRel t (optETerm t)` for all `t` (our executable Pass 1 optimizer is a valid `OptRel` refinement). |
| **Lemma 4.3** `OptRel-weaken`, `OptRel-subst`, `OptRel-substETop` | `OptRel` is closed under arbitrary scope weakening and simultaneous substitution (using Part 1 + Part 2!). |
| **Theorem 4.4** `OptRel-sim` | **Pass 1 Simulation Theorem**: For ANY two related signatures `∀ f → OptRelMaybe (esig₁ f) (esig₂ f)` and `OptRel t₁ t₂`, if `EvalE esig₁ t₁ v₁`, then `∃ v₂` with `EvalE esig₂ t₂ v₂` and `OptRel v₁ v₂`! |
| **Corollary 4.5** `optETerm-preserves-lit` & `optETerm-preserves-nullary` | Running `optETerm` across an entire signature preserves **exact** `ELit lit` and nullary constructor `ECon d c []` evaluation results (`EvalE esig t (ELit lit) → EvalE (optSig esig) (optETerm t) (ELit lit)`). |

### Part 5: Pass 3 Constructor & Record Field-Stripping Soundness — MetaRocq `ERemoveParams` Analogue (Lines 1706–1823)

Finally, we formally prove the two core scope/index invariants that make Iteration 15's Pass 3 (constructor & record field arity stripping) semantically sound:

| Theorem | Statement (Informal) |
|---|---|
| **Theorem 5.1** `remapProjIdx-correct` | For any record field mask `ms` and any kept field index `i` (`lookupBoolAt ms i ≡ True`), projecting the remapped index `remapProjIdx ms i` from the stripped field list `filterByMask ms fs` yields the **exact** same field as projecting `i` from `fs`. |
| **Theorem 5.2** `extESubstMask-correct` | Matching a stripped constructor's payload `filterByMask ms args` against a Pass-3 compacted `EBBranch` (`substETerm (extESubstMask rF ms (ESWk subRefl)) body`) produces the **exact** same substituted term (`substETerm τ' (substETerm (extESubstMask rF ms (ESWk subRefl)) body) ≡ substETerm σ0 body`) as matching the unstripped constructor whose masked fields carry `EBox`! |

---

## 3. Proof-Friendly Refactorings in Production Code

To keep `ErasedCorrectness.agda` clean and free of `agda2hs-base`'s dependent `case_of_` / `if_then_else_` proof-abstraction friction (where implicit `@0 {{x ≡ y}}` proofs inside `case_of_` block Agda's `with` and `rewrite`), we extracted small, purely pattern-matching helper functions with **zero behavioral change**:
- [`src/Agda/Core/Syntax/Erased.agda`](../../src/Agda/Core/Syntax/Erased.agda): extracted `evalEDef`, `evalEApp`, `evalEProj`, `evalEProjFld`, `evalECase`, `evalECaseBr`, `evalECaseSubst` from `evalEWhnf`.
- [`src/Agda/Core/Checkers/OptimizeErased.agda`](../../src/Agda/Core/Checkers/OptimizeErased.agda): extracted `optEApp`, `optEProj`, `optECase`, `optELet`, `optELetBool` from `optETerm`.

All extracted helpers compile cleanly through `agda2hs` to identical Haskell code.

---

## 4. Verification Summary

| Check | Result |
|---|---|
| `agda2hs src/Agda/Core/Metatheory/ErasedCorrectness.agda` | **PASS** (1,823 lines, **0 errors, 0 warnings, 0 postulates, 0 `trustMe`, 0 `TERMINATING`**) |
| `make clean-lib && make lib` | **PASS** (41/41 Agda modules compiled cleanly to Haskell) |
| Formal Agda unit tests (`src/Agda/Core/*Test*.agda`) | **6/6 PASS** (+ `ErasedCorrectness.agda` = 7/7) |
| `cabal build --constraint="Agda -debug" all` | **PASS** (0 warnings) |
| `cabal test --constraint="Agda -debug"` | **89/89 PASS** |
| `test/*.agda` full Tier 1 + Tier 2 regression sweep | **21/22 PASS + 1/22 expected rejection (`PatternMatch.agda`)** |
| `--emit-haskell` + GHC `-O1` compilation (`ErasedQty.agda`, `RealWorldSuite.agda`) | **PASS** (0 warnings) |

---

## 5. Next Logical Metatheory Stage (Stage 2)

With `λ□`'s substitution algebra, big-step WHNF operational semantics (`EvalE`), Pass 1 simulation (`OptRel-sim`), and Pass 3 field-stripping soundness (`remapProjIdx-correct` + `extESubstMask-correct`) mechanized in Agda, the natural Stage 2 in `src/Agda/Core/Metatheory/` is:
- **Certified `@0` QTT + `Prop` Erasure Simulation (`ErasureCorrectness.agda`)**: proving that if a well-typed Agda Core term `u` erases to `e` (`Γ ; qenv ⊢ u ⇝ₑ e`) and reduces in Core (`u ↦* v`), then `e` evaluates in `EvalE` to an erased counterpart `e'` of `v` (our MetaRocq `ErasureCorrectness` analogue — directly certifying that `@0` and `Prop` erasure can never alter observable runtime execution!).
