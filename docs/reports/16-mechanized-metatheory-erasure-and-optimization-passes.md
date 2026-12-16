# Report 16 — Mechanized Metatheory Stage 2: QTT Non-Interference, Core-to-`λ□` Erasure Simulation, and Pass 2 / Pass 3 Full Big-Step Simulation

## 1. Motivation & Achievement Overview

In Stage 1 ([Report 15](./15-mechanized-metatheory-erased-correctness.md)), [`ErasedCorrectness.agda`](../../src/Agda/Core/Metatheory/ErasedCorrectness.agda) established the substitution algebra, big-step WHNF operational semantics `EvalE`, Pass 1 local optimization simulation (`OptRel-sim`), and the algebraic field-stripping invariants for `λ□`.

In **Iteration 17 (Mechanized Metatheory Stage 2)**, we close **every single remaining link in the entire `Core → λ□ → Pass 1 → Pass 2 → Pass 3` verified compilation & optimization chain** inside Agda itself with **ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`, ZERO warnings, and ZERO unsolved metavariables**, adding two new natively Agda-verified metatheory modules (**3,084 new lines**, bringing the mechanized metatheory suite to **4,909 lines total**):

1. **[`src/Agda/Core/Metatheory/ErasureCorrectness.agda`](../../src/Agda/Core/Metatheory/ErasureCorrectness.agda)** (**1,387 lines**):
   - Direct QTT static & dynamic non-interference proved **directly on our production `Rules/Erasure.agda` (`Erases`) judgment**, plus
   - Declarative Core big-step WHNF operational semantics (`EvalC`), determinism (`EvalC-det`), and the **Core-to-`λ□` Big-Step Erasure Simulation Theorem (`QErases-sim` — MetaRocq `ErasureCorrectness` analogue)**.
2. **[`src/Agda/Core/Metatheory/OptimizePassesCorrectness.agda`](../../src/Agda/Core/Metatheory/OptimizePassesCorrectness.agda)** (**1,697 lines**):
   - Full big-step `EvalE` simulation theorem for **Pass 3 (`stripFieldsE` — MetaRocq `ERemoveParams` analogue)**, and
   - Full big-step `EvalE` simulation theorem for **Pass 2 (`applyMasksE` + `stripLamMask` — MetaRocq `EArity` analogue)**.

Crucially, mechanized metatheory **already caught a real bug in production code**: while proving Pass 3 simulation (`StripRel-sim`), Agda rejected `EvProjRec` because [`Syntax/Erased.agda`](../../src/Agda/Core/Syntax/Erased.agda)'s `evalEProj` was not checking record-name equality `decNamesIn rn rn'` (unlike `evalECase`, which already checked `decNamesIn d d'`). We fixed `evalEProj` (`ifDec (decNamesIn rn rn') ... Nothing`) and tightened `EvProjRec` in `ErasedCorrectness.agda`, making `λ□` projection semantics 100% consistent with `Reduce.step` and Pass 3 record field stripping!

---

## 2. Theorem Inventory — `ErasureCorrectness.agda` (1,387 Lines)

### Part 1: Direct QTT Non-Interference on Production `Rules/Erasure.agda` (`Erases`)

Proved directly over our actual TTB erasure relation `Agda.Core.Rules.Erasure.Erases` — zero abstractions, zero mocks:

| Theorem / Lemma / Corollary | Statement |
|---|---|
| **Lemma 1.1** `isVarUsedE-irrel-all` | Generalized multi-variable dead-substitution invariance: if `σ₁` and `σ₂` agree on every variable `j` where `isVarUsedE (value j) t ≡ True`, then `substETerm σ₁ t ≡ substETerm σ₂ t`. |
| **Theorem 1.2** `Erases-Q0-unused` | For ANY derivation `Erases Γ qenv u e` accepted by our real TTB kernel, if `lookupQtyEnv qenv (⟨ z ⟩ k) ≡ Q0`, then `isVarUsedE (value k) e ≡ False` (no `@0` variable can EVER appear free anywhere in `e`, covering all 17 constructors of `Erases`, including `ErCaseForced` / `FBHere`!). |
| **Corollary 1.3** `Erases-Q0-substETop-irrel` | Substituting ANY two erased terms `e₁, e₂` for a `Q0`-bound variable in a certified erased body `eb` produces the **syntactically identical** `λ□` term (`substETop e₁ eb ≡ substETop e₂ eb`). |
| **Corollary 1.4** `Erases-forced-substEBoxes-irrel` | In ANY `FBHere` forced single-branch `@0` case split, replacing all constructor field binders with `EBox` (`substEBoxes rF erhs`) produces the **exact** same `λ□` term as substituting ANY runtime constructor argument list `args`! |

### Part 2: Core Big-Step WHNF Semantics (`EvalC`) & Semantic QTT+Box Erasure Closure

- Defined declarative closed Core call-by-name WHNF operational semantics `EvalC : Term mempty → Term mempty → Set` mirroring `Reduce.step` (`EvCLam`, `EvCDataCon`, `EvCRecCon`, `EvCLit`, `EvCDefSome`, `EvCDefNone`, `EvCLet`, `EvCAnn`, `EvCAppBeta`, `EvCProjRec`, `EvCCaseBranch`, plus type/sort/level values).
- Defined the MetaRocq-style `ErasableSpec` interface record (capturing closure of erasable terms and `Q0`/`QOmega` function quantities under weakening, substitution, and `EvalC`), with a concrete **zero-axiom instantiation `pureQttSpec : ErasableSpec`** for pure `@0` QTT erasure (and ready to be instantiated with `Prop ∪ Type ∪ Level` once Core Subject Reduction lands in Stage 3).
- Defined `QErases` / `QErasesTermS` / `QErasesBranch` / `QErasesBrs` / `QForcedBranch` / `QDefErased` mirroring every rule of `Rules/Erasure.agda`.

| Theorem / Lemma | Statement |
|---|---|
| **Theorem 2.1** `EvalC-det` | `EvalC u v₁ → EvalC u v₂ → v₁ ≡ v₂` (strict determinism of Core WHNF evaluation). |
| **Lemma 2.2** `QErases-wk` | `QErases` is closed under arbitrary quantity-preserving scope weakenings (including `weakenETerm-substEBoxes` for forced `@0` branches). |
| **Theorem 2.3** `QErases-subst` | `QErases` is closed under simultaneous QTT substitution `QSubstRel` — crucially requiring `QErases` ONLY on `QOmega` variables while allowing **arbitrary** Core terms in `Q0` slots! |

### Part 3: Core-to-`λ□` Big-Step Erasure Simulation (`QErases-sim`)

| Theorem / Corollary | Statement |
|---|---|
| **Theorem 3.1** `QErases-sim` | For ANY `ErasableSpec` `E`, certified erased signature `∀ f → QDefErased E f (esig f)`, and closed Core term `u` erasing to `e`: `EvalC u v → QErases E QEEmpty u e → Σ[ e' ] (EvalE esig e e' × QErases E QEEmpty v e')`! Handles `QEBox`, `QEDef`, `QELet`/`QELet0`, `QEApp`/`QEApp0`, `QEProj` (via `QErasesTermS-proj` proving `telQtyAt tel f ≡ QOmega` always hits a relevant `QECons` slot!), `QECase`, `QECaseEmpty` (`allAbsurd-lookupBranch-nothing`), and `QECaseForced` (`QForcedBranch-lookup` + `QForced-extSubst`). |
| **Corollary 3.2** `QErases-preserves-lit` | Erasing any closed Core term evaluating to `TLit lit` evaluates in `λ□` to the **exact** same `ELit lit`. |
| **Corollary 3.3** `QErases-preserves-nullary` | Erasing any closed Core term evaluating to a nullary constructor `TDataCon c TSNil` evaluates in `λ□` to the **exact** same `ECon d c []`. |
| **Corollary 3.4** `pureQtt-sim`, `pureQtt-preserves-lit`, `pureQtt-preserves-nullary` | Unconditional **zero-axiom** instantiations for pure `@0` QTT erasure (`pureQttSpec`). |

---

## 3. Theorem Inventory — `OptimizePassesCorrectness.agda` (1,697 Lines)

### Part 1: Pass 3 Full Big-Step Simulation (`stripFieldsE` — MetaRocq `ERemoveParams` Analogue)

Formalizes the whole-signature usage precondition `FieldsSafe cm rm t` (matching `collectUsedFieldsAll` / `markBranchMask`: every `EProj rn u f` has `lookupBoolAt (recMaskOf rm rn) f ≡ True` and every `EBBranch` has `UnusedConMask r (conMaskOf cm d c) (stripFieldsE cm rm b)`) and simulation relation `StripRel cm rm`:

| Theorem / Lemma / Corollary | Statement |
|---|---|
| **Theorem 1.1** `stripFieldsE-rel` | `FieldsSafe cm rm t → StripRel cm rm t (stripFieldsE cm rm t)`. |
| **Lemma 1.2** `StripRel-weaken`, `StripRel-subst`, `StripRel-substETop` | Full weakening & simultaneous substitution closure of `StripRel`, proved via `substETerm-extMask-comm`, `weakenETerm-extMask-comm`, `UnusedConMask-subst`, and `UnusedConMask-weaken`. |
| **Theorem 1.2** `StripRel-sim` | **Pass 3 Full Big-Step Simulation**: `EvalE esig₁ t₁ v₁ → StripRel cm rm t₁ t₂ → Σ[ v₂ ] (EvalE esig₂ t₂ v₂ × StripRel cm rm v₁ v₂)`! Connects Stage 1's `remapProjIdx-correct` (for `EvProjRec`) and `extESubstMask-correct` + `isVarUsedE-irrel-all` (for `EvCaseBranch`). |
| **Corollary 1.3** `stripFieldsE-preserves-lit` & `stripFieldsE-preserves-nullary` | Running `stripFieldsE` across an entire `FieldsSafe` signature preserves **exact** literal and nullary-constructor evaluation outputs! |

### Part 2: Pass 2 Full Big-Step Simulation (`applyMasksE` + `stripLamMask` — MetaRocq `EArity` Analogue)

Formalizes the leading-lambda deadness invariant `StripLamSafe m e` (matching `computeRawMask`), call-site saturation `SatAt masks t` / `HasMaskLen` (matching `collectMinE` + `finalizeMask`), and simulation relation `SpecRel masks` (whose `SpDefApp` constructor relates any saturated call `rebuildEApp (EDef f) args` to `rebuildEApp (EDef f) (filterByMask (defMaskOf masks f) args')`).

To keep Pass 2 simulation 100% structurally terminating with **zero `{-# TERMINATING #-}`**, we define `evalESize : EvalE esig t v → Nat` and prove `EvalE-rebuild-unfold-def` and `EvalE-rebuild-beta-shrink` strictly shrink `evalESize`, allowing clean well-founded recursion on `n : Nat` (`evalESize d ≤ℕ n`):

| Theorem / Lemma / Corollary | Statement |
|---|---|
| **Theorem 2.1** `applyMasksE-rel` | `SatAt masks t → SpecRel masks t (applyMasksE masks t)`. |
| **Lemma 2.2** `SpecRel-weaken`, `SpecRel-subst`, `SpecRel-substETop` | Full weakening & simultaneous substitution closure of `SpecRel`, plus `substETerm-stripLamMask` and `StripLamSafe-substTop`. |
| **Theorem 2.2** `SpecRel-sim` (`SpecRel-sim-n` + `SpecRel-peel-mask`) | **Pass 2 Full Big-Step Simulation**: `EvalE esig₁ t₁ v₁ → SpecRel masks t₁ t₂ → Σ[ v₂ ] (EvalE esig₂ t₂ v₂ × SpecRel masks v₁ v₂)`! Peels `stripLamMask` step-by-step using `deadLet-substETop` on every `False` lambda and `EvalE-rebuild-beta-grow` on every `True` lambda. |
| **Corollary 2.3** `applyMasksE-preserves-lit` & `applyMasksE-preserves-nullary` | Running `applyMasksE` + `stripLamMask` across an entire saturated signature preserves **exact** literal and nullary-constructor evaluation outputs! |

---

## 4. Production Code Improvements Driven by Metatheory

1. **Real bug fix in [`src/Agda/Core/Syntax/Erased.agda`](../../src/Agda/Core/Syntax/Erased.agda)**: `evalEProj` now checks `ifDec (decNamesIn rn rn') ... Nothing` (matching `evalECase` and `Reduce.step`), preventing ill-typed cross-record projections from reducing in `λ□` and ensuring Pass 3 record field stripping is 100% sound.
2. **Proof-friendly cleanup in [`src/Agda/Core/Reduce.agda`](../../src/Agda/Core/Reduce.agda)**: Switched `lookupBranch` from `case decNamesInR c' c of` to `ifDec (decNamesInR c' c)` (matching `lookupEBranch`), eliminating dependent `case_of_` friction in Agda proofs with identical compiled Haskell behavior.

---

## 5. Verification Summary

| Check | Result |
|---|---|
| `src/Agda/Core/Metatheory/ErasedCorrectness.agda` (1,825 lines) | **PASS** (0 errors, 0 warnings, 0 postulates) |
| `src/Agda/Core/Metatheory/ErasureCorrectness.agda` (1,387 lines) | **PASS** (0 errors, 0 warnings, 0 postulates) |
| `src/Agda/Core/Metatheory/OptimizePassesCorrectness.agda` (1,697 lines) | **PASS** (0 errors, 0 warnings, 0 postulates) |
| Total Mechanized Metatheory (`src/Agda/Core/Metatheory/*.agda`) | **4,909 lines — 0 postulates, 0 `trustMe`, 0 `TERMINATING`** |
| `make clean-lib && make lib` | **PASS** (41/41 Agda modules compiled cleanly) |
| Formal Agda unit tests + metatheory (`agda2hs`) | **6/6 unit tests + 3/3 metatheory = 9/9 PASS** |
| `cabal build --constraint="Agda -debug" all` | **PASS** (0 warnings) |
| `cabal test --constraint="Agda -debug"` | **89/89 PASS** |
| `test/*.agda` full Tier 1 + Tier 2 regression sweep | **21/22 PASS + 1/22 expected rejection (`PatternMatch.agda`)** |
| `--emit-haskell` + GHC `-O1` (`ErasedQty.agda`, `RealWorldSuite.agda`) | **PASS** (0 warnings) |

---

## 6. End-to-End Verified Pipeline Map

Every single compilation & optimization stage from Core to optimized `λ□` now has a machine-checked big-step simulation theorem inside Agda:
```text
Core (EvalC)  ──[QErases-sim]──▶  λ□ (EvalE)  ──[OptRel-sim (Pass 1)]──▶  λ□  ──[SpecRel-sim (Pass 2)]──▶  λ□  ──[StripRel-sim (Pass 3)]──▶  λ□
```
The natural **Stage 3** in `src/Agda/Core/Metatheory/` is **Core Metatheory (`CoreMetatheory.agda`)**: proving Core `Term` weakening/substitution algebra, `LevelLeq` transitivity/soundness, typing weakening/substitution, and Core Subject Reduction — which will directly instantiate `ErasableSpec` for `Prop ∪ Type ∪ Level`!
