# Report 17 — Mechanized Metatheory Stage 3A: Core Substitution Algebra, 2LTT & Universe Soundness, and Size-Change Termination Soundness

**Date:** 2026-11-27
**Status:** Completed & Fully Verified (0 errors, 0 warnings, 0 postulates, 0 `trustMe`, 0 `{-# TERMINATING #-}`)

---

## 1. Executive Summary

Following Stage 1 (`ErasedCorrectness.agda`, 1,825 lines) and Stage 2 (`ErasureCorrectness.agda` + `OptimizePassesCorrectness.agda`, 3,084 lines) — which mechanized the entire erasure and optimization pipeline `Core → λ□ → Pass 1 → Pass 2 → Pass 3` — **Stage 3A** begins mechanizing the **Agda Core kernel metatheory itself** directly against the unmodified production kernel modules (`Syntax/Term.agda`, `Syntax/Weakening.agda`, `Syntax/Substitution.agda`, `Rules/Conversion.agda`, `Rules/WellFormed.agda`, and `Rules/Termination.agda`).

We added **1,866 new lines** across two zero-escape Agda proof modules, bringing the mechanized metatheory library to **6,775 lines across 5 modules**:

1. **[`src/Agda/Core/Metatheory/CoreSyntaxAlgebra.agda`](../../src/Agda/Core/Metatheory/CoreSyntaxAlgebra.agda)** (**766 lines**):
   - Complete mutually-recursive weakening & substitution algebra over all 6 Core AST syntactic classes (`Term`, `TermS`, `Sort`, `Type`, `Branch`, `Branches`), including dependent `TCase` motive binders (`subExtScopeKeep` / `substExtScopeKeep` + `liftBindSubst`) and `substTop` commutation (`substTop-comm`).
   - Proved directly on production `Agda.Core.Syntax.Weakening` and `Agda.Core.Syntax.Substitution` with zero edits to production code.

2. **[`src/Agda/Core/Metatheory/CoreMetatheory.agda`](../../src/Agda/Core/Metatheory/CoreMetatheory.agda)** (**1,100 lines**):
   - **Part 1 — Universe Polymorphism, 2LTT `SSet` Isolation, `Prop` Discipline, & Max-Plus `LevelLeq` Soundness**:
     - `SortLeq-refl`, `ConvSort-sym`, `ConvSort-to-SortLeq`, `ConvSort-to-SortLeq-sym`.
     - **2LTT Isolation**: `SortLeq-no-strict-to-fibrant` (strict `SSet ℓ` / `SSetωₙ` can NEVER embed into any fibrant `Set`/`Prop`/`Setω`/`Propω`), `ConvSort-preserves-strict`, `ConvSort-preserves-prop`, `funSort-strict-dominant-L/R`, `funSort-fibrant-closed`, `funSort-prop-codomain`, `sucSort-preserves-strict`, `sucSort-not-prop`.
     - **Predicative Universe Separation & Bounded Telescopes**: `SortLeq-no-omega-to-small`, `WfTelescopeBounded-fibrant-isolation`, `WfTelescopeBounded-omega-isolation`, `WfTelescopeBounded-prop-record` (certifying that every field of a fibrant datatype/record is fibrant, every field of a small datatype/record is small, and every field of a `Prop` record lives in `Prop`).
     - **Max-Plus `LevelLeq` Soundness**: `LevelLeq-weaken-k`, semantic valuation `evalLevel` into `(ℕ, +, max, ≤)`, **`LevelLeq-sound`**, **`LevelLeq-no-pos-offset-self`**, **`LevelLeq-no-suc-self`** (`lsuc u ≤ˡ u` is uninhabited), and **`SortLeq-no-suc-self`** (impossibility of Type-in-Type `sucSort s ≤ˢ s` across ALL 6 universe hierarchies: `Set ℓ`, `Prop ℓ`, `SSet ℓ`, `Setωₙ`, `Propωₙ`, `SSetωₙ`!).
   - **Part 2 — Size-Change Principle (`Rules/Termination.agda`) Semiring & Termination Soundness**:
     - Complete semiring laws for `(Order, minOrder, compOrder, OUn, OLe)` (`comm`, `assoc`, `idem`, identities, zero absorption, left/right distributivity).
     - Boolean equality & graph membership reflection (`eqOrder-sound`, `eqRow-sound`, `eqMat-sound`, `eqEdge-sound`, `allBool-sound`, `edgeInBool-sound`).
     - Relational measure-vector semantics (`SatOrd`, `SatRow`, `SatMat`) and exact soundness of production matrix composition: `scaleRow-sound`, `joinRows-sound`, `mulRowMat-sound`, **`mulMat-sound`**, and **`compEdge-sound`**.
     - Transitive closure soundness: `closedGraph-comp-in`, **`CallPathAr-sound`**, and **`closedGraph-path-in`** (every finite composable call path in a closed graph has a witness edge in the graph with the exact composed matrix).
     - Fixed diagonal witness **`hasStrictDiag-index`**, **`hasStrictDiag-irrefl`**, constructive well-foundedness `no-inf-descent`, **`strict-diag-no-inf-chain`**, and **`terminatingGraph-idempotent-no-inf`** (proving that in ANY graph certified by production `isTerminatingGraph g ≡ True`, NO idempotent self-loop edge can ever admit an infinite chain of measure vectors!).

---

## 2. Core Syntax Weakening & Substitution Algebra (`CoreSyntaxAlgebra.agda`)

Core terms are significantly richer than `λ□`: in addition to `TVar`, `TDef`, `TLam`, `TApp`, `TProj`, `TLet`, `TLit`, they contain `TData`, `TRec`, `TDataCon`, `TRecCon`, `TPi`, `TSort`, `TLevel`, `TLZero`, `TLSuc`, `TLMax`, `TPrimTy`, `TAnn`, mutually recursive `TermS`, `Sort`, `Type`, `Branch` (`BBranch` + `BAbsurd`), `Branches`, and the dependent `TCase` motive binder `Type (α ◂▸ dataIxScope d ▸ x)` which lifts through BOTH `subExtScopeKeep` / `substExtScopeKeep` AND `subBindKeep` / `liftBindSubst`.

### Key Theorems Proved in `CoreSyntaxAlgebra.agda`

| # | Theorem | Statement |
|---|---|---|
| 1.1 | `weakenTerm-id` (+ `TermS`/`Sort`/`Type`/`Branch`/`Branches`) | `weakenTerm subRefl t ≡ t` |
| 1.2 | `weakenTerm-comp` (+ all 5 mutuals) | `weakenTerm q (weakenTerm p t) ≡ weakenTerm (subTrans p q) t` |
| 1.3 | `substTerm-ext` (+ all 5 mutuals) | `σ₁ ≈S σ₂ → substTerm σ₁ t ≡ substTerm σ₂ t` |
| 1.4 | `substTerm-subToSubst`, `substTerm-id`, `substType-id`, `substSort-id` | `substTerm (subToSubst r p) t ≡ weakenTerm p t`, `substTerm (idSubst r) t ≡ t` |
| 1.5 | `weakenTerm-subst` (+ all 5 mutuals) | `weakenTerm p (substTerm σ t) ≡ substTerm (weakenSubst p σ) t` |
| 1.6 | `substTerm-weaken-gen`, `substTerm-cons-weaken` | `substTerm (consSubst σ u) (weakenTerm (subBindDrop subRefl) t) ≡ substTerm σ t` |
| 1.7 | `substTerm-comp` (+ all 5 mutuals) | `substTerm τ (substTerm σ t) ≡ substTerm (composeSubst σ τ) t` |
| 1.8 | `substTop-comm` (+ `substTopType-comm`, `substTopSort-comm`) | `substTerm σ (substTop r t u) ≡ substTop r' (substTerm (liftBindSubst σ) t) (substTerm σ u)` |

**Key Engineering Detail:**
In `lib/Scope/Sub.hs`, `joinSubLeft r p = fst (splitAssoc (splitRefl r) p)`, so `joinSubLeft (sing [Erased x]) p` reduces definitionally to `subTrans (subBindDrop subRefl) p`. Combined with Stage 1's `coerce-subTrans` and `coerce-subBindDrop-subRefl`, `lookup-subToSubst` proved cleanly in 3 lines without modifying `Scope`! For the nested `TCase` motive (`subBindKeep (subExtScopeKeep r p)` / `liftBindSubst (substExtScopeKeep r σ)`), we proved dedicated composition lemmas `weakenSubst-extKeep`, `composeSubst-extKeep`, `extKeep-wk-agree`, and `extKeep-compSub-agree`.

---

## 3. Universe Polymorphism, 2LTT Isolation, `Prop`, & Max-Plus `LevelLeq` (`CoreMetatheory.agda`, Part 1)

Every theorem in Part 1 operates directly on the production definitions in `Syntax/Term.agda`, `Rules/Conversion.agda`, and `Rules/WellFormed.agda`:

### 3.1 Two-Level Type Theory (2LTT) & `Prop` Discipline
- **`SortLeq-no-strict-to-fibrant`**: `Γ ⊢ s₁ ≤ˢ s₂ → isStrictSort s₁ ≡ True → isStrictSort s₂ ≡ True`, with concrete corollaries `SortLeq-no-sset-to-set`, `SortLeq-no-sset-to-prop`, `SortLeq-no-sset-to-setinf`, and `SortLeq-no-ssetinf-to-setinf`.
- **`ConvSort-preserves-strict` & `ConvSort-preserves-prop`**: `Set`, `Prop`, and `SSet` are strictly disjoint under `ConvSort`.
- **`funSort-strict-dominant-L/R`, `funSort-fibrant-closed`, `funSort-prop-codomain`, `sucSort-preserves-strict`, `sucSort-not-prop`**: Full algebraic characterization of Agda 2.8.0's `--two-level --prop` sort rules.
- **`SortLeq-no-omega-to-small`**: Large universes (`Setωₙ`, `Propωₙ`, `SSetωₙ`) never embed into small universes.
- **Telescope-wide invariants via `AllTelP`**:
  - **`WfTelescopeBounded-fibrant-isolation`**: Every field in any well-formed fibrant datatype constructor or fibrant record telescope is guaranteed fibrant.
  - **`WfTelescopeBounded-omega-isolation`**: Every field in any small datatype constructor or record telescope is guaranteed small.
  - **`WfTelescopeBounded-prop-record`**: Every field in any well-formed `Prop` record (`isRec ≡ True`, `isPropSort k ≡ True`) is guaranteed to live in `Prop`, ensuring projections out of `Prop` records never leak proof-irrelevant data into `Set`.

### 3.2 Max-Plus `LevelLeq` Semantic Soundness & Impossibility of Type-in-Type
- **`LevelLeq-weaken-k`**: `Γ ⊢ u +[ Suc ik ]≤ˡ v → Γ ⊢ u +[ ik ]≤ˡ v`.
- **Semantic Valuation `evalLevel : Term α → (Index → Nat) → Nat`** interpreting `TLZero ↦ 0`, `TLSuc t ↦ suc (evalLevel t ρ)`, `TLMax u v ↦ maxNat (evalLevel u ρ) (evalLevel v ρ)`, `TVar i ↦ ρ i`.
- **`LevelLeq-sound`**: For every `EvalRespecting ρ d` derivation `d : Γ ⊢ u +[ ik ]≤ˡ v` (automatically satisfied by every pure Max-Plus derivation using the 8 algebraic rules `LLRefl`..`LLMaxR2`),
  $$\text{evalLevel}(u, \rho) + \text{idxToNat}(ik) \le_{\mathbb{N}} \text{evalLevel}(v, \rho).$$
- **Anti-Circularity & No Type-in-Type**:
  - **`LevelLeq-no-pos-offset-self`**: `Γ ⊢ u +[ Suc ik ]≤ˡ u → ⊥`
  - **`LevelLeq-no-suc-self`**: `Γ ⊢ TLSuc u +[ Zero ]≤ˡ u → ⊥`
  - **`SortLeq-no-suc-self`**: For **all 6 universe hierarchies** (`STyp`, `SProp`, `SSSet`, `SInf`, `SPropInf`, `SSSetInf`), `Γ ⊢ sucSort s ≤ˢ s → ⊥`!

---

## 4. Size-Change Principle Semiring & Termination Soundness (`CoreMetatheory.agda`, Part 2)

Part 2 proves the mathematical core of the **Lee–Jones–Ben-Amram (POPL 2001) Size-Change Principle** directly against the production checker/TTB functions in `Agda.Core.Rules.Termination`:

1. **Order Semiring Laws**: Commutativity, associativity, idempotency, identities (`OUn` for `minOrder`, `OLe` for `compOrder`), zero absorption (`OUn` for `compOrder`), and left/right distributivity (`compOrder-distrib-minL/R`).
2. **Reflection**: `eqOrder-sound`, `eqRow-sound`, `eqMat-sound`, `eqEdge-sound`, `allBool-sound`, `edgeInBool-sound`.
3. **Measure-Vector Matrix Soundness (`SatOrd`, `SatRow`, `SatMat`)**:
   - `compOrder-sound`, `minOrder-sound`, `unknownRow-sound`, `scaleRow-sound`, `joinRows-sound`, `mulRowMat-sound`.
   - **`mulMat-sound`**: `SatMat m1 v1 v0 → SatMat m2 v2 v1 → SatMat (mulMat ar m2 m1) v2 v0`.
   - **`compEdge-sound`**: `SatMat (callMat e1) v1 v0 → SatMat (callMat e2) v2 v1 → SatMat (callMat (compEdge e2 e1)) v2 v0`.
4. **Transitive Closure (`isClosedGraph`)**:
   - **`closedGraph-comp-in`**: Any two composable edges in a closed graph have an equivalent composed witness edge in the graph.
   - **`CallPathAr-sound`**: Any runtime execution trace (`SatCallPath`) along an arbitrarily long composable call path satisfies the path's composed matrix.
   - **`closedGraph-path-in`**: Every arbitrarily long finite call path `CallPathAr g s ar dst m` in a closed graph `g` is witnessed by a single edge `e ∈ g` with `callSrc e ≡ s`, `callDst e ≡ dst`, and `callMat e ≡ m`.
5. **Non-Existence of Infinite Descending Chains (`isTerminatingGraph`)**:
   - **`hasStrictDiag-index`**: `hasStrictDiag m ≡ True` yields a **fixed** parameter index `d : Index` (depending ONLY on `m`, independent of runtime measure vectors!) such that `∀ v2 v1, SatMat m v2 v1 → suc (v2 d) ≤ℕ v1 d`.
   - **`hasStrictDiag-irrefl`**: No measure vector `v` can satisfy a strict-diagonal matrix with itself (`SatMat m v v → ⊥`).
   - **`strict-diag-no-inf-chain`**: Via constructive well-foundedness `no-inf-descent`, no infinite sequence `seq : Nat → VecVal` can satisfy `∀ k → SatMat m (seq (suc k)) (seq k)`.
   - **`terminatingGraph-idempotent-no-inf`**: In ANY graph certified by production `isTerminatingGraph g ≡ True`, NO idempotent self-loop edge `e ∈ g` can EVER admit an infinite call chain of measure vectors!

---

## 5. Verification & Escape Audit

| Check | Result |
|---|---|
| `CoreSyntaxAlgebra.agda` (`agda2hs`) | **PASS** — 766 lines, 0 errors, 0 warnings |
| `CoreMetatheory.agda` (`agda2hs`) | **PASS** — 1,100 lines, 0 errors, 0 warnings |
| Total Mechanized Metatheory (`src/Agda/Core/Metatheory/*.agda`) | **6,775 lines** across **5/5 modules**, 0 errors, 0 warnings |
| Escape Audit (`postulate`, `trustMe`, `TERMINATING`, `NO_POSITIVITY`, `type-in-type`, `sorry`, `TODO`) | **0 escapes** across all 6,775 lines |
| Formal Agda Checks (5 metatheory + 6 unit tests) | **11/11 PASS** |
| Production kernel files modified | **0 files** (proved directly against unmodified production code!) |
| Haskell Adversarial & Regression Suite (`cabal test`) | **89/89 PASS** |
