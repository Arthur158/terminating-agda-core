# Report 11 — Two-Level Type Theory (`SSet ℓ` / `SSetωₙ`) & Certified Scope-Safe `λ□` Optimization (`EOptimizePropBoxes` + Dead-Box Arity Specialization)

## 1. Overview & Goals

Iteration 12 advances **Agda Core** simultaneously on **Agda feature completeness** and **MetaRocq extraction parity**:

1. **Agda Two-Level Type Theory (`SSet ℓ` & `SSetωₙ`, `--two-level` / `--cubical-compatible`)**:
   - Completes Agda 2.8.0's full three-family universe hierarchy: fibrant relevant (`Set ℓ` / `Setωₙ`), fibrant proof-irrelevant (`Prop ℓ` / `Propωₙ`), and strict non-fibrant (`SSet ℓ` / `SSetωₙ`).
   - Verified empirically against Agda 2.8.0's own typechecker (`--two-level --prop`), including strict-dominance in `funSort` / `piSort`, `SSet ℓ : SSet (lsuc ℓ)` & `SSetωₙ : SSetωₙ₊₁`, and strict-vs-fibrant separation in `SortLeq` (fibrant `Set`/`Prop` fields fit inside `SSet` datatypes & records, while `SSet` fields are strictly forbidden inside fibrant `Set`/`Prop` datatypes & records).
2. **Certified Scope-Safe `λ□` Optimization Pass (`Agda.Core.Checkers.OptimizeErased`)**:
   - Mirrors MetaRocq's certified post-erasure optimization passes (`EOptimizePropBoxes` + `ERemoveParams` / dead-box arity specialization), written directly in Agda with intrinsic scope safety (`ETerm α → ETerm α`) and compiled to Haskell via `agda2hs`.
   - Eliminates `EBox` overhead both locally (box absorption, erased-argument β-reduction, dead-let elimination) and globally across the entire module via **Type-Guided Dead-Box Arity Specialization**, completely stripping unused `Level`, `Type`, and `Prop` parameters and their `HBox` call arguments while preserving soundness even under partial application and higher-order usage.

---

## 2. Part A: Two-Level Type Theory (`SSet ℓ` & `SSetωₙ`)

### 2.1 Complete Six-Constructor `Sort` Lattice

In `src/Agda/Core/Syntax/Term.agda` and `src/Agda/Core/Raw.agda`:

```agda
data Sort (α : Scope Name) : Set where
  STyp     : Term α → Sort α   -- Set ℓ    (fibrant, relevant)
  SProp    : Term α → Sort α   -- Prop ℓ   (fibrant, proof-irrelevant)
  SSSet    : Term α → Sort α   -- SSet ℓ   (strict / non-fibrant, relevant)
  SInf     : Nat    → Sort α   -- Setωₙ    (fibrant, relevant)
  SPropInf : Nat    → Sort α   -- Propωₙ   (fibrant, proof-irrelevant)
  SSSetInf : Nat    → Sort α   -- SSetωₙ   (strict / non-fibrant, relevant)
```

### 2.2 Exact Universe Rules (Verified Against Agda 2.8.0)

1. **Universe Typing (`sucSort` + `TySSet` / `TySSetInf`)**:
   $$\frac{\Gamma \vdash \ell : \mathsf{Level}}{\Gamma \vdash \mathsf{SSet}\;\ell : \mathsf{SSet}\;(\mathsf{lsuc}\;\ell)} \qquad \frac{}{\Gamma \vdash \mathsf{SSet}\omega_n : \mathsf{SSet}\omega_{n+1}}$$
   Crucially, `SSet ℓ` resides in `SSet (lsuc ℓ)` (not `Set (lsuc ℓ)`), preventing fibrant types from quantifying over non-fibrant universes.

2. **Function Space Sort Rule (`funSort` & `piSort`)**:
   Empirically verified against Agda 2.8.0 (`--two-level --prop`), all $6 \times 6 = 36$ combinations of `funSort s₁ s₂` follow a clean two-bit precedence order:
   - **Strict dominance**: if *either* domain `s₁` or codomain `s₂` is strict (`SSet` / `SSetω`), then `(x : A) → B` is strict (`SSet (ℓ₁ ⊔ ℓ₂)` or `SSetω_{max}`), *even when codomain is `Prop`* (e.g. `(A : SSet) → (A → Prop) → SSet`!).
   - **Prop codomain dominance (fibrant)**: otherwise (both fibrant), if codomain `s₂` is `Prop` / `Propω`, the function space is `Prop` / `Propω`.
   - **Fibrant relevant**: otherwise, `Set` / `Setω`.
   - For dependent `piSort k l` where `l` depends on the binder (`strengthenSort top l = Nothing`): lifts `l` to `SSSetInf 0` if `isStrictSort l`, `SPropInf 0` if `isPropSort l`, or `SInf 0` otherwise, then applies `funSort k`.

3. **Invariance in `ConvSort` & One-Way Inclusion in `SortLeq`**:
   - **No silent cumulativity**: `Set ℓ`, `Prop ℓ`, and `SSet ℓ` are disjoint in `ConvSort` (`CSortSSet` compares levels via Max-Plus `LevelLeq`; `CSortSSetInf` compares `Nat`s).
   - **Field universe bounds (`SortLeq`)**: fibrant types (`Set`, `Prop`, `Setω`, `Propω`) may be stored as fields inside strict `SSet` / `SSetω` datatypes and records (`SLeqTypSSet`, `SLeqPropSSet`, `SLeqSSet`, `SLeqTypSInf`, `SLeqPropSInf`, `SLeqSSetSInf`, `SLeqInfSInf`, `SLeqPInfSInf`, `SLeqSSetInf`). Conversely, **no rule** permits `SSet` or `SSetω` on the left when the target is `Set`, `Prop`, `Setω`, or `Propω` — enforcing Agda's fibrancy boundary across all 3 tiers (`WellFormed.agda`, `Verify.hs`, and Tier 3 native Agda certs).

4. **Erasure Compatibility**:
   - `isPropSort (SSSet _) = False` and `isPropSort (SSSetInf _) = False`, so values in `SSet` (such as strict `SNat` or `StrictBox`) remain computationally relevant at runtime, while types `A : SSet ℓ` erase cleanly to `EBox` via `ErBoxType`.

---

## 3. Part B: Certified Scope-Safe `λ□` Optimization (`OptimizeErased.agda`)

### 3.1 O(1) Weakening Frame `ESWk` in `ESubst`

To enable 100% scope-safe single-variable substitution `substETop : ETerm α → ETerm (α ▸ x) → ETerm α` without allocating identity substitution lists or threading `Singleton α`, we extended `ESubst` in `src/Agda/Core/Syntax/Erased.agda` with an explicit weakening frame:

```agda
data ESubst : (@0 α β : Scope Name) → Set where
  ESNil  : ESubst mempty β
  ESWk   : α ⊆ β → ESubst α β
  ESCons : {@0 α β : Scope Name} {@0 x : Name}
         → ESubst α β → ETerm β → ESubst (α ▸ x) β

substETop : ETerm α → ETerm (α ▸ x) → ETerm α
substETop u t = substETerm (ESCons (ESWk subRefl) u) t
```

### 3.2 Pass 1: Local Box-Absorption & Dead-Let Simplifier (`optETerm`)

A structurally terminating, scope-preserving bottom-up pass (`ETerm α → ETerm α`):
- `EApp EBox _ ↦ EBox`
- `EApp (ELam _ b) EBox ↦ substETop EBox b`
- `EProj _ EBox _ ↦ EBox`
- `ECase _ EBox _ ↦ EBox`
- `ELet _ EBox b ↦ substETop EBox b`
- `ELet _ u b` when `not (isVarUsedE Zero b)` `↦ substETop EBox b`

### 3.3 Pass 2: Type-Guided Dead-Box Arity Specialization

For every definition `f` in the verified `Signature`:
1. **Call-Site Minimum Arity (`collectMinAll` + `collectMinApp`)**: computes `minArity(f) : Maybe Nat`, the minimum syntactic application depth of every occurrence of `EDef f` in the module (`Nothing` if uncalled internally, `Just 0` if used bare). Implemented with an accumulator `collectMinApp` so Agda verifies structural termination without `{-# TERMINATING #-}`.
2. **Type-Guided Erased Parameter Mask (`computeRawMask`)**: walks leading `(TPi x a b, ELam _ body)` pairs of `(defType f, ebody f)`. Marks parameter `i` as **dead (`False`)** iff:
   - Its Core type `a` is logically erased (`isPropSort (typeSort a)` or WHNF of `unType a` is `TSort _` / `TLevel`), AND
   - Its bound variable has zero occurrences in `body` (`not (isVarUsedE Zero body)`).
   (Relevant value parameters are never dropped, preserving natural calling conventions for external Haskell callers!)
3. **Partial-Application Soundness (`finalizeMask`)**: truncates the raw mask to `minArity(f)` (if `Just n`) and trims trailing `True`s. Thus every internal call site of `f` is guaranteed saturated up to `length (mask f)`, so even higher-order partial applications like `apply (id lzero Bool) true` safely specialize to `apply id true`!
4. **Scope-Safe Rewriting (`stripLamMask` + `applyMasksE` / `applyMasksApp`)**: strips every `False` leading `ELam` via `substETop EBox b`, filters the corresponding arguments out of every `EDef f` application spine, and runs `optETerm` once more.

### 3.4 Before vs. After on Real Coinductive Streams (`test/Coinduction.agda`)

Before `OptimizeErased`, `zipWith` carried 6 erased `Level`/`Type` lambdas and allocated 6 `HBox` applications on every coinductive step:
```haskell
-- BEFORE (Iteration 11): 9 lambdas, 6 HBox applications per step
d_11_zipWith = HFun (\v0 -> HFun (\v1 -> HFun (\v2 -> HFun (\v3 -> HFun (\v4 -> HFun (\v5 ->
  HFun (\v6 -> HFun (\v7 -> HFun (\v8 ->
    HRec 0 [ hApp (hApp v6 (hProj v7 0)) (hProj v8 0)
           , hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp d_11_zipWith HBox) HBox) HBox) HBox) HBox) HBox) v6) (hProj v7 1)) (hProj v8 1)
           ])))))))))

-- AFTER (Iteration 12): 3 lambdas, ZERO HBox applications!
d_11_zipWith = HFun (\v0 -> HFun (\v1 -> HFun (\v2 ->
  HRec 0 [ hApp (hApp v0 (hProj v1 0)) (hProj v2 0)
         , hApp (hApp (hApp d_11_zipWith v0) (hProj v1 1)) (hProj v2 1)
         ])))
```
Similarly, `repeat`, `mapStream`, `take`, `fromList`, `repeatColist`, `takeColist`, `dropAndRepeat`, and `idˢ` all compile with **zero `HBox` parameters and zero `HBox` arguments**!

---

## 4. Verification Results

1. **Agda & `agda2hs` Build**: `make clean-lib && make lib` — **41/41 Agda modules** typechecked (zero `{-# TERMINATING #-}` in `OptimizeErased.agda`) and compiled to Haskell via `agda2hs`.
2. **Formal Agda Unit Tests**: **6/6 PASS** (`Tests`, `TestEtaRecordsUnit`, `TestProjection`, `TestProjectionNeutral`, `TestWellFormed`, `TestScopeCheck` including new native Agda `refl` proof `propOptEraseAndEval : evalOptNotTrueIsFalse ≡ True`).
3. **Tier 3 Native Agda Certificate for `test/TwoLevelSSet.agda`**: 19 defs, 3 datatypes, 2 records (`SSet`, `SSet₁`, `SSet (lsuc ℓ)`, `SSetω`, `SSetω₁`, `_≡ˢ_`, `Jˢ`, `StrictBox` η-record, `StrictRef` mixing `SSet` + `Prop`, `idˢ : SSetω`, `SNat`/`addˢ`) — **`verified = refl` in 6.91s**!
4. **Cabal Test Suite (`test-hs/Main.hs`)**: **65/65 PASS** (0 warnings in app/tests), adding 8 new tests for `SSet` acceptance, `SSet`-in-`Set`/`Prop` datatype & record rejection, forged Tier 2 `SLeqTyp` rejection, `polyId` dead-box arity specialization, partial higher-order application safety, and dead-let elimination.
5. **Full 19-Module Regression Sweep**: **19/19** terminating/productive `test/*.agda` modules pass Tier 1 + Tier 2 + Erasure T1 + Erasure T2 + `Opt λ□` + `--emit-haskell` (and `test/PatternMatch.agda` is properly rejected).
6. **GHC Compilation & Live Execution (`ghc -O1`)**: All 5 extracted modules (`Ext_TerminationPos`, `Ext_Coinduction`, `Ext_PropIrrel`, `Ext_AgdaFeatures`, `Ext_TwoLevelSSet`) compile with **0 GHC warnings** and pass **16/16 runtime assertions** (with zero `HBox` arguments needed for `zipWith`, `repeat`, `take`, `takeColist`, `repeatColist`, `dropAndRepeat`, or `idˢ`!).
