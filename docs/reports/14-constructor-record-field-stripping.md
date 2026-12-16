# Report 14 — Certified Scope-Safe Constructor & Record Field Arity Stripping (Pass 3 of `OptimizeErased`)

## Executive Summary

Iteration 15 completes Agda Core's zero-overhead erased data-layout pipeline by adding **Pass 3: Certified Scope-Safe Constructor & Record Field Arity Stripping** to `src/Agda/Core/Checkers/OptimizeErased.agda` (the Agda-specific analogue of MetaRocq's `ERemoveParams` / constructor-block compaction pass).

While Pass 2 (Iterations 12 & 14) stripped `@0`, `Prop`, `Type`, and `Level` parameters from **function lambdas and call sites**, constructor and record values in memory still stored `HBox` slots for erased fields (e.g., `vcons0` stored `[HBox, x, xs]`, `Subset0` stored `[5, HBox]`, and `twiceTm0` contained **20 `HBox`es**). Pass 3 eliminates **every** dead `@0`, `Prop`, `Type`, and `Level` field from `ECon`, `ERecCon`, `EBBranch` pattern bindings, and remaps `EProj` projection indices — with **100% intrinsic Agda scope safety** (`ETerm α → ETerm α`) and a **whole-signature usage safeguard**.

### Concrete Runtime Layout Impact (`test/ErasedQty.agda`)
| Type / Constructor | Before Pass 3 | After Pass 3 | `HBox`es Remaining |
|---|---|---|---|
| `Vec0.vcons0 {@0 n} x xs` | `HCon 4 1 [HBox, x, xs]` (3 fields) | `HCon 4 1 [x, xs]` (2 fields — exact `List` layout!) | **0** |
| `Subset0 { val0 ; @0 wit0 }` (`posFive`) | `HRec 0 [5, HBox]` (2 fields) | `HRec 0 [5]` (1 field) | **0** |
| `Tagged0 { @0 tag0 ; payload0 }` (`taggedTen`) | `HRec 1 [HBox, 10]`, `hProj v0 1` | `HRec 1 [10]`, **`hProj v0 0`** | **0** |
| `Var0.vz0` / `Var0.vs0` | 2 fields / 4 fields | **0 fields / 1 field** | **0** |
| `Tm0.tVar0` / `tLam0` / `tApp0` / `tIf0` | 2 / 3 / 4 / 4 fields | **1 / 1 / 2 / 3 fields** | **0** |
| `Env0.eCons0` | 4 fields | **2 fields** | **0** |
| `twiceTm0` (full STLC AST) | **20 `HBox`es** | Pure untyped de Bruijn AST | **0** |

---

## 1. Intrinsically Scope-Safe Design

### 1.1 Generalized `EBBranch` & Slot-Indexed `EProj` (`Syntax/Erased.agda`)
To let Pass 3 compact pattern-match binder scopes and remap record projection indices while keeping **both** `evalEVal` (the Agda-verified evaluator) and `EmitHaskell.hs` completely unchanged:
1. **`EBBranch`** now carries its own compacted reverse scope `{@0 rF : RScope Name} → Singleton c → Singleton rF → ETerm (α ◂▸ rF) → EBranch α c`. Unoptimized erasure (`Rules/Erasure.agda`, `Checkers/Erasure.agda`, `Verify.hs`) continues to instantiate `rF = dataFieldScope c` with zero TTB changes.
2. **`EProj`** takes `(rn : NameRec) → ETerm α → Index → ETerm α` (same Haskell representation `EProj Index ETerm Index`, zero changes to `Verify.hs` or `EmitHaskell.hs`), exposing `rn` at runtime for record-mask lookup and allowing `Index` remapping.
3. **Intrinsically scope-safe branch substitution (`maskRScope`, `maskSingRScope`, `extESubstMask`)**:
   ```agda
   maskRScope : List Bool → RScope Name → RScope Name
   maskRScope _            []              = []
   maskRScope []           rβ              = rβ
   maskRScope (True  ∷ ms) (Erased y ∷ ys) = Erased y ∷ maskRScope ms ys
   maskRScope (False ∷ ms) (_        ∷ ys) = maskRScope ms ys

   extESubstMask : (r : Singleton rβ) → (ms : List Bool) → ESubst α γ
                 → ESubst (α ◂▸ rβ) (γ ◂▸ maskRScope ms rβ)
   extESubstMask ([] ⟨ refl ⟩)              _            σ = σ
   extESubstMask ((Erased y ∷ ys) ⟨ refl ⟩) []           σ = extESubstKeep ((Erased y ∷ ys) ⟨ refl ⟩) σ
   extESubstMask ((Erased y ∷ ys) ⟨ refl ⟩) (True  ∷ ms) σ = extESubstMask (ys ⟨ refl ⟩) ms (liftBindESubst {x = y} σ)
   extESubstMask ((Erased y ∷ ys) ⟨ refl ⟩) (False ∷ ms) σ = extESubstMask (ys ⟨ refl ⟩) ms (ESCons {x = y} σ EBox)
   ```
   Agda's typechecker proves statically that every dropped binder is replaced with `EBox` and every kept binder and outer variable in `α` is shifted to its exact new de Bruijn index — even under arbitrary interleaved masks like `[@0 a, b, @0 c, d] → [b, d]`.

### 1.2 Three-Stage Pass 3 Algorithm (`OptimizeErased.agda` & `ScopeCheck.agda`)
Pass 3 runs immediately after Pass 1 (`optETerm`) and Pass 2 (`rewriteDefsWithMasks`):
1. **Type-Guided Candidate Field Masks (`computeTelFieldMask`)**:
   For every constructor `c` of datatype `d` (under `addContextTel CtxEmpty (dataParTel dt)`) and every record `rn` (under `addContextTel CtxEmpty (recParTel rt)`), computes `keep = not (eqQty q Q0 || isErasedParamType rsig ctx a)`. Relevant fields (`QOmega` non-`Prop`/`Type`/`Level`) always stay `True`, preserving exact public runtime ABI.
2. **Whole-Signature Usage Safeguard (`collectUsedFieldsAll`)**:
   Scans every Pass-2 erased body in the signature:
   - In every `EBBranch (sing c) rF body`, checks `isVarUsedE (listLenIdx bs) body` for each field position (matching `α ◂▸ [f₀, ..., fₖ₋₁]` with zero subtraction!) and ORs into `conMasks[d][c]`.
   - In every `EProj rn u f`, sets `recMasks[rn][f] := True`.
   This guarantees that **no field still referenced anywhere in `λ□` can ever be dropped**.
3. **Scope-Safe Rewriting (`stripFieldsDefs`)**:
   - `ECon d c us` → `filterByMask conMask`
   - `EBBranch rc rF body` → `EBBranch rc (maskSingRScope m rF) (substETerm (extESubstMask rF m (ESWk subRefl)) body')`
   - `ERecCon rn us` → `filterByMask recMask`
   - `EProj rn u f` → `EProj rn u' (remapProjIdx recMask f)` (shifts `f` down by the count of stripped fields before `f`)
   - Followed by a final local `optETerm` cleanup pass.

---

## 2. Verification Results

All checks passed with **zero warnings** and **zero failures**:

| Verification Layer | Result | Details |
|---|---|---|
| **`agda2hs` Compilation (`make lib`)** | **41/41 PASS** | All Agda kernel, checker, erasure, and optimization modules compile cleanly |
| **Formal Agda Unit Tests** | **6/6 PASS** | `Tests`, `TestEtaRecordsUnit`, `TestProjection`, `TestProjectionNeutral`, `TestWellFormed`, `TestScopeCheck` (incl. new native Agda `refl` proof `propStripFieldsEval` checking 1-field `ECon`/`ERecCon` + remapped `EProj 0` + eval) |
| **Cabal Test Suite (`test-hs/Main.hs`)** | **89/89 PASS** | +5 new Pass 3 tests (`@0` ctor stripping, leading `@0` rec + `EProj 1→0`, `Prop` rec field stripping, `Type`/`Set 0` rec field stripping, interleaved `[@0 a, b, @0 c, d]` de Bruijn shifting), **0 warnings** |
| **Full `test/*.agda` Regression Sweep** | **22/22 PASS** | **21/21** terminating/productive modules pass Tier 1 + Tier 2 + Erasure T1/T2 + `Opt λ□` Pass 1–3 + `--emit-haskell`; `PatternMatch.agda` rejected by termination check |
| **Live GHC `-O1` Execution (`ErasedQty.agda`)** | **12/12 PASS** | All functional checks + `countBoxes vec12 == 0`, `countBoxes posFive == 0`, `countBoxes taggedTen == 0`, `countBoxes twiceTm0 == 0`, and `addTagged0 taggedTen 5 == 15` (`hProj v0 0`!) |
| **Live GHC `-O1` Execution (`RealWorldSuite.agda`)** | **9/9 PASS** | Typeclasses (`mconcat`, `addMaybes`), verified `sort` + erased `Prop` proofs, STLC GADT `eval` all pass identically |
| **Tier 3 Native Agda Cert (`CertErasedQty.agda`)** | **PASS (33.24s)** | Zero-trust `verified = refl` inside Agda on updated `test/ErasedQty.agda` (38 defs, 9 datas, 2 recs) |
