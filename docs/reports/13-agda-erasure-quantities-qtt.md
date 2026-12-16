# Report 13 — Agda `@0` Runtime Quantity Erasure (`QTT` / `--erasure`) Across All Three Verification Tiers

## Executive Summary

Iteration 14 extends **Agda Core** with full, formal, Agda-specific **Quantitative Type Theory (QTT) `@0` Runtime Erasure** (`--erasure`), spanning core syntax, type-directed conversion, typing, unification, certified erasure, independent Tier 2 validation, Tier 3 native Agda certificates, scope-safe `λ□` optimization, and GHC-executable Haskell extraction.

Unlike `Prop` erasure (Iteration 8 & 11), which erases definitional proof-irrelevant terms based on their *universe*, Agda's `@0` erasure is **usage-based**: ordinary `Set`-typed values — such as `Nat` lengths in `Vec0`, `Ty`/`Ctx` indices in GADTs, equality witnesses in records, or helper functions marked `@0` — are erased to `□` (`EBox`) at runtime while guaranteeing that **no `@0`-bound variable, `@0` top-level definition, `@0` constructor field, or `@0` record projection can ever leak into a computationally relevant (`@ω`) result**.

### Key Highlights
- **Core & Raw Quantity Tracking (`Qty = Q0 | QOmega`)**: Added `Qty` to `TPi` / `RPi`, `ExtendTel` (all datatype parameters, indices, constructor fields, record parameters, and record fields), and `Signature.sigDefQty` / `RawDefEntry.rawDefQty`. Conversion `CTPi` strictly enforces `q₁ ≡ q₂` across all 3 tiers (rejecting conversions between `@0 A → B` and `A → B`).
- **Sound TTB `@0` QTT Erasure Rules (`Rules/Erasure.agda`)**: Upgraded the formal erasure judgment from `Γ ⊢ u ⇝ₑ e` to **`Γ ; qenv ⊢ u ⇝ₑ e`** with a scoped runtime quantity environment `QtyEnv α`, enforcing:
  - `ErVar`: `lookupQtyEnv qenv y ≡ QOmega` (blocks returning or computing with `@0` variables).
  - `ErDef`: `getDefQty sig f ≡ QOmega` (blocks calling top-level `@0` definitions at runtime).
  - `ErApp0`: `Γ ⊢ u ∶ El s ta`, `ReducesTo Γ ta (TPi Q0 x dom cod)` → erases the argument to `EBox`.
  - `ErDataCon` / `ErRecCon` + `ErCons` / `ErCons0`: checks each field against `telQtys` and erases every `@0` field directly to `EBox`.
  - `ErProj`: `telQtyAt (recConArgTel rt) f ≡ QOmega` (blocks projecting `@0` record fields at runtime).
  - `ErCaseEmpty` & `ErCaseForced`: handles Agda's `lazyMatch` / forced splits on `@0` scrutinees (`Vec0`, `Var0`, `Tm0`, `Env0`) by eliminating dead empty cases (`AllAbsurdBranches`) and eliminating forced single-branch `@0` splits (`ForcedBranchErased`) via `substEBoxes` while binding all unpacked fields at `Q0` so they can never leak!
  - `ErLet0` & `DEFun0`: erases `@0` local `let` bindings and top-level `@0` definitions to `EBox`.
- **Automatic `@0` Lambda & Argument Stripping (`Checkers/OptimizeErased.agda`)**: Extended `computeRawMask` (`eqQty q Q0 || isErasedParamType ...`) so `@0` parameters are completely stripped from function lambdas and call sites at runtime.
- **Always-On Certified Erasure & `@0` Checking (`Main.hs`)**: Every checked Agda module now runs both **Erasure Tier 1** (`ScopeCheck.eraseSignature`) and **Erasure Tier 2** (`Verify.verifyErasedSignature`) automatically on `IsMain` (not just under `--emit-haskell`).
- **Real Bug Caught by Formal Agda Proof**: Our new native Agda `refl` proof `propEraseLeak0Rejected` in `TestScopeCheck.agda` immediately caught a subtle bug where `tryTCM` in `Checkers/Erasure.agda` wrapped recursive `eraseTermF` calls and could swallow `@0` violation errors into an untyped `QOmega` fallback; we refactored every `tryTCM` site (introducing `AppInfo`) so `tryTCM` only ever wraps type-hint queries and never swallows erasure errors.
- **Real-World `@0` Showcase (`test/ErasedQty.agda`)**: 35 definitions, 9 datatypes, 1 record — including `const0`, `apply0`, top-level `@0 ghostDouble`, `pick0` (dependent split before `@0 n`), `Vec0` (`vcons0` with `@0 n`, `vhead0`, `vtail0`, `vmap0`, `vappend0`), `Subset0` (`@0 wit0` witness field), and a **fully `@0`-erased STLC GADT interpreter** (`Var0`, `Tm0`, `Env0`, `lookupEnv0`, `eval0`, `twiceTm0`, `progTwice0`, `progIf0`) with **zero runtime `Ty`/`Ctx` values** and **2-argument extracted `lookupEnv0`/`eval0`**.

---

## 1. Architecture & Formal Design

### 1.1 Quantities in Core Syntax, Conversion, and Typing

In `src/Agda/Core/Name.agda`:
```agda
data Qty : Set where
  Q0     : Qty
  QOmega : Qty
```
Quantities are attached at every binder boundary:
1. **Dependent function types**: `TPi : Qty → (@0 x : Name) → Type α → Type (α ▸ x) → Term α` (`RPi : Qty → RawType → RawType → RawTerm`).
2. **Telescopes**: `ExtendTel : Qty → (@0 x : Name) → Type α → Telescope (α ▸ x) rβ → Telescope α (x ◂ rβ)` (`List (Qty × RawType)` in `Raw.agda`), uniformly covering datatype parameters, datatype indices, constructor fields, record parameters, and record fields, with helpers `telQtys` and `telQtyAt`.
3. **Top-level definitions**: `sigDefQty : NameIn defScope → Qty` on `Signature` (`rawDefQty : Qty` on `RawDefEntry`).
4. **Conversion (`Rules/Conversion.agda`, `Checkers/Converter.agda`, `Verify.hs`)**: `CTPi` requires matching `q : Qty` on both sides (`decQty q1 q2` in Tier 1, `unless (q1 == q2)` in Tier 2), preventing any conversion between `@0 A → B` and `A → B`.
5. **Agda 2.8.0 Frontend (`app/Agda/Core/ToCore.hs`)**: Translates `Agda.Syntax.Common.getQuantity` (`Quantity0 → Q0`, otherwise `QOmega`) on `I.Pi`, `I.ExtendTel`, and `I.Definition`, and tracks `varTypes :: [(Qty, Maybe Core.Type)]` so dependent motive generalization (`mkCorePi q`) preserves `@0` quantities across case splits (tested by `pick0`).

### 1.2 Scoped QTT Erasure Rules (`src/Agda/Core/Rules/Erasure.agda`)

The formal TTB judgment `Erases Γ qenv u e` maintains a scope-indexed runtime quantity environment `qenv : QtyEnv α`:
```agda
data QtyEnv : (@0 α : Scope Name) → Set where
  QEEmpty  : QtyEnv mempty
  QEExtend : Qty → QtyEnv α → QtyEnv (α ▸ x)
```

| Rule | Premise | Erased Output | QTT Soundness Guarantee |
|---|---|---|---|
| `ErVar y` | `lookupQtyEnv qenv y ≡ QOmega` | `EVar y` | Blocks using any `@0` variable in runtime code |
| `ErDef f` | `getDefQty sig f ≡ QOmega` | `EDef f` | Blocks calling any top-level `@0` def at runtime |
| `ErLam q` | `Erases (Γ , x ∶ dom) (QEExtend q qenv) body eb` | `ELam x eb` | Propagates `Q0`/`QOmega` from `TPi q` (checked against `RPi q` in Tier 2) |
| `ErApp0` | `Γ ⊢ u ∶ El s ta`, `ta ↦* TPi Q0 x dom cod`, `u ⇝ₑ eu` | `EApp eu EBox` | Erases `@0` call arguments without erasing `v` |
| `ErDataCon` / `ErRecCon` | `ErasesTermS Γ qenv (telQtys tel) us es` | `ECon` / `ERecCon` | `ErCons0` erases every `Q0` field directly to `EBox` |
| `ErProj f` | `telQtyAt (recConArgTel rt) f ≡ QOmega`, `u ⇝ₑ eu` | `EProj eu f` | Blocks projecting `@0` record fields at runtime |
| `ErCaseEmpty` | `AllAbsurdBranches d bs` | `EBox` | Eliminates empty/all-absurd splits on `@0` scrutinees |
| `ErCaseForced` | `ForcedBranchErased Γ qenv dt ps bs e` | `substEBoxes rF erhs` | Eliminates single-branch forced `@0` splits (`Vec0`, `Tm0`, `Env0`) with all fields bound at `Q0` |
| `ErLet0` | `Erases (CtxLet Γ x u ty) (QEExtend Q0 qenv) body ev` | `ELet x EBox ev` | Erases `@0` local lets while forbidding runtime use of `x` |
| `DEFun0` | `getDefQty sig f ≡ Q0` | `Just EBox` | Completely erases top-level `@0` definitions |

### 1.3 Independent Tier 2 Verification of `ErCaseForced` (`app/Agda/Core/Verify.hs`)

In `FBHere`, the erased result is `e = substEBoxes rF erhs` (replacing the `nFlds` unpacked `@0` fields `0 .. nFlds-1` with `EBox` and shifting outer variables down by `nFlds`). Because `FBHere` checks `rhs` under `qenvBr = replicate nFlds Q0 ++ qenv`, **none of the field variables `0 .. nFlds-1` can ever appear free in `erhs`**. Therefore, `substEBoxes rF` and `shiftETermV nFlds 0` are exact inverses on valid erased terms, allowing Tier 2 `Verify.hs` to reconstruct `erhs = shiftETermV nFlds 0 e` independently and verify `verifyErases sig ctxBr qenvBr rhs (Just ret') erhs drhs` without trusting `E.substEBoxes` or inflating certificate size.

### 1.4 Soundness Bug Caught & Eliminated (`Checkers/Erasure.agda`)

While writing the formal native Agda negative test `propEraseLeak0Rejected` (`leak0 : @0 Bool → Bool; leak0 x = x`) in `src/Agda/Core/TestScopeCheck.agda`, Agda immediately reported `Right True != Left "erasure: @0 erased variable used in computationally relevant position"`.

**Root cause**: `tryTCM` in `eraseRelevantF` wrapped *both* the type-hint query (`reduceToPi` / `reduceToData` / `reduceToRec` / `inferType`) *and* the recursive `eraseTermF` call. When `eraseTermF` rejected the `@0` variable leak inside `leak0`'s body, `tryTCM` caught that error and fell back to the untyped `QEExtend QOmega qenv` branch!

**Fix**: Refactored every case of `eraseRelevantF` and `eraseTermF` (introducing a tiny `AppInfo` helper ADT for `TApp`) so `tryTCM` **only** wraps type-hint lookup (`mPi`, `mPars`, `info`, `mtu`, `mScrut`, `mEu`), and every recursive `eraseTermF` / `eraseBranchesF` / `eraseForcedBranchF` executes outside `tryTCM`.

---

## 2. Extracted Haskell Showcase (`test/ErasedQty.agda`)

With Certified Erasure + `Opt λ□` (`computeRawMask` stripping both `@0` and `Level`/`Type`/`Prop` parameters), `test/ErasedQty.agda` extracts to clean, zero-`unsafeCoerce`, zero-overhead Haskell:

```haskell
-- Top-level `@0 ghostDouble` completely erased:
d_10_ghostDouble = HBox

-- `const0 : {A : Set} → A → @0 Nat → A` stripped from 3 args to 1:
d_7_const0 = HFun (\v0 -> v0)

-- `vhead0 : {@0 A : Set} {@0 n : Nat} → Vec0 A (suc n) → A` stripped from 3 args to 1:
d_13_vhead0 = HFun (\v0 -> case v0 of { HBox -> HBox; HCon _ 0 _ -> HBox; HCon _ 1 [v1, v2, v3] -> v2; ... })

-- `posFive : Subset0 Nat (λ n → n ≡ 5)` erases equality proof `wit0` to HBox:
d_22_posFive = HRec 0 [5, HBox]

-- `eval0 : {@0 Γ : Ctx} {@0 A : Ty} → Tm0 Γ A → Env0 Γ → ⟦ A ⟧ᵀ`:
-- Stripped from 4 args to 2, forced `Case List Γ` / `Case Ty A` splits completely eliminated!
d_27_eval0 = HFun (\v0 -> HFun (\v1 -> case v0 of ...))

-- `twiceTm0` allocates ZERO `Ty` or `Ctx` values at runtime (all `@0` fields are `HBox`):
d_29_twiceTm0 = HCon 7 1 [HBox, HBox, HCon 7 1 [HBox, HBox, ...]]
```

---

## 3. Verification Results

All checks passed with **zero warnings** and **zero failures**:

| Verification Layer | Result | Details |
|---|---|---|
| **`agda2hs` Compilation (`make lib`)** | **41/41 PASS** | All Agda kernel, checker, erasure, and optimization modules compile cleanly |
| **Formal Agda Unit Tests** | **6/6 PASS** | `Tests`, `TestEtaRecordsUnit`, `TestProjection`, `TestProjectionNeutral`, `TestWellFormed`, `TestScopeCheck` (incl. native `refl` proofs `propOptConst0Eval` & `propEraseLeak0Rejected`) |
| **Cabal Test Suite (`test-hs/Main.hs`)** | **84/84 PASS** | +11 new `@0` QTT tests (end-to-end positive, 5 negative T1 erasure leaks, `CTPi` T1 mismatch, 4 forged T2 conversion/erasure attacks), **0 warnings** |
| **Full `test/*.agda` Regression Sweep** | **22/22 PASS** | **21/21** terminating/productive modules pass Tier 1 + Tier 2 + Erasure T1 + Erasure T2 + `Opt λ□` + `--emit-haskell`; `PatternMatch.agda` rejected by termination check |
| **Live GHC `-O1` Execution (`ErasedQty.agda`)** | **7/7 PASS** | `ghostDouble = □`, `pick0 true 10 = 11`, `pick0 false 10 = 10`, `vhead0 (vtail0 (vmap0 (+10) vec1234)) = 12`, `addVal0 posFive 2 = 7`, `eval0 progTwice0 eNil0 = 5`, `eval0 progIf0 eNil0 = 4` |
| **Tier 3 Native Agda Cert (`CertErasedQty.agda`)** | **PASS (25.50s)** | Zero-trust `verified = refl` inside Agda on `test/ErasedQty.agda` (35 defs, 9 datas, 1 rec) |
