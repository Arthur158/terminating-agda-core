# Report 07 — Definitional Proof Irrelevance (`Prop ℓ` & `Propωₙ`) and Strict-Prop Elimination Soundness

## 1. Motivation & Theoretical Foundation

Both **Agda** (`{-# OPTIONS --prop #-}`) and **MetaRocq / Rocq** (`SProp`) provide a universe of **definitionally proof-irrelevant propositions** following **Gilbert, Cockx, Sozeau, and Tabareau (POPL 2019), *"Definitional Proof-Irrelevance without K"*** — where any two inhabitants of a proposition $P : \mathsf{Prop}_\ell$ are definitionally equal ($p \equiv q : P$) without requiring Axiom K or sacrificing decidable typechecking and subject reduction.

Implementing `Prop` soundly in Agda Core requires four tightly coordinated pieces in the Trusted Theory Base (TTB):
1. A disjoint universe hierarchy `Prop ℓ` and `Propωₙ` alongside `Set ℓ` and `Setωₙ`, with exact `sucSort`, `funSort`, and `piSort` rules.
2. A single type-directed conversion rule `CPropIrrel` equating any two terms at any `Prop`-sorted type in $O(1)$ time.
3. **Prop-to-Set large elimination soundness (`propElimOk`)** on `TCase`, preventing `Squash Bool → Bool` from leaking irrelevance into `Set` (which would prove `true ≡ false`), while still permitting empty-`Prop` elimination (`⊥ᵖ → A`) and impossible-index absurd elimination (`true ≡ᵖ false → A`).
4. **Prop-record field & projection soundness (`propProjOk`)** on both `WfRecord` and `TyProj`, preventing `Prop` records from storing/projecting relevant `Set` fields, while permitting `Prop` records with `Prop` fields (`PAnd`), `Set` records with `Prop` fields (`Subset`), and `Prop` datatypes with `Set` constructor fields (`Squash`, `∃ᵖ`).

---

## 2. Core Language & TTB Rules

### 2.1 Sort Hierarchy (`Syntax/Term.agda`, `Syntax/Strengthening.agda`)

```agda
data Sort (@0 α : Scope Name) : Set where
  STyp     : Term α → Sort α   -- Set ℓ
  SProp    : Term α → Sort α   -- Prop ℓ
  SInf     : Nat    → Sort α   -- Setωₙ
  SPropInf : Nat    → Sort α   -- Propωₙ
```

- **`isPropSort`**: `True` on `SProp _` and `SPropInf _`; `False` on `STyp _` and `SInf _`.
- **`sucSort`** (propositions themselves are *relevant* types!):
  - `Prop ℓ : Set (lsuc ℓ)` (`sucSort (SProp l) = STyp (TLSuc l)`)
  - `Propωₙ : Setωₙ₊₁` (`sucSort (SPropInf n) = SInf (1 + n)`)
  *(Never `Prop : Prop`, which would collapse all propositions into one!)*
- **`funSort`** (codomain-Prop closure, matching Agda `--prop` & POPL 2019):
  - Any function type `(x : A) → B` whose codomain `B` lives in `Prop ℓ₂` / `Propωₘ` lives in `Prop (ℓ₁ ⊔ ℓ₂)` / `Propω` (since pointwise irrelevant functions are definitionally equal by function extensionality).
  - Any function type whose codomain lives in `Set ℓ₂` / `Setωₘ` lives in `Set (ℓ₁ ⊔ ℓ₂)` / `Setω`.
- **`piSort`**: when the codomain sort `l` depends on the bound variable `x` (universe-polymorphic functions), `strengthenSort` returns `Nothing` and `piSort` lifts to **`SPropInf 0` (`Propω`)** if `isPropSort l`, or **`SInf 0` (`Setω`)** otherwise!

### 2.2 Type-Directed Conversion (`Rules/Conversion.agda`, `Checkers/Converter.agda`)

- **`ConvSort`**: added `CSortProp (u ≤ˡ v) (v ≤ˡ u)` and `CSortPropInf m n (m ≡ n)`. `Set` and `Prop` are strictly disjoint.
- **`ConvTerm`**: added a single rule:
  ```agda
  CPropIrrel :
      {@0 s : Sort α} {@0 ty : Term α}
    → @0 isPropSort s ≡ True
    ---------------------------------
    → Γ ⊢ u ≅ v ∶ El s ty
  ```
  In `convertTermCheck`, `isPropSort sa` is checked *first*, before reducing `ta`, `u`, or `v` — giving $O(1)$ definitional proof irrelevance everywhere (including inside constructor arguments, record fields like `Subset`, and function applications!).

### 2.3 Large Elimination & Record Projection Soundness (`Rules/Typing.agda`, `Rules/WellFormed.agda`)

- **`TyCase` guard (`propElimOk`)**:
  ```agda
  allBranchesAbsurd BsNil                    = True
  allBranchesAbsurd (BsCons (BAbsurd _ _) bs) = allBranchesAbsurd bs
  allBranchesAbsurd (BsCons (BBranch _ _ _) _) = False

  propElimOk ds ms bs = not (isPropSort ds) || isPropSort ms || allBranchesAbsurd bs
  ```
  - Eliminating a `Prop` datatype into a `Prop` motive (`mapSquash`, `bindSquash`, `symᵖ`, `transᵖ`): **ALLOWED**.
  - Eliminating an empty `Prop` datatype (`⊥ᵖ → A`) or an indexed `Prop` datatype whose every branch is `BAbsurd` (`true ≡ᵖ false → A`): **ALLOWED**.
  - Eliminating an inhabited `Prop` datatype with any `BBranch` into a `Set` motive (`unsquash : Squash Bool → Bool`): **REJECTED** by both Tier 1 (`TypeCheck.agda`) and Tier 2 (`Verify.hs`)!
- **`TyProj` & `WfRecord` guard (`propProjOk`)**:
  - `propProjOk rs fs = not (isPropSort rs) || isPropSort fs`.
  - Enforced both at record declaration time (`WfTelescopeBounded Γ k isRec tel` with `isRec = True` for `WfRecord`, `isRec = False` for `WfDataConstructor`) **and** at every projection site (`TyProj`)!
  - `Squash (A : Set a) : Prop a` (`isRec = False`) and `Subset (A : Set a) (P : A → Prop b) : Set (a ⊔ b)` (`isPropSort (STyp _) = False`) and `PAnd (P : Prop a) (Q : Prop b) : Prop (a ⊔ b)` (`isPropSort (SProp _) = True`) all **PASS**, while `record BadBox (A : Set) : Prop where field unbox : A` is **REJECTED**!
- **Sort Typing & Well-Formedness**: added `TyProp`, `TyPropInf`, `WfSortProp`, `WfSortPropInf`, complete 12-constructor `SortLeq` across `STyp`/`SProp`/`SInf`/`SPropInf`, plus `NoOccSortProp`/`NoOccSortPropInf` (positivity) and `SCSortProp`/`SCSortPropInf` (termination).

### 2.4 Haskell Front-End (`ToCore.hs`) & Independent Tier 2 Validator (`Verify.hs`)

- `ToCore.hs`: added `I.UProp ↦ SProp`, `I.Inf I.UProp n ↦ SPropInf n`, and `I.DontCare t ↦ toCore t` (unwrapping Agda's irrelevant term wrapper cleanly).
- `ToRaw.hs`, `EmitAgda.hs`, `PrettyPrint.hs`: updated for `RSProp` / `RSPropInf`.
- `Verify.hs`: independently enforces `isPropSortV` on `CPropIrrel`, `propElimOkV` on `TyCase`, `propProjOkV` on `TyProj` and `WfRecord`, and all 12 `SortLeq` constructors.

---

## 3. Verification Summary

| Verification Layer | Suite / Target | Result |
|---|---|---|
| **Agda → Haskell (`agda2hs`)** | All 37 core Agda modules (`make clean-lib && make lib`) | **37/37 compiled cleanly** |
| **Formal Agda Unit Tests** | `Tests`, `TestEtaRecordsUnit`, `TestProjection`, `TestProjectionNeutral`, `TestWellFormed`, `TestScopeCheck` | **6/6 PASS** |
| **Cabal Build (`ghc-9.10.3`)** | `lib:agda-core`, `exe:agda-core`, `test:agda-core-tests` | **0 errors, 0 warnings** |
| **Cabal Test Suite (`test-hs/Main.hs`)** | 37 tests (incl. `Squash` + `CPropIrrel`, `⊥ᵖ → Bool`, negative `unsquash` Prop→Set, negative `BadBox` Prop record with Set field, forged T2 `CPropIrrel` on Set, forged T2 `TyCase` Prop→Set) | **37/37 PASS** |
| **End-to-End Agda Module (`test/PropIrrel.agda`)** | 14 defs, 8 datatypes, 2 records (`⊥ᵖ`, `exfalsoᵖ`, `⊤ᵖ`, `topIrr`, `Squash`, `squashIrr`, `mapSquash`, `bindSquash`, `∃ᵖ`, `existsIrr`, `PAnd`, `pandSym`, `pandIrr`, `Subset`, `subsetIrr`, `_≡ᵖ_`, `symᵖ`, `transᵖ`, `noConfusionᵖ`, `propId`, `propConst`) | **Tier 1 ✅ Tier 2 ✅ Tier 3 (`verified = refl`) in 7.22s ✅** |
