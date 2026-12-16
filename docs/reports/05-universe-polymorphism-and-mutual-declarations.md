# Report 05 — Universe Polymorphism (`Level` + Max-Plus `Sort` Algebra), Dependent Motive Generalization, and Two-Pass Mutual Declaration Pre-Registration

## 1. Motivation & Theory

Prior to Iteration 6, Agda Core represented universes solely by closed natural numbers (`STyp : Nat → Sort α`). That single design restriction blocked nearly all idiomatic Agda code — starting with `Agda.Builtin.Equality` (`_≡_ : {a : Level} {A : Set a} → A → A → Set a`) and `test/EtaExampleNathaniel.agda`. Specifically, auditing `test/EtaExampleNathaniel.agda` revealed four orthogonal gaps:

1. **Universe polymorphism (`Level` & `Setω`)**: First-class `Level` terms (`lzero`, `lsuc`, `_⊔_`, level variables, and expressions returning `Level`), dependent universe sorts `Set ℓ`, and transfinite sorts `Setωₙ` (`SInf n`) for functions quantifying over `Level` (such as `id : (a : Level) → (A : Set a) → A → A : Setω₀`).
2. **Definitional Max-Plus level algebra**: Agda identifies universe levels modulo the commutative, associative, idempotent max-plus semiring axioms (`a ⊔ lzero = a`, `a ⊔ b = b ⊔ a`, `(a ⊔ b) ⊔ c = a ⊔ (b ⊔ c)`, `a ⊔ a = a`, `lsuc (a ⊔ b) = lsuc a ⊔ lsuc b`, `a ⊔ lsuc a = lsuc a`) *plus* WHNF reduction of open/defined level terms — both for sort conversion (`Γ ⊢ k ≅ˢ l`), term conversion at type `Level` (`Γ ⊢ u ≅ v ∶ Level`), and predicative universe bounds on datatype constructors and record fields (`Γ ⊢ k ≤ˢ l`).
3. **Mutual / forward declarations**: Agda modules frequently declare mutually recursive definitions or forward-referenced types (e.g., `Tms'` declared before `Tms•` and `Tms▷` in `EtaExampleNathaniel.agda`, or `even`/`odd`). Single-pass compilation fails with "unknown definition" on any forward reference.
4. **Dependent elimination with later-bound dependent arguments**: In `_◆_ : (Θ Γ Δ : Ctx) → Tms Θ Γ → Tms Θ Δ → Tms Θ (Γ ▷▷ Δ)`, Agda's `CompiledClauses` splits on `Δ` *after* binding `δ : Tms Θ Γ` and `σ : Tms Θ Δ`. A naïve weakened constant `TCase` motive neither refines the return type `Tms Θ (Γ ▷▷ Δ)` nor updates `σ`'s type from `Tms Θ Δ` to `Tms Θ •` / `Tms Θ (Δ' ▷)`. Similarly, indexed dependent eliminators like `J : (P : (y : A) → x ≡ y → Set b) → P x refl → (p : x ≡ y) → P y p` require abstracting both the scrutinee `p` and its index variable `y` into the `TCase` motive.

---

## 2. Core Language & Trusted Theory Base (TTB) Design

### 2.1 First-Class `Level` Terms and Universe-Polymorphic `Sort` (`Syntax/Term.agda`, `Syntax/Strengthening.agda`)

We extended `Term α` with four level constructors and upgraded `Sort α` to carry arbitrary open level terms plus transfinite `Setωₙ`:

```agda
data Sort (@0 α : Scope Name) : Set where
  STyp : Term α → Sort α   -- Set ℓ (where ℓ : Level)
  SInf : Nat    → Sort α   -- Setωₙ (SInf 0 = Setω, SInf 1 = Setω₁, ...)

-- Added to Term α:
TLevel : Term α
TLZero : Term α
TLSuc  : Term α → Term α
TLMax  : Term α → Term α → Term α
```

Derived sort combinators:
- `levelSort = STyp TLZero` (`Set₀`) and `levelType = El levelSort TLevel`.
- `sucSort (STyp l) = STyp (TLSuc l)` and `sucSort (SInf n) = SInf (1 + n)`.
- `funSort`: `STyp l₁ × STyp l₂ ↦ STyp (TLMax l₁ l₂)`, `STyp _ × SInf m ↦ SInf m`, `SInf n × STyp _ ↦ SInf n`, `SInf n × SInf m ↦ SInf (max n m)`.
- **`piSort`** (placed in `Syntax/Strengthening.agda` to keep `Term.agda` acyclic):
  ```agda
  piSort : {@0 x : Name} → Sort α → Sort (α ▸ x) → Sort α
  piSort k l = case strengthenSort (subBindDrop subRefl) l of λ where
    (Just l') → funSort k l'
    Nothing   → funSort k (SInf 0)
  ```
  When the codomain sort `l` does *not* depend on the bound variable `x` (e.g., `(A : Set a) → A → A`), strengthening succeeds and returns `funSort k l'`. When `l` *does* depend on `x` (e.g., `(a : Level) → (A : Set a) → A → A`), strengthening returns `Nothing` and `piSort` cleanly lifts the function space to `Setω` (`funSort k (SInf 0)`), matching Agda's exact universe rules without requiring `Level`-dependent `SInf` or impredicativity.

All syntax traversals (`Weakening`, `Substitute`, `Strengthening`, `VarInTerm`, `Raw`, `ScopeCheck`) were updated for `Sort α` containing `Term α` and the four new `Term` constructors. Notably, `dataSort` and `recSort` live in `dataParScope d` / `recParScope rn` so universe-polymorphic datatypes like `data _≡_ (a : Level) (A : Set a) (x : A) : A → Set a` carry `dataSort = STyp (TVar a)` and instantiate via `instDataSort dt pars` / `instRecSort rt pars`.

### 2.2 Cut-Free Max-Plus Level Inequality Judgment `LevelLeq` (`Rules/Conversion.agda`)

A key theoretical choice was how to formalize universe-level equality and inequality in the TTB. Rather than baking in ad-hoc normalization functions or adding an unsound/uncheckable transitivity cut rule, we formalized a **cut-free, syntax-directed Max-Plus inequality judgment** `Γ ⊢ u +[ k ]≤ˡ v` (meaning $u + k \le v$ in the max-plus semiring, where `k : Index` is a Peano offset avoiding `Nat` pattern matching for `agda2hs`):

```agda
data LevelLeq {α} Γ where
  LLRefl    : Γ ⊢ u +[ Zero ]≤ˡ u
  LLZero    : Γ ⊢ TLZero +[ Zero ]≤ˡ v
  LLSucL    : {@0 ik : Index} → Γ ⊢ u +[ Suc ik ]≤ˡ v → Γ ⊢ TLSuc u +[ ik ]≤ˡ v
  LLSucR    : {@0 ik : Index} → Γ ⊢ u +[ ik ]≤ˡ v → Γ ⊢ u +[ ik ]≤ˡ TLSuc v
  LLSucBoth : {@0 ik : Index} → Γ ⊢ u +[ ik ]≤ˡ v → Γ ⊢ u +[ Suc ik ]≤ˡ TLSuc v
  LLMaxL    : {@0 ik : Index} → Γ ⊢ u +[ ik ]≤ˡ w → Γ ⊢ v +[ ik ]≤ˡ w → Γ ⊢ TLMax u v +[ ik ]≤ˡ w
  LLMaxR1   : {@0 ik : Index} → Γ ⊢ u +[ ik ]≤ˡ v → Γ ⊢ u +[ ik ]≤ˡ TLMax v w
  LLMaxR2   : {@0 ik : Index} → Γ ⊢ u +[ ik ]≤ˡ w → Γ ⊢ u +[ ik ]≤ˡ TLMax v w
  LLRedL    : {@0 ik : Index} → @0 ReducesTo Γ u u' → Γ ⊢ u' +[ ik ]≤ˡ v → Γ ⊢ u +[ ik ]≤ˡ v
  LLRedR    : {@0 ik : Index} → @0 ReducesTo Γ v v' → Γ ⊢ u +[ ik ]≤ˡ v' → Γ ⊢ u +[ ik ]≤ˡ v
  LLNeu     : Γ ⊢ u ~ v ∶ a → Γ ⊢ u +[ Zero ]≤ˡ v
```

**Why this 11-rule calculus is remarkable:**
1. **Soundness**: Every rule is directly valid in the standard $(\mathbb{N}, \max, +)$ interpretation (plus $\beta\delta\iota\zeta$-equivalence via `LLRedL`/`LLRedR` and neutral congruence via `LLNeu`). There is no cut/transitivity rule, so `LevelLeq` derivations are completely checkable in linear time by Tier 2 (`Verify.hs`).
2. **Completeness for Max-Plus**: Distributing `TLSuc` over `TLMax` (`lsuc (a ⊔ b) ≤ lsuc a ⊔ lsuc b`) works automatically because `LLSucL` accumulates the offset `k` *before* `LLMaxL` splits `a ⊔ b`, and then `LLMaxR1`/`LLMaxR2` + `LLSucBoth` cancel the offset against each branch!
3. **Unifies three judgments**:
   - **Sort conversion** (`ConvSort`): `CSortTyp (Γ ⊢ u +[0]≤ˡ v) (Γ ⊢ v +[0]≤ˡ u)`, plus `CSortRefl` and `CSortInf m n (m ≡ n)`.
   - **Level term conversion** (`ConvTerm`): `CLevel (Γ ⊢ u +[0]≤ˡ v) (Γ ⊢ v +[0]≤ˡ u)` at type `TLevel` (type-directed!).
   - **Universe bounds** (`SortLeq` in `Rules/WellFormed.agda`): `SLeqTyp (Γ ⊢ u +[0]≤ˡ v)`, `SLeqTypInf` (`Set u ≤ Setωₙ`), and `SLeqInf m n (m ≤ n)`.

The decision procedure in `Checkers/Converter.agda` (`checkLevelLeqF` + `checkLevelLeqAtom`) peels `TLMax` and `TLSuc` on the left (reducing via WHNF as needed), then recursively searches `TLMax` and `TLSuc` on the right (`LLMaxR1`/`LLMaxR2`, `LLSucBoth`/`LLSucR`) down to `LLZero`, `LLRefl`, or `LLNeu`.

### 2.3 Typing, Positivity, and Well-Formedness Updates

- **`Rules/Typing.agda` & `Checkers/TypeCheck.agda`**:
  - `TyType` now requires `Γ ⊢ l ∶ levelType` to prove `Γ ⊢ TSort (STyp l) ∶ sortType (STyp (TLSuc l))` — preventing ill-typed terms inside sorts!
  - Added `TyInf` (`Γ ⊢ TSort (SInf n) ∶ sortType (SInf (1 + n))`), `TyLevel`, `TyLZero`, `TyLSuc`, `TyLMax`.
  - Updated `inferCaseF`, `checkLambdaF`, `inferSort` to call `convSorts ctx` (supporting Max-Plus sort conversion everywhere).
- **`Rules/WellFormed.agda` & `Checkers/WellFormed.agda`**:
  - Added `WfSort Γ s` (`WfSortTyp (Γ ⊢ l ∶ levelType) | WfSortInf`), checked for both `dataSort` (in `MkWfDatatype`) and `recSort` (in `MkWfRecord`) under `Γpars`.
  - Updated `WfTelescopeBounded` to weaken the target sort `k` (`weakenSort (subBindDrop subRefl) k`) when stepping under each field binder, because `k` can now mention parameter variables!
- **`Rules/Positivity.agda` & `Checkers/Positivity.agda`**:
  - Split `NoOccSort` into `NoOccSortTyp (NoOcc d Γ l)` (checking the level expression itself!) and `NoOccSortInf`, and added `NoOccLevel`, `NoOccLZero`, `NoOccLSuc`, `NoOccLMax`.

---

## 3. Haskell Compiler Front-End & Three-Tier Verification Updates

### 3.1 `ToCore.hs`: `Agda.Primitive`, `I.Level`/`I.Sort`, and Dependent Motive Generalization

1. **Universe & Level Translation**:
   - `I.Def` recognizes `Agda.Primitive.{Level, lzero, lsuc, _⊔_}` (including η-expansion for partially applied `lsuc` and `_⊔_`).
   - `I.Level (I.Max c ps)` translates constant offsets `c` and `I.Plus k t` summands into `TLZero`/`TLSuc`/`TLMax`.
   - `I.Sort` translates `I.Univ I.UType`, `I.Inf I.UType`, `I.LevelUniv`, and unreduced sort combinators `I.UnivSort`, `I.FunSort`, `I.PiSort` directly via `Core.sucSort`/`Core.funSort`/`Core.piSort`.
2. **Dependent Motive Generalization (`clauseToCore`)**:
   - We upgraded `unnestPiWithHeads` to `unnestPiWithTypes :: Int -> Core.Type -> [Maybe Core.Type] -> ...`, tracking each local variable's exact `Core.Type` in the scope where it was bound.
   - When `CC.Case` splits on Core variable `k` and either `ty` or any later-bound variable's type `afterTys !! j` mentions `k`:
     - Fold `afterTys` onto `ty` into `piTy = foldr mkCorePi ty afterTys` (in scope `N - k`, where `var 0` is the scrutinee).
     - Extract `ixVarMap = buildIxVarMap mScrutTy` mapping any distinct, non-parameter free index variables of `scrutIxs` to the motive's index binders `1 .. idcs`.
     - Remap `piTy` into the motive scope `N + idcs + 1` (`remapGenMotive`), abstracting both the scrutinee (`0`) and any index variables (`1 .. idcs`).
     - In each constructor branch, wrap the body in `k` lambdas (`iterate TLam clause !! k`) with `renamingList` mapping later variables `r < k` to the newly re-bound refined variables `0 .. k-1` and outer variables `r > k` to `r + ar + k`.
     - Apply the resulting `TCase` to `[TVar (k-1), ..., TVar 0]`.
   - When a split is non-dependent (no occurrence of `k` in `ty` or `afterTys`), the zero-overhead constant weakened motive is preserved.
   - This single general mechanism unlocks *both* dependent later-argument refinement (as in `_◆_` in `EtaExampleNathaniel.agda`) *and* full dependent indexed elimination (`J` on `_≡_`) with **zero changes to Agda Core's typing rules**.

### 3.2 `Main.hs`: Two-Pass Module Pre-Registration & `GeneralizableVar` Skipping

- `agdaCoreCompile` now collects `[Internal.Definition]`, and `agdaCorePostModule` runs two passes:
  - **Pass 1a (`registerTypeDecls`)**: Pre-registers all `Datatype`s (and their `dataCons` arities) and `Record`s (and their constructors + projections).
  - **Pass 1b (`registerValueDecls`)**: Pre-registers all functions, axioms, and constructor names while cleanly skipping surface-only `Internal.GeneralizableVar` (`variable Γ Δ : Ctx`).
  - **Pass 2 (`convertModuleDecls`)**: Converts every declaration using the complete module-wide symbol table, enabling forward references (`Tms'` referencing `Tms•`/`Tms▷`) and mutual recursion (`even`/`odd`).

### 3.3 Independent Tier 2 Validator (`Verify.hs`) & Tier 3 Exporter (`EmitAgda.hs`)

- `ToRaw.hs` and `EmitAgda.hs` were updated for `RSTyp RawTerm`, `RSInf Nat`, `RLevel`, `RLZero`, `RLSuc`, `RLMax`.
- `Verify.hs` gained complete independent implementations of:
  - `shiftSortS`, `substManySort`, `instSort`, `strengthenDropSortV`, `swapPosSortV`, `shrinkSortV`, `funSortV`, `piSortV`, `sucSortV`.
  - `verifyLevelLeq` (all 11 Max-Plus rules), `verifyWfSort`, updated `verifySortLeq`, `verifyConvSort`, `CTLevel`, `CLevel`, `TyType`/`TyInf`/`TyLevel`/`TyLZero`/`TyLSuc`/`TyLMax`, `NoOccSortTyp`/`NoOccSortInf`/`NoOccLevel`/`NoOccLZero`/`NoOccLSuc`/`NoOccLMax`.
  - `inferCaseScrutinee` (verifying `convSorts` on `instDataSort dt pars` in `TyCase`) and `verifyTyTermWithConv` for `RLet` under `TyConv` (verifying `checkLetF` derivations in checking mode).
  - Fixed `verifyWfConsForData` to use cutoff-incrementing `shiftTelS` for multi-index dependent telescopes.

---

## 4. Verification Summary

| Verification Layer | Suite / Target | Result |
|---|---|---|
| **Agda → Haskell (`agda2hs`)** | All 35 core Agda modules (`make clean-lib && make lib`) | **35/35 compiled cleanly** |
| **Formal Agda Unit Tests** | `Tests`, `TestEtaRecordsUnit`, `TestProjection`, `TestProjectionNeutral`, `TestWellFormed`, `TestScopeCheck` | **6/6 PASS** |
| **Cabal Build (`ghc-9.10.3`)** | `lib:agda-core`, `exe:agda-core`, `test:agda-core-tests` | **0 errors, 0 warnings** |
| **Cabal Test Suite (`test-hs/Main.hs`)** | Positive, adversarial Tier 1, & forged Tier 2 attacks (incl. `Setω`, `maxSucComm`, `Setω` in `Set a`, bogus `lsuc a ≡ a`, forged `LevelLeq`) | **24/24 PASS** |
| **End-to-End Agda Modules (Tier 1 + Tier 2)** | All 15 `test/*.agda` modules (including `Agda.Builtin.Equality`, `EtaExampleNathaniel.agda`, and new `UniversePoly.agda`) | **15/15 PASS (100% of `test/*.agda`!)** |
| **Tier 3 Zero-Trust Native Agda Certs** | `CertEtaNathaniel.agda` (`verified = refl`) | **PASS in 3.69s** |
| **Tier 3 Zero-Trust Native Agda Certs** | `CertUniversePoly.agda` (22 defs, 5 datas, 2 recs, `J`, 8 Max-Plus laws, mutual `even`/`odd`, `verified = refl`) | **PASS in 14.32s** |
