# Report 01: Core Soundness Fixes, Local Let-Contexts, Type-Directed Conversion, and Full Record / `ToCore` Support

## 1. Executive Summary

This report documents the foundational theoretical and engineering overhaul of **Agda Core** across two coupled dimensions:
1. **Closing soundness holes in the Trusted Theory Base (TTB)** (`Rules/Typing.agda`, `Rules/Conversion.agda`, `Reduce.agda`, `Syntax/Context.agda`, `Syntax/Signature.agda`), upgrading conversion from an unsound untyped relation to a clean **Abel–Öhman–Vezzosi style type-directed conversion judgment** that natively supports **function η-equality**, **dependent record η-equality**, **0-field unit η-records (`⊤`)**, **non-η records (`recEta = False`)**, **local `let`-definitions (`CtxLet`)**, **postulates/axioms (`AxiomDef`)**, and **heuristic lazy delta-unfolding**.
2. **Completing and fixing the Agda-to-Core backend (`app/Agda/Core/ToCore.hs`, `app/Main.hs`)** to translate full record declarations, constructors, prefix/postfix/partial projections, projection-like functions, η-record pattern matches (`etaBranch` via `TLet`), copatterns (`projPatterns`), catch-all branches, and axioms, while fixing critical de Bruijn indexing and motive weakening bugs.

**Verification outcome**:
- All 7 Agda source & proof-test modules (`Core.agda`, `Tests.agda`, `TestEtaRecordsUnit.agda`, `TestProjection.agda`, `TestProjectionNeutral.agda`, `Rules/Unification.agda`, `Checkers/Unifier.agda`) typecheck cleanly in Agda 2.8.0.
- `TestEtaRecordsUnit.agda` was upgraded from asserting `Left "Cannot apply untyped eta-conversion..."` to proving `Right _` for **both** `etaExpandEmptyRec : (a : EmptyRecord) → a ≡ EmptyRecord.constructor` and `testUnitConvPositive : (a b : EmptyRecord) → a ≡ b`.
- `agda2hs` compiles all 26 modules to clean Haskell in `lib/`, and `cabal build` compiles `agda-core` with zero warnings in `app/`.
- **12 of 13** test files in `test/*.agda` now compile and typecheck **100%** (up from 5/13 at baseline, with all `Prelude.!!` and `__IMPOSSIBLE__` crashes eliminated). The sole remaining file (`test/EtaExampleNathaniel.agda`) depends on universe polymorphism (`Setω`, `Level`) and mutual declaration pre-registration, addressed in subsequent iterations.

---

## 2. Audit of Pre-Existing Soundness Holes in the TTB

Before implementing new features, we performed a line-by-line theoretical audit of `Rules/Typing.agda` and `Rules/Conversion.agda`. Five critical soundness bugs were discovered and fixed:

### 2.1 `TyCase` Motive Context Bug (`Rules/Typing.agda`)
**Previous rule** (broken):
```agda
ixs' = weaken (subExtScope iRun subRefl) ixs
Γ'   = addContextTel Γ (instDataIxTel dt pars)
tx   = dataType d (weaken αInα' k) (weaken αInα' pars) ixs'
```
**Theoretical flaw**:
- `Γ'` extends `Γ` with the freshly bound index variables `dataIxScope d`.
- The motive `return : Type (α ◂▸ dataIxScope d ▸ x)` must be checked under `Γ', x : D pars i₁ ... iₙ` where `i₁ ... iₙ` are those **bound index variables** (`termSrepeat iRun`), NOT the scrutinee's concrete indices `weaken ixs`!
- Because `TyBBranch` later instantiates `return` with each constructor's indices `instConIx con pars' cargs`, checking `return` against the fixed `weaken ixs` made `TyCase` and `TyBBranch` inconsistent on indexed datatypes.
- Furthermore, the sort `k` of the scrutinee's datatype was completely unconstrained instead of being fixed to `instDataSort dt pars`.

**Fix**:
We abstracted the shared motive and branch type computations into `Syntax/Signature.agda`:
- `caseMotiveCtx Γ d dt iRun pars x` constructs `addContextTel Γ (instDataIxTel dt pars) , x ∶ dataType d (weaken ds) (weaken pars) (termSrepeat iRun)` where `ds = instDataSort dt pars`.
- `caseReturnType Γ u ixs ret`, `branchCtx Γ con pars`, and `branchReturnType Γ c con r pars ret` eliminate five duplicated ~20-line `let` blocks across `Rules/Typing.agda`, `Rules/Conversion.agda`, `Checkers/TypeCheck.agda`, and `Checkers/Converter.agda`.

### 2.2 Unconstrained Universe Sorts in `TyConv` and `TyLam`
**Previous rules** (broken):
- `TyConv : Γ ⊢ u ∶ a → unType a ≅ unType b → Γ ⊢ u ∶ b` completely ignored `typeSort a` vs `typeSort b`, permitting arbitrary universe forging (`El (STyp 0) Nat` coerced to `El (STyp 99) Nat`).
- `TyLam : Γ , x ∶ a ⊢ u ∶ b → Γ ⊢ TLam x u ∶ El k (TPi x a b)` left `k` completely unconstrained instead of `piSort (typeSort a) (typeSort b)`.

**Fix**:
- Introduced `ConvSort` (`k ≅ˢ l`) and `ConvType` (`Γ ⊢ a ≅ᵀ b`), requiring `TyConv` to check **both** sort equivalence and type-term conversion.
- Fixed `TyLam` to produce `El (piSort (typeSort a) (typeSort b)) (TPi x a b)`.
- Updated `checkLambda`, `inferCase`, and `inferSort` to verify sort agreement via `convSorts`.

### 2.3 Unsound Untyped η-Conversion & Inability to Check Unit η-Records
**Previous rules** (broken):
- `CEtaFunctionsLeft` / `CEtaFunctionsRight` derived `f ≅ TLam x b` whenever `b ≅ f x` without checking that `f` has a `TPi` type (allowing `Zero ≅ λ x → Zero x`).
- `CEtaRecordsLeft` / `CEtaRecordsRight` derived `rt ≅ TRecCon rn args` without checking that `rt` has type `TRec rn pars` or that `rn` actually has η-equality enabled.
- Empty records (`recFieldScope rn = []`) were explicitly rejected with `lengthOfRScope singScope ≡ zero → ⊥`, making Agda's signature η-unit type `⊤` impossible to support.

### 2.4 Non-Dependent `TyLet` Without Context Definitions
**Previous rule**:
- `TyLet : Γ ⊢ u ∶ a → Γ , x ∶ a ⊢ v ∶ weaken b → Γ ⊢ TLet x u v ∶ b` forbade `b` from depending on `x`, made `TLet` non-inferrable, and never made `x ≡ u` definitionally equal inside `v`.

**Fix**:
- Added `CtxLet : Context α → (@0 x : Name) → Term α → Type α → Context (α ▸ x)` to `Syntax/Context.agda` and `lookupLet : Context α → x ∈ α → Maybe (Term α)` to `Syntax/Weakening.agda`.
- Indexed `step`, `reduce`, and `ReducesTo` by `Γ : Context α`, unfolding `CtxLet` variables when `lookupEnvironment` reaches the ambient scope.
- Upgraded `TyLet` to `Γ ⊢ u ∶ a → CtxLet Γ x u a ⊢ v ∶ b → Γ ⊢ TLet x u v ∶ substTop (singScope Γ) u b`, making `TLet` both dependent and inferrable (`inferLet`), and enabling η-record pattern matching (`etaBranch`) to compile cleanly to `TLet` projections!

### 2.5 Bonus Catch: Real Bug in Existing Hand-Written Agda Tests
Our new type-directed conversion checker immediately caught an unnoticed bug in both `src/Agda/Core/TestEtaRecordsUnit.agda:84` and `src/Agda/Core/TestProjection.agda:162`: the hand-written `_≡_` datatype declared `dataIxTel` as `y : TVar (⟨ "x" ⟩ Zero)` instead of `y : TVar (⟨ "A" ⟩ (Suc Zero))`! The previous untyped converter ignored `dataIxTel` completely; type-directed conversion read `dataIxTel` to determine the type at which to compare indices, immediately exposing the wrong de Bruijn index.

---

## 3. Formal Specification of Type-Directed Conversion (`Rules/Conversion.agda`)

Following Abel–Öhman–Vezzosi (POPL 2018), conversion is factored into five clean, mutually-inductive judgments indexed by `@0 Γ : Context α`:

1. **Sort conversion** (`k ≅ˢ l`):
   - `CSortRefl : k ≅ˢ k` (isolated as its own judgment so Iteration 6's universe-level algebra plugs in without touching typing rules).
2. **Type conversion** (`Γ ⊢ a ≅ᵀ b`) and **Type-term conversion** (`Γ ⊢ A ≅ᵀᵐ B`):
   - `CTypeRefl`, `CType : sa ≅ˢ sb → Γ ⊢ u ≅ᵀᵐ v → Γ ⊢ El sa u ≅ᵀ El sb v`
   - `CTRefl`, `CTRedL`, `CTRedR`, `CTSort`, `CTPi` (extending `Γ` with `x ∶ a`), `CTData` (comparing `pars` at `instDataParTel dt` and `ixs` at `instDataIxTel dt ps`), `CTRec` (comparing `pars` at `instRecParTel rt`), `CTNeu`.
3. **Typed term conversion** (`Γ ⊢ u ≅ v ∶ a`):
   - `CRefl`, `CTyRed` (reduces `unType a` to WHNF while preserving `typeSort a`).
   - **Unified Function η (`CFunEta`)**:
     ```
     Γ , x ∶ a ⊢ TApp (weaken u) x ≅ TApp (weaken v) x ∶ b
     ------------------------------------------------------
     Γ ⊢ u ≅ v ∶ El k (TPi x a b)
     ```
     Handles `λ vs λ`, `λ vs f`, `f vs λ`, and `f vs g` in one rule without needing domain annotations on `TLam`.
   - **Unified Record η (`CRecEta`)**:
     ```
     recEta (sigRecs sig rn) ≡ True
     Γ ⊢ˢ etaProjTermS rfields (TProj u) ⇔ etaProjTermS rfields (TProj v) ∶ instRecConArgTel rt pars
     ------------------------------------------------------------------------------------------------
     Γ ⊢ u ≅ v ∶ El k (TRec rn pars)
     ```
     - For **0-field unit η-records**, `etaProjTermS` yields `⌈⌉` and `instRecConArgTel` is `⌈⌉`, so `CSNil` discharges ANY `u ≅ v` at unit type in O(1)!
     - For **dependent records** (e.g. `Σ`), `CSCons` substitutes `fst ↦ u .fst` into `B fst` when comparing `u .snd ≅ v .snd`.
     - For **non-η records** (`recEta = False`), `CRecEta` is inapplicable and conversion falls back to `CRecCon` / `CNeu`.
   - `CRedL`, `CRedR`, `CDataCon`, `CRecCon`, `CTypeTerm` (types as terms at `TSort`), `CNeu`.
4. **Neutral conversion** (`Γ ⊢ u ~ v ∶ a`, type-synthesizing):
   - `CNVar` (`lookupVar Γ x`), `CNDef` (`getType sig f`), `CNApp` (reduces function type to `TPi x b c`, checks `w ≅ w' ∶ b`, synthesizes `substTop w c`), `CNProj` (reduces record type to `TRec rn pars`, synthesizes `projectionType`), `CNCase` (checks scrutinee, motive in `caseMotiveCtx`, and branches in `branchCtx`).
5. **Telescopic & Branch conversion** (`Γ ⊢ˢ us ⇔ vs ∶ Δ`, `ConvBranch`, `ConvBranches`).

### 3.1 Heuristic Lazy Delta-Unfolding (`Checkers/Converter.agda`)
In `convertTypeTermCheck` and `convertTermAtWhnfType` (for non-Pi, non-η-record types), the checker uses `tryTCM` (added to `TCM.agda`) to attempt `convertNeutral` **before** calling `reduceTo`:
- If both sides share a `TDef f` head with convertible arguments (e.g. `ackermann m n ≅ ackermann m' n'`), `CNDef` + `CNApp` succeeds immediately without unfolding `f`!
- If head comparison fails (e.g. `const Nat x y ≅ const Nat x z`), `tryTCM` falls back to WHNF reduction (`CRedL` / `CRedR`).
- Because `CNDef` is a sound congruence rule in `ConvNeutral`, this optimization is **100% sound and complete**.

### 3.2 `agda2hs` Compilation Detail
During `agda2hs` compilation we encountered and resolved two subtle backend constraints:
1. Forced dot-pattern rejection in `convertBranch` when matching both `(sing c)` and `(sing c')` on `Branch α c` — solved by keeping `rc2 : Singleton c` unforced in `CBBranch`.
2. Implicit `More` field naming collision in `convertNeutral {{More}} ctx (TVar x)` (where `agda2hs` generated `convertNeutral (More x) ctx (TVar x)`) — solved by explicitly binding `{{More {{fl}}}}`.

---

## 4. `ToCore.hs` and `Main.hs` Engineering Overhaul

### 4.1 Bugs Fixed in `ToCore.hs`
1. **Missing binder shift in `I.Telescope`**: `toCore (I.ExtendTel ty t)` lacked `updateDbMapLocalLam`, breaking every dependent telescope (`List`, `Vector`, `Σ`, `_+_`).
2. **Wrong `renamingList` in `DatatypeDefn` and `ConstructorDefn`**: `conIndTel` ran with `[]` instead of `[0 .. pars-1]`, and `conIx` ran with `[0 .. length ixs - 1]` instead of `[0 .. pars + arity - 1]`, causing `Prelude.!!: index too large` crashes on parameterized datatypes (`SimpleDatatypes.left`, `DependentDatatypes.list1`, `EtaRecords.xAsData`).
3. **Missing `renamingList` shift under `raise` in `compileToTDataOrTRec` and `I.Con`**: added `updateDbMapLocalLams` matching `raise k` when η-expanding partial applications.
4. **Missing motive & branch weakening in `clauseToCore`**:
   - Weakened the `TCase` motive by `idcs + 1` (accounting for the scrutinee binder `x`), fixing `SimpleDatatypes.if`.
   - Weakened `ty` by `arity` when descending into constructor branches (accounting for pushed constructor fields in Core scope).
5. **Ordered branches & catch-all expansion**: stored declaration-ordered `dataConsQNs` and `conArity` (queried via Agda's `getConstInfo` in `Main.hs`) so `TCase` branches match `AllNameCon d` in exact order, expanding `CC.catchallBranch` for omitted constructors.
6. **Projection-like functions**: Agda's projection-like optimization strips `projIndex - 1` leading unused parameters from `funCompiled` and `namedClausePats`. Accounting for `droppedPars` fixed `RecordProjection.Pair_fst_alias_expl_args`.

### 4.2 New Features in `ToCore.hs` and `Main.hs`
- **Complete Record translation**: `Internal.Record` populates `globalRecs`, `globalRecCons`, and `globalProjs`. `I.RecordDefn` extracts `recSort`, `recEta` (from `_recEtaEquality'`), `recParTel`, and `recConArgTel` (via `dropTel pars _recTel`).
- **Prefix, postfix, and partial projections**: `applyElims` handles `I.Proj _ qn`; `I.Def` handles fully applied prefix projections (`Pair.fst x`) and partially applied projections (`Pair.fst {A} {B}`, `Pair.fst`) via η-expansion.
- **Record pattern matching & copatterns**: `CC.etaBranch` compiles to nested `TLet (TProj ...)` bindings (validated by our new `CtxLet`/`TyLet` rules); `CC.projPatterns` compiles to `TRecCon`.
- **Axioms / Postulates**: `I.AxiomDefn` translates to `Core.AxiomDefn` / `Core.AxiomDef` (neutral in `Reduce.agda`).

---

## 5. Verification Results

| Test Suite | Baseline | After Report 01 |
|---|---|---|
| `src/Agda/Core.agda` (`agda`) | Pass | **Pass** |
| `src/Agda/Core/Tests.agda` (`agda`) | Pass | **Pass** |
| `src/Agda/Core/TestEtaRecordsUnit.agda` (`agda`) | Asserted `Left` (failure) | **Pass (`Right _` for both unit η proofs!)** |
| `src/Agda/Core/TestProjection.agda` (`agda`) | Pass (with buggy `dataIxTel`) | **Pass (with fixed `dataIxTel`)** |
| `src/Agda/Core/TestProjectionNeutral.agda` (`agda`) | Pass | **Pass** |
| `make lib` (`agda2hs`) + `cabal build` | Stale `lib/` | **Pass (0 errors, 0 warnings in `app/`)** |
| `test/Zero.agda` | 1/1 | **1/1** |
| `test/One.agda` | 4/4 | **4/4** |
| `test/EtaFunctions.agda` | 7/7 | **7/7** |
| `test/EtaFunctionsExplConst.agda` | 12/12 | **12/12** |
| `test/PatternMatch.agda` | 8/8 | **8/8** |
| `test/SimpleDatatypes.agda` | 4/6 (1 error, 1 crash) | **6/6** |
| `test/DependentDatatypes.agda` | Crash (`!!`) + record fail | **4/4 + `DeciderContainer`** |
| `test/TRecTypechecking.agda` | 0/2 | **2/2** |
| `test/EtaRecords.agda` | Crash (`!!`) + records fail | **10/10** |
| `test/EtaRecordsUnit.agda` | 0/2 | **2/2** |
| `test/SigmaRecord.agda` | 0/4 | **4/4** |
| `test/RecordProjection.agda` | 1/16 + `__IMPOSSIBLE__` crash | **16/16** |
| `test/EtaExampleNathaniel.agda` | Blocked (universe poly + mutual) | Blocked (universe poly + mutual; planned for Iterations 5–6) |
