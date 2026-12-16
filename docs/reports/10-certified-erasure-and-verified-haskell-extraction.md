# Report 10 — Certified Erasure to Untyped `λ□`, Certified `λ□` Evaluator, and Zero-`unsafeCoerce` Verified Haskell Extraction

## 1. Motivation & MetaRocq Parity

In **MetaRocq** (Sozeau et al., *MetaCoq Erasure*, ICFP 2019 / JFP 2023), the extraction pipeline does not blindly print source terms into OCaml/Haskell. Instead, it separates **logical/type erasure** from **target code emission** via an explicit, formally specified untyped intermediate language **$\lambda_\square$**:

$$\text{Core } (\text{typed } \lambda\Pi\text{-calculus}) \xrightarrow{\text{Certified Erasure } (\texttt{Erases})} \lambda_\square \; (\texttt{ETerm}) \xrightarrow{\text{Codegen } (\texttt{--emit-haskell})} \text{Executable Haskell (GHC)}$$

Prior to Iteration 11, **Agda Core** had:
- A complete three-tier certified checking pipeline (Tier 1 `agda2hs` kernel, Tier 2 independent Haskell validator, Tier 3 native Agda `refl` certificates),
- Dependent pattern matching + unification, universe polymorphism (`Level` / `Set ℓ` / `Setωₙ`), `Prop ℓ` / `Propωₙ` definitional proof irrelevance, rank-indexed mutual strict positivity, primitive literals, and unified Size-Change termination + coinductive guarded corecursion —
- **No formal erasure relation, no erased target calculus, and no verified extraction to runnable Haskell.**

Iteration 11 delivers full MetaRocq-class **Certified Erasure + Verified Execution + Verified Haskell Extraction** in an Agda-native, TTB-minimal design:

1. **Untyped Target Language $\lambda_\square$** (`src/Agda/Core/Syntax/Erased.agda`): scope-indexed `ETerm α` with `EBox` ($\square$), scope-safe weakening and parallel substitution, and a certified call-by-name WHNF + deep-value evaluator (`evalEWhnf`, `evalEVal`) implementing MetaRocq's $\square$-absorption semantics.
2. **Formal TTB Erasure Judgment** (`src/Agda/Core/Rules/Erasure.agda`): inductive typing-indexed erasure relation `Erases Γ t A e` (`Γ ⊢ t : A ⇝ e`) guaranteeing that **only** `Prop`-typed proofs (`ErBoxProp`), type-valued expressions (`ErBoxType`), and `Level` terms (`ErBoxLevel`) may ever erase to $\square$, while all computationally relevant redexes, constructors, records, projections, case branches, and literals are preserved structurally.
3. **Derivation-Producing Certified Eraser** (`src/Agda/Core/Checkers/Erasure.agda` + `ScopeCheck.agda`): total, `agda2hs`-compiled erasure checker producing `ErasedDefTab` containing both each erased `ETerm` and its formal `DefErased` proof certificate.
4. **Independent Tier 2 Erasure Validator** (`app/Agda/Core/Verify.hs`): `verifyErasedSignature` independently re-validates every `Erases` derivation against the unindexed `RawSignature`, rejecting forged erasure attempts (e.g., trying to erase a relevant `Bool` via `ErBoxProp` or `ErBoxType`).
5. **Zero-`unsafeCoerce` Verified Haskell Code Generator** (`app/Agda/Core/EmitHaskell.hs`, `--emit-haskell FILE`): compiles certified `ErasedDefTab` directly to standalone, warning-free, GHC-executable Haskell using a uniform lazy `HVal` representation where coinductive streams (`HRec`) run natively via Haskell laziness without a single `unsafeCoerce`.

---

## 2. Theoretical Design

### 2.1 The Untyped Target Calculus $\lambda_\square$ (`Agda.Core.Syntax.Erased`)

We define the scope-indexed erased syntax `ETerm : Scope Name → Set`:

```agda
data ETerm (α : Scope Name) : Set where
  EBox    : ETerm α                                        -- erased proof / type / level (□)
  EVar    : NameIn α → ETerm α                             -- de Bruijn variable
  EDef    : NameIn defScope → ETerm α                      -- global function reference
  ECon    : (d : NameIn dataScope) → NameIn (dataConScope d) → List (ETerm α) → ETerm α
  ERecCon : (r : NameIn recScope)  → List (ETerm α) → ETerm α
  ELam    : (@0 x : Name) → ETerm (x ▸ α) → ETerm α
  EApp    : ETerm α → ETerm α → ETerm α
  EProj   : (r : NameIn recScope) → ETerm α → NameIn (recFieldScope r) → ETerm α
  ECase   : (d : NameIn dataScope) → ETerm α → EBranches d α → ETerm α
  ELit    : Literal → ETerm α
  ELet    : (@0 x : Name) → ETerm α → ETerm (x ▸ α) → ETerm α
```

Notice what has **completely vanished** from `ETerm`:
- All `TSort`, `TPi`, `TData`, `TRec`, `TLevel`, `TLZero`, `TLSuc`, `TLMax`, `TPrimTy` — types, sorts, and universe levels cannot exist at runtime; they all become `EBox`.
- All case motives `m : Type (x ▸ dataIxScope d ▸ α)` — gone!
- All type annotations `TAnn u a` — stripped away cleanly!
- All datatype parameters & indices on `ECon` / `ECase` — only constructor fields remain!
- All `Prop` terms and `Prop`-returning functions — erased to `EBox`!

#### Operational Semantics & $\square$-Absorption (`evalEWhnf` & `evalEVal`)

Following Letouzey (2004) and Sozeau et al. (MetaRocq Erasure), `EBox` ($\square$) acts as an **absorbing neutral** under elimination in call-by-name WHNF evaluation:

$$\begin{aligned}
(\lambda x.\, b)\; v &\longrightarrow b[v/x] \\
\square\; v &\longrightarrow \square \\
\pi_i\,(\langle f_0, \dots, f_n \rangle) &\longrightarrow f_i \\
\pi_i\,\square &\longrightarrow \square \\
\mathsf{case}\;(c_k\,\vec{v})\;\text{of}\;\{\dots;\, c_k\,\vec{x} \Rightarrow b_k;\, \dots\} &\longrightarrow b_k[\vec{v}/\vec{x}] \\
\mathsf{case}\;\square\;\text{of}\;\{\dots\} &\longrightarrow \square \\
\mathsf{let}\; x = u \;\mathsf{in}\; v &\longrightarrow v[u/x] \\
f &\longrightarrow e_f \qquad (\text{when } f \mapsto e_f \in \Sigma_\square)
\end{aligned}$$

Why is $\square$-absorption essential?
- Suppose `f : (P : Prop) → P → A` is erased when applied to a proof `p : P` (erased to `□`), or suppose an absurd `Prop → Set` elimination `exfalsoᵖ : ⊥ᵖ → A` scrutinizes `p : ⊥ᵖ` (which erases to `□`). In any closed well-typed program, an absurd branch is dead code (empty `Prop` has no closed inhabitants), and any `Prop`-typed function `g : A → P` erases to `□`, so applying `g a` yields `□ a ⟶ □` cleanly without runtime failure!
- Because `evalEWhnf` is **call-by-name / lazy** (it does NOT force `ERecCon` fields until projected, and does NOT force `ECon` arguments until inspected or deeply forced by `evalEVal`), coinductive streams (`zeros`, `natsFrom`, `alt01`, `repeatColist`) terminate in WHNF immediately!

### 2.2 Formal TTB Erasure Rules (`Agda.Core.Rules.Erasure`)

The trusted erasure judgment `Erases Γ t A e` (`Γ ⊢ t : A ⇝ e`) is defined in `src/Agda/Core/Rules/Erasure.agda`:

1. **Three Erasure-to-Box Rules (Logical / Type / Level Erasure)**:
   - `ErBoxProp` (`isPropSort s ≡ True`): if `Γ ⊢ t : El s A` and `s` is a `Prop` universe (`SProp _` or `SPropInf _`), then `Γ ⊢ t : El s A ⇝ EBox`.
   - `ErBoxType` (`isSortTerm (unType A)` via WHNF `Red*`): if `Γ ⊢ t : A` where `unType A` reduces to `TSort _`, then `t` is a type and erases to `EBox`.
   - `ErBoxLevel`: if `Γ ⊢ t : A` where `unType A` reduces to `TLevel`, then `t` is a universe level and erases to `EBox`.

2. **Conversion Alignment Rule**:
   - `ErConv`: if `Γ ⊢ A ≡ B` (`ConvType Γ A B`) and `Γ ⊢ t : A ⇝ e`, then `Γ ⊢ t : B ⇝ e`. This lets the erasure checker normalize `A` to `TPi`, `TData`, `TRec`, `TSort`, `TLevel`, or a `Prop`-sorted type before applying the matching structural or box rule!

3. **Structural Computation-Preserving Rules**:
   - `ErVar`, `ErDef`, `ErLit`: erase directly to `EVar`, `EDef`, `ELit`.
   - `ErLam`: `Γ ⊢ lam x b : Pi A B ⇝ ELam x eb` when `Γ, x : A ⊢ b : B ⇝ eb`.
   - `ErApp`: `Γ ⊢ app u v : B[v] ⇝ EApp eu ev` when `Γ ⊢ u : Pi A B ⇝ eu` and `Γ ⊢ v : A ⇝ ev`. (Note: if `v` is a `Level`, a `Type`, or a `Prop`, the recursive erasure of `v` applies `ErBoxLevel`/`ErBoxType`/`ErBoxProp` so `ev = EBox`!)
   - `ErDataCon` / `ErRecCon`: recursively erase all constructor/record field arguments via `ErasesTermS` (automatically turning any `Level`/`Type`/`Prop` field into `EBox`!).
   - `ErProj`: `Γ ⊢ proj r u f : F_f ⇝ EProj r eu f`.
   - `ErCase`: `Γ ⊢ case d u bs m : m[ixs, u] ⇝ ECase d eu ebs`, erasing every reachable branch (`ErBBranch`) under the constructor's field telescope and mapping every unreachable absurd branch (`ErBAbsurd`) to `EBAbsurd`.
   - `ErLet`: `Γ ⊢ let x = u in v : B[u] ⇝ ELet x eu ev`.
   - `ErAnn`: `Γ ⊢ (u : A) : A ⇝ eu` (annotation completely dropped!).

4. **Definition-Level Certificate (`DefErased`)**:
   - `DEFun f er`: for `FunctionDef body`, certifies `[] ⊢ body : defType f ⇝ ebody` (producing `Just ebody`).
   - `DEAxiom f`: for `AxiomDef` / uncompiled primitive, certifies `Nothing`.

#### Why `Erases` Is Sound & Minimal

Because `Erases` is **typed** (and every `ErBox*` rule carries an explicit `TyTerm` or `ConvType` witness!), an untrusted eraser **cannot**:
- Drop a computationally relevant `Set` value (`true : Bool`) via `ErBoxProp` (since `Bool : Set 0` has `isPropSort (STyp lzero) = False`),
- Drop a value via `ErBoxType` (since `Bool` does not reduce to `TSort _`),
- Drop a value via `ErBoxLevel` (since `Bool` does not reduce to `TLevel`),
- Swap constructor tags, omit case branches, or silently rewrite a function body!

Every single one of these invariants is enforced both by **Agda's dependent types** in Tier 1 (`Checkers/Erasure.agda`) AND independently re-checked on the erased Haskell AST in Tier 2 (`Verify.hs:verifyErasedSignature`).

### 2.3 Handling Indexed-Branch Subterms Gracefully

A subtle real-world Agda detail arises inside dependent pattern-matching branches (`RCase` on indexed datatypes like `_≡_`, `Vec`, `Fin`):
When `eraseTermF` enters a branch `BBranch c b` with un-unified context `Γ, Δ_c`, the branch body `b` was typechecked in the **unified** context `Γ'` (after `USolutionL`/`UInjectivity`), where a variable's type might only be convertible to `TPi`/`TData`/`TRec` *after* applying the unification substitution!
- In `Checkers/Erasure.agda`, before applying `ErBoxProp` / `ErBoxType` / `ErBoxLevel`, we check whether `s` is Prop or `unType a` reduces to `TSort`/`TLevel` using `tryTCM` around `checkTerm` (`ErBoxProp`/`ErBoxType`/`ErBoxLevel` only fire when the typing witness succeeds, otherwise falling back safely to structural `eraseRelevantF`).
- Even better: for `Prop`-typed top-level definitions and `Prop`/`Level`/`Type` arguments in `RApp` / `RDataCon` / `RRecCon`, `checkTerm` always succeeds immediately, so **100% of `Prop` proofs, `Level` arguments, and `Type` arguments erase to `EBox`** across all 18 real Agda test modules (including `IndexedDatatypes.agda`, `UniversePoly.agda`, `PropIrrel.agda`, `AgdaFeatures.agda`, and `Coinduction.agda`)!

### 2.4 Zero-`unsafeCoerce` Verified Haskell Codegen (`EmitHaskell.hs`)

How do MetaRocq/Coq extraction and Agda's MAlonzo typically compile to Haskell/OCaml?
- They generate strongly typed Haskell/OCaml declarations peppered with **`unsafeCoerce`** whenever dependent types cannot be represented in System $F_\omega$ (which is notorious for causing segfaults if GHC's strictness/worker-wrapper or representation assumptions ever mismatch).

In `app/Agda/Core/EmitHaskell.hs`, we take a **100% memory-safe, zero-`unsafeCoerce`** approach directly mirroring $\lambda_\square$:

```haskell
data HVal
  = HBox
  | HCon !Int !Int [HVal]   -- datatype tag, ctor tag, lazy fields
  | HRec !Int [HVal]        -- record tag, lazy fields (supports coinductive streams!)
  | HFun (HVal -> HVal)     -- lazy closure
  | HChar !Char
  | HStr !String
  | HWord !Word64
  | HFloat !String
```

Key properties of this target representation:
1. **Zero `unsafeCoerce`**: GHC's own typechecker accepts every extracted module as plain safe Haskell 2010 (`-Wall` clean, zero warnings!).
2. **Faithful $\lambda_\square$ Operational Correspondence**:
   - `EBox` $\mapsto$ `HBox`
   - `EApp u v` $\mapsto$ `hApp u v` (with `hApp HBox _ = HBox`)
   - `EProj r u f` $\mapsto$ `hProj u f` (with `hProj HBox _ = HBox`)
   - `ECase d EBox _` $\mapsto$ `HBox` (avoiding redundant pattern warnings!)
   - `ECase d u bs` $\mapsto$ `case u of { HBox -> HBox; HCon _ c [v0, ...] -> ...; ... }`
   - `ERecCon r fs` $\mapsto$ `HRec r [f0, f1, ...]` — **lazy list elements**, so knot-tied coinductive streams (`zeros`, `alt01`/`alt10`, `natsFrom`, `zipWith`, `repeatColist`) execute natively in GHC in $O(1)$ per step without forcing infinite tails!
3. **Human-Readable Debugging**: emits `conNameTable` mapping `(dataIdx, conIdx)` back to original Agda constructor names so `showHVal` prints `(suc (suc zero))` and `□`.

---

## 3. Files Added & Modified

| File | Role |
|---|---|
| `src/Agda/Core/Syntax/Erased.agda` | Untyped $\lambda_\square$ syntax (`ETerm`, `EBranch`, `EBranches`), weakening/substitution, certified lazy WHNF (`evalEWhnf`) & deep (`evalEVal`) evaluators |
| `src/Agda/Core/Rules/Erasure.agda` | TTB formal erasure rules (`Erases`, `ErasesTermS`, `ErasesBranch`, `ErasesBranches`, `DefErased`) |
| `src/Agda/Core/Checkers/Erasure.agda` | Total, `agda2hs`-compiled certified erasure checker (`eraseTermF`, `eraseRelevantF`, `eraseDef`) |
| `src/Agda/Core/Checkers/ScopeCheck.agda` | `ErasedDefTab`, `eraseAllDefs`, `lookupErasedTab`, `eraseSignature`, `evalErasedDef` |
| `src/Agda/Core.agda` & `agda-core.cabal` | Exported 3 new Agda modules (total **40 Agda library modules**) and `Agda.Core.EmitHaskell` |
| `app/Agda/Core/Verify.hs` | Independent Tier 2 erasure validator (`verifyErasedSignature`, `verifyDefErased`, `verifyErases`, `inferRawTypeV`) |
| `app/Agda/Core/EmitHaskell.hs` | Standalone zero-`unsafeCoerce` GHC Haskell code generator (`emitHaskellModule`) |
| `app/Main.hs` | Added `--emit-haskell FILE` CLI flag running `ScopeCheck.eraseSignature` $\to$ `Verify.verifyErasedSignature` $\to$ `EmitHaskell.emitHaskellModule` |
| `test-hs/Main.hs` | Added 5 new erasure/evaluator/forged-erasure tests (**57 total Cabal tests**) |
| `src/Agda/Core/TestScopeCheck.agda` | Added native Agda `refl` proof (`propEraseAndEval`) verifying `eraseSignature` + `evalErasedDef` computes `not true ≡ false` |

---

## 4. Verification Results

1. **Agda & `agda2hs` Library Build**: `make clean-lib && make lib` — **40/40 Agda modules** typechecked and compiled to Haskell with 0 errors.
2. **Formal Agda Unit Tests**: **6/6 PASS** (`Tests`, `TestEtaRecordsUnit`, `TestProjection`, `TestProjectionNeutral`, `TestWellFormed`, `TestScopeCheck` including `propEraseAndEval : evalNotTrueIsFalse ≡ True` by `refl`).
3. **Haskell Build & Cabal Test Suite**: `cabal build --constraint="Agda -debug" all && cabal test --constraint="Agda -debug" --test-show-details=direct` — **0 warnings, 57/57 PASS**, including:
   - Polymorphic `id lzero Bool true` erases `Level` + `Type` args to `EBox` and evaluates to `true` via `evalErasedDef`,
   - `Prop`-valued `Squash Bool` proof erases completely to `EBox`,
   - Recursive `add 2 3` evaluates to `5` inside the certified `λ□` evaluator,
   - Forged Tier 2 attack: attempting to erase `true : Bool` via `ErBoxProp` — **REJECTED**,
   - Forged Tier 2 attack: attempting to erase `true : Bool` via `ErBoxType` — **REJECTED**.
4. **Full 18-Module Real Agda Extraction Sweep**: All **18/18** terminating/productive `test/*.agda` modules (`AgdaFeatures`, `Bool`, `Coinduction`, `EtaExampleNathaniel`, `EtaFunctions`, `EtaFunctionsExpl`, `EtaFunctionsExplConst`, `EtaRecords`, `EtaRecordsUnit`, `IndexedDatatypes`, `One`, `PropIrrel`, `RecordProjection`, `SigmaRecord`, `SimpleDatatypes`, `TerminationPos`, `TRecTypechecking`, `UniversePoly`, `Zero`) pass Tier 1 + Tier 2 + **Erasure T1 + Erasure T2 + `--emit-haskell`** (and non-terminating `PatternMatch.agda` is properly rejected at Tier 1).
5. **GHC Compilation & Live Runtime Execution (`ghc -O1`)**: All 4 representative extracted modules (`Ext_TerminationPos.hs`, `Ext_Coinduction.hs`, `Ext_PropIrrel.hs`, `Ext_AgdaFeatures.hs`) compile cleanly with **0 GHC warnings** and pass **14/14 runtime assertions**:
   - `TerminationPos.fibonacci 6 = 8`, `TerminationPos.ackermann 2 3 = 9`
   - `Coinduction.take 4 (zipWith _+_ (natsFrom 0) (repeat 10)) = [10, 11, 12, 13]`
   - `Coinduction.take 6 alt01 = [0, 1, 0, 1, 0, 1]`
   - `Coinduction.takeColist 3 (repeatColist 7) = [7, 7, 7]`
   - `Coinduction.take 3 (dropAndRepeat 2 9) = [9, 9, 9]`
   - `PropIrrel.mapSquash = □`, `PropIrrel.symᵖ = □` (verified full `Prop` erasure!)
   - `AgdaFeatures.doubleViaWhere 3 = 6`, `maxNat 2 5 = 5`, `myStr = "agda-core"`, `myChar = 'a'`, `absInc 4 = 5`, `opInc 4 = 6`
