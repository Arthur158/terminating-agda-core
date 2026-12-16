# Report 08 — Rank-Indexed Mutual Strict Positivity, First-Class Primitive Literals, `Agda.Builtin.*` Compilation, and Broad Agda Feature Coverage (Iteration 9)

## 1. Motivation & MetaRocq Alignment

To rival **MetaRocq** functionally while remaining natively **Agda-specific**, a certifying kernel needs three things beyond single-datatype positivity and Peano-only programs:

1. **Sound mutual strict positivity across ALL datatypes AND records** — In Iterations 2–8, `Rules/Positivity.agda` checked `SPTelescope d` per datatype individually and did not check record fields at all. That left two classic soundness holes:
   - Mutual negative datatype cycles (`data BadA where mkA : (BadB → Bool) → BadA` with `data BadB where mkB : BadA → BadB`).
   - Negative self-referential records (`record BadRec where field f : BadRec → Bool`) and mutual record-datatype negative cycles (`record Box where field f : Bad → Bool` with `data Bad where mk : Box → Bad`).
   - Meanwhile, Agda's expressive **large-elimination inductive records** (such as `Tms` / `Tms•` / `Tms▷` in `test/EtaExampleNathaniel.agda`, where `Tms`'s field `Tms' Δ Γ` reduces in WHNF to `TCase Ctx Γ { • ⇒ Tms• Δ ; Γ ▷ ⇒ Tms▷ Δ Γ }`) need `SPCase` and `SPRec` in the positivity rules!
2. **First-class primitive constant types & literals** — MetaRocq's `PCUICAst` includes primitive constants (`tInt`, `tFloat`, `tString`). In Agda, the built-in primitive types are `Char`, `String`, `Word64`, and `Float` (`Agda.Builtin.{Char, String, Word, Float}`), while `Agda.Builtin.Nat.Nat` is an actual inductive datatype (`zero`, `suc`) whose compiled primitives (`_+_`, `_-_`, `_*_`, `_==_`, `_<_`, `div-helper`, `mod-helper`) carry full `CompiledClauses` case trees.
3. **Broad real-world Agda surface-feature coverage** — Real Agda modules routinely use all 12 `Agda.Builtin.*` modules, numeric/char/string/float literals, multi-argument catchall fallthrough clauses (like `Agda.Builtin.Nat._==_`), `where`-blocks, `with`-abstractions, extended lambdas (`λ where`), parameterized modules, `abstract`/`opaque`, and `@0` erasure.

---

## 2. Theory & TTB Formalization

### 2.1 Rank-Indexed Mutual Strict Positivity (`PosRanks`)

In [`Name.agda`](../../src/Agda/Core/Name.agda) and [`Rules/Positivity.agda`](../../src/Agda/Core/Rules/Positivity.agda), we assign every datatype $d \in \text{dataScope}$ a natural-number rank $\rho_D(d) \in \mathbb{N}$ and every record $r \in \text{recScope}$ a rank $\rho_R(r) \in \mathbb{N}$, packaged as:

```agda
record PosRanks : Set where
  no-eta-equality; pattern
  constructor MkPosRanks
  field
    dataRanks : List Nat
    recRanks  : List Nat
```

The two mutually-defined judgments are parameterized by `(pr : PosRanks) (r : Nat)`:

1. **Strict rank bound `NoOcc pr r Γ u`** ("every datatype or record occurring in `u`, modulo WHNF reduction, has rank strictly less than $r$"):
   - `NoOccData d'`: requires `dataRank pr d' < r` and `NoOccTermS` on parameters & indices.
   - `NoOccRec rn`: requires `recRank pr rn < r` and `NoOccTermS` on parameters.
   - `NoOccDataCon {d'} c`: requires `dataRank pr d' < r` and `NoOccTermS` on fields.
   - `NoOccRecCon rn`: requires `recRank pr rn < r` and `NoOccTermS` on fields.
   - `NoOccProj {rn} f`: requires `recRank pr rn < r` and `NoOcc` on the record term.
   - `NoOccCase d'`: requires `dataRank pr d' < r` and `NoOcc` on scrutinee, motive, and all branches.

2. **Strict positivity `SPType pr r Γ u`** ("occurrences of rank $r$ are strictly positive; no occurrence has rank $> r$"):
   - `SPNoOcc`: `NoOcc pr r Γ u`
   - `SPRed`: `@0 ReducesTo Γ u u'` → `SPType pr r Γ u'`
   - `SPData d'`: requires `dataRank pr d' <= r` and `NoOccTermS` on parameters & indices.
   - `SPRec rn`: requires `recRank pr rn <= r` and `NoOccTermS` on parameters.
   - `SPPi`: `NoOcc pr r Γ (unType a)` (strict `< r` in domain!) and `SPType pr r (Γ , x ∶ a) (unType b)`.
   - `SPCase d'`: requires `dataRank pr d' < r` (strictly earlier datatype!), `NoOcc` on scrutinee and motive, and `SPBranches pr r` on every constructor branch (`SPBBranch` / `SPBAbsurd`).

**Well-Formedness Integration** ([`Rules/WellFormed.agda`](../../src/Agda/Core/Rules/WellFormed.agda)):
- Every datatype constructor checks `SPTelescope pr (dataRank pr d) Γpars (conIndTel con)`.
- Every record declaration **now also checks** `SPTelescope pr (recRank pr rn) Γpars (recConArgTel rt)`.
- `WfFullSignature` ([`ScopeCheck.agda`](../../src/Agda/Core/Checkers/ScopeCheck.agda)) carries the single global `pr : PosRanks` certificate, checked uniformly across every datatype constructor and every record in Tier 1, Tier 2, and Tier 3.

**Soundness Theorem (Unforgeability)**:
Suppose a signature contained any cycle $T_0 \to T_1 \to \dots \to T_k = T_0$ of datatypes and/or records containing at least one negative (or parameter/index/case-head) occurrence $T_i \xrightarrow{<} T_{i+1}$. Then any valid `PosRanks` witness must satisfy:
$$\rho(T_0) \le \rho(T_1) \le \dots < \rho(T_{i+1}) \le \dots \le \rho(T_k) = \rho(T_0)$$
yielding $\rho(T_0) < \rho(T_0)$, which is impossible in $\mathbb{N}$. Conversely, any purely strictly-positive mutual block (such as `Even`/`Odd`, or `Tms`/`Tms•`/`Tms▷` via `SPCase` on `Ctx`) shares a single rank $r$ with $\rho(\text{Nat}) < r$ or $\rho(\text{Ctx}) < r$!

### 2.2 Automatic Bellman-Ford Rank Inference (`Checkers/Positivity.agda`)

Rather than requiring users or Agda to supply SCC annotations, [`Checkers/Positivity.agda`](../../src/Agda/Core/Checkers/Positivity.agda) infers minimal valid `PosRanks` automatically:

1. Collect directed dependency edges `(src, dst, isStrict)` across all datatype constructor telescopes and record field telescopes (modulo WHNF reduction):
   - `isStrict = True` for `NoOcc` positions (`rank(src) >= rank(dst) + 1`).
   - `isStrict = False` for `SPData`/`SPRec` positions (`rank(src) >= rank(dst)`).
2. Initialize all ranks to `0` and run monotone Bellman-Ford relaxation (`relaxPosRanks`) for at most $|V| = N_{\text{data}} + N_{\text{rec}}$ rounds (structurally recursive on `dZeros ++ rZeros`, 100% total in Agda and `agda2hs`-clean).
3. If convergence holds, we obtain a provably minimal valid `PosRanks`; if an edge is still violated after $|V|$ rounds, a positive-weight cycle (a true negative mutual cycle) is guaranteed to exist, and we fail immediately with `"mutual non-strictly-positive datatype/record cycle detected"`.
4. Crucially, `computePosRanks` is **completely untrusted**: its output `pr` is formally verified by `checkWfDataConstructor`/`checkWfRecord` (Tier 1), independently verified by `Verify.hs` (Tier 2), and natively checked by Agda `refl` (Tier 3).

### 2.3 First-Class Primitive Types & Literals (`TPrimTy`, `TLit`)

In [`Name.agda`](../../src/Agda/Core/Name.agda), [`Syntax/Term.agda`](../../src/Agda/Core/Syntax/Term.agda), [`Raw.agda`](../../src/Agda/Core/Raw.agda), [`Rules/Typing.agda`](../../src/Agda/Core/Rules/Typing.agda), and [`Rules/Conversion.agda`](../../src/Agda/Core/Rules/Conversion.agda):

- **Syntax** (just 2 new `Term` constructors):
  - `PrimType = PTChar | PTString | PTWord64 | PTFloat`
  - `Literal = LChar Char | LString String | LWord64 Nat | LFloat String`
  - `TPrimTy : PrimType → Term α` and `TLit : Literal → Term α` (both closed constants in WHNF with no free variables, `NoOcc`, and no recursive calls).
- **Typing rules** (2 rules):
  - `TyPrimTy : Γ ⊢ TPrimTy pt ∶ sortType levelSort` (`Char, String, Word64, Float : Set₀`)
  - `TyLit : Γ ⊢ TLit lit ∶ El levelSort (TPrimTy (litType lit))`
- **Conversion rules** (2 rules):
  - `CTPrimTy`: `eqPrimType pt1 pt2 ≡ True → Γ ⊢ TPrimTy pt1 ≅ᵀᵐ TPrimTy pt2`
  - `CLit`: `eqPrimType (litType l1) pt ≡ True → eqLit l1 l2 ≡ True → Γ ⊢ TLit l1 ≅ TLit l2 ∶ El k (TPrimTy pt)`
- **Exact `Nat` literal handling (zero extra TTB rules!)**:
  Because `Agda.Builtin.Nat.Nat` is an inductive datatype (`zero`/`suc`), `I.Lit (I.LitNat n)` desugars directly to Peano `TDataCon` chains in [`ToCore.hs`](../../app/Agda/Core/ToCore.hs) (`mkPeanoNat`), giving full definitional computation (`2 + 3 ≡ 5`, `3 * 4 ≡ 12`, `7 - 4 ≡ 3`, `isTwo 2 ≡ true`) with zero extra kernel rules!

---

## 3. Haskell Bridge Upgrades & Critical `CompiledClauses` Catchall Bugfix

### 3.1 `Agda.Builtin.*` Primitives, `LitNat`, `CC.litBranches`, and `AbstractDefn`

- **`Main.hs`**:
  - Tracks `globalNat :: Maybe (Index, Index, Index)` when `Agda.Builtin.Nat.Nat` (`zero`, `suc`) is pre-registered.
  - Skips registering `Agda.Builtin.{Char.Char, String.String, Word.Word64, Float.Float}` as axioms (mapping them directly to `TPrimTy` in `ToCore.hs`, mirroring `Agda.Primitive.Level ↦ TLevel`).
- **`ToCore.hs`**:
  - **`I.PrimitiveDefn pd`**: When `Just cc <- I._primCompiled pd` (all 7 functions of `Agda.Builtin.Nat`: `_+_`, `_-_`, `_*_`, `_==_`, `_<_`, `div-helper`, `mod-helper`), compiles the primitive identically to `I.FunctionDefn` (full definitional bodies + SCP termination proof!). When `Nothing <- I._primCompiled pd` (opaque runtime primitives in `Char`, `String`, `Word`, `Float`, `Int`), translates cleanly as `Core.AxiomDefn`.
  - **`I.AbstractDefn d`**: Unwraps `toCoreDefn d ty`.
  - **`CC.litBranches`**: When non-empty on `LitNat`, desugars cleanly into nested `TCase Nat` splitting `0, 1, ..., maxN` with catchall fallback.

### 3.2 Critical Bugfix: Nested `CompiledClauses` Catchall Fallback Propagation (`FallBack`)

While testing `Agda.Builtin.Nat`, our kernel immediately caught a subtle bug in `ToCore.hs` on `_==_`:

```agda
zero  == zero  = true
suc n == suc m = n == m
_     == _     = false
```

Agda's clause compiler compiles `_==_` to an outer `Case arg0` with `catchallBranch = Just (Done false)`, whose `zero` and `suc` branches contain inner `Case arg1` nodes with `catchallBranch = Nothing` and omitted constructors (`suc` under `zero`, `zero` under `suc`). Previously, `clauseToCore` discarded the outer `catchallBranch` when recursing into `conBranches`, causing the omitted inner branches to be emitted as `BAbsurd` — which our Tier 1 kernel rightly rejected as `"absurd branch is actually reachable"`!

**Fix**: Added `type FallBack = (CC.CompiledClauses, RenamingList, Int)` propagated through `clauseToCore` and shifted via `shiftFallBack` whenever binders are pushed (`+ ar` for non-dependent branches, `shiftForGen` for dependent generalized branches). Missing inner branches (and `CC.Fail` under a catchall) now jump cleanly to the enclosing fallback with exact variable renamings — preserving references to outer pattern variables!

---

## 4. Verification Results

All **three verification tiers** were tested after every change:

1. **Agda & `agda2hs` Build**:
   - **37/37** Agda modules checked and compiled cleanly via `make clean-lib && make lib`.
   - `cabal build --constraint="Agda -debug" all` succeeded with **0 errors, 0 warnings**.
2. **Expanded Cabal Test Suite (`test-hs/Main.hs`) — 44/44 PASS** (7 new tests added):
   - `[PASS] positive: mutual indexed datatypes Even/Odd + even2`
   - `[PASS] negative T1: mutual negative datatype cycle BadA/BadB rejected`
   - `[PASS] negative T1: negative self-referential record BadRec rejected`
   - `[PASS] negative T1: mutual record+datatype negative cycle Box/Bad rejected`
   - `[PASS] forged T2: mutual negative BadA/BadB with equal ranks`
   - `[PASS] positive: primitive literals Char/String/Word64/Float + refl eq`
   - `[PASS] negative T1: unequal String literals rejected`
3. **Formal Agda Unit Tests — 6/6 PASS**:
   - `Tests.agda`, `TestEtaRecordsUnit.agda`, `TestProjection.agda`, `TestProjectionNeutral.agda`, `TestWellFormed.agda`, `TestScopeCheck.agda`.
4. **End-to-End `test/AgdaFeatures.agda` (ALL 12 `Agda.Builtin.*` modules + surface features)**:
   - Compiled and verified **all 12 built-in modules** (`Equality`, `Bool`, `Nat`, `Word`, `Char`, `List`, `Maybe`, `Sigma`, `String`, `Int`, `Float`, `Unit`) plus `AgdaFeatures` (**122 defs, 8 datatypes, 2 records**).
   - **Tier 1 (Agda-verified kernel)**: PASS.
   - **Tier 2 (Independent Haskell validator `Verify.hs`)**: PASS.
   - **Tier 3 (Zero-trust standalone native Agda certificate `/tmp/CertAgdaFeatures.agda`)**: `verified = refl` verified directly by Agda in **5.20s**!
5. **Full `test/*.agda` Regression Sweep — 17/17 terminating files PASS Tiers 1 & 2**:
   - All 17 terminating files pass (including `EtaExampleNathaniel.agda` under the new `SPCase` + `SPRec` record positivity check, `PropIrrel.agda`, `TerminationPos.agda`, `UniversePoly.agda`, `IndexedDatatypes.agda`, `AgdaFeatures.agda`).
   - `test/PatternMatch.agda` remains correctly rejected by the Size-Change termination checker.
