# Report 06 — Sound Termination Checking via the Size-Change Principle (TTB)

## 1. Motivation & Theoretical Design

A type theory without termination checking is logically inconsistent: `loop : ∀ {A : Set} → A; loop = loop` inhabits `⊥`, and non-terminating functions in types cause conversion checking to diverge. Following the Trusted Theory Base (TTB) methodology and Lee–Jones–Ben-Amram's **Size-Change Termination Principle (SCP, POPL 2001)** — and building upon lessons learned from inspecting the repository's prior `termination-checking` WIP stashes (`GraphSCP.agda`, `SCPAbstract.agda`, `SCPLoops.agda`, `Terminating.agda`, `Terminate.agda`) — we formalized a **complete, finite, certifying Size-Change Termination theory** inside Agda Core and wired it into all three verification tiers.

### Why Prior Coinductive / Single-Argument Sketches Fell Short
Inspecting the prior `stash@{0}` work highlighted two key pitfalls:
1. **Single-descending-argument checking (`Terminating.agda`)** cannot verify lexicographic recursion (`ackermann`), argument-swapping recursion (`countdown2`), mutual recursion (`even`/`odd`, `isZero3`/`isOne3`/`isTwo3`), or nested constructor patterns (`fibonacci (suc (suc n)) = fibonacci (suc n) + fibonacci n`).
2. **Coinductive/universally-quantified SCP rules (`SCPAbstract.agda`, `SCPLoops.agda`)** require constructing proofs over arbitrary infinite call chains or all idempotent cycles — impossible to serialize as finite, independently checkable derivation certificates without first materializing the finite transitive closure of the call graph.

### Our Certifying Size-Change Principle (Three Axiomatic Conditions)
By **Lee–Jones–Ben-Amram (2001), Theorem 4**, a finite program terminates if there exists an explicit finite call graph $G : \text{List } \text{CallEdge}$ such that:
1. **Sound Syntactic Call Coverage (`DefCallsCovered G f` for every `f` in `defScope`)**: Every syntactic call to any `FunctionDef h` inside every `FunctionDef f` (including partial applications and bare higher-order references, padded with `OUn`, and including calls inside type annotations and `TCase` motives!) has its extracted call matrix edge present in $G$. (`AxiomDef` calls carry an explicit proof `getDefinition sig h ≡ AxiomDef` and make no outgoing calls.)
2. **Transitive Closure (`isClosedGraph G ≡ True`)**: For all composable edges $e_1 : f \to g$ and $e_2 : g \to h$ in $G$, the composed edge $e_2 \circ e_1 : f \to h$ (matrix product over the tropical order semiring $\{<, \le, ?\}$) is also in $G$.
3. **Idempotent Self-Loop Descent (`isTerminatingGraph G ≡ True`)**: Every idempotent self-loop $e : f \to f$ in $G$ (where $e \circ e = e$) has at least one strictly decreasing diagonal entry (`OLt`) on its diagonal.

---

## 2. Soundness of Subterm Extraction (Four Critical Subtleties)

Extracting accurate yet **100% sound** call matrices from Agda Core's terms required solving four classic type-theoretic subtleties:

### 2.1 Tropical Order Semiring & Exact Matrix Multiplication (`Rules/Termination.agda`)
- `Order = OLt | OLe | OUn` with:
  - Sequential composition `compOrder`: `OLt · OLt = OLt · OLe = OLe · OLt = OLt`, `OLe · OLe = OLe`, anything with `OUn` is `OUn`.
  - Best-bound join `minOrder`: `OLt ⊓ _ = OLt`, `OLe ⊓ OLe = OLe`, `OLe ⊓ OUn = OLe`, `OUn ⊓ OUn = OUn`.
  - Structural descent `descOrder`: `OLe ↦ OLt`, `OLt ↦ OLt`, `OUn ↦ OUn`.
- Matrix multiplication `mulMat callerAr m2 m1` uses row-scaling + row-joining (`mulRowMat`) without any partial transpose or `Nat` pattern matching, cleanly handling 0-arity constants (`loop0 : ℕ; loop0 = loop0` produces a `0 × 0` idempotent matrix with empty diagonal → `hasStrictDiag [] = False` → **REJECTED**!).

### 2.2 Pattern-Match Equations (`PatEq α`) Instead of Unsound Constructor Depth Arithmetic
Why does `fibonacci (suc (suc n)) = fibonacci (suc n) + fibonacci n` terminate, and why does `ackermann (suc m) (suc n) = ackermann m (ackermann (suc m) n)` have `suc m ≤ param 0`, whereas `bad (node (node l r) x) = bad (node (node l l) l)` does **NOT** terminate?
- Naïve constructor-depth arithmetic (`dec - 1` on `TDataCon`) is **unsound** on branching trees (`node l l` can be strictly larger than `node l r`!).
- Instead, entering branch `BBranch c r rhs` of `TCase d r (TVar v) bs m` records an exact syntactic **pattern-match equation** `MkPatEq d c (rScopeVars r) (weakenNameIn s v)`, asserting that `TDataCon d c flds` is definitionally equal to the scrutinee variable `v`!
- `evalTermVar` evaluates arbitrary nested constructor applications bottom-up through `eqs`:
  - `fibonacci (suc (suc n))`: `suc n` matches `suc n ≡ m` → `lookupSizeEnv env m = [OLt]` ✅.
  - `deepFib (suc (suc (suc n)))`: `suc n ≡ m2`, then `suc m2 ≡ m1` → `[OLt]` ✅.
  - `ackermann (suc m) (suc n)`: `suc m` matches `suc m ≡ x` → `[OLe, OUn]` ✅.
  - `treeShift (node (node l m) r)`: `node l m` matches `node l m ≡ l0` → `[OLt]` ✅.
  - `bad-pred (suc n) = bad-pred (suc n)`: `suc n` matches `suc n ≡ x` → `[OLe]` (NOT `OLt`) → **REJECTED** ✅.
  - `bad (node (node l r) x) = bad (node (node l l) l)`: `node l l` does NOT match `node l r` → `[OUn]` → **REJECTED** ✅.

### 2.3 Higher-Order Strictly-Positive Subterms (`appStrictOrder`)
For branching `W`-like trees (`data WTree where wnode : (Bool → WTree) → WTree; wdepth (wnode f) = suc (wdepth (f true) + wdepth (f false))`):
- Every datatype in `WfFullSignature` is already certified **strictly positive** (`SPTelescope`).
- A variable `f` can only acquire `OLt` by being unpacked from a datatype constructor field (never from a top-level parameter, which starts at `OLe`, or a lambda, which starts at `OUn`).
- Thus, in `termSizeRow` for `TApp u v`, applying `appStrictRow` (`OLt ↦ OLt`, `OLe/OUn ↦ OUn`) soundly preserves strict subterm descent for higher-order constructor fields (`f true < wnode f`) while rejecting `loop f = loop (f x)` (`OLe ↦ OUn`)!

### 2.4 Ordinal Tree-Height Bound for Nullary Constructors (`nullaryRow`)
Consider `babyackermann (suc m) (suc n) = babyackermann m (babyackermann zero n)`:
- Without knowing `zero < suc m`, the inner call `babyackermann zero n` has matrix `[[OUn, OUn], [OUn, OLt]]`, whose composition with the outer call `[[OLt, OUn], [OUn, OUn]]` collapses to `[[OUn, OUn], [OUn, OUn]]`!
- Under the standard well-founded ordinal tree-height measure $h$ on inductive values, every nullary constructor $c\ []$ has minimum height $h(c\ []) = 0$, whereas every parameter $p_i$ destructed by a constructor with $\ge 1$ fields (witnessed by at least one `OLt` entry in column $i$ of `env`) has height $h(p_i) \ge 1 > 0 = h(c\ [])$.
- `nullaryRow ar env` joins `appStrictRow r` across all rows `r` in `env`, assigning `OLt` to `TDataCon c TSNil` in every column whose parameter has been non-nullarily destructed, and `OUn` otherwise (joined with any matching `PatEq`).
- Consequently, `babyackermann zero n` gets `[[OLt, OLt], [OUn, OLt]]` (ACCEPTED), while `badZero zero = badZero zero` has no `OLt` in `env` and gets `[[OLe]]` (**REJECTED**)!

---

## 3. Implementation Across All Three Verification Tiers

1. **Tier 1 (`src/Agda/Core/Rules/Termination.agda`, `src/Agda/Core/Checkers/Termination.agda`, `src/Agda/Core/Checkers/ScopeCheck.agda`)**:
   - All 37 Agda modules (including the two new termination modules) typecheck in Agda with **zero `{-# TERMINATING #-}` pragmas** (using `Fuel` for `closeGraphF`, `collectTermCallsF`, and `checkTermCallsF`), compile cleanly via `agda2hs`, and build in GHC with zero warnings.
   - `WfTermination` (`MkWfTermination termGraph termDefs termClosed termValid`) is now an integral component of `WfFullSignature` inside `ScopeCheck.checkRawSignature` — every signature checked by the kernel must now pass scoping, typing, strict positivity, predicative universe bounds, **and** Size-Change Termination!
   - Added `collectAllDefCalls`, `checkAllDefCalls`, `lookupSizeEnv`, `extendSizeEnvR`, `rScopeVars` to `ScopeCheckThings` so Tier 3 native Agda certificates unfold cleanly.
2. **Tier 2 (`app/Agda/Core/Verify.hs`)**:
   - Added ~300 lines of completely independent termination derivation verification (`verifyWfTermination`, `verifyWfTermTab`, `verifyPeelCalls`, `verifyTermCalls`, `mulMatV`, `nullaryRowV`, `VPatEq`, etc.) directly over `RawSignature`, with zero calls to `agda2hs`-compiled checkers.
   - Independently verifies caller arity, matrix dimensions, transitive closure of `termGraph`, strict diagonal descent of every idempotent self-loop, and every `TermCallsCovered` inference step.
3. **Tier 3 (`app/Agda/Core/EmitAgda.hs`)**:
   - Every emitted `.agda` certificate now natively certifies both type soundness AND termination via `verified = refl`!

---

## 4. Verification Summary

| Verification Layer | Suite / Target | Result |
|---|---|---|
| **Agda → Haskell (`agda2hs`)** | All 37 core Agda modules (`make clean-lib && make lib`) | **37/37 compiled cleanly** |
| **Formal Agda Unit Tests** | `Tests`, `TestEtaRecordsUnit`, `TestProjection`, `TestProjectionNeutral`, `TestWellFormed`, `TestScopeCheck` | **6/6 PASS** |
| **Cabal Build (`ghc-9.10.3`)** | `lib:agda-core`, `exe:agda-core`, `test:agda-core-tests` | **0 errors, 0 warnings** |
| **Cabal Test Suite (`test-hs/Main.hs`)** | 31 tests (incl. `countdown2`, negative `loop`/`badPred`/`loop0`/`loopHO`, & 2 forged Tier 2 termination attacks) | **31/31 PASS** |
| **End-to-End Agda Modules (Tier 1 + Tier 2)** | All 15 terminating `test/*.agda` modules (incl. `EtaExampleNathaniel`, `UniversePoly`, `IndexedDatatypes`, and new 15-def `TerminationPos.agda`) | **15/15 PASS** |
| **Negative End-to-End Agda Module** | `test/PatternMatch.agda` (`loop`, `bad-pred`, `countdown` with `{-# NON_TERMINATING #-}`) | **Correctly REJECTED by Tier 1** |
| **Tier 3 Zero-Trust Native Agda Cert** | `CertTerminationPos.agda` (all 15 defs: `foo`, `_+_`, `fibonacci`, `deepFib`, `babyackermann`, `ackermann`, `countdown2`, `treeSize`, `treeShift`, `wdepth`, `even`/`odd`, `isZero3`/`isOne3`/`isTwo3`, `verified = refl`) | **PASS in 2.07s!** |
