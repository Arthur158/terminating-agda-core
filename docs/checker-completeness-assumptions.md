# C07 Part I — Complete Assumption Audit of Checker Completeness

This document provides a precise dependency inventory of every existing checker completeness theorem in `src/Agda/Core/Metatheory/`, classifying each premise into categories **A–J** and recording whether it is derivable, bridgeable, open, necessary (with counterexample), or intentionally restricted.

---

## 1. Classification Key (Categories A–J)

| Code | Category |
|---|---|
| **A** | Standard declarative well-formedness (`WfSignature`, `WfContext`, `WfType`, `TyTerm`) |
| **B** | Independent syntactic or bidirectional condition (`Ordinary`, `NonLet`, `Synth`, `Check`, `BidirComplete`) |
| **C** | Mathematical semantic assumption (strong normalization, confluence, reduction to WHNF `ReducesTo`) |
| **D** | Existing foundational theorem not yet connected |
| **E** | Missing foundational theorem (owned by parallel foundational agent: general validity, general conversion completeness, unrestricted substitution/transitivity) |
| **F** | Explicit algorithmic certificate (`V.Plan`, `SortPath`, `Fragment`, `SourceRecDefs`, `PosRankEvidence`) |
| **G** | Direct operational success assumption (e.g., `EventuallyOk (convertType ...)`, `EventuallyDep (checkWfTermination ...)`) |
| **H** | Redundant or derivable assumption |
| **I** | Impossible or inconsistent assumption |
| **J** | Intentional language expressiveness restriction (e.g., unannotated `TLam`/`TDataCon`/`TRecCon` rejected by `inferTypeF`; `Prop → Set` large elimination restricted to all-absurd branches) |

---

## 2. Inventory of Central Existing Theorems

### 2.1 `CheckerCompleteness.checkTypeF-complete` / `checkType-complete` / `inferType-complete`

- **File**: `src/Agda/Core/Metatheory/CheckerCompleteness.agda`
- **Statements**:
  - `checkTypeF-complete : Γ → (d : Γ ⊢ u ∶ A) → Sites (Converts rsig) d → EventuallyOk rsig (λ fl → checkTypeF {{fl}} Γ u A)`
  - `checkType-complete : Γ → (d : Γ ⊢ u ∶ A) → Sites (Converts rsig) d → LevelSites (Converts rsig) Γ (typeSort A) → (w : WfType Γ A) → Sites (Converts rsig) w → EventuallyOk rsig (λ _ → checkType Γ u A)`
  - `inferType-complete : Γ → (d : Γ ⊢ u ∶ A) → Subsites (Converts rsig) d → LevelSites (Converts rsig) Γ (typeSort (synthesis d)) → (w : WfType Γ (synthesis d)) → Sites (Converts rsig) w → EventuallyInfer rsig Γ u (synthesis d)`
- **Premises**:
  1. `d : Γ ⊢ u ∶ A` (**A** — declarative typing).
  2. `Sites (Converts rsig) d` / `Subsites (Converts rsig) d` (**G + B + I**):
     - Embeds `BidirComplete d` implicitly (`Subsites R _ = ⊥` on 7 constructors: `TyLam`, `TyDataCon`, `TyRecCon`, `TyApp`, `TyCase`, `TyProj`, `TyLet` — **I** on those 7 constructors!).
     - Requires `Converts rsig Γ (synthesis d) A` (**G** — direct operational success of `convertType` at every conversion site!).
  3. `LevelSites (Converts rsig) Γ (typeSort A)` (**A + G** — typing of `annotationLevel (typeSort A)` plus `Sites (Converts rsig)` on it).
  4. `w : WfType Γ A` + `Sites (Converts rsig) w` (**A + G** — formation of expected/synthesized type plus operational conversion sites).
- **Assessment**: Eliminates `G` only when composed with `TypedCheckerCompleteness.Solve` + `ConversionFragment.complete`; **cannot** cover the 7 excluded constructors (`TyLam`, `TyDataCon`, `TyRecCon`, `TyApp`, `TyCase`, `TyProj`, `TyLet`) at all.

### 2.2 `TypedCheckerCompleteness.Solve.check` / `infer` / `check-stored` / `infer-stored`

- **File**: `src/Agda/Core/Metatheory/TypedCheckerCompleteness.agda`
- **Statements**:
  - `Solve.check : Valid Γ → (d : Γ ⊢ u ∶ a) → BidirComplete d → Certified d → Sites R d → (w : WfType Γ a) → BidirComplete w → Certified w → Sites R w → LevelReady R Γ (typeSort a) → EventuallyCheckedCertified`
  - `Solve.check-stored` eliminates the explicit `w` and `Certified w` by extracting `formed (d , c)` from `Certified d` (**H** eliminated!).
- **Premises**:
  1. `Valid Γ` (**A + F** — inductive context validity with `Certified` formation of every binding and `Certified` typing of every `CtxLet` value; stronger than `WfContext Γ`).
  2. `BidirComplete d` (**B + I** — covers 19/26 `TyTerm` constructors; `⊥` on `TyLam`, `TyDataCon`, `TyRecCon`, `TyApp`, `TyCase`, `TyProj`, `TyLet`).
  3. `Certified d` (**F / E** — finite-depth recursive formation & child certificate from `Rules.Intrinsic`; not yet derivable from arbitrary `TyTerm` without the parallel agent's general validity/regularity theorem).
  4. `Sites R d` / `Subsites R d` (**F** — parameterized by relation `R`, typically `ConversionFragment.Fragment`, removing direct `G` operational conversion success when `solve : Solver rsig R` is inhabited!).
  5. `Solver rsig R` (**F** — inhabited for `R = ConversionFragment.Fragment` via `ConversionFragment.complete`, with **zero** operational assumptions!).
  6. `LevelReady R Γ s` (**A + F** — typing + `Certified` + `BidirComplete` + `Sites R` for `annotationLevel s`; derivable automatically for closed/finite levels `TLZero`, `TLSuc`, `SInf`, `SPropInf`, `SSSetInf`!).
- **Assessment**: Cleanly removes `G` (operational conversion success) via `Solver rsig Fragment`, and `check-stored` removes redundant `w`/`Certified w`. Still blocked on the 7 excluded `TyTerm` constructors because of `BidirComplete`.

### 2.3 `DependentFragment.Solve.syn` / `chk` / `inference` / `checking`

- **File**: `src/Agda/Core/Metatheory/DependentFragment.agda`
- **Statements**:
  - `Solve.syn : Synth Γ u a → D.Infers rs Γ u a`
  - `Solve.chk : Check Γ u a → D.Checks rs Γ u a`
  - `Solve.inference : Synth Γ u a → Form Γ a → Check Γ (annotationLevel (typeSort a)) levelType → EventuallyInfersPublic`
  - `Solve.checking : Check Γ u a → Form Γ a → Check Γ (annotationLevel (typeSort a)) levelType → EventuallyOk rs (λ _ → checkType Γ u a)`
- **Premises**:
  - **ZERO operational checker-success assumptions (`G`)!** Every constructor of `Synth`, `Check`, `Args`, `Arms` uses only independent mathematical/structural premises:
    - `ReducesTo` (**C** — reduction to WHNF)
    - `Fragment` (**F** — independent conversion certificate)
    - `SortPath` (**F** — independent level/sort comparison certificate)
    - `V.Plan` / `V.Refine` / `I.Match` (**F** — independent indexed unification plan)
    - `propElimOk` / `propProjOk` (**J** — `Prop` elimination/projection soundness guards)
    - `Ordinary u` (**B** — syntactic non-intro/non-let check for `Check.via`)
- **Gaps identified in `DependentFragment.Synth`**:
  - Missing direct constructors for 9 of the 19 `BidirComplete` rules (`TDef`, `TSort (SProp u)`, `TSort (SSSet u)`, `TSort (SInf n)`, `TSort (SPropInf n)`, `TSort (SSSetInf n)`, `TLMax u v`, `TPrimTy pt`, `TLit lit`), which currently require routing through `Synth.certified` (bringing back `Valid Γ`, `Certified d`, `BidirComplete d`, `Subsites Fragment d`).
  - No general bridge yet from declarative `Γ ⊢ u ∶ a` to `Synth` / `Check` (Part IV of C07!).
  - No annotation-insertion completeness theorem yet (Part V of C07!).

### 2.4 `DeclarationCompleteness` / `SignatureCompleteness` / `DependentSignatureCompleteness`

- **Files**: `DeclarationCompleteness.agda`, `SignatureCompleteness.agda`, `DependentSignatureCompleteness.agda`
- **Premises**:
  - `RawSignatureScoped rs` (**B** — independent raw scope predicate, C02).
  - `PosRankEvidence rs sig` (**F** — positivity rank certificate, C03).
  - `CoveredDatatype` / `CoveredDataConstructor` / `CoveredRecord` (**F** — telescope + positivity + index coverage, C05).
  - `CoveredDef (sing sig) f` (**G / F** — currently requires `Checks`/`Forms` directly, i.e., `EventuallyOkGen`! C07 Part XI bridges independent `GenCheck` / `GenSynth` derivations directly to `CoveredDef`!).
  - `DependentTermEvidence` / `SourceRecDefs` (**F** — acyclic or source-level structural recursion certificate, C03–C04).

---

## 3. Priority Predicate Analysis

| Predicate | Category | Derivable? | Counterexample to Removing? | C07 Action |
|---|---|---|---|---|
| `BidirComplete d` | **B + I** (excludes 7 constructors) | Replaceable by direction-sensitive `SynthCover`/`CheckCover` | Yes: unannotated `TLam`/`TDataCon`/`TRecCon` fail `inferTypeF` (**J**) | **Generalized in Part III** to cover all 26 `TyTerm` constructors |
| `Certified d` | **F / E** | Derivable for `GenSynth`/`GenCheck` outputs via soundness; general `TyTerm → Certified` is open (**E**, parallel agent) | No soundness counterexample; needed to avoid unformed intermediate types in `TyConv` chains | **Bridged in Part X** (`CheckerValidityBridge.agda`) + parametric interface (Part XII) |
| `Valid Γ` | **A + F** | Derivable compositionally from `GenForm`/`GenSynth` extensions; `WfContext → Valid` needs `TyTerm → Certified` (**E**) | Needed to ensure `lookupVar Γ x` is well-formed & certified | **Bridged in Part X** (`valid-extend-from-form`, `valid-let-from-synth`) |
| `Sites R d` / `Subsites R d` | **F** (or **G** if `R = Converts`) | Eliminable for syntactic-equality / reflexivity / canonical-head / common-reduct fragments | Yes for arbitrary `TyConv`: undecidable/non-normalizing conversions cannot be checked without **C** | **Eliminated on syntactic & common-reduct fragments in Parts VIII–IX** |
| `Solver rsig R` | **F** | Already inhabited unconditionally for `R = Fragment` (`ConversionFragment.complete`) | Required unless `R` is specialized to `Fragment` | **Connected in Part VIII–IX** |
| `LevelReady R Γ s` | **A + F** | Automatically derivable for `STyp TLZero`, `STyp (TLSuc ...)`, `SInf`, `SPropInf`, `SSSetInf`, and from `GenCheck Γ (annotationLevel s) levelType` | Required because `checkFormationF` explicitly checks `annotationLevel (typeSort a) : Level` | **Automated in Part VIII** (`levelReady-zero`, `levelReady-suc`, `levelReady-inf`, `genCheck-to-levelReady`) |
| `CoveredDef ...` | **G** (currently `EventuallyOkGen`) | Derivable directly from `GenCheck` + `GenForm` + `GenLevel`! | Needed for `checkWfDef` | **Eliminated in Part XI** (`genDef-to-coveredDef`) |
| `SupportedRawSignature rs` | **B + F + G** | `srsScoped` (C02), `srsPosRanks` (C03), `srsTerm` (C04), `srsDatas`/`srsCons` (C05), `srsDefs` (**C07 Part XI**) | Positivity & termination are independent of term typing (**F**) | **Unified in Part XI–XII** (`DeclarativeSignatureBridge.agda`) |
