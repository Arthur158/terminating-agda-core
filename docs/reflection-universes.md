# Universe-Polymorphic Reflection and Verified Level Translation (R05)

This document describes the standalone universe-polymorphic reflection library under `src/Agda/Core/Reflection/Universe/`. It provides a reusable, mechanically verified foundation for quoting, checking, translating, and reconstructing universe-polymorphic Agda types and level expressions without modifying any existing reflection, kernel, or metatheory files.

Run `scripts/agda-limited -i src src/Agda/Core/Reflection/Universe/Audit.agda` to check the library and examples.

Use `quoteCheckedType` for the signature-independent fragment. The datatype path through `reflectPolyType` returns raw syntax and relies on caller-supplied sort rules. Run the Core checker on the resulting signature. The examples combine reflected types with manually written Core bodies and datatype declarations.

## 1. Native Agda 2.8 Reflection Representation of Universes

Probing actual native declarations via `Agda.Builtin.Reflection.getType`, `getDefinition`, `withReconstructed true`, and `normalise` establishes the following representation in Agda 2.8.0:

| Agda surface construct | Native `Agda.Builtin.Reflection` representation |
|---|---|
| `Level` | `R.def (quote Agda.Primitive.Level) []` |
| `lzero` | `R.def (quote Agda.Primitive.lzero) []` |
| `lsuc ℓ` | `R.def (quote Agda.Primitive.lsuc) (visArg ℓ ∷ [])` |
| `a ⊔ b` | `R.def (quote Agda.Primitive._⊔_) (visArg a ∷ visArg b ∷ [])` |
| Level variable `ℓ` | `R.var i []` (de Bruijn index `i` referencing a `Level` binder) |
| `Set`, `Set₁`, `Set₂` | `R.agda-sort (R.lit 0)`, `R.agda-sort (R.lit 1)`, `R.agda-sort (R.lit 2)` |
| `Set ℓ` (open level) | `R.agda-sort (R.set (R.var i []))` |
| `Set (lsuc (lsuc ℓ))` | `R.agda-sort (R.set (R.def (quote lsuc) (visArg (R.def (quote lsuc) (visArg (R.var i []) ∷ [])) ∷ [])))` |
| `Set (a ⊔ b)` | `R.agda-sort (R.set (R.def (quote _⊔_) (visArg (R.var i []) ∷ visArg (R.var j []) ∷ [])))` |
| `Setω`, `Setω₁` | `R.agda-sort (R.inf 0)`, `R.agda-sort (R.inf 1)` |
| `Prop ℓ`, `Prop₀` | `R.agda-sort (R.prop t)`, `R.agda-sort (R.propLit 0)` |

### Syntactic vs Normalized Distinction

- **Closed sorts**: Even when the user writes `Set (lsuc (lsuc lzero))`, Agda's `R.getType` normalizes closed literal sorts to `R.agda-sort (R.lit 2)`.
- **Level terms**: Inside function bodies, `R.getDefinition` preserves syntactic level expressions such as `lsuc (a ⊔ lzero ⊔ b)`, whereas `R.normalise` reduces `lzero ⊔ lsuc lzero` to `lsuc lzero`.
- **Reconstruction**: `Reconstruction.agda` provides both `reconstructSort` (syntactic `R.set` / `R.prop`) and `reconstructSortNorm` (collapsing closed `uLit k` to `R.lit k` / `R.propLit k`). Both are proved to round-trip cleanly through `quoteSort`.
- **No `Propω` in `R.Sort`**: Agda 2.8's `R.Sort` has no `Propω` constructor; `reconstructSort` explicitly rejects `uPropInf` with `Left` rather than approximating it.
- **No silent `Set₀` fallback**: `R.agda-sort R.unknown` and `R.unknown` in level/type positions are explicitly rejected.

## 2. Module Overview (`src/Agda/Core/Reflection/Universe/`)

| Module | Purpose |
|---|---|
| `Syntax.agda` | Intrinsically scoped `Ix n`, `Vis`, `ULevel n`, `USort n`, `UArg n`, `UType n`, renaming/weakening, sort algebra (`uSucSort`, `uFunSort`, `uStrengthenLevel`, `uStrengthenSort`, `uPiSort`), scoped contexts `UCtx n`, and well-formedness judgments (`LevelOk`, `SortOk`, `TypeOk`). |
| `Quotation.agda` | Executable quotation (`quoteLevel`, `quoteSort`, `quoteType`) from native `R.Term`/`R.Sort`, plus decidable well-formedness checkers (`checkLevelOk`, `checkSortOk`, `checkTypeOk`, `quoteCheckedType`) producing certified `LevelOk`/`SortOk`/`TypeOk` derivations. |
| `Reconstruction.agda` | Reconstructs `ULevel`, `USort`, and `UType` back into native `R.Term`/`R.Sort`, preserving visibility (`uVis`/`uHid`) and quantity (`Q0`/`QOmega`) on Pi binders and datatype arguments. Primitive level operations reconstruct their operands with canonical visible unrestricted arguments. |
| `Translation.agda` | Translates into both `Agda.Core.Raw` (`levelToRaw`, `sortToRaw`, `typeOkToRaw`, `translateTypeRaw`, standalone `reflectPolyType`) and intrinsically scoped `Agda.Core.Syntax.Term` (`Scoped.levelToCore`, `Scoped.sortToCore`, `Scoped.typeToCore`, `Scoped.typeElToCore`). |
| `Weakening.agda` | Syntax-level weakening/strengthening laws and commutation of scoped Core translation with `weakenTerm`/`weakenSort`/`weakenType`. |
| `Substitution.agda` | Simultaneous & top-level level substitution, semantic evaluation (`evalULevel-subst`), and commutation with Core `substTerm`/`substSort`/`substTop`. |
| `Correctness.agda` | Round-trip laws, `uSucSort`/`uFunSort`/`strengthenSort`/`uPiSort` agreement with Core, and Core `TyTerm` formation theorems (`level-ty`, `sort-ty`, `type-ty`, `quoted-closed-type-ty`). |
| `Examples.agda` | Reflected native examples (`identity`, `const`, `compose`, `Option`, `Pair`, `liftSet`, `Endo`, `Set₁`/`Set₂`/`Setω`, nested `lsuc`/`_⊔_`, mixed binders), Core checker `verify` acceptance, native `spliceType` reconstruction, and 12 negative tests. |
| `Audit.agda` | Aggregate audit importing all 8 modules and instantiating Core formation on reflected examples. |

## 3. Supported Fragment and Assumptions

### Supported
- Open and closed level expressions built from `lzero`, `lsuc`, `_⊔_`, and in-scope `Level` variables.
- Sorts `Set ℓ`, `Prop ℓ`, `Setₙ`, `Propₙ`, `Setωₙ` (plus `Propωₙ` in Core/syntax).
- Dependent function types with arbitrary nesting of `Level`, type (`Set ℓ` / `Sort`), and term binders, with exact `uPiSort` promotion to `Setω` when a codomain sort depends on the bound variable.
- Universe-polymorphic datatypes (`Option {ℓ} A : Set ℓ`, `Pair {a b} A B : Set (a ⊔ b)`) via `UQuoteEnv` (`DataMeta`) and `UDataRules` (`DataSortRule`).
- Both implicit (`uHid`) and explicit (`uVis`) binders with relevant modality (`Q0` or `QOmega`).

### Explicitly Rejected
- `R.unknown` in sort, level, or type positions.
- `R.instance′` and `R.irrelevant` arguments.
- Out-of-scope de Bruijn indices, applied level/type variables, and wrong arity on `lzero`/`lsuc`/`_⊔_`/`Level`.
- Ill-sorted binder uses (type variable used as level; level variable used as type).

### Explicit Assumptions in Mechanized Theorems
- `quoteType-reconstructType` is proved for the signature-free fragment (`NoDataType`: `uLevelTy`, `uSortTy`, `uTVar`, `uPi`).
- Core formation (`level-ty`, `sort-ty`, `type-ty`) assumes explicit context alignment `CtxAligned Γ uctx ρ`; for closed types (`uEmpty` / `CtxEmpty`), `ctxAligned-empty` discharges this unconditionally (`quoted-closed-type-ty`).
- Core substitution commutation (`levelToCore-subst`, `sortToCore-subst`) assumes `SubAligned ρ₁ ρ₂ σ τ`; `subAligned-lift` and `subAligned-top` construct it for lifted and top-level substitutions.

## 4. Remaining Limitations

- **Datatype formation in `TypeOk`**: `TypeOk` and `type-ty` cover the signature-independent fragment (`Level`, sorts, type variables, dependent `Pi`). Universe-polymorphic datatypes (`Option`, `Pair`) are handled in executable raw translation (`translateTypeRaw` / `reflectPolyType`) and verified end-to-end by the Core checker (`verify polyDataSig`), rather than by a signature-parameterized `TyData` proof in `Correctness.agda`.
- **Term-level body quotation**: R05 focuses on universe-polymorphic level, sort, and type quotation/translation/reconstruction; automatic discovery of universe-polymorphic function bodies and datatype declarations is left to integration with `Discover.agda` (see Section 5).
- **`SSet` / strict sorts**: Not yet included in `USort` (can be added directly alongside `uSet`/`uProp`).

## 5. Integration with automatic discovery (Completed in R07)

The steps below have been implemented and verified in R07 (see [`docs/reflection-universe-integration.md`](reflection-universe-integration.md)): `Reflection.agda`, `Visibility.agda`, `Patterns.agda`, `UniverseRaw.agda`, and `Discover.agda` now handle universe-polymorphic functions and datatypes end-to-end, with mechanized compatibility, round-trip, and datatype sort-instantiation proofs in [`UniverseFidelity.agda`](../src/Agda/Core/Reflection/UniverseFidelity.agda) and 26 positive / 16 negative audits in [`UniverseIntegrationAudit.agda`](../src/Agda/Core/Reflection/UniverseIntegrationAudit.agda).

1. **`src/Agda/Core/Reflection/Visibility.agda` (R04)**: Map `Universe.Syntax.Vis` (`uVis`/`uHid`) directly to R04's `Vis` (`vis`/`hid`) — they are isomorphic 2-constructor enums.
2. **`src/Agda/Core/Reflection.agda`**: Recognize `Agda.Primitive.Level`, `lzero`, `lsuc`, and `_⊔_` in `QuoteWith.reflectTerm` (delegating to `RLevel`, `RLZero`, `RLSuc`, `RLMax`) and add `RLevel`/`RLZero`/`RLSuc`/`RLMax` cases to `unquoteRawTerm` / `unquoteWithVis` (delegating to `Reconstruction.reconstructLevel`).
3. **`src/Agda/Core/Reflection/Discover.agda`**:
   - Replace the two-level `small` / `piSort` helper with `Universe.Quotation.quoteType` + `Universe.Translation.translateTypeRaw`, passing discovered datatypes as `UQuoteEnv` and their declared result sorts as `UDataRules`.
   - Extend `parameterTel` to accept `Level` parameters (`R.def (quote Level) []`) alongside `Set ℓ` parameters, and record `rawDataSort` using `Universe.Translation.sortToRaw` instead of hardcoding `RSTyp RLZero`.
   - Extend `walk` to ignore primitive names (`Level`, `lzero`, `lsuc`, `_⊔_`) when collecting user dependencies.
4. **`src/Agda/Core/Reflection/Install.agda`**: No structural changes needed once `Discover.agda` emits universe-polymorphic `RawType`s, since `Install.agda` already declares installed functions using their original native `R.getType`.
