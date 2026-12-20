# Reflection Support for Implicit Arguments and Translation Fidelity

This document describes the R04 extension to MetaAgda (`Agda.Core.Reflection.*`), which generalizes automatic discovery, quotation, Core checking, transformation, and native installation to ordinary polymorphic Agda programs with implicit arguments, together with mechanized translation-fidelity proofs.

## 1. Architecture and Representation

Agda Core's raw syntax (`Agda.Core.Raw`) intentionally omits binder visibility (`visible` vs `hidden`): both `{A : Set} → A → A` and `(A : Set) → A → A` elaborate to the same `RPi` / `RLam` / `RApp` structure in the kernel.

To preserve Agda's binder visibility across quotation and installation without modifying the kernel or `Agda.Core.Raw`, visibility metadata is carried on the reflection side in [`src/Agda/Core/Reflection/Visibility.agda`](../src/Agda/Core/Reflection/Visibility.agda):

- `Vis`: `vis | hid` (explicit vs implicit; `R.instance′` is explicitly rejected).
- `VisType`: `vAtom | vPi Vis VisType VisType`, a structural visibility skeleton extracted from native Agda types via `extractVisType`. It tracks higher-order binder visibilities (e.g. `({A : Set} → A → A) → Bit → Bit` becomes `vPi vis (vPi hid vAtom (vPi vis vAtom vAtom)) (vPi vis vAtom vAtom)`).
- `VisEnv`: records per-definition `VisType`s (`veDefs`), datatype parameter/index visibilities (`veDataPars`, `veDataIxs`), constructor field visibilities (`veCons`), and record parameter/field visibilities (`veRecPars`, `veRecCons`).
- `Program` in [`src/Agda/Core/Reflection/Discover.agda`](../src/Agda/Core/Reflection/Discover.agda) stores `visibilities : VisEnv` alongside `forward : QuoteEnv` and `backward : UnquoteEnv`.
- `unquoteWithVis` (with `unquoteSpine`, `unquoteArgsWithVis`, `unquoteFieldArgsWithVis`) reconstructs native `R.Term`s using `UnquoteEnv`, `VisEnv`, the local `VisCtx`, and the expected `VisType`. Existing explicit-argument entry points (`UnquoteEnv`, `MkUnquoteEnv`, `unquoteRawTerm`, `Pat.rebuild`) remain backward compatible.

## 2. Erased Constructor Parameter Placeholders vs Genuine Implicit Arguments

In Agda's reflection representation:

- **Erased constructor parameter prefixes** appear on `R.con c args` with `R.arg-info R.hidden (R.modality R.relevant R.quantity-0)` and `R.unknown` (one per datatype parameter). `QuoteWith.reflectFields` strips exactly `parameterCount dIdx` such placeholders and rejects missing placeholders, visible arguments, `quantity-ω` arguments, or concrete syntax in placeholder positions.
- **Genuine implicit constructor fields** (e.g. `mkBox : {x : A} → Box A` on `data Box (A : Set) : Set`) carry `R.hidden`, `R.relevant`, `R.quantity-ω` and are quoted as ordinary constructor fields after the erased parameter prefix is consumed.
- **Agda-elided implicit function arguments**: when Agda's default reflection (`withReconstructed = false`) returns a function body, implicit arguments that Agda can reconstruct from later arguments (such as `{A}` in `unbox boxHigh`) may appear as `R.unknown`. During `discover`, [`Discover.agda`](../src/Agda/Core/Reflection/Discover.agda) fetches both the default and `R.withReconstructed true` definitions and merges them (`mergeClauses` / `mergeTerm`), filling elided implicit arguments in `R.def`/`R.var` applications while strictly preserving `R.unknown` constructor parameter placeholders on `R.con`.

## 3. Supported Syntax and Explicitly Rejected Constructs

### Supported

- Implicit type parameters (`{A : Set} → ...`), multiple implicit binders (`{A B C : Set} → ...`), and mixed visible/implicit binders (`{A : Set} → (B : Set) → A → {y : B} → A`).
- Implicit function applications, nested implicit applications, and partially applied polymorphic functions (`identity {Bit}`, `const high`).
- Higher-order functions taking polymorphic arguments with implicit binders (`({A : Set} → A → A) → Bit → Bit`).
- Parameterized datatypes with explicit or implicit constructor fields, pattern matching via `Pat.rebuildWithVis`, and both single-function (`install`) and whole-group (`installAll`) installation (including `CheckedPipeline` integration).
- Top-level clauses without case splits peel leading hidden `RLam` binders into LHS hidden pattern binders (`peelHidden` in [`Install.agda`](../src/Agda/Core/Reflection/Install.agda)) so Agda's elaborator does not auto-insert implicit patterns before checking a top-level implicit lambda.

### Explicitly Rejected

- **Instance arguments** (`R.instance′`): rejected in `fromRVis`, `checkArgInfo`, `QuoteWith.reflectTerm` (`R.lam`, `R.pi`, `reflectArgs`), `Pat.checkPat`, and `Discover` (`parameterTel`, `small`, `indices`, `fields`).
- **Irrelevant arguments** (`R.irrelevant`): rejected in `checkRelevance`, `checkArgInfo`, `QuoteWith.reflectTerm`, `Pat.checkPat`, and `Discover`.
- **Non-placeholder `R.unknown`**: rejected by `QuoteWith.reflectTerm`.
- **Malformed constructor parameter prefixes**: missing prefix, visible argument in prefix position, `quantity-ω` argument in prefix position, or concrete term in prefix position are rejected by `QuoteWith.reflectFields`.
- **Visibility mismatches during unquoting**: unquoting an `RLam` against `vAtom` or applying a non-function (`vAtom`) in `unquoteWithVis` returns `Left`.

## 4. Mechanized Correctness vs Concrete Audits vs Native Checks

We distinguish three levels of assurance:

### A. General Mechanized Theorems ([`src/Agda/Core/Reflection/VisibilityFidelity.agda`](../src/Agda/Core/Reflection/VisibilityFidelity.agda))

Universally quantified proofs over arbitrary terms, argument lists, visibility environments, and transformation pipelines:

1. **Visibility and modality soundness**: `fromRVis-toRVis`, `checkArgInfo-visArg`, `fromRVis-instance-rejected`, `checkRelevance-irrelevant-rejected`.
2. **Constructor parameter accounting and placeholder separation**: `reflectFields-strips-placeholders`, `reflectFields-rejects-nil`, `reflectFields-rejects-visible`, `reflectFields-rejects-omega`, `splitData-zero`, `splitData-one`, `splitData-two`, `splitData-missing`.
3. **Argument order and visibility preservation**: `unquoteArgsWithVis-vis`, `unquoteArgsWithVis-len`, `unquoteFieldArgsWithVis-vis`, `unquoteFieldArgsWithVis-len`.
4. **Binder depth and variable reference preservation**: `unquoteWithVis-lams`, `unquote-reflect-var`.
5. **Round-trip fidelity**. Given aligned name and visibility tables (`EnvAligned` and `VisAligned`) and a derivation of `SupportedTerm uEnv vEnv ctx vt t`, `unquoteWithVis-roundtrip` constructs a reflected term `r` and proves both equations for the same parameter count function `pc`.

   ```agda
   Rebuild.unquoteWithVis pc uEnv vEnv ctx vt t ≡ Right r
   Quotation.reflectTerm pc qEnv r ≡ Right t
   ```

   The proof uses induction over terms, spines, argument lists and field lists. At a data constructor it prepends exactly `pc d` erased placeholders and proves that quotation removes those slots before translating the fields. Native installation uses `unquoteForInstall` to reserve parameter slots before positional hidden fields. The bare `unquoteWithVis` remains the zero-prefix specialization. The theorem concerns reconstruction for quotation. It assumes agreement on counts and does not prove that discovery computed the right counts or that native elaboration preserves semantics.
6. **Compatibility with checked transformation pipelines**: `sameInterface-len`, `transform-preserves-defCount`, `runPipeline-preserves-defCount`, `pipeline-visEnv-count-preserved`, `checkedPipeline-batch-interface`.

### B. Concrete End-to-End Audits ([`src/Agda/Core/Reflection/ImplicitAudit.agda`](../src/Agda/Core/Reflection/ImplicitAudit.agda))

Full `quoteProgram` → Core `recheck` / `checkProgramPipeline` → `Group.compareAll` → `install` / `installAll` → observable `refl` checks for:

- `identity : {A : Set} → A → A`
- `const : {A B : Set} → A → B → A`
- `compose : {A B C : Set} → (B → C) → (A → B) → A → C`
- `mapOption : {A B : Set} → (A → B) → Option A → Option B`
- Nested implicit applications (`nestedImplicit`)
- Partially applied functions (`idBit`, `constHigh`)
- Higher-order implicit arguments (`applyPoly`, `useApplyPoly`)
- Mixed visibility binders (`pickMixed`)
- Parameterized datatype with a genuine implicit constructor field (`Box` / `mkBox` / `unbox` / `boxHigh` / `unboxHigh`)
- Mutually dependent group installation (`installAll`) with a 2-pass `CheckedPipeline` and `Group.compareAll`
- 11 concrete negative tests verifying rejection of instance args, irrelevant args, malformed constructor prefixes, non-placeholder `R.unknown`, and `unquoteWithVis` mismatches.

### C. Native Elaborator Checks

Every `unquoteDecl ... = install ...` and `unquoteDecl ... = installAll ...` declaration in `ImplicitAudit.agda` and the existing reflection audits is re-typechecked by Agda's native elaborator against the original declared type signature, and behavioral agreement is witnessed by propositional `refl` equations.

## 5. Remaining Limitations

- **Dependent declaration installation**: `Install.declareGroup` rejects groups whose type signatures depend on a function being replaced. Term-level `RPi` reconstruction now preserves binder visibility when unquoted against `vPi v domVt codVt` (see [`docs/reflection-dependent-fidelity.md`](reflection-dependent-fidelity.md)), while `vAtom` preserves backward-compatible visible defaults; non-`Set₀` `RPi` sorts remain outside `QuoteWith.reflectTerm`.
- **Universe polymorphism**: Resolved in R07 — `Discover.translateType`, `UniverseRaw`, `Reflection`, `Visibility`, and `Patterns` now support end-to-end universe-polymorphic discovery, Core checking, transformation pipelines, and installation (see [`docs/reflection-universe-integration.md`](reflection-universe-integration.md)).
- **Parameterized records**: `Discover` continues to restrict discovered records to unparameterized records in `Set`.
- **Datatype applications**: Resolved in R06 — [`VisibilityFidelity.agda`](../src/Agda/Core/Reflection/VisibilityFidelity.agda) now proves `splitData-append`, `splitData-short`, `splitData-reconstruct`, and `splitData-unique` for arbitrary parameter and index counts, and extends `SupportedTerm` and `unquoteWithVis-roundtrip` to arbitrary `RData` applications (see [`docs/reflection-dependent-fidelity.md`](reflection-dependent-fidelity.md)).
- **Instance and irrelevant arguments**: remain explicitly rejected rather than translated.
