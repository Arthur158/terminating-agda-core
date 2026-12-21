# End-to-End Universe-Polymorphic Reflection Integration (R07)

This document describes the R07 integration of universe-polymorphic quotation, discovery, sort inference, Core verification, checked transformation pipelines, and native installation across the existing MetaAgda reflection API.

## 1. Architecture

Universe-polymorphic Agda declarations now flow through the exact same automatic reflection pipeline as monomorphic declarations, with zero handwritten `RawSignature`, `RawDataEntry`, `UQuoteEnv`, or `UDataRules`:

```text
Native Agda declaration (e.g. `identity : ∀ {ℓ} {A : Set ℓ} → A → A`,
                         `Option {ℓ} A : Set ℓ`, `Pair {a b} A B : Set (a ⊔ b)`)
        ↓ `quoteProgram` (`Discover.agda`)
Automatic dependency discovery (skips `Level`/`lzero`/`lsuc`/`_⊔_` primitives;
  derives `Level` & `Set ℓ` parameter telescopes, `rawDataSort`, and `VisEnv`)
        ↓ `UniverseRaw.agda` + `Reflection.agda` + `Patterns.agda`
Universe-aware quotation & sort inference (`RLevel`, `RLZero`, `RLSuc`, `RLMax`,
  `RSort`, `rawPiSort` → `RSInf 0`, `instantiateDataSort`)
        ↓ `recheck` / `checkProgramPipeline` (`Checked.agda` / `CheckedPipeline.agda`)
Core verification & checked transformation pipelines (`Batch`, `Group.compareAll`)
        ↓ `install` / `installAll` (`Install.agda` + `Visibility.agda`)
Native Agda reconstruction & elaborator verification
```

### Key Modules

| Module | Role in R07 |
|---|---|
| [`src/Agda/Core/Reflection.agda`](../src/Agda/Core/Reflection.agda) | Exports `isUniversePrim`; translates `Level`, `lzero`, `lsuc`, `_⊔_` directly in `QuoteWith.reflectDefOrPrim` (checking arity, visibility, relevance) and reconstructs `RLevel`/`RLZero`/`RLSuc`/`RLMax`/`RSort` in `unquoteRawTerm`. |
| [`src/Agda/Core/Reflection/Visibility.agda`](../src/Agda/Core/Reflection/Visibility.agda) | Reconstructs `RLevel`, `RLZero`, `RLSuc`, `RLMax`, `RSort (RSTyp l)`, `RSort (RSProp l)`, and `RSort (RSInf n)` in `Rebuild.unquoteWithVis`. |
| [`src/Agda/Core/Reflection/Patterns.agda`](../src/Agda/Core/Reflection/Patterns.agda) | Generalizes `rename` and `renameTy` via `renameSort` to support open universe sorts in clause bodies and pattern-matching motives (e.g. `mapOption`, `swapPair`). |
| [`src/Agda/Core/Reflection/UniverseRaw.agda`](../src/Agda/Core/Reflection/UniverseRaw.agda) | Scoped binder table (`RawScope`, `lookupRawScope`), level/sort validation (`checkRawLevel`, `checkRawSort`, `quoteRawLevel`, `quoteRawSort`), sort algebra (`rawSucSort`, `rawMaxLevel`, `rawFunSort`, `rawPiSort`), and datatype result-sort instantiation (`substRawSort`, `instantiateDataSort`). |
| [`src/Agda/Core/Reflection/Discover.agda`](../src/Agda/Core/Reflection/Discover.agda) | Replaces `small` / `piSort` with `translateType`, generalizes `parameterTel` and `stripPars` to `Level` and `Set ℓ` parameters, extracts `dataSorts` automatically, and instantiates datatype result sorts on every application. |
| [`src/Agda/Core/Reflection/UniverseFidelity.agda`](../src/Agda/Core/Reflection/UniverseFidelity.agda) | Mechanized proofs connecting `UniverseRaw` / `Reflection` / `Visibility` / `CheckedPipeline` to R05's `Universe.*` library and Core `TyTerm` formation. |
| [`src/Agda/Core/Reflection/UniverseIntegrationAudit.agda`](../src/Agda/Core/Reflection/UniverseIntegrationAudit.agda) | 22 single-entry installation tests, one group pipeline, three theorem examples and 16 rejection checks. |

## 2. Supported Syntax and Automatic Metadata Construction

- **Universe primitives**: `Level`, `lzero`, `lsuc`, `_⊔_`, open level variables, closed literals (`Set`, `Set₁`, `Set₂`), `Set ℓ`, `Setωₙ`, and `Prop ℓ` / `Propₙ`.
- **Functions**: implicit and explicit level binders, multiple independent universes, higher-order polymorphic arguments (`(∀ {ℓ} {A : Set ℓ} → A → A) → Bit → Bit`), functions returning types (`Set ℓ`, `Set (lsuc ℓ)`, `Set (a ⊔ b ⊔ c)`, `Set (lsuc a ⊔ b)`), functions returning levels (`lsuc (a ⊔ b)`), nested polymorphic applications, and mixed level/type/term binders.
- **Datatypes**: automatic discovery of `Level` and `Set ℓ` parameter telescopes (`Option {ℓ} (A : Set ℓ) : Set ℓ`, `Pair {a b} (A : Set a) (B : Set b) : Set (a ⊔ b)`), automatic `rawDataSort` extraction, constructor parameter stripping (`stripPars`), pattern matching (`mapOption`, `fromOption`, `fstPair`, `swapPair`), nested polymorphic datatypes (`Option (Pair A B)`), and cross-universe instantiation (`Pair Set Bit`).
- **Explicit rejections**: `R.unknown` sorts/levels (never defaulted to `Set₀`), wrong arities on `Level`/`lzero`/`lsuc`/`_⊔_`, out-of-scope level variables, term/type variables used as levels, instance/irrelevant arguments, malformed erased placeholders, unsupported strict sorts, and ill-typed Core universe annotations.

## 3. Mechanized Correctness Theorems ([`UniverseFidelity.agda`](../src/Agda/Core/Reflection/UniverseFidelity.agda))

All theorems below are general, universally quantified, and proved without postulates:

- **A & C. Translation compatibility & context alignment with R05**:
  - `lookupRawScope-ctxToRaw : ∀ {n} (Γ : UCtx n) (i : Ix n) → lookupRawScope (ctxToRaw Γ) (ixToNat i) ≡ Just (binderToRaw (lookupUCtx Γ i))`
  - `shiftRawLevel-wkLevel`, `shiftRawSort-wkSort`, `wkRawBinder-compat`
  - `strengthenRawLevel-compat`, `strengthenRawSort-compat`, `rawSucSort-compat`
  - `checkRawLevel-compat`, `checkRawSort-compat`
  - `rawMaxLevel-sound-ulevel : ∀ {n} (ρ : Nat → Nat) (a b : ULevel n) → evalRawLevel ρ (rawMaxLevel (levelToRaw a) (levelToRaw b)) ≡ max (evalRawLevel ρ (levelToRaw a)) (evalRawLevel ρ (levelToRaw b))`
- **B. Universe round-trip fidelity**:
  - `unquoteWithVis-universe-roundtrip : ∀ pc app qEnv uEnv vEnv {ctx vt t} → PrimsUnshadowed qEnv → UniverseTerm ctx vt t → Σ[ r ∈ R.Term ] (Rebuild.unquoteWithVis pc uEnv vEnv ctx vt t ≡ Right r × QuoteWith.reflectTerm pc app qEnv r ≡ Right t)`
  - `unquoteRawTerm-level-roundtrip : ∀ pc app qEnv uEnv {n} → PrimsUnshadowed qEnv → (l : ULevel n) → Σ[ r ∈ R.Term ] (unquoteRawTerm uEnv (levelToRaw l) ≡ Right r × QuoteWith.reflectTerm pc app qEnv r ≡ Right (levelToRaw l))`
- **D. Datatype result-sort instantiation**:
  - `substRawLevel-agrees`, `substRawSort-agrees`, `instantiateDataSort-agrees` (proving `instantiateDataSort (ctxToRaw Γ) ps (sortToRaw s) ≡ Right (sortToRaw (substSort σ s))` whenever `ps` matches `σ` and `SortOk Γ (substSort σ s)`).
- **E. Metadata preservation across checked pipelines**:
  - `transform-preserves-datas`, `transform-preserves-recs`, `runPipeline-preserves-datas`, `checkedPipeline-preserves-datas`, `checkedPipeline-preserves-recs`.
- **F. Core formation bridge**:
  - `CoreFormationBridge.InAnySig.closed-universe-type-formation` (connecting closed `quoteCheckedType` results to R05's Core `TyTerm` derivation in `CtxEmpty`).

## 4. End-to-End Audits ([`UniverseIntegrationAudit.agda`](../src/Agda/Core/Reflection/UniverseIntegrationAudit.agda))

- **22 single-entry universe-polymorphic programs** (`identity`, `const`, `compose`, `identityExp`, `flipPoly`, `idSet1`, `idSet2`, `liftSet`, `liftSet2`, `maxSet3`, `mixedSucMax`, `levelOp`, `applyPolyId`, `wrapOption`, `mapOption`, `fromOption`, `mkPair`, `fstPair`, `swapPair`, `wrapPairOpt`, `pairSetBit`, `nestedPolyApp`) each pass `quoteProgram` → `recheck` → `install` → `refl`.
- **1 multi-function universe-polymorphic group** (`polyGroup`: `identity`, `polyHelper`, `const`, `polyRoot`) passes `quoteProgram` → 2-pass `checkProgramPipeline` → `Group.compareAll` → `installAll` → `refl`.
- **3 concrete theorem instantiations** (`pos24-universe-roundtrip`, `pos25-unquoteRawTerm-level`, `pos26-pair-sort-inst`).
- **16 negative regression tests** verifying rejection at quotation, validation, instantiation, and Core checking layers.

[UniverseMetadataAudit](../src/Agda/Core/Reflection/UniverseMetadataAudit.agda) checks R06 metadata consistency and primitive name lookup on the discovered environment for `wrapPairOpt`. It instantiates the open-level round-trip theorem in that environment.

## 5. Remaining Limitations & Next Directions

- **Sort information in function types**. Discovery computes sorts for native signatures. Generic term quotation of `R.pi` still annotates both sides with `Set₀`. R06’s [counterexample](reflection-dependent-fidelity.md) still applies.
- **Name lookup**. The round-trip proofs assume `PrimsUnshadowed qEnv` because ordinary environment lookups take precedence. Discovery skips the four primitive names. A proof that every successful discovery satisfies this invariant remains open.
- **Formation**. The closed formation theorem takes an R05 `quoteCheckedType` success witness. A successful discovery alone does not supply this witness.


- **Universe-polymorphic records**: `Discover` continues to restrict discovered records to unparameterized records in `Set₀`.
- **Strict sorts (`SSet` / `SSetω`)**: not yet enabled in `UniverseRaw.checkRawSort` or `Visibility.unquoteWithVis`.
- **Datatype result sorts depending on indices**: `extractDataSort` explicitly rejects datatypes whose result sort mentions an index variable.
- **Next directions**: R08 (`docs/reflection-discovery-soundness.md`) has now completed symbolic discovery soundness (`buildEnv-EnvAligned`, `buildEnv-PrimsUnshadowed`, `StrongVisAligned`), unified R06+R07 round-trip fidelity (`unified-roundtrip`), `rpi-sort-loss-resolved`, `CertifiedProgram`, and `unquoteForInstall-agrees-with-Rebuild`. Remaining follow-ups: universe-polymorphic records, `RCase`/`RProj` round-trip fidelity, and reflection-based verified tactics (R09).
