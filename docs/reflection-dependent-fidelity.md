# Generalized Reflection Fidelity for Dependent Datatypes (R06)

This document records the R06 generalization of MetaAgda's mechanized reflection fidelity proofs to arbitrary parameterized and indexed datatype applications (`RData`), automatically checked metadata consistency (`EnvAligned` + `VisAligned`), and dependent function types (`RPi`).

## 1. Exact Mechanized Theorem Statements

All theorems below are proved constructively with zero postulates, holes, or unsafe pragmas.

### A. General `splitData` Theorems ([`src/Agda/Core/Reflection/VisibilityFidelity.agda`](../src/Agda/Core/Reflection/VisibilityFidelity.agda))

```agda
splitData-append :
  ∀ d ps is →
  splitData d (listLen ps) (ps ++ is) ≡ Right (RData d ps is)

splitData-short :
  ∀ d n args →
  listLen args <ℕ n →
  splitData d n args ≡ Left "missing datatype parameter"

splitData-reconstruct :
  ∀ d n args d′ ps is →
  splitData d n args ≡ Right (RData d′ ps is) →
  d′ ≡ d × (listLen ps ≡ n × ps ++ is ≡ args)

append-split-unique :
  ∀ {A : Set} (ps₁ is₁ ps₂ is₂ : List A) →
  ps₁ ++ is₁ ≡ ps₂ ++ is₂ →
  listLen ps₁ ≡ listLen ps₂ →
  ps₁ ≡ ps₂ × is₁ ≡ is₂

splitData-unique :
  ∀ d n args ps₁ is₁ ps₂ is₂ →
  splitData d n args ≡ Right (RData d ps₁ is₁) →
  splitData d n args ≡ Right (RData d ps₂ is₂) →
  ps₁ ≡ ps₂ × is₁ ≡ is₂
```

### B. Decidable Metadata Consistency ([`src/Agda/Core/Reflection/MetadataConsistency.agda`](../src/Agda/Core/Reflection/MetadataConsistency.agda))

```agda
checkEnvAligned-sound :
  ∀ qEnv uEnv →
  checkEnvAligned qEnv uEnv ≡ True →
  EnvAligned qEnv uEnv

checkVisAligned-sound :
  ∀ pc uEnv vEnv →
  checkVisAligned pc uEnv vEnv ≡ True →
  VisAligned pc uEnv vEnv

checkMetadataConsistent-sound :
  ∀ pc qEnv uEnv vEnv →
  checkMetadataConsistent pc qEnv uEnv vEnv ≡ True →
  EnvAligned qEnv uEnv × VisAligned pc uEnv vEnv

checkProgramMetadata-sound :
  ∀ p →
  checkProgramMetadata p ≡ True →
  EnvAligned (forward p) (backward p)
    × VisAligned (programParamCount p) (backward p) (visibilities p)
```

### C. Generalized Round-Trip Fidelity ([`src/Agda/Core/Reflection/VisibilityFidelity.agda`](../src/Agda/Core/Reflection/VisibilityFidelity.agda))

```agda
unquoteWithVis-roundtrip :
  ∀ {qEnv uEnv vEnv ctx vt t} →
  EnvAligned qEnv uEnv →
  VisAligned pc uEnv vEnv →
  SupportedTerm uEnv vEnv ctx vt t →
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis pc uEnv vEnv ctx vt t ≡ Right r
     × Quotation.reflectTerm pc qEnv r ≡ Right t)

unquoteWithVis-roundtrip-checked :
  ∀ {qEnv uEnv vEnv ctx vt t} →
  checkMetadataConsistent pc qEnv uEnv vEnv ≡ True →
  SupportedTerm uEnv vEnv ctx vt t →
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis pc uEnv vEnv ctx vt t ≡ Right r
     × Quotation.reflectTerm pc qEnv r ≡ Right t)

unquoteWithVis-pi-vis :
  ∀ pc uEnv vEnv ctx v domVt codVt q s1 dom s2 cod {rDom rCod} →
  Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom dom ≡ Right rDom →
  Rebuild.unquoteWithVis pc uEnv vEnv (domVt ∷ ctx) codVt cod ≡ Right rCod →
  Rebuild.unquoteWithVis pc uEnv vEnv ctx (vPi v domVt codVt)
    (RPi q (REl s1 dom) (REl s2 cod))
    ≡ Right (R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
                  (R.abs (primStringFromList "_") rCod))
```

## 2. Supported Syntax and Required Invariants

`SupportedTerm` now covers:

- Neutral spines (`RVar`, `RDef`, `RApp`) with mixed implicit/explicit visibility.
- Lambdas (`RLam`) with visibility-directed binders, including `RData` beneath lambdas.
- **Arbitrary parameterized and indexed datatype applications** (`RData d ps is`, `stData`): arbitrary parameter count `pc d`, arbitrary index count, mixed visible/hidden parameters and indices, nested `RData`, and variable/constructor/application subterms.
- **Data constructors** (`RDataCon d c args`, `stDataCon`) with arbitrary parameter placeholder count `pc d` and genuine implicit or explicit fields.
- Records and record constructors (`RRec`, `RRecCon`).
- **Dependent function types** (`RPi q (REl (RSTyp RLZero) dom) (REl (RSTyp RLZero) cod)`):
  - `stPiVis`: explicit or implicit binder (`vPi v domVt codVt`), pushing `domVt` onto `ctx` so higher-order dependent codomains (e.g. `(f : Steps → Steps) → Vec Bit (f end)`) and nested dependent binders round-trip with exact visibility and quantity (`Q0`/`QOmega`).
  - `stPiAtom`: atom-expected `RPi` defaulting to visible binder and `vAtom ∷ ctx`.
- `Set₀` (`RSort (RSTyp RLZero)`) and `Char` literals (`RLit (LChar c)`).

### Required Invariants

- **`EnvAligned qEnv uEnv`**: every index in `ueDefs`, `ueDatas`, `ueCons`, `ueRecs`, `ueRecCons`, and `ueProjs` maps back via `lookupQName` without cross-table collisions.
- **`VisAligned pc uEnv vEnv`** checks outer table lengths, the number of constructors per datatype and the number of parameters against `pc`. It does not validate field visibility against the native declaration or the number of indices against the Core signature. The round-trip theorem also requires `SupportedTerm` for the supplied tables.
- Both invariants are discharged automatically on concrete `Program`s via `checkProgramMetadata p ≡ True` (`refl`) and `checkProgramMetadata-sound`.
- The bare `unquoteWithVis` remains available for field-only reconstruction. Native installation uses `unquoteForInstall`, which derives the parameter count from `veDataPars` and reserves the same slots as quotation for aligned metadata.

## 3. Discovered Counterexamples and Subtle Findings

### A. `RPi` Sort-Loss Counterexample (Mechanized: `rpi-sort-loss-counterexample`)

In `QuoteWith.reflectTerm`, `R.pi` always reconstructs both domain and codomain as `REl (RSTyp RLZero) ...`, and `unquoteWithVis` drops `RawSort` annotations when emitting `R.pi`. Consequently, for `(A : Set) → A`:

```agda
rpiSortLossTerm =
  RPi QOmega (REl (RSTyp (RLSuc RLZero)) (RSort (RSTyp RLZero)))
             (REl (RSTyp RLZero) (RVar 0))
```

`rpi-sort-loss-counterexample` proves that `unquoteWithVis` succeeds with `r`, `Quotation.reflectTerm` succeeds with `t'`, and `t' ≡ rpiSortLossTerm → ⊥` (the domain sort `RSTyp (RLSuc RLZero)` is lost and replaced by `RSTyp RLZero`).

**Smallest sound extension**: Preserving non-`Set₀` sorts across `RPi` round-trip requires universe-aware type quotation/translation (integrating R05's `Agda.Core.Reflection.Universe.*` sort inference rather than hardcoding `RSTyp RLZero` in `QuoteWith.reflectTerm`).

### B. Native Installation of Constructors with Both Datatype Parameters and Leading Hidden Fields

The regression uses `vcons : ∀ {n} → A → Vec A n → Vec A (step n)` with a genuine hidden index. Without a placeholder for the datatype parameter `A`, native Agda took the first positional hidden argument `end` as a type and reported `Steps !=< Set`. Both plain and pattern-matching installation now supply the erased prefix. The audit discovers, checks and installs `useVecWithApp` and verifies the resulting value by `refl`.

## 4. End-to-End Audits ([`src/Agda/Core/Reflection/DependentFidelityAudit.agda`](../src/Agda/Core/Reflection/DependentFidelityAudit.agda))

- **7 discovered, Core-checked (`recheck`), and natively installed (`install`) programs** with automatic `checkProgramMetadata p ≡ True` (`refl`) and observable `refl` checks: `Triple` (3 params), `Vec` (1 param + 1 index), `Fin` (0 params + 1 index), nested `Option (Triple Bit Bit Bit)`, mixed-visibility `MixedData {A} B {C}`, `Box` with genuine implicit field `{x : A}`, and `Vec (Option Bit) (bumpSteps end)`.
- **16 positive mechanized round-trip proofs** via `unquoteWithVis-roundtrip-checked` and `splitData-append`.
- **12 negative regression tests** covering `splitData-short`, malformed `pc`/`veDataPars`/`veDataIxs`/`veCons`/`qeDatas`/def-data collisions, `unquoteWithVis` arity mismatches, and `rpi-sort-loss-counterexample`.

## 5. Remaining Limitations & Next Steps

- **Non-`Set₀` sorts in `RPi`**: **resolved in R08** (`UniverseQuotation.agda` + `UnifiedFidelity.agda`); the historical `rpi-sort-loss-counterexample` is preserved for context-free `Quotation.reflectTerm`, while `quoteTermInScope` and `unified-roundtrip` preserve true universe sorts.
- **`RCase`, `RProj`, `RLet`, `RAnn`**: not yet included in `SupportedTerm` / `UnifiedTerm` for round-trip fidelity (though `unquoteForInstall-agrees-with-Rebuild` in R08 covers all `RawTerm`s).
- **Automatic proof of `checkProgramMetadata (discover ...)`**: **substantially resolved in R08** (`DiscoverySoundness.agda` proves `buildEnv-EnvAligned` and `buildEnv-PrimsUnshadowed` symbolically from independent source-level `DiscoveryNamesValid`, and `UnifiedFidelity.certifyProgram` certifies discovered `Program`s with `StrongVisAligned`). See `docs/reflection-discovery-soundness.md`.
