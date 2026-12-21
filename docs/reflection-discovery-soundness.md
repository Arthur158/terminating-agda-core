# R08 — Verified Discovery Soundness & Universe-Correct Quotation

This document specifies the mechanized results, architecture, certified API,
assumptions, and remaining limitations delivered by R08 on branch
`feat/reflection-discovery-soundness`.

## 1. Architecture & Modules

R08 adds five new modules under `src/Agda/Core/Reflection/` and two minimal,
API-preserving visibility exports in existing reflection modules:

| File | Role |
|---|---|
| `src/Agda/Core/Reflection/UniverseQuotation.agda` | Context-aware, universe-correct quotation (`UQuoteContext`, `quoteTypeInScope`, `quoteTermInScope`), resolution of R06's `rpi-sort-loss-counterexample`, and full R05 type translation compatibility (`quoteTypeInScope-R05-compat`). |
| `src/Agda/Core/Reflection/DiscoverySoundness.agda` | Independent source-level name invariants (`DiscoveryNamesValid`), pure table-builder soundness (`buildEnv-EnvAligned`, `buildEnv-PrimsUnshadowed`), primitive non-shadowing extension laws and decidable checker (`checkPrimsUnshadowed` sound & complete), and strengthened `StrongVisAligned` + `checkStrongVisAligned`. |
| `src/Agda/Core/Reflection/UnifiedFidelity.agda` | Unified R06 + R07 round-trip fidelity (`UnifiedTerm`, `UnifiedType`, `unified-roundtrip`, `certified-roundtrip`), certified discovery API (`ProgramCoherent`, `CertifiedProgram`, `certifyProgram`), `CheckedPipeline` coherence preservation, and pointwise reconstruction boundary agreement (`unquoteForInstall-agrees-with-Rebuild`). |
| `src/Agda/Core/Reflection/DiscoverySoundnessAudit.agda` | 16 positive (P01–P16) and 13 negative (N01–N12 and N23) regression & non-vacuity audits for discovery soundness, primitive non-shadowing, `StrongVisAligned`, `certifyProgram`, and `CheckedPipeline` preservation. |
| `src/Agda/Core/Reflection/UnifiedFidelityAudit.agda` | 18 positive (P17–P34) and 10 negative (N13–N22) regression & non-vacuity audits for `rpi-sort-loss-resolved`, `unified-roundtrip`, `quoteTypeInScope-R05-compat`, reconstruction boundary agreement, and structural-vs-typing separation. |
| `src/Agda/Core/Reflection/Discover.agda` | Exposed `number` and `conSlots` (pure table-numbering helpers) so `DiscoverySoundness` proves theorems directly on `Discover.build`'s actual builders. |
| `src/Agda/Core/Reflection/Visibility.agda` | Lifted `unquoteForInstall`'s local `count` helper to top-level `installParamCount` (identical runtime behavior) so `UnifiedFidelity` proves pointwise agreement with `Rebuild.unquoteWithVis`. |

No foundational typing, conversion, reduction, termination, compilation, or R05
`Reflection/Universe/` modules were modified.

## 2. Resolution of R06's Dependent Function Sort-Loss Counterexample

R06's `VisibilityFidelity.rpi-sort-loss-counterexample` proved that the
context-free `Quotation.reflectTerm` loses non-`Set₀` sorts on `(A : Set) → A`
by annotating both domain and codomain with `RSTyp RLZero`. That historical
counterexample is preserved intact in `VisibilityFidelity.agda`.

`UniverseQuotation.agda` introduces `UQuoteContext` and mutually recursive
`quoteTypeInScope` / `quoteTermInScope` reusing R07's `RawScope`,
`lookupRawScope`, `binderForRawType`, `rawSucSort`, `rawPiSort`, and
`instantiateDataSort`, without defaulting unknown sorts to `Set₀`:

- `rpi-sort-loss-resolved`: proves `(A : Set) → A` (`rpiSortLossTerm`) now
  round-trips through `Rebuild.unquoteWithVis` and `quoteTermInScope` with its
  `RSTyp (RLSuc RLZero)` (`Set₁`) domain sort intact.
- `quoteTermInScope-RPi-sound`: general theorem proving `quoteTermInScope`
  recovers `RPi q (REl k dom) (REl l cod)` whenever the domain and codomain
  quote with true sorts `k` and `l`.

## 3. Metadata Construction Soundness & Primitive Non-Shadowing

`DiscoverySoundness.agda` defines independent source-level invariants on the
six name tables passed to `Discover.build`'s `WithRecordConstructors` /
`WithRecordNames` (`DiscoveryNamesValid`: per-namespace `NoDups` /
`NoDupsNested`, cross-namespace `Disjoint`, and `NoPrimNames` — never assuming
output alignment) and proves:

- `lookupQName-number`, `lookupQName-number-notin`, `lookupQName-conSlots`,
  `lookupQName-conSlots-notin`
- `buildEnv-EnvAligned`: `DiscoveryNamesValid ... → EnvAligned (buildQuoteEnv ...) (buildUnquoteEnv ...)`
- `buildEnv-PrimsUnshadowed`: `DiscoveryNamesValid ... → PrimsUnshadowed (buildQuoteEnv ...)`
- `checkDiscoveryNamesValid-sound`: executable decidable checker producing
  `DiscoveryNamesValid`
- `primsUnshadowed-extDef`, `primsUnshadowed-extData`, `primsUnshadowed-extRec`,
  `primsUnshadowed-extProj`, `primsUnshadowed-extCon`, `primsUnshadowed-extRecCon`
- `checkPrimsUnshadowed-sound` AND `checkPrimsUnshadowed-complete`
- `buildVis-map-VisAligned`: non-circular length-preservation theorem for
  `Discover.build`'s `MkVisEnv` map construction.

## 4. Strengthened Visibility Metadata (`StrongVisAligned`)

`StrongVisAligned sig uEnv vEnv` extends R06's `VisAligned` with signature-level
arity agreement:

- `sigDefsLen`, `sigDatasLen`, `sigRecsLen` compare the numbers of definitions, datatypes and records with the corresponding name tables. N23 checks that certification rejects an extra Core definition even when the name and visibility tables agree with each other.
- `dataParAligned` (`veDataPars` lengths match `rawDataPars`)
- `dataIxAligned` (`veDataIxs` lengths match `rawDataIxs`)
- `conFieldAligned` (`veCons` field lengths match `rawConFields`)
- `recParAligned` (`veRecPars` lengths match `rawRecPars`)
- `recFieldAligned` (`veRecCons` field lengths match `rawRecFields`)

`checkStrongVisAligned` is executable and proved sound via
`checkStrongVisAligned-sound`, while preserving R06's `checkMetadataConsistent`
and `checkProgramMetadata` APIs.

## 5. Unified R06 + R07 Round-Trip Fidelity

`UnifiedFidelity.agda` unifies dependent datatypes/records/constructors/spines,
universe expressions, and sort-preserving `RPi` under `UnifiedTerm` /
`UnifiedType`, covering all 15 supported constructors:
`RVar`, `RDef`, `RApp`, `RLam`, `RPi`, `RData`, `RDataCon`, `RRec`, `RRecCon`,
`RLevel`, `RLZero`, `RLSuc`, `RLMax`, `RSort`, and `RLit (LChar c)`.

- `unified-roundtrip` & `unifiedType-roundtrip`: exact syntactic round-trip
  between `Rebuild.unquoteWithVis` and `quoteTermInScope` / `quoteTypeInScope`
  under `EnvAligned`, `VisAligned`, and `PrimsUnshadowed`.
- `certified-roundtrip`: end-to-end corollary taking a `CertifiedProgram` and
  using `unquoteForInstall` directly.

## 6. Full R05 Translation Compatibility

`UniverseQuotation.agda` connects `quoteTypeInScope` directly to R05's
`Universe.Reconstruction` and `Universe.Translation`:

- `quoteRawLevel-reconstructLevel`: exact syntactic agreement with `levelToRaw`.
- `quoteRawSort-reconstructSort`: exact syntactic agreement with `sortToRaw`.
- `rawFunSort-sem` and `rawPiSort-sem`: semantic equivalence (`SortSemEq`,
  accounting for `rawMaxLevel` zero/successor normalization and proving
  strengthenability equivalence by semantic lower bounds).
- `quoteTypeInScope-R05-compat`: full agreement on the entire
  signature-independent `TypeOk` fragment (`tokLevel`, `tokSort`, `tokTVar`,
  `tokPi`), proving `quoteTypeInScope` succeeds with a `RawType` that is
  `TypeSemEq` to `typeOkToRaw d` and yields the exact same `binderForRawType`.

## 7. Certified Discovery API & Pipeline Preservation

- `ProgramCoherent p`: bundles `EnvAligned`, `StrongVisAligned (whole p)`, and
  `PrimsUnshadowed (forward p)`.
- `CertifiedProgram` & `certifyProgram : Program → Either String CertifiedProgram`:
  executable structural certification with descriptive error messages,
  explicitly separated from Core typing certification (`verify` / `Accepted` /
  `CheckedPipeline`), as demonstrated by positive audit `p34-structural-vs-typing-separation`.
- `transform-preserves-defCount`, `transform-preserves-StrongVisAligned`,
  `runPipeline-preserves-StrongVisAligned`,
  `checkedPipeline-preserves-StrongVisAligned`, and
  `checkedPipeline-preserves-coherence`: body-only checked transformations
  preserve all structural discovery invariants.

## 8. Verified Reconstruction Boundary

- `installParamCount-agrees`: under `StrongVisAligned sig uEnv vEnv`,
  `installParamCount vEnv d ≡ sigParamCount (rawDatas sig) d` for every `d : Nat`
  (both in-range and out-of-range).
- `unquoteWithVis-pc-agree`: pointwise extensionality of `Rebuild.unquoteWithVis`
  in its parameter-count oracle.
- `unquoteForInstall-agrees-with-Rebuild` & `certified-unquoteForInstall-agrees`:
  proves `unquoteForInstall` agrees identically with
  `Rebuild.unquoteWithVis (programParamCount p)` on **every** `RawTerm` —
  covering ordinary, parameterized, hidden-field, nested, indexed, and
  level-parameterized constructors.

## 9. Assurance-Level Table

| Claim | Assurance Level | Exact Premise / Boundary |
|---|---|---|
| `rpi-sort-loss-resolved` | Mechanized theorem (concrete) | Resolves R06's `rpiSortLossTerm` under `quoteTermInScope`. |
| `quoteTermInScope-RPi-sound` | General mechanized theorem | Domain & codomain quote with true sorts `k`, `l`. |
| `buildEnv-EnvAligned` / `buildEnv-PrimsUnshadowed` | General mechanized theorem | Independent source-level `DiscoveryNamesValid` (no circularity). |
| `checkPrimsUnshadowed` | General mechanized theorem | Sound AND complete for `PrimsUnshadowed`. |
| `checkStrongVisAligned` | General mechanized theorem | Sound for `StrongVisAligned`. |
| `unified-roundtrip` / `certified-roundtrip` | General mechanized theorem | `UnifiedTerm` (15 constructors) + `ProgramCoherent` (via `certifyProgram`). |
| `quoteTypeInScope-R05-compat` | General mechanized theorem | Signature-independent `TypeOk` fragment (`SortSemEq` up to `rawMaxLevel`). |
| `unquoteForInstall-agrees-with-Rebuild` | General mechanized theorem | Unconditional on all `RawTerm`s under `StrongVisAligned`. |
| `checkedPipeline-preserves-coherence` | General mechanized theorem | Any `CheckedPipeline` preserves `EnvAligned`, `StrongVisAligned`, `PrimsUnshadowed`. |
| Native `R.TC` discovery (`walk`) & elaborator (`unquoteDecl`) | Outside mechanized model | Trusted host boundary: Agda's `R.TC` monad & native elaborator are not formalized in Core. |

## 10. Remaining Limitations

- **Scope of certification**. The checks establish lookup and arity properties. They cannot recover the original binder visibility from Core syntax. A successful certificate alone does not establish well-typedness or membership in `UnifiedTerm`.
- **Quotation entry points**. Use `quoteTermInScope` with the appropriate binder context for universe-aware products. The original `reflectIn` and context-free quotation path retain R06’s limitation.

- **`RCase`, `RProj`, `RLet`, `RAnn`**: not yet included in `UnifiedTerm` for
  `unified-roundtrip` (though `unquoteForInstall-agrees-with-Rebuild` covers all
  `RawTerm`s under `StrongVisAligned`, including cases where both procedures return an error).
- **Parameterized / universe-polymorphic records**: `Discover` currently
  restricts records to unparameterized records in `Set`; extending `RRec` sorts
  in `quoteTypeInScope` is straightforward once `Discover` lifts that limit.
- **Native `R.TC` monad**: Agda's builtin `R.getDefinition` / `R.unquoteDecl`
  primitives remain outside the mechanized model. Call `certifyProgram` explicitly after `quoteProgram`. Ordinary discovery and installation do not invoke it automatically. Proving that every successful discovery satisfies the source invariants and passes certification remains open.
- **Body-specific re-certification after transformation**: `CheckedPipeline`
  preserves `ProgramCoherent` (metadata/interface), whereas verifying that a
  newly synthesized replacement body belongs to `UnifiedTerm` remains a
  body-level check.
