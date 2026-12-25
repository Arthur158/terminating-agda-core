# General Dependent Elaboration, Substitution Compatibility, and Constructive Signature Certification (C09)

This document summarizes the **C09** mechanized verified-elaboration layer in `src/Agda/Core/Metatheory/`, building on C07's 26-constructor bidirectional specification (`GenSynth`/`GenCheck`) and C08's initial derivation-directed elaboration infrastructure.

All new modules are purely additive, contain **zero postulates, zero holes, zero unsolved metavariables, and zero unsafe pragmas**, and leave the kernel, production checkers, unifier, foundational metatheory, and existing C01–C08 modules untouched.

---

## What the proofs establish

The theorem covers 26 rule forms **conditionally**. For example, `gecApp` requires a head-transparent argument derivation and a stable codomain. A plain `TyLSuc` derivation cannot inhabit `HTElabCond`, so even a universe at a successor level falls outside the direct `gecType` rule. Projection and case still require transport for every head-transparent replacement. Spine elements need `GenCheck` evidence.

The two executable paths differ under binders. `discoverPlan` returns `pKeep` for `hLam` and keeps the body for `hLet`. Direct `elaborateWithHints` follows both body hints. The two inequalities in `BinderHintBoundary` demonstrate the difference. Both paths preserve stripped syntax. `ValidHints` is defined as `GenCheck` of the direct output, so proving success requires separate typing evidence. The no-extra-wrapper result concerns a specific application hint with empty child hints.

The raw target and its scope proof are constructed from scoped plans and input. For verification, `SourceElaboratedSignature` also asks for positivity, declaration structure, ranks, definition evidence and termination **on the computed target**. The C09 examples establish scope and annotation correspondence. C10 discharges the certificate obligations for both examples in `ConstructiveSignatureWitnesses`.

## 1. Progress on C08 limitations (A–F)

| C08 Limitation | Root Cause in C08 | C09 Resolution | Module(s) |
|---|---|---|---|
| **A — 19/26 Rules in `ElabCond`** | `TyData`, `TyRec`, `TyDataCon`, `TyRecCon`, `TyProj`, `TyLet`, `TyCase` only had separate compositional helpers | Unified mutual 26/26-rule theorem (`elaborate-ht`, `elaborate-general-check`, `elaborate-general-synth`, `elaborate-general-args`, `elaborate-general-arms`, `elaborate-general-public`) covering **all 26 `TyTerm` constructors** + `TyTermS` + `TyBranches`/`TyBranch` | `GeneralDerivationElaboration.agda` |
| **B — Universal `∀ {v'} → AnnotatedTerm v v' → ...` on `ecApp`** | Quantified over arbitrary structurally annotated arguments (including ill-typed ones) | Replaced by two-tier `HTElabCond` (`HeadTransparent Γ v v'`) + structural 7-family `StableCodomain Γ v c` (`scNondep`, `scVarLevel`, `scVarTyp`, `scVarProp`, `scVarSSet`, `scData`, `scRec`), proved sound via `stableCodomain-to-substCompat` | `TypedAnnotationCorrespondence.agda`, `AnnotationSubstitutionCompatibility.agda`, `GeneralDerivationElaboration.agda` |
| **C — Universal `∀ {l'} → AnnotatedTerm l l' → ...` on `ecType`/`ecProp`/`ecSSet`** | Quantified over arbitrary structurally annotated level terms | Eliminated via unconditional `LC.Below`/`LC.Path`/`LC.SortPath` transport under `HeadTransparent` (`fragment-sortType-suc-typ`, `fragment-sortType-suc-sset`) | `AnnotationSubstitutionCompatibility.agda`, `GeneralDerivationElaboration.agda` |
| **D — Target-certificate assumption in `ElaboratedRawSignature`** | Required caller to pre-supply both `ersTarget` and `GenDependentSignature ersTarget` | Replaced by `RawAnnotationPlan` + general `applyRawSigPlan-scoped` + `SourceElaboratedSignature`, which **computes** `rs' = applyRawSigPlan sesPlans rs` and, given the component evidence above, **constructs** `AnnotatedRawSignature rs rs'`, `RawSignatureScoped rs'`, `GenDependentSignature rs'`, and `EventuallyDep (verify rs')` | `RawElaborationCorrespondence.agda`, `ConstructiveSignatureElaboration.agda` |
| **E — Manual `AnnotationPlan` construction** | `AnnotationPlan` was hand-written and checked via `ValidAnnotationPlan` | Implemented at two levels: **Level P1** (`construct-plan-check`, constructively generating `AnnotationPlan` from declarative typing derivations with `PlanCond`) and **Level P3** (`discoverPlan` / `elaborateWithHints`, genuinely executable non-`@0` runtime elaborator using `requiresHeadAnnotation` with a local application-head test) | `AnnotationPlanConstruction.agda`, `HintDirectedElaboration.agda` |
| **F — `TLet` context mismatch** | Elaborating `u` to `u'` in `TLet x u v` shifted body context from `CtxLet Γ x u a` to `CtxLet Γ x u' a` | Mechanized `CtxTransport` + `CtxInsensitiveCheck` + `elaborate-let-from-source-ctx`, transporting level/sort comparisons and checks directly from the original source context `CtxLet Γ x u a` | `AnnotationContextTransport.agda` |

---

## 2. Two-Tier Architecture: Where Head Transparency Applies

A core finding of C09 is the exact reduction boundary of `TAnn`:

- **16 Head-Transparent Rules (`HTElabCond`)**: `TyTVar`, `TyDef`, `TyLevel`, `TyLZero`, `TyPrimTy`, `TyLit`, `TyInf`, `TyPropInf`, `TySSetInf`, `TyPi`, `TyData`, `TyRec`, `TyDataCon`, `TyRecCon`, `TyAnn`, `TyConv`.
  Every elaborated term produced by `elaborate-ht` satisfies `HeadTransparent Γ u u'` (`∀ w → ReducesTo Γ u w → ReducesTo Γ u' w`), proved via `ht-refl`, `tann-reduces-to`, and `ht-wrap`.
- **10 Remaining Rules (`GeneralElabCond`)**: `TyLSuc`, `TyLMax`, `TyType`, `TyProp`, `TySSet`, `TyLam`, `TyApp`, `TyProj`, `TyLet`, `TyCase`.
  As proved in `GeneralElaborationBoundaryAudit.boundary-02-lsuc-not-headTransparent`, `TLSuc (TAnn TLZero levelType)` reduces to `TLSuc (TAnn TLZero levelType)` rather than `TLSuc TLZero` (because WHNF does not step under `TLSuc`). This example rules out unrestricted transport through every constructor.

Using `HTElabCond` for the level argument of `gecType`/`gecProp`/`gecSSet`, the argument of `gecApp`, the record target of `gecProj`, and the scrutinee of `gecCase` eliminates all universal `∀ {v'} → AnnotatedTerm` premises soundly without any unproven congruence axiom.

---

## 3. Module Inventory

| Module | Role |
|---|---|
| `TypedAnnotationCorrespondence.agda` | `HeadTransparent Γ u u'`, `StableAnnotation Γ u u' a`, composition & congruence laws |
| `AnnotationSubstitutionCompatibility.agda` | Unconditional `LC.Below`/`LC.Path`/`LC.SortPath` transport under `HeadTransparent`; `fragment-sortType-suc-typ/sset`; 7-family `StableCodomain` & `stableCodomain-to-substCompat` |
| `AnnotationContextTransport.agda` | `lookupLet` preservation, `CtxTransport`, `CtxInsensitiveCheck`, `elaborate-let-from-source-ctx` |
| `GeneralDerivationElaboration.agda` | Unified mutual 26/26-rule derivation-directed elaboration (`HTElabCond` + `GeneralElabCond` + `GeneralSpineCond` + `GeneralBranchesCond`) |
| `AnnotationPlanConstruction.agda` | Level P1 constructive `AnnotationPlan` generator from declarative typing (`construct-plan-ht`, `construct-plan-check`) |
| `HintDirectedElaboration.agda` | Level P3 genuinely executable (non-`@0`) `ElabHints`, `elaborateWithHints`, `discoverPlan`, application-head test, conditional checking |
| `RawElaborationCorrespondence.agda` | Executable `RawAnnotationPlan`, unconditional `AnnotatedRawSignature`, general `applyRawSigPlan-scoped`, Part XVII `TopLamPreserving` & `outer-tann-changes-funArity` |
| `ConstructiveSignatureElaboration.agda` | `SourceDefElab`, `SourceElaboratedSignature`, `constructive-build-genDependent`, `constructive-signature-verify`, `mkDefOnlySourceElabSig` |
| `GeneralVerifiedElaboration.agda` | Consolidated top-level API (`LEVEL G1`–`G4`) |
| `GeneralElaborationAudit.agda` | Positive distinguishing audits covering 26-rule `gecApp`/`gecType`/`gecProp`/`gecSSet`/`gecLet`, `scVarTyp`, Level P1 & P3 plans, constructive `rsBeta` & `rsLetBeta` signature elaboration, and `funArity` preservation |
| `GeneralElaborationBoundaryAudit.agda` | Binder disagreement and adversarial boundary checks (`outer-tann-changes-funArity`, `TLSuc` non-`HeadTransparent`, ill-typed structural annotation, `requiresHeadAnnotation` classification, `Nothing` hints, `rpKeep` rejection) |

---

## 4. `funArity` and Termination Interaction (Part XVII)

In `Agda.Core.Rules.Termination`:

```agda
funArity (TLam _ body) = Suc (funArity body)
funArity _             = Zero
```

C09 mechanizes both sides of this boundary in `RawElaborationCorrespondence.ArityCompatibility`:

1. **Positive (`topLamPreserving-funArity`)**: Any elaboration that preserves top-level `TLam` binders (inserting `TAnn` only inside the function body) preserves `funArity` identically.
2. **Negative (`outer-tann-changes-funArity`)**: Wrapping a top-level `TLam` in `TAnn` strictly changes `funArity` from `Suc _` to `Zero`, which changes call-matrix arity extraction in the termination checker. Because `gecLam` and `pcLamKeep`/`pcLamPlan` elaborate lambdas in checking mode without outer `TAnn`, derivation-directed elaboration naturally preserves `funArity`.

---

## 5. Explicit Answers to the Three Research Questions (C08 vs C09)

1. **How close is the unified elaboration theorem to all 26 `TyTerm` rules without target-side or universal-annotation assumptions?**
   - **C08**: 19/26 rules in `ElabCond`; `ecApp`/`ecType`/`ecProp`/`ecSSet` required universal `∀ {v'} → AnnotatedTerm v v' → ...` premises; 7 rules (`TyData`, `TyRec`, `TyDataCon`, `TyRecCon`, `TyProj`, `TyLet`, `TyCase`) were only separate helpers.
   - **C09**: **26/26 rules** in a single unified mutual theorem (`elaborate-ht` + `elaborate-general-check` + `elaborate-general-args` + `elaborate-general-arms`), with **zero** universal `∀ {v'} → AnnotatedTerm` premises on `gecApp`, `gecType`, `gecProp`, or `gecSSet`.

2. **Can annotation plans be generated constructively and executed at runtime without erased typing derivations?**
   - **C08**: `AnnotationPlan` was hand-written by the caller.
   - **C09**: Yes, at two levels: **Level P1** (`AnnotationPlanConstruction.construct-plan-check`) constructively synthesizes `AnnotationPlan` + `ValidAnnotationPlan` from declarative typing derivations with `PlanCond`; **Level P3** (`HintDirectedElaboration.discoverPlan` / `elaborateWithHints`) runs at runtime (non-`@0`) on `Term α` using `requiresHeadAnnotation`, with unconditional `AnnotatedTerm`/`stripTerm` fidelity and a local no-extra-wrapper result for applications.

3. **Can elaborated whole-program verification certificates (`GenDependentSignature rs'` and `EventuallyDep (verify rs')`) be constructed from source-side evidence rather than pre-supplied?**
   - **C08**: `ElaboratedRawSignature` required pre-supplying both `ersTarget` and `GenDependentSignature ersTarget`.
   - **C09**: `SourceElaboratedSignature` computes `rs' = applyRawSigPlan sesPlans rs` and, given the component evidence above, constructively builds `AnnotatedRawSignature rs rs'`, `RawSignatureScoped rs'` (for arbitrary signatures with arbitrary defs/datas/recs via `applyRawSigPlan-scoped`), `GenDependentSignature rs'`, and `EventuallyDep (verify rs')`.

---

## 6. Remaining Limitations

1. **General dependent codomain substitution beyond `StableCodomain`**: `StableCodomain` covers 7 structural families (non-dependent, `Level`, `Set x`, `Prop x`, `SSet x`, `TData`, `TRec`). Arbitrary computed/neutral dependent codomains (e.g. `F x` where `F` reduces on `x`) still require a general conversion-congruence theorem for `TAnn` under arbitrary substitutions (owned by the foundational conversion/subject-reduction workstream).
2. **`TLet` body elaboration when the body depends on `lookupLet` unfolding of the bound variable**: `CtxInsensitiveCheck` covers let-bodies whose checking does not rely on unfolding the newly bound `x`'s definition; bodies that unfold `x` require general conversion congruence through `lookupLet`.
3. **Datatype/record positivity and termination transport under arbitrary body `RAnn`**: `applyRawSigPlan-scoped` is proved for arbitrary signatures (including datatypes and records), and `mkDefOnlySourceElabSig` discharges empty data/rec tables automatically. General automatic transport of `PosRankEvidence`, `StructurallyBoundedDef`, and `GeneralTermEvidence` from `rs` to `applyRawSigPlan ps rs` for signatures with recursive functions and datatypes remains an open next step (subject to the `TopLamPreserving` `funArity` condition established in Part XVII).
