# C08 — Derivation-Directed Elaboration and General Declarative-to-Bidirectional Typing Completeness

## 1. Executive Summary

C08 constructs annotated terms for a fragment of declarative typing. `levelB-verified-elaboration` takes a typing derivation, a matching `ElabCond`, and formation and level evidence. It produces an annotated term, a source correspondence proof, bidirectional and declarative typing, and eventual public checking. The recursive relation has constructors for 19 of the 26 typing rules. The other seven have separate composition lemmas that consume evidence for their parts. A general source-to-signature elaborator remains open.

For each step of a `SupportedStepChain`, the caller supplies `GenForm` and `GenLevel` for the source type and `Fragment` for the adjacent comparison. The proof inserts exactly one annotation per step. This avoids having to compare the two endpoints directly when checking the annotated term. It establishes no general transitivity theorem for conversion of the original term.

The development contains 16 Agda modules. The raw beta example proves that, at every fuel budget of at least 20, the original signature fails with the lambda inference error and the annotated signature succeeds. The example uses explicit raw bodies and a proof that they differ only by annotation. It is separate from the conditional signature theorem.

---

## 2. Central Question (Direct Comparison with C07)

> *Given an arbitrary declarative typing derivation `Γ ⊢ t : A`, how much additional evidence is now required to construct an annotated term `t'` which is accepted by the executable checker at type `A`?*

**Compared with C07:**
- The 19-rule derivation theorem avoids `BidirComplete`. In particular it handles lambdas and applications. C07 also supported data and record types, whose derivations need separate composition lemmas in C08.
- `elaborate-check` and `elaborate-synth` construct target judgments under `ElabCond`. These conditions can require bidirectional evidence for types and local comparisons. In particular `ecPi` takes formation evidence for both component types.
- **Eliminated — Global conversion-chain normalization / transitivity**: `SupportedStepChain` + `elaborate-conversion-chain` require only *local* step-by-step `Fragment Γ Aᵢ Aᵢ₊₁` and intermediate `GenForm`/`GenLevel` (inserting `TAnn` at each step).
- For a nondependent codomain represented by weakening, `substTop-weaken-eq` cancels substitution. Where a `Fragment` comparison of the resulting type with itself is needed, it must still be justified.
- **Eliminated — `CtxLet` variable-lookup transport**: `lookupVar-ctxLet-irrelevant` proves `lookupVar (CtxLet Γ x u' a) v ≡ lookupVar (CtxLet Γ x u a) v` definitionally (`refl`).
- **Eliminated — `propElimOk` re-verification under branch elaboration**: `propElimOk-annotated` proves `allBranchesAbsurd` and `propElimOk` are invariant under `AnnotatedBranches`.

**Still required:**
1. **Local conversion-step evidence** (`Fragment Γ Aᵢ Aᵢ₊₁`) at each conversion boundary (isolated from global normalization).
2. **Formation**. The public theorems require `GenForm` and `GenLevel`. Successor and maximum level rules compose checks for their operands.
3. **Dependent substitution**. The compositional application lemma needs `SubstCompatBridge` for the specific elaborated argument. The recursive `ecApp` premise is stronger. It quantifies over every argument related by `AnnotatedTerm`, even when no typing evidence for that argument is supplied. The universe rules have a similar requirement for annotated levels.
4. **Indexed branch unification plans** (`V.Plan` / `V.Refine` / `I.Match`) for `TCase` on indexed datatypes.
5. **Whole signatures**. `ElaboratedRawSignature rs` contains the target signature, its annotation relation to the source, and the complete `GenDependentSignature` certificate for the target. The theorem uses that certificate to derive eventual verification. Constructing it from source evidence remains open.

---

## 3. Theorem Dependency Diagram

```text
StructuralAnnotations (Part I: full 20-constructor AnnotatedTerm/Type/Sort/TermS/Branch/Branches/Context + weakening + subst)
        │
        ▼
AnnotationErasure (Part II: stripTerm, idempotence, source fidelity, removeInsertedTerm, weakening)
        │
        ▼
AnnotationPreservation (Part III: head-eliminator TAnn reduction transparency + TypedAnnotated)
        │
        ▼
ConversionElaboration (Part XI: ElaboratedCheck/Synth, elabCheck-to-synth, SupportedStepChain)
        │
        ├──▶ DerivationElaboration (Parts IV–V: 19-rule ElabCond → elaborate-check/synth)
        │       └──▶ ApplicationElaboration (Part VI: lambda, nested lambda, app, beta-redex, app2)
        │               └──▶ DependentApplicationElaboration (Part VII: substTop-weaken-eq, SubstCompatBridge)
        │                       └──▶ LetElaboration (Part VIII: lookupVar-ctxLet-irrelevant, nested let)
        ├──▶ ConstructorElaboration (Part IX: ElaboratedArgs, TData, TRec, TDataCon, TRecCon, TProj)
        ├──▶ CaseElaboration (Part X: propElimOk-annotated, ElaboratedArms, TCase)
        ├──▶ AnnotationDiscovery (Part XII: executable AnnotationPlan, applyPlan, requiresHeadAnnotation)
        ├──▶ ElaborationStability (Part XIII: identity, idempotence, exact countInserted bound)
        └──▶ SignatureElaboration (Part XIV: AnnotatedRawSignature → GenDependentSignature → verify)
                        │
                        ▼
             VerifiedElaboration (Parts XV–XVI: Levels A, B, C, D master hierarchy)
                        │
                        ├──▶ ElaborationAudit (Part XVII: positive & whole-signature audits)
                        └──▶ ElaborationBoundaryAudit (Part XVIII: 15 adversarial boundary checks)
```

---

## 4. Assumption Elimination Table (Before vs After C08)

| Premise | Before C08 (C07) | After C08 | Remaining Reason |
|---|---|---|---|
| `BidirComplete d` | Required by `bidir-to-genCheck`, `decl-bidir-bridge` | **Eliminated** in `DerivationElaboration` (`levelB-verified-elaboration`) and all C08 elaborators | Kept only for Level A zero-annotation backward compatibility |
| `GenCheck Γ u′ A` | Bidirectional evidence | Constructed by the 19-rule path | Separate composition lemmas can take checked children. Plan validity requires a check of the result. |
| `GenSynth Γ u' A` | Supplied externally as input | **Constructed as conclusion** by `elaborate-synth` & `elabCheck-to-synth` | — |
| `Sites` / `Subsites` | Required by the older declarative bridge | Absent from `ElabCond` | Local comparisons are required at casts, self-comparisons and changed dependent indices. |
| Global chain normalization | C07 also offers a local endpoint bridge | Supported chains use intermediate annotations | Formation and adjacent conversion witnesses remain required. |
| `Certified d` / `Valid Γ` | Already bypassed by `GenSynth`/`GenCheck` | **Completely absent** from all C08 elaboration theorems | Legacy `TypedCheckerCompleteness` only |
| `GenForm` / `GenLevel` | Public entry points | Also used at intermediate annotation sites | General formation and operand checks remain inputs. |
| `SubstCompatBridge` | Unformalized | **Eliminated** for nondependent codomains (`substTop-weaken-eq`) & preserved args; **inhabited** for `TAnn` level codomain | General dependent conversion congruence under substitution belongs to parallel foundational track |
| `CoveredDef` | Derived from `GenDef` in C07 | Target `GenDependentSignature` supplied | Target definition coverage, positivity and termination still require evidence. |

---

## 5. Typing rules and separate composition lemmas

| # | `TyTerm` Constructor | Elaboration Module & Theorem | Category |
|---|---|---|---|
| 1–9 | `TyTVar`, `TyDef`, `TyLevel`, `TyLZero`, `TyPrimTy`, `TyLit`, `TyInf`, `TyPropInf`, `TySSetInf` | `DerivationElaboration.elaborate-check` | General derivation-directed (identity, 0 inserted `TAnn`) |
| 10–14 | `TyLSuc`, `TyLMax`, `TyType`, `TyProp`, `TySSet` | `DerivationElaboration.elaborate-check` | General derivation-directed (compositional on level child) |
| 15–16 | `TyPi`, `TyAnn` | `DerivationElaboration.elaborate-check` | General derivation-directed |
| 17 | `TyConv` | `DerivationElaboration` + `ConversionElaboration.elaborate-conversion-chain` | General stepwise `TAnn` insertion (0 global transitivity) |
| 18 | `TyLam` | `DerivationElaboration` + `ApplicationElaboration.elaborate-lambda-check/synth` | General derivation-directed + synthesis promotion |
| 19 | `TyApp` | `DerivationElaboration` + `ApplicationElaboration` + `DependentApplicationElaboration` | General derivation-directed (auto-annotates check-only head + dependent `SubstCompatBridge`) |
| 20 | `TyLet` | `LetElaboration.elaborate-let-synth/check-from-check/nondep` | General compositional (auto-annotates check-only bound term + `lookupVar-ctxLet-irrelevant`) |
| 21–22 | `TyData`, `TyRec` | `ConstructorElaboration.elaborate-data/rec-synth` | General compositional with `ElaboratedArgs` |
| 23–24 | `TyDataCon`, `TyRecCon` | `ConstructorElaboration.elaborate-dataCon/recCon-check/synth` | General compositional + synthesis promotion via `TAnn` |
| 25 | `TyProj` | `ConstructorElaboration.elaborate-proj-from-synth/check` | General compositional (auto-annotates `TRecCon` target) |
| 26 | `TyCase` | `CaseElaboration.elaborate-case-from-synth/check` | General compositional (`propElimOk-annotated` + all 7 `GenArms` modes) |

---

## 6. Proof-Directed vs Executable Distinction

- **Proof-directed (`@0`)**: `DerivationElaboration.elaborate-check`, `ApplicationElaboration`, `LetElaboration`, `ConstructorElaboration`, `CaseElaboration`, `ConversionElaboration`, `VerifiedElaboration` operate on erased typing derivations and produce erased completeness/soundness witnesses.
- **Non-erased operations**. The caller supplies the plan. `ValidAnnotationPlan Γ p u a` is defined as `GenCheck Γ (applyPlan p u) a`. This interface alone does not discover a valid plan from raw syntax.
  - `AnnotationDiscovery.requiresHeadAnnotation : Term α → Bool`
  - `AnnotationDiscovery.AnnotationPlan` + `applyPlan : AnnotationPlan → Term α → Term α` + `planInsertCount`
  - `AnnotationErasure.stripTerm` + `removeInsertedTerm`
  - `SignatureElaboration.stripRawTerm`
- **Proof-level regression**. `audit-06-beta-outcomes` checks the exact rejection and acceptance for all fuel budgets at least 20. This is a sufficient bound.
