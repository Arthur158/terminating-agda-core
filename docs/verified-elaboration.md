# C08 — Derivation-Directed Elaboration and General Declarative-to-Bidirectional Typing Completeness

## 1. Executive Summary

Task C08 closes the central gap left by C07: instead of merely classifying `TyTerm` constructors or requiring manually supplied `GenCheck` / `GenSynth` / `BidirComplete` certificates, C08 constructs a **verified, compositional, derivation-directed elaboration pipeline** that transforms declarative typing derivations into suitably `TAnn`-annotated terms accepted by Agda Core's production bidirectional checker (`Checkers/TypeCheck.agda`) and public whole-program verifier (`Reflection/Checked.verify`).

A headline mathematical contribution is **stepwise conversion-chain elaboration** (`ConversionElaboration.agda`): given an arbitrary finite conversion chain `A₀ ≅ A₁ ≅ ... ≅ Aₙ`, inserting explicit intermediate annotations `(((u' : A₀) : A₁) ... : Aₙ₋₁)` eliminates the need for global conversion transitivity or a single monolithic `Fragment Γ A₀ Aₙ` witness, with an exact proved insertion count (`countInserted ≡ countInserted(base) + k`).

All **14 new Agda modules** under `src/Agda/Core/Metatheory/` pass `scripts/agda-limited -i src` with **zero postulates, zero holes, zero unsafe pragmas, and zero modifications to existing files**.

---

## 2. Central Question (Direct Comparison with C07)

> *Given an arbitrary declarative typing derivation `Γ ⊢ t : A`, how much additional evidence is now required to construct an annotated term `t'` which is accepted by the executable checker at type `A`?*

**Compared with C07:**
- **Eliminated — `BidirComplete d` (for 19 rules in `DerivationElaboration`, and all 26 via C08's compositional elaborators)**: no longer required for `TyLam`, `TyApp`, `TyConv`, `TyLet`, `TyDataCon`, `TyRecCon`, `TyProj`, `TyCase`.
- **Eliminated — Manual `GenCheck`/`GenSynth` target construction**: `elaborate-check` and `elaborate-synth` construct `GenCheck Γ t' A` and `GenSynth Γ t' A` as *outputs*.
- **Eliminated — Global conversion-chain normalization / transitivity**: `SupportedStepChain` + `elaborate-conversion-chain` require only *local* step-by-step `Fragment Γ Aᵢ Aᵢ₊₁` and intermediate `GenForm`/`GenLevel` (inserting `TAnn` at each step).
- **Eliminated — Nondependent substitution conversion**: `substTop-weaken-eq` cancels `substTop r v' (weakenType (subBindDrop subRefl) C) ≡ C` syntactically (zero conversion needed for nondependent applications and nondependent `TLet` targets).
- **Eliminated — `CtxLet` variable-lookup transport**: `lookupVar-ctxLet-irrelevant` proves `lookupVar (CtxLet Γ x u' a) v ≡ lookupVar (CtxLet Γ x u a) v` definitionally (`refl`).
- **Eliminated — `propElimOk` re-verification under branch elaboration**: `propElimOk-annotated` proves `allBranchesAbsurd` and `propElimOk` are invariant under `AnnotatedBranches`.

**Still required:**
1. **Local conversion-step evidence** (`Fragment Γ Aᵢ Aᵢ₊₁`) at each conversion boundary (isolated from global normalization).
2. **Local formation & sort-level evidence** (`GenForm Γ A`, `GenLevel Γ (typeSort A)`) at inserted `TAnn` sites and public checker entry points (automatically discharged for standard finite-zero, successor, maximum, and infinite sorts).
3. **Dependent substitution compatibility** (`SubstCompatBridge Γ B v v'`) when an elaborated argument `v'` differs syntactically from `v` inside a genuinely *dependent* codomain `B` (mechanically inhabited for nondependent codomains, untouched arguments, and `TAnn`-wrapped level variables via `TAnn` transparency).
4. **Indexed branch unification plans** (`V.Plan` / `V.Refine` / `I.Match`) for `TCase` on indexed datatypes.
5. **Whole-signature structural side conditions** (`GenDependentSignature rs'`) for public `verify rs'`.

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
| `GenCheck Γ u' A` | Supplied externally as input | **Constructed as conclusion** by `elaborate-check` & Levels B–C | Still input only for Level A identity |
| `GenSynth Γ u' A` | Supplied externally as input | **Constructed as conclusion** by `elaborate-synth` & `elabCheck-to-synth` | — |
| `Sites` / `Subsites` | Required for declarative-to-bidirectional bridge | **Eliminated** in `DerivationElaboration` | Local `Fragment` step per `TyConv` instead |
| Global `ConvChain → Fragment` | Required (`cfChain`) for multi-step casts | **Eliminated** by stepwise `TAnn` insertion (`elaborate-conversion-chain`) | Only per-step `Fragment Γ Aᵢ Aᵢ₊₁` needed |
| `Certified d` / `Valid Γ` | Already bypassed by `GenSynth`/`GenCheck` | **Completely absent** from all C08 elaboration theorems | Legacy `TypedCheckerCompleteness` only |
| `GenForm` / `GenLevel` | Required at public entry points | Required at inserted `TAnn` & public entry points | Automatic for `STyp/SProp/SSSet TLZero`, `TLSuc`, `TLMax`, `SInf/*Inf` |
| `SubstCompatBridge` | Unformalized | **Eliminated** for nondependent codomains (`substTop-weaken-eq`) & preserved args; **inhabited** for `TAnn` level codomain | General dependent conversion congruence under substitution belongs to parallel foundational track |
| `CoveredDef` | Replaced by `GenDef` in C07 | Bridged from `ElaboratedRawSignature` → `GenDependentSignature` → `verify` | Structural positivity/termination still required for `verify` |

---

## 5. Complete 26-Constructor Elaboration Matrix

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
- **Genuinely executable (runtime, non-erased)**:
  - `AnnotationDiscovery.requiresHeadAnnotation : Term α → Bool`
  - `AnnotationDiscovery.AnnotationPlan` + `applyPlan : AnnotationPlan → Term α → Term α` + `planInsertCount`
  - `AnnotationErasure.stripTerm` + `removeInsertedTerm`
  - `SignatureElaboration.stripRawTerm`
  - Concrete public `verify rsBeta fuel20` (rejected) vs `verify rsBetaAnn fuel20` (accepted) in `ElaborationAudit.agda`.
