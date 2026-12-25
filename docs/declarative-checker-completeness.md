# C07 — General Declarative-to-Algorithmic Type Checker Completeness

## 1. Executive Summary

Task C07 bridges Agda Core's independently specified declarative/bidirectional type theory to its executable verified type checker (`Checkers/TypeCheck.agda`) and whole-program verifier (`Reflection/Checked.verify`). It generalizes `CheckerCompleteness.BidirComplete` (which previously returned `⊥` on 7 of 26 `TyTerm` constructors) to **all 26 `TyTerm` constructors**, eliminates operational checker-success assumptions and `Valid`/`Certified` requirements from the bidirectional checking/inference layer, establishes **annotation completeness** via `TAnn` operational transparency, isolates remaining foundational metatheory dependencies in an explicit parametric interface with nontrivial mechanized inhabitants, and mechanizes **18 adversarial boundary/refutation theorems** proving why unrestricted declarative-to-algorithmic completeness is false without bidirectional discipline or annotation insertion.

All 13 new Agda modules under `src/Agda/Core/Metatheory/` pass `scripts/agda-limited -i src` with **zero postulates, zero holes, zero unsafe pragmas, and zero modifications to existing files**.

---

## 2. Central Question

> *If someone gives us an arbitrary declarative typing derivation `Γ ⊢ u ∶ a`, what additional evidence do we still require before we can prove that our executable checker accepts it?*

1. **Bidirectional discipline or `TAnn` annotation insertion** (`CheckerSpecificationBoundary`, `AnnotationCompleteness`):
   - Check-only introduction forms (`TLam`, `TDataCon`, `TRecCon`) cannot be inferred (`inferTypeF` rejects them at every fuel budget), and unannotated eliminations over them (`TApp (TLam ...) v`, `TLet x (TLam ...) v`, `TProj (TRecCon ...) f`) are rejected by *both* `inferType` and `checkType` at every fuel budget.
   - Wrapping a checkable introduction in `TAnn u a` is operationally transparent (`step ... (TAnn u a) ≡ Just ... u`) and promotes checking to synthesis (`ann-promotes-check-to-synth`, `annotate-app-head`, `annotate-let-bound-infer/check`, `annotate-proj-head`).
2. **Conversion normalization / `Fragment` membership** (`AlgorithmicConversionBridge`, `CheckerCompletenessInterface`):
   - Declarative conversions (`Γ ⊢ a ≅ᵀ b` or `ConvChain Γ a b`) must be discharged into `ConversionFragment.Fragment` (WHNF reduction + structural comparison + `SortPath` + neutral/data/record comparison). In general, this requires weak head normalization and confluence (isolated in `NormalizingFragment` / `ChainNormalizing`).
3. **Type & sort-level formation** (`GeneralCheckingCompleteness`, `AutomaticComparisonCoverage`):
   - Public `checkType` and `inferType` call `checkFormationF`, requiring `GenForm Γ a` and `GenLevel Γ (typeSort a)` (automatically discharged for standard finite-zero, successor, maximum, and infinite sorts).
4. **Indexed unification / branch refinement plans** (for `TCase` on indexed families):
   - Provided structurally via `V.Plan` / `V.Refine` / `I.Match` inside `GenArms`.
5. **Typing validity / recursive certification** (only when interfacing with legacy `TypedCheckerCompleteness.Valid`/`Certified` pipelines, isolated in `ValidityFoundation`; **not** required by `GenSynth`/`GenCheck`!).
6. **Whole-signature structural side conditions** (for `verify rs`):
   - Scopedness (`RawSignatureScoped`), positivity (`PosRankEvidence`, `StructurallyBoundedDef`, `StructuralIndexedDatatype/Con`, `StructuralRecord`), and termination (`GeneralTermEvidence`), now bridged directly from independent `GenDef` definitions via `GenDependentSignature`.

---

## 3. Module Architecture & Dependency Diagram

```text
CheckerSpecificationBoundary (Part II)
GeneralBidirectionalCoverage (Part III)
        │
        ▼
DeclarativeBidirectionalBridge (Part IV: GenSynth/GenCheck/GenArgs/GenArms, ConvChain)
        │
        ▼
GeneralCheckingCompleteness (Part VI: 26-rule mutual completeness + soundness)
   ├──▶ GeneralInferenceCompleteness (Part VII: principality, uniqueness, cross-fuel)
   ├──▶ AnnotationCompleteness (Part V: Annotates, TAnn transparency, head recovery)
   ├──▶ AutomaticComparisonCoverage (Part VIII: GenLevel, auto LevelReady, SynSites)
   │       ├──▶ AlgorithmicConversionBridge (Part IX: NormalizingFragment + inhabitants)
   │       ├──▶ CheckerValidityBridge (Part X: GenCtx, ValidityFoundation)
   │       └──▶ DeclarativeSignatureBridge (Part XI: GenDef → CoveredDef → verify)
   │                    │
   ▼                    ▼
CheckerCompletenessInterface (Part XII: CheckerFoundations + FragmentFoundations)
        │
        ▼
VerifiedCheckerSpecification (Part XIII: unified soundness + completeness + stability)
        │
        ├──▶ GeneralCheckerCoverageAudit (Parts XIV–XV: all 26 TyTerm constructors)
        └──▶ CheckerCompletenessBoundaryAudit (Part XVI: 18 boundary & refutation checks)
```

---

## 4. Before-and-After Assumption Comparison

| Component / Assumption | Before C07 | After C07 |
|---|---|---|
| `BidirComplete` coverage | 19/26 `TyTerm` constructors (`⊥` on 7: `TyLam`, `TyDataCon`, `TyRecCon`, `TyApp`, `TyCase`, `TyProj`, `TyLet`) | **26/26** via `GenCheckCover` (and 22/26 synthesizable via `GenSynthCover`), with mechanized strictness proofs for all 7 |
| `DependentFragment.Synth` | 13 direct rules + `certified` escape hatch requiring `Valid Γ`, `Certified d`, `BidirComplete d` | **`GenSynth` / `GenCheck`**: all **26/26** rules directly, **zero** `certified` escape hatch, **zero** `Valid`/`Certified` |
| `BidirComplete` embedding | Required `Valid Γ` + `Certified d` via `DependentCompleteness.seed` | `bidir-to-genSynth` embeds any `BidirComplete d` + `Subsites Fragment d` directly into `GenSynth` with **no `Valid` or `Certified`** |
| `LevelReady` / sort levels | Manual 4-tuple `(l , cert , bidir , sites)` per sort | Automatic `GenLevel` + `auto-levelReady-*` for `STyp/SProp/SSSet TLZero`, `SInf/SPropInf/SSSetInf`, `TLSuc`, `TLMax` |
| Syntactic `Sites`/`Subsites` | Hand-assembled `Fragment.same refl` tuples | Automatic `auto-sites-syntactic` / `auto-subsites-syntactic` |
| `CoveredDef` in `DependentStructuralSignature` | Operational `DC.Checks` / `EventuallyOkGen` | Independent `GenDef` / `GenDependentSignature` (`genDependent-verify-complete : GenDependentSignature rs → EventuallyDep (verify rs)`) |
| Annotation completeness | Unformalized | `Annotates`, `eraseTopAnn-idempotent`, `tann-step-transparent`, `tann-reduces-to`, `ann-promotes-check-to-synth`, `annotate-app-head`, `annotate-let-bound-infer/check`, `annotate-proj-head` |
| Boundary / negative results | Informal | **18 mechanized theorems** including universal-fuel rejections and refutations of unrestricted inference & checking completeness |

---

## 5. Complete Theorem Inventory & Classification

| Module | Key Theorems | Classification |
|---|---|---|
| `CheckerSpecificationBoundary` | `inferTypeF-lam/datacon/reccon-fails`, `checkTypeF-app-lam-fails`, `checkTypeF-let-lam-fails`, `refute-unrestricted-inference-completeness`, `refute-unrestricted-checking-completeness-beta/let`, `constLam-eventually-checks`, `ann-beta-redex-eventually-infers` | **Unconditional general theorems & refutations** (all `globals`, `sig`, `Γ`, `fl`, `ρ`) |
| `GeneralBidirectionalCoverage` | `GenSynthCover`, `GenCheckCover`, `genSynthCover-to-check`, `bidirComplete-to-genSynthCover/CheckCover`, `strictly-extends-TyLam/DataCon/RecCon/App/Proj/Case/Let` | **Unconditional structural theorems** (all 26 `TyTerm` rules) |
| `DeclarativeBidirectionalBridge` | `GenSynth`, `GenCheck`, `GenArgs`, `GenArms`, `bidir-to-genSynth`, `bidir-to-genCheck`, `depFrag-to-genSynth/Check`, `ConvChain`, `stripOuterConv`, `decl-bidir-bridge` | **Unconditional structural bridges** (zero operational assumptions) |
| `AnnotationCompleteness` | `Annotates`, `annotates-trans`, `eraseTopAnn-idempotent`, `tann-step-transparent`, `tann-reduces-to`, `tann-conv-whnf`, `ann-promotes-check-to-synth`, `annotate-app-head`, `annotate-let-bound-infer/check`, `annotate-proj-head` | **Unconditional general theorems** |
| `GeneralCheckingCompleteness` | `Solve.syn`, `Solve.chk`, `Solve.args`, `Solve.arms`, `Solve.inference`, `Solve.checking`, `Solve.checkRegular-complete`, `Solve.inferRegular-complete`, `genSynth-sound`, `genCheck-sound`, `genForm-sound` | **Unconditional 26-rule mutual completeness & soundness** |
| `GeneralInferenceCompleteness` | `genSynth-principal`, `genSynth-unique`, `genSynth-agrees-with-any-run`, `genSynth-check-compatible`, `gen-runs-both`, `genInfer-crossFuel-agree` | **Unconditional inference metatheory** |
| `AutomaticComparisonCoverage` | `GenLevel`, `genLevel-*`, `auto-levelReady-*`, `auto-frag-*`, `SynSites`, `auto-sites-syntactic`, `auto-subsites-syntactic` | **Unconditional automatic coverage eliminators** |
| `AlgorithmicConversionBridge` | `fragment-sound`, `fragment-to-converts`, `fragment-tann-level-left/right`, `NormalizingFragment`, `ChainNormalizing`, `normalizing-to-convertsGen`, `normalizing-solver`, `fragment/synEq/commonLevel-is-normalizing` | **Conditional bridge + 3 unconditional nontrivial inhabitants** |
| `CheckerValidityBridge` | `GenCtx`, `genCtx-to-wfContext`, `genForm-sort-*`, `ValidityFoundation`, `wfContext-to-valid` | **Unconditional `GenCtx` + conditional `ValidityFoundation`** |
| `DeclarativeSignatureBridge` | `GenDef`, `genDef-to-coveredDef`, `checkWfDef-gen-complete`, `GenDependentSignature`, `genDependent-to-structural`, `genDependent-signature-complete`, `genDependent-verify-complete` | **Unconditional bridge to `checkRawSignature` & public `verify`** |
| `CheckerCompletenessInterface` | `CheckerFoundations`, `foundations-bidir-check/infer`, `FragmentFoundations`, `fragmentFoundations-check`, `inhabitant-fragment/synEq/commonLevel` | **Parametric interface + 3 unconditional inhabitants** |
| `VerifiedCheckerSpecification` | `spec-checkType/inferType/checkRegular/inferRegular-sound`, `spec-check/infer-recheck-stable`, `VerifiedCheckSpec`, `VerifiedInferSpec`, `verify-check-spec`, `verify-infer-spec` | **Unified soundness + completeness + stability specification** |
| `GeneralCheckerCoverageAudit` | `audit-var` .. `audit-case` (all 26 `TyTerm` constructors) | **Mechanized 26-constructor coverage audit** |
| `CheckerCompletenessBoundaryAudit` | `boundary-01` .. `boundary-18` + positive contrasts | **18 mechanized adversarial negative/boundary audits** |

---

## 6. Remaining Limitations & Foundational Open Problems

1. **Global strong normalization & confluence (`NormalizingFragment` for arbitrary `Γ ⊢ a ≅ᵀ b`)**: Discharging arbitrary declarative conversion chains into `Fragment` depends on semantic normalization and confluence (developed in the parallel foundational metatheory track).
2. **Global typing validity (`ValidityFoundation` for arbitrary `Γ ⊢ u ∶ a`)**: Only needed by legacy `TypedCheckerCompleteness` consumers; bypassed completely by `GenSynth`/`GenCheck`.
3. **Dependent-type substitution across `TAnn` in `TLet`**: Annotating a let-bound term `TLet x u v` to `TLet x (TAnn u a) v` replaces `substTop u b` with `substTop (TAnn u a) b`; while `TAnn u a` reduces identically to `u` (`tann-step-transparent`), discharging conversion between `substTop (TAnn u a) b` and `substTop u b` in dependent types uses congruence of conversion under substitution.
4. **Automatic source-level annotation insertion for arbitrary `TyTerm` derivations**: `AnnotationCompleteness` proves local promotion (`ann-promotes-check-to-synth`) and head recovery (`annotate-app-head`, `annotate-let-bound-*`, `annotate-proj-head`); lifting this to an automatic whole-term elaborator for arbitrary nested declarative derivations with dependent indices requires full conversion congruence over `TAnn`.
