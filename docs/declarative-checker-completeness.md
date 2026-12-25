# C07 — General Declarative-to-Algorithmic Type Checker Completeness

## 1. Executive Summary

C07 separates the direction required at each typing rule from the evidence that makes a checker call succeed. The direction predicates `GenCheckCover` and `GenSynthCover` inspect derivations. The successful execution theorems use the stronger judgments `GenCheck` and `GenSynth`, including reduction, comparison and branch evidence. No general translation from the direction predicates alone is established. The existing declarative bridge still requires `BidirComplete`.

The 14 Agda modules add local annotation rules, a definition-level bridge to signature verification and counterexamples to unrestricted completeness. For example, the checker must infer the function in an application. A well-typed unannotated lambda in that position can therefore prevent checking even when the expected result type is supplied.

---

## 2. Central Question

> *If someone gives us an arbitrary declarative typing derivation `Γ ⊢ u ∶ a`, what additional evidence do we still require before we can prove that our executable checker accepts it?*

1. **Bidirectional discipline or `TAnn` annotation insertion** (`CheckerSpecificationBoundary`, `AnnotationCompleteness`):
   - Check-only introduction forms (`TLam`, `TDataCon`, `TRecCon`) cannot be inferred (`inferTypeF` rejects them at every fuel budget), and unannotated eliminations over them (`TApp (TLam ...) v`, `TLet x (TLam ...) v`, `TProj (TRecCon ...) f`) are rejected by *both* `inferType` and `checkType` at every fuel budget.
   - Wrapping a checkable introduction in `TAnn u a` is operationally transparent (`step ... (TAnn u a) ≡ Just ... u`) and promotes checking to synthesis (`ann-promotes-check-to-synth`, `annotate-app-head`, `annotate-let-bound-infer/check`, `annotate-proj-head`).
2. **Conversion normalization / `Fragment` membership** (`AlgorithmicConversionBridge`, `CheckerCompletenessInterface`):
   - The local bridge `local-bidir-infer` uses `BidirComplete d`, comparison subsites for a relation mapped into `Fragment`, and formation and level evidence for the synthesized type. `local-bidir-check` uses formation and level evidence for the expected type and also requires conversion at the root endpoints. Neither needs `ValidityFoundation` or a global handler for every conversion chain. The three instances inhabit `FragmentFoundations` only. No instance of the larger `CheckerFoundations` is claimed.
3. **Type & sort-level formation** (`GeneralCheckingCompleteness`, `AutomaticComparisonCoverage`):
   - The public completeness proofs take `GenForm Γ a` and `GenLevel Γ (typeSort a)`. Zero and infinite levels have direct witnesses. Successor and maximum rules compose evidence for their operands.
4. **Indexed unification / branch refinement plans** (for `TCase` on indexed families):
   - Provided structurally via `V.Plan` / `V.Refine` / `I.Match` inside `GenArms`.
5. **Typing validity / recursive certification** (only when interfacing with legacy `TypedCheckerCompleteness.Valid`/`Certified` pipelines, isolated in `ValidityFoundation`; **not** required by `GenSynth`/`GenCheck`!).
6. **Whole-signature structural side conditions** (for `verify rs`):
   - `GenDef` supplies coverage for a definition from its type and sort formation, level evidence and a body checked against its declared type. `GenDependentSignature` separately requires scopedness, positivity, datatype, constructor, record, rank and termination evidence.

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
| `BidirComplete` coverage | 19/26 `TyTerm` constructors (`⊥` on 7: `TyLam`, `TyDataCon`, `TyRecCon`, `TyApp`, `TyCase`, `TyProj`, `TyLet`) | Direction predicates inspect all 26 rules. Synthesis excludes three introduction forms and follows the premise for `TyConv`. Child directions still matter. |
| Bidirectional evidence | `DependentFragment` allowed a certified fallback | `GenSynth` and `GenCheck` use explicit rules without that fallback. Conversion requires supported comparison evidence. |
| `BidirComplete` embedding | Required `Valid Γ` + `Certified d` via `DependentCompleteness.seed` | `bidir-to-genSynth` embeds any `BidirComplete d` + `Subsites Fragment d` directly into `GenSynth` with **no `Valid` or `Certified`** |
| Level evidence | `LevelReady` | `auto-levelReady-*` covers zero and infinite sorts. Separate `GenLevel` rules compose successor and maximum evidence. |
| Comparison sites | `Sites` and `Subsites` | `SynSites` and `SynSubsites` suffice when the necessary syntactic equalities and successful equality tests are supplied. |
| `CoveredDef` in `DependentStructuralSignature` | Operational `DC.Checks` / `EventuallyOkGen` | Independent `GenDef` / `GenDependentSignature` (`genDependent-verify-complete : GenDependentSignature rs → EventuallyDep (verify rs)`) |
| Annotation completeness | Unformalized | `Annotates`, `eraseTopAnn-idempotent`, `tann-step-transparent`, `tann-reduces-to`, `ann-promotes-check-to-synth`, `annotate-app-head`, `annotate-let-bound-infer/check`, `annotate-proj-head` |
| Boundary / negative results | Informal | **18 mechanized theorems** including universal-fuel rejections and refutations of unrestricted inference & checking completeness |

---

## 5. Complete Theorem Inventory & Classification

| Module | Key Theorems | Classification |
|---|---|---|
| `CheckerSpecificationBoundary` | `inferTypeF-lam/datacon/reccon-fails`, `checkTypeF-app-lam-fails`, `checkTypeF-let-lam-fails`, `refute-unrestricted-inference-completeness`, `refute-unrestricted-checking-completeness-beta/let`, `constLam-eventually-checks`, `ann-beta-redex-eventually-infers` | **Unconditional general theorems & refutations** (all `globals`, `sig`, `Γ`, `fl`, `ρ`) |
| `GeneralBidirectionalCoverage` | `GenSynthCover`, `GenCheckCover`, `genSynthCover-to-check`, `bidirComplete-to-genSynthCover/CheckCover`, `strictly-extends-TyLam/DataCon/RecCon/App/Proj/Case/Let` | Direction classification across 26 rules |
| `DeclarativeBidirectionalBridge` | `GenSynth`, `GenCheck`, `GenArgs`, `GenArms`, `bidir-to-genSynth`, `bidir-to-genCheck`, `depFrag-to-genSynth/Check`, `ConvChain`, `stripOuterConv`, `decl-bidir-bridge` | Old derivations require coverage and comparison evidence |
| `AnnotationCompleteness` | `Annotates`, `annotates-trans`, `eraseTopAnn-idempotent`, `tann-step-transparent`, `tann-reduces-to`, `tann-conv-whnf`, `ann-promotes-check-to-synth`, `annotate-app-head`, `annotate-let-bound-infer/check`, `annotate-proj-head` | Local insertion at selected positions |
| `GeneralCheckingCompleteness` | `Solve.syn`, `Solve.chk`, `Solve.args`, `Solve.arms`, `Solve.inference`, `Solve.checking`, `Solve.checkRegular-complete`, `Solve.inferRegular-complete`, `genSynth-sound`, `genCheck-sound`, `genForm-sound` | Completeness for Gen judgments with formation and level premises at public entry points |
| `GeneralInferenceCompleteness` | `genSynth-principal`, `genSynth-unique`, `genSynth-agrees-with-any-run`, `genSynth-check-compatible`, `gen-runs-both`, `genInfer-crossFuel-agree` | Uniqueness for GenSynth and compatibility with checking for NonLet |
| `AutomaticComparisonCoverage` | `GenLevel`, `SynSites`, `auto-sites-syntactic` | Conditional on operand or site evidence |
| `AlgorithmicConversionBridge` | `fragment-sound`, `fragment-to-converts`, `fragment-tann-level-left/right`, `NormalizingFragment`, `ChainNormalizing`, `normalizing-to-convertsGen`, `normalizing-solver`, `fragment/synEq/commonLevel-is-normalizing` | **Conditional bridge + 3 unconditional nontrivial inhabitants** |
| `CheckerValidityBridge` | `GenCtx`, `genCtx-to-wfContext`, `genForm-sort-*`, `ValidityFoundation`, `wfContext-to-valid` | **Unconditional `GenCtx` + conditional `ValidityFoundation`** |
| `DeclarativeSignatureBridge` | `GenDef`, `genDef-to-coveredDef`, `checkWfDef-gen-complete`, `GenDependentSignature`, `genDependent-to-structural`, `genDependent-signature-complete`, `genDependent-verify-complete` | Eventual acceptance given GenDependentSignature |
| `CheckerCompletenessInterface` | `local-bidir-check`, `local-bidir-infer`, `foundations-bidir-check/infer` | Three instances of the fragment layer only |
| `VerifiedCheckerSpecification` | `spec-checkType/inferType/checkRegular/inferRegular-sound`, `spec-check/infer-recheck-stable`, `VerifiedCheckSpec`, `VerifiedInferSpec`, `verify-check-spec`, `verify-infer-spec` | Soundness and conditional eventual acceptance |
| `GeneralCheckerCoverageAudit` | `audit-var` through `audit-case` | Compositional examples, some assuming child judgments |
| `CheckerCompletenessBoundaryAudit` | `boundary-01` .. `boundary-18` + positive contrasts | **18 mechanized adversarial negative/boundary audits** |

---

## 6. Remaining Limitations & Foundational Open Problems

1. **Conversion**. Mapping arbitrary declarative conversion chains to supported algorithmic comparisons remains open. The fragment results do not establish that normalization alone would suffice.
2. **Global typing validity (`ValidityFoundation` for arbitrary `Γ ⊢ u ∶ a`)**: Only needed by legacy `TypedCheckerCompleteness` consumers; bypassed completely by `GenSynth`/`GenCheck`.
3. **Dependent-type substitution across `TAnn` in `TLet`**: Annotating a let-bound term `TLet x u v` to `TLet x (TAnn u a) v` replaces `substTop u b` with `substTop (TAnn u a) b`; while `TAnn u a` reduces identically to `u` (`tann-step-transparent`), discharging conversion between `substTop (TAnn u a) b` and `substTop u b` in dependent types uses congruence of conversion under substitution.
4. **Automatic source-level annotation insertion for arbitrary `TyTerm` derivations**: `AnnotationCompleteness` proves local promotion (`ann-promotes-check-to-synth`) and head recovery (`annotate-app-head`, `annotate-let-bound-*`, `annotate-proj-head`); lifting this to an automatic whole-term elaborator for arbitrary nested declarative derivations with dependent indices requires full conversion congruence over `TAnn`.
