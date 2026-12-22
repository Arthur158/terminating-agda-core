# Agda Core — Mechanized Metatheory & Assumption Status

**Every checked signature now has a proved translation to Core-Haskell.** The conservative compiler retains all fields and arguments. The optimized path still requires a certificate. Unrestricted closed subject reduction remains open after the neutral conversion repair. See [coverage and limitations](#what-the-compiler-proof-covers).

Every theorem status below distinguishes rigorously between:
- **Proved (unconditional)**: zero assumptions, zero postulates, machine-checked by Agda 2.8.0.
- **Proved (conditional)** means the theorem requires additional evidence. The table marks implications with refuted hypotheses separately.
- **Outstanding** marks an open proof obligation or longer-term research target.

---

Small tooling tasks with independent checks are listed in [the delegation queue](delegable-tasks.md).

For local Linux proof checks, run [scripts/agda-limited](../scripts/agda-limited) in place of `agda`. It serializes checks using the same wrapper file and runs one GHC capability. After locking, it reads MemAvailable from /proc/meminfo. At 13 GiB or more it allows an 8 GiB heap and 11 GiB address space. Otherwise the limits are 5 GiB and 8 GiB. This snapshot does not account for tighter container limits or later changes in memory use. It requires `flock` and `prlimit` from util-linux. Direct Agda commands, editor processes and other checkouts have independent memory budgets.

```sh
scripts/agda-limited -i src src/Agda/Core/Metatheory/MixedTerminationAudit.agda
```

See the [progress tracker](progress.md) for estimates by research area and changes since the previous proof batch.

## 1. Theorem Dependency Inventory

| Property | Status | Module & Key Theorem | Remaining Dependencies |
|---|---|---|---|
| Core weakening & substitution algebra | **Proved (unconditional)** | [`CoreSyntaxAlgebra.agda`](../src/Agda/Core/Metatheory/CoreSyntaxAlgebra.agda) | None |
| Evaluator determinism (`reduce-det`) | **Proved (unconditional)** | [`CoreMetatheory.agda`](../src/Agda/Core/Metatheory/CoreMetatheory.agda) | None |
| WHNF idempotence (`whnf-idemp`) | **Proved (unconditional)** | [`CoreMetatheory.agda`](../src/Agda/Core/Metatheory/CoreMetatheory.agda) | None |
| Conversion weakening (all 9 judgments) | **Proved (unconditional)** | [`CoreTypingMetatheory.agda`](../src/Agda/Core/Metatheory/CoreTypingMetatheory.agda) | None |
| Universe-level arithmetic & `SLeq` | **Proved (unconditional)** | [`CoreTypingMetatheory.agda`](../src/Agda/Core/Metatheory/CoreTypingMetatheory.agda) | None |
| Canonical forms (`TLam`, `TDataCon`, `TRecCon`, `TLit`) | **Proved (unconditional)** | [`CoreSubjectReduction.agda`](../src/Agda/Core/Metatheory/CoreSubjectReduction.agda) | None |
| [Substitution with local evidence](#substitution-with-local-evidence) | **Proved conditionally** | [LocalSubstitution](../src/Agda/Core/Metatheory/LocalSubstitution.agda) | All term and branch rules. Casts, solved branches and conflicts have obligations for the chosen substitution. |
| Full typing substitution (all 26 `TyTerm` constructors, **including `TyCase`**) | **Vacuous under current hypotheses** | [`ConversionSubst.agda`](../src/Agda/Core/Metatheory/ConversionSubst.agda) (`TyTerm-subst-full`) | `CoreMetaHyp` (conversion substitution & open unification substitution) |
| Krivine-machine soundness of big-step `EvalC` (`EvalC u v → ReducesTo CtxEmpty u v`) | **Proved (unconditional)** | [`ConversionSubst.agda`](../src/Agda/Core/Metatheory/ConversionSubst.agda) (`evalC-reduces`, `evalC-ksteps`) | None (discharges `ConvInvHyp.ci-evalC-reduces`!) |
| Unrestricted closed subject reduction for declarative typing | **Open** | [BranchAudit.agda](../src/Agda/Core/Metatheory/BranchAudit.agda) | The former derivation is blocked by `wrong-index-impossible`. |
| Closed subject reduction on validated entries | **Proved** | [CheckedReduction.agda](../src/Agda/Core/Metatheory/CheckedReduction.agda) and [ReductionExamples.agda](../src/Agda/Core/Metatheory/ReductionExamples.agda) | Evaluation search and type validation must succeed. All five example entry points pass. |
| Closed constructor typing inversion | **Proved** | [ReachableIndices.agda](../src/Agda/Core/Metatheory/ReachableIndices.agda) | Recovers fields and a path of comparisons. Rigid index observations require a computational datatype at the selected position. |
| Constructor field comparisons through casts | **Proved for computational chains** | `ReachableIndices.inject`, `Project.field-chain` and `chain-equation` | Projecting a field requires a fixed computational datatype head across prefixes. Typed equality at a nullary value requires endpoint typing and type formation. |
| Dependent field transport | **Proved for paired type and value comparisons** | `DependentIndices.move` and `Recover.equation` | Each step compares the types and values in one computational universe. The final type must reduce to a datatype for field inversion. |
| Computed dependent indices | **Proved for supported selectors** | `DependentIndices.Computed` and `ComputedIndexAudit.case-step` | Fixed computational sort, a constructor selecting a common result type, and typed endpoints for the generated payload guard. The case preservation example uses a specific indexed family. |
| Same-constructor equality | **Proved with typed field comparisons** | `ConstructorEquality.At.Equal` and `GuardSpine` | Both applications must be typed at the same datatype. The derived raw conversion survives context substitution. |
| Exact unifier instances | **Proved for every trace** | [TraceFactor.agda](../src/Agda/Core/Metatheory/TraceFactor.agda) | A closing substitution factors exactly iff the eliminated variable equations hold syntactically. Guards alone do not imply this. |
| Guarded branch body replay | **Partial, certified on success** | [BodyReplay.agda](../src/Agda/Core/Metatheory/BodyReplay.agda) | Rebuilds branch typing using chains of satisfied guards, including under matching lambdas. |
| Case typing substitution | **Proved for certified derivations** | `CheckedReduction.certify-typing` and `certify-branches` | Persistent motive, scrutinee and branch derivations. Open unification and conflict proofs still require separate replay. |
| Direct typing substitution | **Proved with local evidence** | [CoreSubjectReduction.agda](../src/Agda/Core/Metatheory/CoreSubjectReduction.agda) | Each cast requires `CastStable`. The structural theorem excludes cases. |
| Reusable typing and branch certificates | **Proved for certified judgments** | [PersistentTyping.agda](../src/Agda/Core/Metatheory/PersistentTyping.agda) | A single substitution uses `CtxSubst`. Retaining a certificate across further substitutions uses `Env`. |
| Changed binder domains | **Proved for persistent bodies** | [BinderTransport.agda](../src/Agda/Core/Metatheory/BinderTransport.agda) | A new variable can be used at the old domain given a conversion in that direction. Rebuilding the lambda also requires a codomain bridge in the new context. |
| Open dependent telescopes | **Certified on success** | [PairedBinders.agda](../src/Agda/Core/Metatheory/PairedBinders.agda) | Lift two related typed substitutions through the same target telescope with local casts at each binder. |
| Paired typed substitutions | **Proved for supported comparisons** | `TypedSubstitution` (`telescope`, `keep`, `open-images`, `checked-images`) | Computational comparisons, direct endpoint evidence and supported families |
| Substitution congruence | **Proved for supported families** | `SubstitutionCongruence` (`preserves`, `from-parameters`, `projection`, `motive`) | Computationally related substitutions and family evidence |
| Dependent transport | **Proved with local evidence** | [DependentTransport.agda](../src/Agda/Core/Metatheory/DependentTransport.agda) and [FieldTransport.agda](../src/Agda/Core/Metatheory/FieldTransport.agda) | A successful comparison produces a cast stable under substitution. General raw transport remains open. |
| Typed conversion | **Proved for a conservative relation** | [StableConversion.agda](../src/Agda/Core/Metatheory/StableConversion.agda) | Symmetry and transitivity, substitution into raw judgments and typed substitution for direct endpoints. |
| `IsQOmegaFn` audit counterexample (`idBool : Bool → Bool`) | **Proved (unconditional)** | [`Assumptions.agda`](../src/Agda/Core/Metatheory/Assumptions.agda) (`IsQOmegaFn-counterexample`) | None (motivates `TypedErasure.agda`) |
| **`CtxLet` substitution counterexample (`OldCtxSubst`) & repaired `CtxSubst.substLet` (Review 2 Finding 4.1)** | **Proved (unconditional)** | [`Assumptions.agda`](../src/Agda/Core/Metatheory/Assumptions.agda) (`oldCtxSubst-let-mismatch`, `repairedCtxSubst-rejects-let-mismatch`), [`CoreSubjectReduction.agda`](../src/Agda/Core/Metatheory/CoreSubjectReduction.agda) (`CtxSubst.substLet`) | None (all 8 `CtxSubst` combinators repaired & verified!) |
| **UNCONDITIONAL Operational Reduction Substitution under Repaired `CtxSubst` (`step-subst`, `reduceState-subst-whnf`, `ReducesTo-subst-TDataCon/TSort/TLevel/TPi/TData/TRec` — Iteration 32)** | **Proved (unconditional / discharged)** | [`ReductionSubst.agda`](../src/Agda/Core/Metatheory/ReductionSubst.agda) | **None!** Permanently **DELETED 3 fields** (`cs-red-con-subst`, `cs-red-sort-subst`, `cs-red-level-subst`) from `ConvSubstHyp` (two refuted fields remain) |
| **Unconditional Substitution & Weakening for ALL 5 Declarative Conversion Judgments (`DLevelLeq`, `DConvSort`, `DConvType`, `DConvTerm` incl. η + `Prop`, `DConvTermS`)** | **Proved (unconditional)** | [`DeclarativeConversionMetatheory.agda`](../src/Agda/Core/Metatheory/DeclarativeConversionMetatheory.agda) (`dLevelLeq-subst`, `dConvSort-subst`, `dConvType-subst`, `dConvTerm-subst`, `dConvTermS-subst`, `dConvType-weaken`) | None (0 assumptions!) |
| Production QTT non-interference | **Proved (unconditional)** | [`ErasureCorrectness.agda`](../src/Agda/Core/Metatheory/ErasureCorrectness.agda) | None |
| Type-indexed erasure `TErases` (`Prop + Type + Level + @0`, zero `IsQOmegaFn`) | **Vacuous under current hypotheses** | [`TypedErasure.agda`](../src/Agda/Core/Metatheory/TypedErasure.agda) (`TErases-sim`) | `CoreMetaHyp` (via `mkCoreSRHyp`) |
| Typed erasure embeds into production `Rules/Erasure.agda` | **Proved (unconditional)** | [`TypedErasure.agda`](../src/Agda/Core/Metatheory/TypedErasure.agda) (`TErases-to-Erases`, `TDefErased-to-DefErased`) | None |
| **Certified type-indexed erasure (`eraseTypedSignature`) directly from `WfFullSignature`** | **Proved (unconditional)** | [`ProductionCorrectness.agda`](../src/Agda/Core/Metatheory/ProductionCorrectness.agda) (`eraseFromTyTerm`, `eraseTypedSignature`) | Produces typed erasure evidence on success. |
| Structural certification of a production erasure table | **Proved for successful checks** | [ErasureCertificate.agda](../src/Agda/Core/Metatheory/ErasureCertificate.agda) and [ProductionCorrectness.agda](../src/Agda/Core/Metatheory/ProductionCorrectness.agda) | `deriveTable` can return `Nothing`. |
| Pass 1 (`optETerm`) simulation | **Proved (unconditional)** | [`ErasedCorrectness.agda`](../src/Agda/Core/Metatheory/ErasedCorrectness.agda) (`OptRel-sim`, `optETerm-rel`) | None |
| Pass 2 (`applyMasksE` + `stripLamMask`) simulation | **Proved (unconditional)** | [`OptimizePassesCorrectness.agda`](../src/Agda/Core/Metatheory/OptimizePassesCorrectness.agda) (`SpecRel-sim`) | None |
| Pass 3 (`stripFieldsE`) simulation | **Proved (unconditional)** | [`OptimizePassesCorrectness.agda`](../src/Agda/Core/Metatheory/OptimizePassesCorrectness.agda) (`StripRel-sim`) | None |
| **Production optimizer analyses satisfy `SatAt`, `StripLamSafe`, `MaskBoundBy`, `ConMaskCompatBodies`, `FieldsSafe`** | **Proved (unconditional)** | [`OptimizerAnalysisCorrectness.agda`](../src/Agda/Core/Metatheory/OptimizerAnalysisCorrectness.agda) + [`ProductionCorrectness.agda`](../src/Agda/Core/Metatheory/ProductionCorrectness.agda) (`Erases-ConMaskCompat`, `rewriteDefsWithMasks-ConMaskCompat`) | None (0 assumptions — `paConCompat` eliminated!) |
| **All 6 production `optimizeErasedSignature` sub-stages certified** | **Proved (unconditional)** | [`ProductionCorrectness.agda`](../src/Agda/Core/Metatheory/ProductionCorrectness.agda) (`pass1/2A/2B/3A/3B-sig-rel`) | None (0 assumptions!) |
| **General deep & higher-order observable preservation (`ObsVal` + `ObsShape`)** | **Vacuous under current hypotheses** | [`ObservableCorrectness.agda`](../src/Agda/Core/Metatheory/ObservableCorrectness.agda) (`pipeline-preserves-obs`, `pipeline-fundamental-obs`) | `CoreMetaHyp` |
| Compilation of every checked signature | **Proved** | [TotalCompiler.agda](../src/Agda/Core/Metatheory/TotalCompiler.agda) | `compileFull-correct` covers every entry and every source observation. |
| Preservation through production erasure and optimization | **Proved for certified tables** | [ProductionCorrectness.agda](../src/Agda/Core/Metatheory/ProductionCorrectness.agda) (`production-compiler-correctness` and `production-compiler-correctness-typed`) | Successful checking and erasure, an erasure certificate, a relevant entry with empty specialization mask and a source observation |
| **5 mechanized end-to-end challenge examples** (`idBool`, `polyId`, `const0`, `notBool`, `Vec.head`) | **Proved (concrete)** | [`Examples.agda`](../src/Agda/Core/Metatheory/Examples.agda) | Two automatic certificates and three explicit usage proofs |
| **MetaAgda verified Core-to-Core pass API (`stripTopAnn-sound`, `deepStripHeadAnns-sound`, `VerifiedCorePass`, `simplifyAndUnquoteMacro`)** | **Proved (unconditional)** | [`Reflection.agda`](../src/Agda/Core/Reflection.agda) (`deepStripHeadAnnsPass`, `normalizeHeadAnnsPass`, `simplifyAndUnquoteMacro`) | None (0 assumptions!) |
| **Verified STG-style closure Runtime IR (`ETerm → RTerm`, `EvalE → EvalR`, `EvalEObs → EvalRObs`)** | **Proved (unconditional)** | [`RuntimeIR.agda`](../src/Agda/Core/Syntax/RuntimeIR.agda), [`RuntimeIRCorrectness.agda`](../src/Agda/Core/Metatheory/RuntimeIRCorrectness.agda) (`lowerToR-sim`, `lowerToR-preserves-obs`) | None (0 assumptions!) |
| Core-Haskell lowering and end-to-end preservation | **Unconditional lowering, certified end-to-end** | [CoreHaskellCorrectness.agda](../src/Agda/Core/Metatheory/CoreHaskellCorrectness.agda) and [ProductionCorrectness.agda](../src/Agda/Core/Metatheory/ProductionCorrectness.agda) | `production-to-core-haskell-correctness` uses typed erasure. `production-from-wf-to-core-haskell` uses executable erasure. Both require a certified table. |
| **Core STLC + Primitives + `⊥` Normalization, Adequacy & Logical Consistency** | **Proved (unconditional)** | [`Normalization.agda`](../src/Agda/Core/Metatheory/Normalization.agda) (`fundamental-norm`, `fragment-normalizing`, `core-fragment-consistent`) | None (0 assumptions!) |
| Proved syntactic-equality conversion fast path | **Proved (unconditional)** | [`Converter.agda`](../src/Agda/Core/Checkers/Converter.agda) (`synEqSort`, `synEqType`, `synEqTerm`, `synEqTermS`) | None (0 postulates, yields `LLRefl`/`CSortRefl`/`CTypeRefl`/`CTRefl`/`CRefl`) |
| **Full Church-Rosser Confluence (`parRed*-confluence`) & Simultaneous Parallel Substitution (`parRed-subst`) for all 20 Core `Term` constructors (β+ζ+δ+ι+π+`TAnn`)** | **Proved (unconditional)** | [`DeclarativeConversion.agda`](../src/Agda/Core/Rules/DeclarativeConversion.agda), [`ParallelReduction.agda`](../src/Agda/Core/Metatheory/ParallelReduction.agda) (`completeDev`, `parRed-triangle`, `parRed-diamond`, `parRed*-confluence`) | None (0 assumptions!) |
| **Declarative Unification Conflict Substitution (`declConflict-subst`) & Unconditional Non-Joinability (`declTermConflict-not-joinable`)** | **Proved (unconditional)** | [`DeclarativeUnification.agda`](../src/Agda/Core/Rules/DeclarativeUnification.agda), [`ParallelReduction.agda`](../src/Agda/Core/Metatheory/ParallelReduction.agda) | None (0 assumptions — resolves Review 1 §3.2 open-conflict substitution!) |
| **Krivine-Machine `ReducesTo` & Big-Step `EvalC` → `ParRed*` Confluence Bridge** | **Proved (unconditional)** | [`ConfluenceBridge.agda`](../src/Agda/Core/Metatheory/ConfluenceBridge.agda) (`step-closed-parRed*`, `reducesTo-closed-parRed*`, `evalC-parRed*`, `reducesTo-parRed*-confluence`) | None (0 assumptions!) |
| **Open-Context & Closed Principal Types / Type Uniqueness up to Conversion (`TVar`, `TDef`, `TData`, `TRec`, `TApp`, `TProj`, `TCase`, `TSort`, `TLevel`, `TLit`, `TAnn`)** | **Closed uniqueness vacuous, open conditional** | [`PrincipalTypes.agda`](../src/Agda/Core/Metatheory/PrincipalTypes.agda) (`inv-Ty*-open`, `principal-type-unique`, `principal-type-unique-open`) | `CoreMetaHyp` for closed uniqueness, `ConvInvHyp` for closed inversion, `OpenConvAlg` for open uniqueness |
| Recursive typing | **Proved for certified derivations** | [Intrinsic.agda](../src/Agda/Core/Rules/Intrinsic.agda) and [IntrinsicInversion.agda](../src/Agda/Core/Metatheory/IntrinsicInversion.agda) | Formation at every typing node, typed constructor parameters, lambda domains and typed let bindings through final casts. |
| Intrinsic substitution and head contraction | **Proved for stable bodies** | [IntrinsicSubstitution.agda](../src/Agda/Core/Metatheory/IntrinsicSubstitution.agda) and [IntrinsicContraction.agda](../src/Agda/Core/Metatheory/IntrinsicContraction.agda) | Requires stability under recursively typed variable images. Includes a dependent universe example for both beta and let. |
| [Structural substitution](#structural-substitution) | **Proved for supported derivations** | [StructuralSubstitution](../src/Agda/Core/Metatheory/StructuralSubstitution.agda) | Requires let-respecting intrinsic images, declaration evidence and supported hidden parameter derivations. |
| Intrinsic substitution with local definitions | **Proved for equation-respecting stable bodies** | [IntrinsicLets](../src/Agda/Core/Metatheory/IntrinsicLets.agda) and [IntrinsicLetAudit](../src/Agda/Core/Metatheory/IntrinsicLetAudit.agda) | A local definition is inlined or retained with its substituted body. Computed aliases require a reduction to a stable head. |
| Formation of checked and inferred types | **Proved** | [Regularity.agda](../src/Agda/Core/Metatheory/Regularity.agda) | Both `WfSort Γ (typeSort a)` and `WfType Γ a` follow at any fuel and environment. |
| Sorts of explicit annotations | **Proved** | [AnnotationValidity](../src/Agda/Core/Metatheory/AnnotationValidity.agda) | The annotation level is typed before conversion, even under outer casts. |
| Function type components | **Proved** | [AnnotationValidity](../src/Agda/Core/Metatheory/AnnotationValidity.agda) | Each domain and codomain has a well-formed sort and type, including under outer conversions. |
| Exact obligations for successful checking | **Proved** | [CheckPath](../src/Agda/Core/Metatheory/CheckPath.agda) | A path through lets and lambdas exists for every success. Target formation and the obligations below it are necessary and sufficient for certification. |
| Recursive validity for higher-order simple types | **Proved** | [SimpleValidity](../src/Agda/Core/Metatheory/SimpleValidity.agda) | Both workers yield certificates for their exact returned derivations at every successful budget. |
| Recursive certification of public success | **Open** | [RecursiveValidity](../src/Agda/Core/Metatheory/RecursiveValidity.agda) | The bridge still requires evidence for intermediate judgments. |
| Validity of raw typing | **Refuted** | [ConversionValidityAudit.agda](../src/Agda/Core/Metatheory/ConversionValidityAudit.agda) | Even a persistent, covered derivation in the empty context can fail formation. This refutes the conversion field of `ValidityHyp` independently. |
| Substitution of regular judgments | **Proved with stability evidence** | [RegularSubstitution.agda](../src/Agda/Core/Metatheory/RegularSubstitution.agda) | Both typing and formation must survive substitution. |
| Open-context type-constructor injectivity | Proved | [ConversionConfluence.agda](../src/Agda/Core/Metatheory/ConversionConfluence.agda) | Transport through dependent case motives remains conditional. |
| Open level conversion | **Complete for free variables, zero, successor and maximum** | [OpenLevels](../src/Agda/Core/Metatheory/OpenLevels.agda) | A failed inequality has a separating valuation. Variables must have no local definition. |
| Finite level conversion | **Sound and complete for numeric levels** | [NumericLevels](../src/Agda/Core/Metatheory/NumericLevels.agda) and [NumericUniverses](../src/Agda/Core/Metatheory/NumericUniverses.agda) | Both endpoints must reduce recursively to zero, successors and maxima. No extra assumption about preservation of their numeric values is needed. |
| Public checking of arithmetic universes | **Proved** | [ArithmeticChecker](../src/Agda/Core/Metatheory/ArithmeticChecker.agda) | For expressions over zero, successor and maximum, checking `Set u` against `Set (suc v)` succeeds for sufficiently large fuel exactly when the two level expressions have equal values. Existence uses a valid context. |
| Executable checker | **Raw soundness and eventual certified success on a fragment** | [TypedCheckerCompleteness](../src/Agda/Core/Metatheory/TypedCheckerCompleteness.agda) and [ConversionFragment](../src/Agda/Core/Metatheory/ConversionFragment.agda) | The public theorems use certified bidirectional derivations in valid contexts with covered formation and conversion sites. General conversion completeness remains open. |
| Recursive checker certificates | **Partial** | [CheckerCoverage](../src/Agda/Core/Metatheory/CheckerCoverage.agda) and [CheckerTransfer](../src/Agda/Core/Metatheory/CheckerTransfer.agda) | Local coverage or a certified bidirectional reference derivation suffices for the corresponding successful calls. |
| Cases on variables | **Eventual success with index solutions and delayed conflicts** | `IndexSolution.solve`, `refute`, `NeutralCompleteness.Split`, `DependentFragment.Arms` | At `STyp`, plans cover constructor comparisons, variable pairs, direct solutions, finite swap sequences, constructor cycles and selected conversion steps. A numeric mismatch can give a stable stuck outcome even after partial refinement. |
| Constructors, projections and indexed cases | **Eventual success for the structural rules** | `DependentFragment.Args`, `Arms`, `Solve.both` | For a known constructor, each branch supplies evidence of selection or exclusion. The empty branch list is covered. No general unification fallback theorem. |
| Dependent fragment | **Soundness, synthesis uniqueness and eventual public success** | `DependentFragment.principal`, `sound`, `unique`, `compatible`, `Solve.inference`, `Solve.checking` | The completeness proof requires fragment checks for the result or requested type and its level. Conversion compatibility covers non-let heads. |
| Successful inference across fuel budgets | **Exact type equality for all successful runs** | `InferencePrincipality.agreement`, `CrossFuelAgreement.explain` | Fixed globals, signature, context and term. Checking may construct a different proof. No guarantee of success. |
| Public inference and checking in one environment | **Exact trace in both directions** | `CheckerAgreement.explain`, `reconstruct`, `public-conversion`, `TraceConversion.image` | Given inference success, checking is equivalent to target formation by the worker plus a trace. Direct endpoint conversion for non-let heads. Nested lets admit transport for safe inner casts. |
| Open synthesis through eliminations and lets | **Proved for two covered derivations** | `StablePrincipality.unique`, `formation`, `infer-check-agree` | Stable joins on major premises, exact let types. Final comparison needs matching sorts and joins to synthesis. |
| Unique synthesized type before final conversions | **Proved on the bidirectional fragment** | `CheckerCompleteness.unique-synthesis` | Only the first derivation needs coverage. No conversion hypothesis. |
| Conversion substitution and closed conversion algebra | Raw substitution refuted, closed algebra open | [ObligationAudit.agda](../src/Agda/Core/Metatheory/ObligationAudit.agda) | Replacement statements remain open. |
| Full dependent-type strong normalization & full-kernel consistency | **Research track** | Fragment proved in `Normalization.agda`; dependent-type extension open | Reducibility candidates for indexed inductive families + universes |
| Haskell emission (`EmitHaskell.hs`) & GHC runtime semantics | **Validated empirically** | Lowering to closure IR proved in `RuntimeIRCorrectness.agda`; GHC validated by differential tests (4/4 + SAT solver + 95/95 Haskell tests) | Formal `RTerm → GHC Core` proof |

### What the compiler proof covers

[TotalCompiler.agda](../src/Agda/Core/Metatheory/TotalCompiler.agda) provides two routes.

* `compileFull-correct` takes only a successful `checkRawSignature` equation. It produces the actual `compileFull` output equation and proves preservation through the Core-Haskell AST for every definition and every deep `EvalCObs` observation. No entry mask, erasure check or termination assumption is required. [Conservative.agda](../src/Agda/Core/Metatheory/Conservative.agda) proves weakening, substitution, evaluation simulation and field-by-field observation preservation. This translation retains proof data and quantity-zero arguments. It provides no guarantee of physical erasure, noninterference or optimized performance.
* `Checked.correct` selects the verified optimized output for a relevant entry with a successful structural certificate and an empty definition mask. Otherwise it selects the conservative output. The choice is fixed before evaluation. The optimized route applies field masks to observations. The conservative route preserves their original layout.

The existing optimizing CLI is unchanged. The new selection runs at proof level and `compileFull` is a computational Agda function. Neither theorem covers Haskell printing or the behavior of GHC.

For a fixed raw signature, [`compileCertified`](../src/Agda/Core/Metatheory/ProductionCorrectness.agda) runs `checkRawSignature`, `eraseSignatureFromWf` and a structural check of the resulting erasure derivations. A `Right` result carries the successful check and erasure equations. Its `CertifiedBuild.preserves` proof applies to every `QOmega` entry with an empty definition mask. Given a Core observation, it derives the corresponding Core-Haskell observation after field masking and lowering. It assumes neither a target evaluation nor termination of the source.

The [certificate](../src/Agda/Core/Metatheory/ErasureCertificate.agda) covers every definition before optimization. It uses the quantity-based simulation and extends it recursively to observed constructor and record fields. The automatic route handles `idBool` and `notBool`. When the structural check is inconclusive, the general theorem can also use explicit [usage evidence](../src/Agda/Core/Metatheory/QuantityPolicy.agda). The examples supply this for `polyId`, `const0` and `Vec.head`. Agda also checks that the automatic route declines `const0` and that an all-box table cannot certify `idBool`.

[ProofObservationAudit.agda](../src/Agda/Core/Metatheory/ProofObservationAudit.agda) constructs a checked proof definition with quantity `QOmega`. Production erasure boxes its constructor. Neither original certificate policy can witness that table. The total compiler selects the fallback. The source observation rules exclude proof constructors, so this is a certificate limitation, not a miscompilation.

### Conversion and subject reduction

[StableConversion.agda](../src/Agda/Core/Metatheory/StableConversion.agda) compares typed endpoints by reflexivity or a common stable weak-head reduct. Proof irrelevance requires a type formation derivation and two inhabitants. The audit checks that a proof compares with its constructor, that a level supplied as a proof is rejected and that a type annotation reduces in a non-reflexive comparison. The checker uses existing typing rules for endpoint derivations. It does not replace the raw converter throughout the kernel.

`TyTerm-subst` and `prop-beta-direct` no longer take `CoreSRHyp`. Each cast in the direct fragment must survive the relevant substitutions. `replay-cast` constructs that evidence for supported conversions, including dependent function types, binder renaming and level arithmetic. `beta` and `zeta` derive the types of substituted bodies. For a concrete case, `instantiate` transports the scrutinee and motive. It prefers the branch checker at the new indices because the validator can inspect those derivations directly. If checking fails it tries persistent replay. Both paths can fail.

`validateEntry` checks the signature, searches for an evaluation and validates its typing. Projection replay first derives the field typing by lookup in the evaluated record. If transport fails, it checks the field directly. Case replay first tries to derive the selected body typing from the source branch. Unsupported cases fall back to checking that body at the required type. Determinism extends successful validation to every evaluation of that entry. Fuel limits the search, not the proof. [ReductionExamples.agda](../src/Agda/Core/Metatheory/ReductionExamples.agda) instantiates the result on all five examples. Validation is separate from the universal compiler theorem.

The former closed counterexample relied on treating a defined identity `idP : P → P` as stuck. This let raw conversion compare `idP (D yes)` with `idP (D no)` by proof irrelevance, even though neither argument inhabits `P`. Unfolding exposes the distinct indices. The rules now require evidence that a neutral variable has no let binding and a neutral global has no body. The checker and independent verifier enforce both conditions. [BranchAudit.agda](../src/Agda/Core/Metatheory/BranchAudit.agda) proves `wrong-index-impossible` for the checked example signature. Every typing of `wrap yes` retains an index reducing to `yes`, even across arbitrary conversion chains.

---

### Cases on variables

Suppose a scrutinee reduces to a variable. No constructor has been selected, so the checker must consider the branches in their field contexts. [NeutralCompleteness](../src/Agda/Core/Metatheory/NeutralCompleteness.agda) proves five sufficient conditions for eventual success. Each feeds into the existing structural case rule.

* `unindexed` checks the body at the branch return type in the context extended by the fields.
* `index-match` requires nonempty indices and a constructor comparison tree that reaches the empty telescope. The proof establishes that the computed substitution is the identity. Consequently the original body and return type suffice.
* `index-clash` justifies an absurd branch when unequal constructors of the same datatype appear or a context variable occurs strictly inside a constructor tree on the opposite side. Both stops can follow solutions and reordering.
* `index-stuck` checks an ordinary body in its original field context when the unifier reliably returns `UnifyStuck`. The structural rule covers unequal numeric levels and refuted open level comparisons after any supported prefix. The separate `reject-stuck` theorem proves eventual rejection of an absurd annotation in this situation.
* `index-refine` checks the substituted body at the substituted return type in the final context computed by a successful plan.

[IndexOutcome](../src/Agda/Core/Metatheory/IndexOutcome.agda) defines the trees independently of checker success. At each internal node the two terms reduce to the same constructor and the equation type reduces to its datatype at an `STyp` sort. Cancellation prepends the field equations and substitutes the reconstructed constructor into the remaining dependent telescope. A bound for the node combines the three reduction bounds with the child bound and adds one recursive step. For every sufficiently large environment and worker budget, the production unifier returns a solved trace with unchanged context and identity substitution, or an absurd trace, as specified by the tree. Proof witnesses can vary with the budgets.

The [audit](../src/Agda/Core/Metatheory/NeutralCompletenessAudit.agda) proves public inference and checking for two open terms. One splits an ordinary natural number. The second splits a variable of type `D (next base)`. The matching constructor returns its level field. The other constructor lives at `next (next base)`, so cancellation exposes a conflict between `next base` and `base`. Both examples derive `Solve.Runs` with independently chosen public budgets above one bound. The [Haskell regressions](../test-hs/Main.hs) submit the complete indexed signature to the extracted checker and independent validator. Changing the second index to make that constructor reachable causes the checker to reject the absurd branch.

[IndexSolution](../src/Agda/Core/Metatheory/IndexSolution.agda) describes finite unification plans at `STyp`. Equal variables delete an equation. For distinct variables the checker tries to eliminate the later binder first. A variable can also occur on either side opposite a constructor. A direct solution requires a context variable, a negative cycle test and successful strengthening to the context preceding that variable. After instantiating the remaining telescope, the proof applies the solution to both sides and the telescope. Matching constructors can expose field equations at any point.

If strengthening fails and `swapVarTerm` returns a finite sequence of adjacent swaps, the proof transports the entire problem including the current equation. The [worker](../src/Agda/Core/Checkers/Unifier.agda) now names the two operations `prefixSwap` and `resumeSwaps`. Induction over the returned sequence keeps the transformed equations together with the trace. Both orientations use this induction. The plan still requires evidence of the actual reordering decision. The [swap audit](../src/Agda/Core/Metatheory/IndexSwapAudit.agda) checks both orientations of `a = next b` with `b` declared after `a`. Moving `b` before `a` makes the solution possible. The final images are `a ↦ next b` and `b ↦ b`.

For every sufficiently funded run, `solve` gives the specified final context and substitution for a matching plan. If the first step yields θ and the remaining steps yield τ, the composite is `composeSubst θ τ`, which applies τ to every image in θ. The implementation skips composition when the remaining trace is empty. The proof uses the right identity law to cover that optimization. For a clashing plan, `refute` gives an actual `UnifyAbsurd` result by prepending earlier steps to the stopping trace. This conclusion requires no final substitution.

The [dependent audit](../src/Agda/Core/Metatheory/IndexSolutionAudit.agda) splits a variable of type `D (next base)` using `wrap : (f : N) → D f`. The branch returns `wrap f` at `D f`. Solving the equation removes the field binder, leaving `wrap (next base)` at `D (next base)`. The audit proves eventual public inference and checking, and the Haskell test validates the complete signature independently.

The [chain audit](../src/Agda/Core/Metatheory/IndexChainAudit.agda) takes `v : D (next y) (next y)` and matches `wrap f : D f (next base)`. The first equation gives `f = next y`. Cancelling `next` in the second gives `base = y`. The final context contains just `v : D (next base) (next base)`. The example explicitly fixes all three substitution images, including `f ↦ next base`, then proves eventual public inference and checking. The extracted checker and independent validator accept the corresponding signature. Replacing the returned field with `base` makes the checker reject it.

The [delayed conflict audit](../src/Agda/Core/Metatheory/IndexConflictAudit.agda) proves eventual public inference and checking for a split on `D y y one base`, where `one = next base`. The constructor `diag f g : D g g f f` forces `g = y`, then `y = y`, then `f = one`. Only the last index exposes `one = base`. The extracted checker and independent validator accept the signature. Changing the final constructor index to `base` makes the branch reachable and the checker rejects its absurd annotation.

[IndexCycle](../src/Agda/Core/Metatheory/IndexCycle.agda) proves that `findCycle` succeeds for every `CycleProof`. A failed search is equivalent to the absence of that evidence. The detector follows only constructor fields and can choose a different occurrence of the variable. This theorem concerns the current context. An arbitrary substitution may hide the occurrence, as in [OpenCycle](../src/Agda/Core/Metatheory/OpenCycle.agda).

The [cycle audit](../src/Agda/Core/Metatheory/IndexCycleAudit.agda) proves public inference and checking for a split on `v : D y y` with `wrap f : D (next f) f`. The worker moves `f` across `v` and `y` in one decision. Eliminating `y` changes the type of `v` to `D (next f) (next f)`. The remaining equation `f = next f` produces a cycle stop. Changing the final constructor index to `next f` makes the constructor reachable and the extracted checker rejects the absurd branch.

#### Conversion and stuck level indices

`delete-conv` combines a proof of dispatch to the converter with a structural `Argument`. This covers all pairs of reduced numeric level heads and selected identical heads, including definitions, applications and projections. A successful conversion instantiates the rest of the telescope with the reduced left side. The continuation can solve the problem, expose a contradiction or reach a stable mismatch.

[IndexLevels](../src/Agda/Core/Metatheory/IndexLevels.agda) handles numeric levels with reductions to zero, successor and maximum. Equal heights allow deletion. Unequal heights force a stable stuck result regardless of the remaining telescope. [IndexClassification](../src/Agda/Core/Metatheory/IndexClassification.agda) proves both converses for a single numeric level equation. Equal heights characterize eventual success with the identity substitution. Unequal heights characterize eventual stuck results. Neither permits an eventual absurd trace. The proof compares independent thresholds at a common sufficient budget.

The [level audit](../src/Agda/Core/Metatheory/IndexLevelAudit.agda) splits a variable of type `D 0`. The first constructor has index `max 0 0` and succeeds by conversion. The second has index `suc 0` and requires an ordinary body. The public inference and checking proofs cover both branches together. The Haskell tests reject an absurd annotation and an ill-typed body for the second branch.

[IndexFallback](../src/Agda/Core/Metatheory/IndexFallback.agda) supplies the structural mismatch witness. `IndexSolution.stuck` propagates it through the same plans as solutions and conflicts. The worker discards the trace on this path. The branch checker therefore checks the original body in its original field context, without applying the partial substitution.

The [delayed fallback audit](../src/Agda/Core/Metatheory/IndexStuckAudit.agda) splits `v : D y 0` against `wrap f : D (next f) (suc 0)`. The first equation moves `f` across two binders and eliminates `y`. The second gets stuck. The proof checks a body that returns `y`. Both the extracted checker and independent validator accept it. Replacing the return value by `v` or marking the branch absurd causes rejection.

Open cases include fallback to the second variable, general conversion-based deletion, computed symbolic levels and other neutral scrutinees. A low-fuel run that falls back after a stuck result gives no guarantee that a larger budget follows that path.

### Constructor and elimination completeness

[ConstructorCompleteness](../src/Agda/Core/Metatheory/ConstructorCompleteness.agda) combines checking bounds for dependent argument lists. The tail telescope is instantiated with the actual preceding argument. Datatype and record formation check their parameter spines. Datatype formation also checks indices. Constructor checks require a reduction of the expected type to the right family, checked parameters and fields, and conversion of the constructed result to the target.

[EliminationCompleteness](../src/Agda/Core/Metatheory/EliminationCompleteness.agda) proves eventual inference for projections at the field type computed from the actual record and its parameters. The rule retains the restriction on projecting from Prop. Indexed case inference uses the exposed data type, the elimination restriction, sort comparison, formation of the motive in its extended context and checks for every branch.

The structural `Arms` rules cover the path where the scrutinee reduces to a known constructor. For a matching branch, substitute the actual constructor fields into the body and check it at the instantiated motive. An absurd alternative needs evidence that its constructor differs. The variable case uses the separate rules above. `Solve.both` combines synthesis, checking and formation to produce one sufficient threshold for the two public calls, whose budgets may differ.

The [audit](../src/Agda/Core/Metatheory/EliminationCompletenessAudit.agda) checks a signature with a record storing a level and an indexed family with two constructors. Both constructors can inhabit index zero. The motive refers to the index and the selected body refers to the constructor field. Projection evaluates to level zero and the case evaluates to Set zero. Both examples have uniform success bounds. Marking the selected branch absurd fails inference at fuel 24, and determinism rules out a structural branch certificate independently of fuel.

### Eventual success for dependent terms

[DependentFragment](../src/Agda/Core/Metatheory/DependentFragment.agda) defines mutually inductive synthesis and checking rules without a premise that the checker succeeds. The rules cover variables, levels, universes, dependent functions, annotations, applications, lambda checking and both modes of let. A certified leaf can import the previous bidirectional fragment with a valid context and local conversion witnesses.

The application rule requires a reduction exposing the function type, a check of that type at its sort, and a checked argument. Its result uses the actual argument in the dependent codomain. A lambda checks the renamed codomain in the extended context. A let checks its body against a weakened target, while inference synthesizes the body type and substitutes the bound term. Conversion uses `ConversionFragment.Fragment` and sort comparison uses `LevelComparison.SortPath`.

[DependentCompleteness](../src/Agda/Core/Metatheory/DependentCompleteness.agda) combines thresholds by taking maxima and reserving fuel for the parent call. Worker recursion and evaluation budgets may independently exceed the threshold. For public checking, the result or requested type must also have a formation derivation. Every greater budget then succeeds. The proof does not show that success below the threshold persists or that all declarative programs have fragment derivations.

The worker proofs yield ordinary typing derivations and uniqueness of synthesized types even without the public formation premise. For non-let heads, synthesis and checking in the fragment entail a conversion between the two types. The [audit](../src/Agda/Core/Metatheory/DependentCompletenessAudit.agda) proves both public calls succeed for all independent budgets of at least 11 on

```agda
let f = (λ k → Set k : (l : Level) → Set (lsuc l)) in f lzero
```

The example checks renaming from l to k. The synthesized result is Set (lsuc lzero). Inference fails at budget 1. The proof supplies a sufficient bound without claiming minimality.

### Agreement across fuel budgets

[InferencePrincipality](../src/Agda/Core/Metatheory/InferencePrincipality.agda) proves that every successful inference worker returns a derivation satisfying both `Covered` and `Exact` from StablePrincipality. In applications, projections and cases, the checker exposes a rigid Π, record or datatype by reduction. The reduction and reflexivity at the exposed head witness a stable join. Inferred lets inherit exactness from both premises. A bare lambda or constructor cannot succeed in inference mode.

Consequently, for fixed globals, signature, context and term, **any two successful public inferences return syntactically equal types**. The two environments can supply unrelated fuel budgets. No prior derivation or certificate is needed. The theorem does not equate proof objects, assert monotonicity of success or give unrestricted declarative uniqueness. The separate `before-casts` theorem compares a successful result with any covered declarative derivation before its final casts.

[CrossFuelAgreement](../src/Agda/Core/Metatheory/CrossFuelAgreement.agda) recovers a principal derivation at the inferred type and a trace to the exact checked derivation, with the converter calls from the checking run. Under lets the proof first aligns the independently inferred types of the bound term, then compares the two bodies in the same context. For non-let heads this yields conversion and formation of both types. For lets the trace always exists given the two successes, and `certify` can recover substitution-stable conversion when the inner cast passes inspection. The same-environment theorem below still provides the stronger guarantee of replay with the original derivation.

[CrossFuelAudit](../src/Agda/Core/Metatheory/CrossFuelAudit.agda) tests budgets 12 and 32 in both orders, an open application with dependent result, nested definitions, a change of universe annotation and an unsuccessful inference at budget 1.

### Agreement of public checker runs

Fix the term, context and checker environment, including fuel. Suppose inference succeeds with type A and derivation d. [CheckerAgreement](../src/Agda/Core/Metatheory/CheckerAgreement.agda) proves both directions of

```
checkType Γ u B returns e   ⇔   FormationRun ρ Γ B × Trace ρ d e
```

`FormationRun` records successful checking of the level of B and of B at its declared sort. A trace records the converter calls linking the two derivations, descending under each outer let. The reverse theorem returns the exact derivation e. It assumes successful inference and does not decide which declarative derivations have a successful run.

For a term whose outermost form is not a let, `public-conversion` recovers formation of both endpoint types and a conversion from A to B. There is no separate anchor, sort equality or reference derivation premise. Moreover, `split` and `combine` show that intrinsic certification of e is equivalent to intrinsic certification of d together with recursive formation of B. Lambdas and bare constructors cannot satisfy the inference premise.

For a let, the checker weakens B into the body. Instantiating that weakening gives B back, so the wrapper conversion adds no obligation to the transport proof. [TraceConversion](../src/Agda/Core/Metatheory/TraceConversion.agda) transports the innermost conversion under substitutions respecting local equations. This uses `IntrinsicLets.define-law` and `IntrinsicApplication.direct`. The [partial recognizer](../src/Agda/Core/Metatheory/EquationInspection.agda) inspects the existing conversion proof for `TypesOK`. Failure is inconclusive. The [audit](../src/Agda/Core/Metatheory/CheckerAgreementAudit.agda) exercises two dependent lets, a change of universe annotation from zero to max(zero, zero), and rejection of an unstable neutral reduction. These are erased proofs. Runtime checking is unchanged.

### Stable principality in open contexts

[StablePrincipality](../src/Agda/Core/Metatheory/StablePrincipality.agda) compares two derivations of the same term. Removing final conversions gives equal types when both derivations satisfy `Covered`. This proof does not assume a global conversion algebra. For example, two typings of an application may cast its function differently. If each cast connects the synthesized type of the function to its exposed Π by a stable join, determinism and rigidity force the same domain and codomain. Substituting the same argument then gives the same result type. Record projections and dependent cases use the corresponding record and data heads.

Let bindings require exact synthesized types for both premises. A bare lambda has no domain in its syntax, and constructor parameters may be hidden. The proof covers constructors with empty parameter scope and allows arbitrary checked terms behind annotations. Only premises that determine the resulting type are inspected.

For any intrinsically certified derivation, `strip` preserves its certificate through final conversions, so `formation` gives validity before those casts. To compare final types, `Anchored` additionally requires unchanged sorts and a stable join to each result. `infer-check-agree` gets endpoint formation from successful public runs. The resulting `TypeEq` yields a conversion after context substitution via `StableConversion.stable`. Deriving these anchors for arbitrary conversions remains open.

[Audit](../src/Agda/Core/Metatheory/StablePrincipalityAudit.agda) compares actual runs on level zero at Level and an annotated copy of Level, strips a double cast, and checks a dependent application in an open let.

### What public typing guarantees

Raw conversion can expand `Level` to a let expression whose unused value has no type. Reduction discards that value. Consequently a raw `TyConv` proof can assign zero a type that fails formation. The counterexample survives arbitrary substitutions. The unconditional sort and context lookup lemmas in `TypingValidity` remain useful.

[Regular typing](../src/Agda/Core/Rules/Regular.agda) pairs a derivation with formation of its result type. Conversion requires formation of the target. Regular lambda introduction requires both component levels, a formed domain and a regular body. Both annotation paths check level typing, type formation and the value. The extracted `TyAnn` constructor takes those three proofs in that order. The independent Haskell verifier replays all three. Regenerate extracted sources when updating callers.

`checkRegular` and `inferRegular` return both proofs. The existing `checkType` and `inferType` interfaces project the same successful computations. Their fuel-indexed workers still produce raw premises. The formation guarantee concerns the result and does not establish regularity of every intermediate derivation. Public completeness requires coverage for the expected type in checking and the synthesized type in inference. The fragment excludes applications, lambdas, lets, cases, projections and constructor terms.

For a typed context substitution, `EnvironmentComposition.necessary` and `sufficient` characterize composability by persistent typing of every variable image. Regular substitution separately tracks persistence of formation. The audit rejects the malformed type at each public entry point and under stable typing, and specializes a valid annotated zero. Successful reduction validation now carries formation through evaluation via `Preserved.regular-reduction`. General subject reduction remains open.

### Recursive typing and hidden parameters

The raw constructor rule checks fields alone. In [OpenCycle](../src/Agda/Core/Metatheory/OpenCycle.agda), the nullary constructor `k` belongs to `D n n`. The proof `unchecked-parameter` instantiates it with an untypable term. Even though the resulting family fails formation, `regular-outer-let` has the well-formed result `Level`. The raw rule is retained so the counterexample remains checkable.

Use `Γ ⊢ⁱ u ∶ a` for proofs that need regularity throughout the derivation. It pairs a raw derivation with a finite tree indexed by that exact proof. Each node contains result formation and certificates for its premises. Constructor nodes also contain checked parameter spines. Lambda nodes require domain formation. Conversion retains the source tree and requires target formation. All branch forms with a typed right-hand side are traversed. Sort formation checks its levels and permits a single final coercion over a direct formation rule, avoiding an infinite hierarchy of auxiliary sort checks. Depth zero rejects a typing node. [IntrinsicDepth](../src/Agda/Core/Metatheory/IntrinsicDepth.agda) proves that a larger bound preserves the evidence.

`rejected-children` excludes the malformed parameter independently of the result formation test. `rejected-let` excludes the original enclosing derivation. The same constructor with a valid parameter passes direct checking and inference under an annotation in a let. [ConversionValidityAudit](../src/Agda/Core/Metatheory/ConversionValidityAudit.agda) also rules out malformed intermediate casts and lambda domains hidden by an unused binding. Rejection concerns the exact derivations. The same syntax may admit a different valid proof.

The extracted workers now check data and record parameters, both parts of an exposed function type at lambda introduction, types exposed by elimination and types inferred under lets. Direct worker tests reject four malformed inputs accepted by the earlier workers. The public executable API still returns raw derivations and retains its separate result formation theorem. The recursive certificates live at Agda proof level. They are produced by [IntrinsicChecker](../src/Agda/Core/Metatheory/IntrinsicChecker.agda) and required by `TotalCompiler.validateEntry`. Successful entry validation certifies every function type, function body and axiom type in the definition table, plus the entry and its evaluated value. The ordinary compiler and independent Haskell verifier do not require this extra certificate.

[IntrinsicSubstitution](../src/Agda/Core/Metatheory/IntrinsicSubstitution.agda) quantifies over all recursively typed variable images. [IntrinsicLets](../src/Agda/Core/Metatheory/IntrinsicLets.agda) restricts that quantifier to environments preserving local definitions. The old stability proof implies the new one. The converse holds in contexts without definitions. Identity and weakening require formed lookups in the target. For a substitution satisfying the let law, composition with all such environments is equivalent to stability of the first substitution’s images. Ordinary extension and let elimination preserve the law.

[ReductionSubst](../src/Agda/Core/Metatheory/ReductionSubst.agda) now proves that reduction to a stable weak-head form commutes with any substitution satisfying the let law alone. The older typed statements follow as corollaries. For a type alias whose definition reduces to a stable head, `computed-alias` uses that simulation to construct a conversion when the alias is retained. The variable image supplies formation evidence. When the alias is inlined, the two types agree syntactically.

[IntrinsicLetAudit](../src/Agda/Core/Metatheory/IntrinsicLetAudit.agda) demonstrates the distinction with `A = String`. Assigning `Char` to A satisfies the old image typing condition. It destroys the conversion from String to A and violates the new law. The audit checks both retaining and eliminating the aliases in `A = String, B = A`. The open example `apply-alias` checks substitution of any intrinsically typed string into an annotation using the older alias under a fresh binder. The negative example refutes preservation of the particular conversion under arbitrary typed images. It does not refute the earlier conditional substitution theorem. Deriving stability for arbitrary intrinsic typing trees and unrestricted subject reduction remain open.

### Recursive validity at every typing step

[RecursiveValidity](../src/Agda/Core/Metatheory/RecursiveValidity.agda) proves both directions of `Certified d ⇔ Every Local d` for the same raw derivation. At each explicit typing node, supply recursive formation of its result type. Supply formation of a lambda domain and certified hidden parameter spines at data and record introductions. Each of these auxiliary proofs can use its own depth. The traversal covers all field arguments, motives, branch bodies in their actual contexts, annotations and intermediate casts. Absurd branches have no body premise.

`necessary` reads these obligations from a certificate. `build-term` combines them by increasing sibling bounds to a common depth. `Select` projects a premise by a function that works for every property. `at-premise` gives a certified formation proof of its type. Thus a single impossible formation anywhere along a selected path refutes certification of the specified derivation.

[BinderValidity](../src/Agda/Core/Metatheory/BinderValidity.agda) inverts function formation through casts and recovers the open codomain under its original binder. `hereditary` gives both the open family and the instantiated result at each application and let, and both endpoints at casts. This is specific to the instance in the derivation. Substitution for arbitrary typed images remains open.

The [audit](../src/Agda/Core/Metatheory/RecursiveValidityAudit.agda) constructs a valid let, rejects an alternative proof of the same term beneath any number of casts, inverts a twice-cast Pi type, and derives local evidence from successful public level inference. The public bridges still require `Checks` or `Covered`. General public success gives formation of the result and its sort. The function type rule now records both component levels. Deriving recursive evidence for all workers remains open.

### Automatic substitution through casts

[DeclarationFamilies](../src/Agda/Core/Metatheory/DeclarationFamilies.agda) now constructs the evidence required by StructuralSubstitution for non-reflexive casts. Each cast requires a stable source derivation, a comparison accepted by EquationInspection and a target that remains formed in every admissible environment. The raw conversion rules are unchanged.

Application codomains, definition types and cast targets share a formation search. It recognizes level expressions directly and can check more complex annotations with the Core checker. The resulting typing tree must itself pass structural inspection, including any inserted casts. The level proof commutes with substitution for all six sorts. The default adds 24 steps to the explicit derivation size for synthesized proofs. Search failure is inconclusive.

[CastFamiliesAudit](../src/Agda/Core/Metatheory/CastFamiliesAudit.agda) replaces manual evidence for a cast to an annotated Level, carries a converted abstract application through a let and substitutes an arbitrary certified level into both sides of a comparison. It rejects malformed type and level annotations despite successful reductions. A reduction ending at a stuck variable still falls outside the stable-head test.

### Functions without a visible body

[DeclarationFamilies](../src/Agda/Core/Metatheory/DeclarationFamilies.agda) extracts the open codomain from a certified product using binder inversion. A structural proof of the type code plus a substitution-invariant boundary can supply a uniform family. When a variable may change its head, `specialize` instead checks the actual substituted type before reading back formation. With ContextOK and both premise certificates, `certify` reconstructs the exact application certificate on success.

For raw derivations, `BodyFamilies.codomain` can also check the declared result type of an abstract function. This covers Level, primitive types, infinite sorts and finite sorts indexed by recognized level expressions. Function typing is a separate obligation. `BodyFamilies.derive` composes persistent application premises using the recovered family.

[DeclarationFamiliesAudit](../src/Agda/Core/Metatheory/DeclarationFamiliesAudit.agda) revisits `f : (ℓ : Level) → Set ℓ` without the earlier manual structural support proof. It certifies the original application, then uses it inside a let. A separate local assumption `g : (X : Set₁) → X` exercises argument-specific recovery. Set₀ succeeds, while a converted argument with a mismatched written universe fails the alignment test. This is a limit on certificate recovery. The conversion rules are unchanged.

### Result families from body derivations

[BodyFamilies](../src/Agda/Core/Metatheory/BodyFamilies.agda) computes a structural depth from the typing proof and builds support for the existing substitution theorem. This covers variables, level operations, universes, primitive types, literals, supported annotations and reflexive casts. A stable typing yields formation of its result in each admissible environment. For nested lets and applications with a visible lambda, the search composes the inner argument's substitution stability with the family of the inner body. It does not require stability of the whole lambda.

After image-based search misses, mobile replay uses the family with stable context entries and the mobile argument. The validator uses the actual certified argument at identity substitution. If needed, entries can be reconstructed by checking successive declaration types in their original scopes. This only certifies the lookup types. The validator still visits all premises.

[BodyFamiliesAudit](../src/Agda/Core/Metatheory/BodyFamiliesAudit.agda) recovers a variable's family for an arbitrary lookup type. It exercises application and let results whose type is a beta redex, including a nested example with shadowing. It separately checks that the validator needs no extra parent evidence and that an ill-typed discarded argument still blocks certification. The declaration route above covers additional function heads. Automatic cast support is partial. General conversion stability remains open.

### Substitution with surviving declarations

[MobileFamilies](../src/Agda/Core/Metatheory/MobileFamilies.agda) builds a let-respecting substitution environment from stable source entries and a context weakening. Only source variables need typed images. Newly added declarations in the target need no separate ContextOK proof. This gives a direct route from let-respecting substitution stability to mobile typing.

For either an application or a let, `result` takes stable source entries, a family for the open result type and an argument typed under weakening. It instantiates the family separately at each weakening. The argument need not be stable under arbitrary substitutions. The `apply` and `let-in` proofs use this result directly. Supplying the family remains an obligation.

[MobileInstantiation](../src/Agda/Core/Metatheory/MobileInstantiation.agda) also supports automatic replay without a supplied family. It carries target declarations alongside substitution images. Under a product, it extends the target context by the substituted domain and lifts the image table. [ContextInstantiationAudit](../src/Agda/Core/Metatheory/ContextInstantiationAudit.agda) combines a substituted argument with an outer level beneath a shadowing binder. It checks both typing rules and rejects using a shadowing value as a type.

### Stable declarations across binders

[MobileContext](../src/Agda/Core/Metatheory/MobileContext.agda) defines `Entries Γ` by requiring stable formation of each variable's lookup type. The extension proof composes the weakening that adds a binder with every subsequent weakening. It handles both an ordinary assumption and a let. In the let case a mobile typing of the value supplies formation of its type. Restricting to identity weakening gives `IntrinsicSubstitution.ContextOK`. The table alone makes no claim about the values of arbitrary existing lets.

[DerivationMobility](../src/Agda/Core/Metatheory/DerivationMobility.agda) starts closed replay with the empty table. Lambda, product and let premises populate the table as replay descends. Open replay accepts a supplied table or uses the earlier search. Type and level lookup can reuse the declared type's formation proof. Conversion and target formation remain separate obligations.

[MobileContextAudit](../src/Agda/Core/Metatheory/MobileContextAudit.agda) checks a product whose domain is `(λ i → Set₀) 0` and whose codomain uses the bound type. Replay succeeds with the domain evidence and fails without it. A same-named let preserves access to the outer type while the inner level cannot serve as a type. The audit derives identity substitution images and also recovers a successor level at a beta-computed declaration.

### Computed declarations in variable lookup

[MobileFormation](../src/Agda/Core/Metatheory/MobileFormation.agda) now supports a variable whose declared type computes to a universe or to Level. Given stable formation of the requested type, `lookup-at` runs the Core converter and obtains stable formation of the declared type from a provider. Variable introduction followed by a cast yields typing under every later weakening. No raw conversion rule changes.

[UniverseLookupAudit](../src/Agda/Core/Metatheory/UniverseLookupAudit.agda) validates the polymorphic identity with domain `let k = 0 in Set₀` and uses the resulting A under another binder. It also checks `Set (suc i)` with i declared at `let k = 0 in Level`. A malformed discarded argument still permits raw comparison but fails recovery. A wrong universe and exhausted conversion fuel fail too. Literal lookup needs no fuel.

### Computed components of dependent products

[MobileFormation](../src/Agda/Core/Metatheory/MobileFormation.agda) now shares a single product traversal between structural recognition and recognition with computed leaves. At each product the domain is checked in the current context and the codomain in the context extended by the target domain. The stored sort must match the product sort. The resulting evidence survives further weakening. Conversion, variable lookup, global references, lambda domains and substitution fallback use this traversal.

[ProductTransferAudit](../src/Agda/Core/Metatheory/ProductTransferAudit.agda) casts the polymorphic identity to `(A : Set₀) → (let d = 0 in A) → (let c = 0 in A)`. Validation succeeds at depth six where direct formation fails. A higher-order identity can take this converted term as an argument and return it. Raw conversion still holds when the first let discards an ill-typed application, but transfer and validation fail. Selecting the inner value as a type also fails recognition.

### Formation across conversion

[ConversionFormation](../src/Agda/Core/Metatheory/ConversionFormation.agda) constructs a transfer from formation of the source type to formation of the target under every later context weakening. [ComputedSyntax](../src/Agda/Core/Metatheory/ComputedSyntax.agda) proves literal equality through nested lets, lambdas, applications, annotations, products and level expressions. It compares binder names and quantities. It remains partial, including for case expressions.

For an unchanged type expression with convertible sort annotations, `rise` lifts sort conversion through successor. The proof casts the expression's certified typing at the universe level and reads back formation at the new sort. The target needs independently typed levels and boundary alignment. For a changed expression, the automatic route requires a separate typing of the actual target that survives weakening. Both the validator and mobility inference retain their previous fallback searches.

[ConversionFormationAudit](../src/Agda/Core/Metatheory/ConversionFormationAudit.agda) changes a computed product's sort from max zero zero to zero. The validator succeeds at depth six where direct formation fails. A cast to a well-typed let computing Level also succeeds at depth zero. A second let with the same reduct discards an ill-typed application. Its conversion still exists, but the transfer and validation tests reject it. These are certificate results. The raw conversion rules are unchanged.

### Weakening instantiated results

[MobileInstantiation](../src/Agda/Core/Metatheory/MobileInstantiation.agda) searches for formation of σC that survives every later context weakening. Given a table of typed images for σ, a successful search returns **StableType Δ (σC)**. The level rules use the original variable occurrence to recover a mobile typing before composing successor and maximum. At a type reference the image must have the requested universe and pass the boundary check. A product lifts the table for the codomain and transports its outer sort by the product substitution law.

[DerivationMobility](../src/Agda/Core/Metatheory/DerivationMobility.agda) uses this result for applications and lets when the instantiated type alone is outside the earlier recognizer. The original argument derivation supplies the mobile image. The function or body still needs its own weakening proof. The search can fail for unsupported computed heads, unavailable mobile evidence or a type comparison that cannot establish syntactic equality.

[MobileInstantiationAudit](../src/Agda/Core/Metatheory/MobileInstantiationAudit.agda) proves weakening for both rules with a computed level beneath two binders, and checks polymorphic identity at a type computed by a let. Direct recognition of both instantiated types fails. A type used in place of a level is rejected.

### Weakening dependent typings

[SimpleWeakening.General](../src/Agda/Core/Metatheory/SimpleWeakening.agda) takes evidence that types and sorts remain formed under every context weakening. The original simple-type API supplies one implementation of that evidence. An annotation reuses formation from the weakened term. A lambda needs its domain and outer product sort, since its weakened body certifies the codomain. [ProductFormation](../src/Agda/Core/Metatheory/ProductFormation.agda) assembles the product and its annotations for both weakening and substitution.

[MobileFormation](../src/Agda/Core/Metatheory/MobileFormation.agda) recognizes dependent products, context variables at matching universes, primitives, Level and all six sorts. Finite levels compose weakening evidence for zero, successor, maximum and recognized computations. The product typing rule can also recover domain and codomain formation from the actual type premises when their boundaries align.

[MobileFormationAudit](../src/Agda/Core/Metatheory/MobileFormationAudit.agda) checks the identity at (A : Set zero) → A → A, then uses its application to Level and zero under a new binder. It checks a product over Prop, a computed level inside a lambda and rejection of incorrect lookups and product sorts. Automatic recovery remains partial for computed heads, conversions with unrecognized targets, constructors, projections and cases.

### Computed arguments under binders

[MobileImages](../src/Agda/Core/Metatheory/MobileImages.agda) stores optional evidence for each substitution image. Each entry carries its assigned type and intrinsic typing after every context weakening. When crossing a binder, `lift` leaves the new slot empty and shifts older entries using composition of weakenings. Lookup checks the weakened assigned type against the requested type. Type uses also pass the existing universe alignment check.

[DerivationMobility](../src/Agda/Core/Metatheory/DerivationMobility.agda) reconstructs this evidence for supported typing rules. [ResultFormation.from-typing](../src/Agda/Core/Metatheory/ResultFormation.agda) tries the earlier search first, then uses the actual derivation to obtain mobile evidence. The validator still visits all original premises. Some rules require intermediate types whose formation survives weakening. There is no general implication from certification to mobility.

[MobileImagesAudit](../src/Agda/Core/Metatheory/MobileImagesAudit.agda) covers an arbitrary mobile level under two binders with a repeated name. For an annotated successor, application and let both certify at search depth zero while the earlier recognizer and direct depth-zero search fail. Additional cases exercise a beta redex, a primitive type and rejection of interchanged level and type uses.

### Structural result formation

[OpenFormation.Build.derive](../src/Agda/Core/Metatheory/OpenFormation.agda) accepts an arbitrary source type C, substitution σ, target context Δ and a resolver for typing premises H. Success returns **H → Formed Δ (σ C)**. It traverses products, all six universe forms, Level and primitives directly. For other heads it requests typing at the instantiated universe and checks alignment. This is a partial search with a proof of the result on success.

[ResultFormation](../src/Agda/Core/Metatheory/ResultFormation.agda) tries this route when the earlier recognizers fail. H is the actual argument or let value certificate. At a direct occurrence, an exact type comparison permits reuse of H without inspecting the argument syntax. A product checks the stored sort before substitution. Its codomain uses a lifted substitution and fresh target evidence. A context variable needs a matching lookup and formation of the requested type. For computed arguments the validator can also carry a weakening proof as described above.

[OpenFormationAudit](../src/Agda/Core/Metatheory/OpenFormationAudit.agda) covers (p : Prop i) → Level for every certified closed level i, a strict universe let at depth zero, and (i : Level) → (X : Prop i) → X with the external provider disabled. A mismatched variable lookup, incorrect product sort and incorrect argument domain fail the search.

### Substitution at used variables

For p witnessing a polymorphic family C in Γ, [FamilyUses.instantiate](../src/Agda/Core/Metatheory/FamilyUses.agda) proves **Uses σ Δ p → Formed Δ (σ C)** for an arbitrary simultaneous substitution σ. Level occurrences require intrinsic typing at Level. A type reference requires typing at its substituted universe and alignment of its actual image. Products check the outer sort in Δ, then recurse on the domain and on the codomain with the lifted substitution in the extended target. Only type references request alignment. The result concerns type formation and gives no typing theorem for unused images or the whole substitution.

The search accepts a provider of intrinsic typings. [ResultFormation](../src/Agda/Core/Metatheory/ResultFormation.agda) uses this route when the existing whole-image proof is unavailable. The validator retains direct formation search and still certifies the original argument premise.

[FamilyUsesAudit](../src/Agda/Core/Metatheory/FamilyUsesAudit.agda) proves formation of A → A with A mapped to Level and B mapped to any closed term. Mapping B to Set zero at an inconsistent universe blocks the selected search for B and A → B. A dependent let validates at depth zero where direct formation fails. These depths measure certificate search, with the worker fuel held at 24.

### From certified terms to types

[TypeReadback](../src/Agda/Core/Metatheory/TypeReadback.agda) proves that a certified Γ ⊢ u ∶ sortType s yields formation of El s u when its boundary is aligned. For a written universe u = TSort k the condition is s = sucSort k. The proof follows conversions back to the introduction to recover the levels of k and constructs fresh canonical evidence. All other heads have trivial alignment. This proves existence of formation evidence without asserting that the original derivation satisfies the stricter boundary test.

Weakening preserves alignment. Thus a typing preserved by weakening yields formation under every weakening and, for finite Set, a polymorphic image. Arbitrary substitution can replace a variable by a universe. The general family theorem requires alignment of the images. For a written universe, a stable typing at any assigned type gives a family at the canonical successor.

[ResultFormation](../src/Agda/Core/Metatheory/ResultFormation.agda) uses this result directly for the newest variable after comparing the actual domain with the instantiated universe. Under additional binders it uses the existing argument recognizer to obtain mobility. [The audit](../src/Agda/Core/Metatheory/TypeReadbackAudit.agda) checks a let computing Level as A and inside A → A, mismatches and arbitrarily long reflexive conversion chains.

### Instantiating dependent results

[IntrinsicApplication](../src/Agda/Core/Metatheory/IntrinsicApplication.agda) now treats a function parameter and a local definition as two sites of one substitution theorem. Given an open family C stable under intrinsic environments, an environment σ and a certified image σv at σA, `instantiate` proves formation of σ(C[v/x]). The let environment also records the equation for x. At identity, context validity and the argument's actual certificate suffice. Stability of the argument lets the result itself travel through future substitutions.

[ResultFormation](../src/Agda/Core/Metatheory/ResultFormation.agda) supplies an automatic route for the validator. A universe result checks its stored sort and reconstructs its level from the certified argument and older level slots. This works for all six sort constructors, with finite expressions built from variables, zero, successor and maximum. For polymorphic references and dependent products, the recognizer uses images that remain usable under weakening. Unrecognized cases retain direct formation search.

[The audit](../src/Agda/Core/Metatheory/ResultFormationAudit.agda) certifies both (λ i → Set i) v and let i = v in Set i with v itself a let. Direct formation search fails at the same depth of zero. The public inference example still runs with worker fuel 24. General stability of arbitrary open types remains open.

### Reconstructing formation from typing premises

[FormationObligations](../src/Agda/Core/Metatheory/FormationObligations.agda) proves **Certified d ⇔ Every Required d** for each exact typing derivation d. Each rule describes what evidence remains to be supplied. Its two proofs extract that evidence from the usual local certificate and reconstruct the certificate from the evidence and the child proofs. The `Using` module lifts these proofs through the entire derivation, including telescopes, motives and branch bodies. A new reconstruction rule only needs the two local directions.

For a dependent lambda the domain and the kind of the product sort suffice at the parent. The body supplies formation of the codomain in the extended context. Intrinsic formation of each component certifies its sort annotation, so `form-pi` rebuilds the product. An annotation reuses the result type of its term. A cast can reuse its premise when the two types are provably identical. Conversion alone does not grant that shortcut. Constructor parameters and unrecognized result types retain their independent obligations.

`Gather` runs one local search per explicit typing node. The parameter n limits recursive search for missing evidence, independently of the depth of the supplied derivation. `validate` certifies that derivation. `check` and `infer` also retain the exact public result equation. These are proof-level wrappers. Public checker success alone still does not establish that local search succeeds.

The [audit](../src/Agda/Core/Metatheory/FormationObligationsAudit.agda) checks the dependent function λ i → Set i and a let expression with zero additional formation depth. The public checker still uses its own fuel. It also proves a fixed local budget suffices for arbitrary towers of reflexive casts over a valid let. Hiding the earlier invalid derivation under any number of casts still prevents certification at every depth.

### Certificates along checking paths

[WorkerFormation](../src/Agda/Core/Metatheory/WorkerFormation.agda) proves that a certified formation proof returned by the worker can be stored at the intrinsic boundary and expanded back to a certificate for that same proof. This uses the single final cast produced when checking a sort. The `Supports` premise separates certification of the original level from checking the underlying type at its formed sort.

[TraceValidity](../src/Agda/Core/Metatheory/TraceValidity.agda) compares successful inference and checking in the same environment. For any number of leading lets, both runs use the same derivations for the bound values and the same final synthesis. Write `S` for certificates of those shared derivations. The exact characterizations are

```
Certified inferred  ⇔  S × Sources
Certified checked   ⇔  S × Targets
```

`Sources` requires formation of each substituted let result. `Targets` requires formation of each requested type down to the final cast. Weakening into a let followed by substitution recovers the original target. For `Level` all target obligations are automatic, so certification transfers from inference to checking without additional formation premises.

[CheckPath](../src/Agda/Core/Metatheory/CheckPath.agda) needs only a successful check to recover a path, including runs where inference fails. For each let it records the bound derivation and weakened body target. For each lambda the obligations include the actual function type before conversion, its domain and the body target. At the end it requires a certificate for the derivation before the final cast. `necessary` and `sufficient` show that these obligations plus formation of the requested type characterize certification of the original derivation.

`CheckPath.check` is an erased Agda procedure. Success returns the original run equation and a recursive certificate. It can fail when local evidence cannot be found within the budget. The [audit](../src/Agda/Core/Metatheory/TraceValidityAudit.agda) certifies two dependent lets with distinct inferred and requested types. It also checks a lambda between lets at local depth eight, where direct whole-tree inspection at depth eight fails. The two budgets measure different work. This gives no runtime speed comparison or general completeness guarantee.

### Automatic recursive validity for simple types

Consider `let twice = (λ f → λ x → f (f x)) in twice (λ y → lsuc y) lzero`, with `twice` annotated at `(Level → Level) → Level → Level`. A single successful inference supplies a recursive certificate for the exact derivation returned, including the two uses of `f` under the binder. The [audit](../src/Agda/Core/Metatheory/SimpleValidityAudit.agda) also checks the program at `Level` and certifies the earlier check-only example with a lambda between lets. Neither example requires a second certificate-search budget.

[SimpleFormation](../src/Agda/Core/Metatheory/SimpleFormation.agda) defines three syntactic conditions. `Simple` covers `Level`, primitive types, finite `Set` universes with closed levels built from zero, successor and maximum, and nondependent arrows with canonical stored sorts. `Local` requires simple types at every context entry. It makes no claim about the values of let entries supplied by a caller. `Fragment` covers variables, references with simple declared types, literals, level computations, the supported type expressions, lambdas, applications, annotations and lets. Term-level level expressions may refer to variables. The universe indices in simple types are closed.

[SimpleValidity](../src/Agda/Core/Metatheory/SimpleValidity.agda) proves by mutual induction over the workers that, for every environment and fuel, under these syntactic conditions,

```
checkTypeF Γ u A = Right d     ⇒ Certified d
inferTypeF Γ u   = Right (A,d) ⇒ Simple A × Certified d
```

The checking direction assumes `Simple A`. Inference establishes it for the result, so the proof can extend the context at a let and substitute into an application result. Reduction determinism identifies the exposed function components. Weakening and substitution preserve their shapes. The public corollaries derive `CheckPath.Below`, recover certified formation at any selected premise in its own context, and certify both witnesses from the regular entry points.

[SimpleRecognition](../src/Agda/Core/Metatheory/SimpleRecognition.agda) recognizes all three conditions. The public wrappers also accept the weaker variable requirement described below. The erased Agda wrappers return `Nothing` outside the fragment. Inside it, `check-exact` and `infer-exact` prove that projecting away the extra evidence returns the original derivation or error at the same fuel. For example, the public checker accepts `Level` with a stored universe level `max(0,0)` when checking zero, while the recognizer requires the canonical level `0`. Recognition completeness concerns the syntactic fragment. General dependent certification and declarative checker completeness remain open.

### Exact dependent applications

Consider the annotated function $f = \lambda i.\,\mathrm{Set}(\max(i,\mathrm{suc}(i)))$. When inference succeeds on $f\,v$, the returned type is exactly

$$
\mathrm{Set}(\mathrm{suc}(\max(v,\mathrm{suc}(v)))).
$$

Both occurrences contain the original argument, even when it is a let expression. [The audit](../src/Agda/Core/Metatheory/LevelFunctionsAudit.agda) checks this equation and recursive validity on a computed argument. It also checks open and constant examples and rejection of the type `Level` as a level value.

[DependentApplication](../src/Agda/Core/Metatheory/DependentApplication.agda) packages exact type equality and certification of the returned derivation in `Exact`. For a head known to infer a syntactic Pi, `application` needs coverage of argument checking and a way to form the instantiated codomain from a certified argument. It identifies the exposed Pi by reduction determinism. The same argument proof supplies both a child of the application and the input to substitution. At the exact expected type, `check-exact` transports formation from the inferred certificate across type equality.

[LevelFunctions](../src/Agda/Core/Metatheory/LevelFunctions.agda) discharges those conditions for annotated functions returning universes. An index can use the newest level binder, zero, successor and maximum. Successful strengthening leaves a closed expression, while failure gives the infinite product sort. Typed substitution works in either case. The syntactic theorem `universe-call` accepts arguments in the simple term fragment under simple local contexts, at any successful fuel. The separate simple recognizer remains unchanged. General dependent codomains and heads exposed only after reduction remain open.

### Nested level functions and open indices

In a context containing a level $k$, consider the annotated function

$$
f = \lambda i.\lambda j.\,\mathrm{Set}(\max(k,\max(\mathrm{suc}(i),j))).
$$

After applying $f$ to $\mathrm{suc}(k)$ the remaining type still binds $j$. The second application to $v$ gives precisely $\mathrm{Set}(\mathrm{suc}(\max(k,\max(\mathrm{suc}(\mathrm{suc}(k)),v))))$. The [audit](../src/Agda/Core/Metatheory/LevelSpinesAudit.agda) gives all three variables the same printed name. It checks the open residual type, uses a let expression as the final argument and verifies rejection of an ill-typed call. A separate example drops an unused binder while retaining an open finite universe level.

[OpenLevels](../src/Agda/Core/Metatheory/LevelFamilies.agda) tracks level variables by context position and declared type. Expressions include zero, successor and maximum. Successful strengthening preserves expressions in the smaller context. Substitutions mapping level positions to expressions lift under another binder. Consequently, any finite chain of Level products ending in a Set universe is closed under these substitutions, including its stored product sorts.

[LevelSpines](../src/Agda/Core/Metatheory/LevelSpines.agda) proves that a nested annotated lambda returning a universe starts a chain of exact inferences. Each application to a level expression preserves the family and recursively certifies the exact worker derivation on success. Both regular entry points also certify their returned formation witnesses for these applications. A separate final step accepts the broader simple term fragment in a simple context, with an exact typing certificate. It need not preserve the family grammar or certify the regular formation witness. These are proof combinators. The simple recognizer remains unchanged.

### Computed arguments and polymorphic functions

A computed level can occur in the middle of an application chain. Suppose the first argument of a two-argument function is a beta redex containing a let. The checker substitutes the entire expression under the remaining binder. The [computed argument audit](../src/Agda/Core/Metatheory/ComputedSpinesAudit.agda) verifies both the resulting open type and the exact type obtained after supplying a second let expression.

[SimpleWeakening](../src/Agda/Core/Metatheory/SimpleWeakening.agda) defines `Mobile Γ u a`. Every context weakening gives a certified typing of the weakened term at the weakened type. [SimpleValidity](../src/Agda/Core/Metatheory/SimpleValidity.agda) now derives this property from each successful worker run in the simple fragment. Certification of the original run still refers to its exact returned proof. Weakening may construct a fresh proof. No claim is made about success at the same fuel after weakening.

[ComputedFamilies](../src/Agda/Core/Metatheory/ComputedFamilies.agda) interprets level variables by mobile terms. A partial application retains formation and a proof that any next mobile level argument gives another valid result. Composition of substitutions connects this proof to the checker’s literal `substTop`. [ComputedSpines](../src/Agda/Core/Metatheory/ComputedSpines.agda) obtains the argument evidence directly from the successful check. This works at every position for simple-fragment arguments in a simple context. The separate regular formation witness for computed results remains outside this theorem.

[TypeSchemes](../src/Agda/Core/Metatheory/TypeSchemes.agda) handles a different form of dependency. A variable declared at exactly `Set 0` may appear as a type in the domain or codomain of a Pi. Substitution must provide a well-formed scheme for each variable used in type position. An ordinary value binder whose domain differs syntactically from `Set 0` creates no such obligation. Strengthening reflects equality with the closed type `Set 0`, which lets the proof lift this invariant under either kind of binder.

[SchemeChecking](../src/Agda/Core/Metatheory/SchemeChecking.agda) covers annotated nested lambdas ending in a variable and applications with covered arguments. The [audit](../src/Agda/Core/Metatheory/SchemeCheckingAudit.agda) checks polymorphic identity at `Level` and at an ambient type variable. It specializes a four-argument constant function to `Level` and `String`, checks that the result has type `Level`, and rejects both a bad type argument and a bad value argument to identity. These theorems use explicit fragment evidence. The automatic recognizer still covers the earlier simple fragment. The next section extends this result to open universe levels. General value-indexed types remain open.

### Universe-polymorphic identity

Consider the annotated function

$$
\mathrm{id} : (\ell : \mathrm{Level}) \to (A : \mathrm{Set}\,\ell) \to A \to A.
$$

[PolyIdentity](../src/Agda/Core/Metatheory/PolyIdentity.agda) proves the types after each application. Given argument coverage for the level and the type, and checking coverage for the value at the formed type, `call` proves that every successful inference returns exactly the supplied type with its supplied universe index. It recursively certifies the returned derivation. The result holds for arbitrary environments and successful fuel budgets. It does not assert that every run succeeds.

[PolyImages](../src/Agda/Core/Metatheory/PolyImages.agda) records what a substituted variable must supply for type formation under every context weakening. Level entries supply certified level terms. Entries at a finite Set supply formation of the type at the precise substituted level once that level is typed. Argument checking is a separate premise. [PolyFamilies](../src/Agda/Core/Metatheory/PolyFamilies.agda) lifts the invariant through mixed Pi binders. It counts only the binders in the original result path, so choosing a function type for A does not add a parameter to the declaration.

[PolyChecking](../src/Agda/Core/Metatheory/PolyChecking.agda) covers annotated lambda chains with variables and applications in the body, with types built from Level, finite Set expressions, variables declared at those universes, and dependent products. Level expressions use variables, zero, successor and maximum. Successful checks can additionally supply computed simple levels and universes over them as arguments. The last A → A step reuses the established formation of A for the result. The recognizer remains limited to the simple fragment. General value indices, arbitrary convertible universe annotations and certification of the separate regular formation witness are outside this result.

The [audit](../src/Agda/Core/Metatheory/PolyCheckingAudit.agda) tests a closed call, an open call with repeated binder names, a function-valued argument and a computed level. For `k = let j = 0 in j`, the checker accepts `id (suc k) (Set k) Level` and returns the unreduced type `Set k`. It also rejects supplying `Set 0` as a type living in `Set 0` at the tested budget.

### Polymorphic application and composition

The checker now has recursive certification theorems for these annotated functions, with all type parameters at a common finite universe level.

```agda
apply : (ℓ : Level) → (A B : Set ℓ) → (A → B) → A → B
apply ℓ A B f x = f x

compose : (ℓ : Level) → (A B C : Set ℓ) → (B → C) → (A → B) → A → C
compose ℓ A B C g f x = g (f x)

specialize : (ℓ : Level) → (A : Set ℓ) → ((Y : Set ℓ) → Y → Y) → A → A
specialize ℓ A f x = f A x
```

[PolyChecking](../src/Agda/Core/Metatheory/PolyChecking.agda) now proves checking and synthesis together on bodies containing applications. The low-level `app` constructor takes evidence for the substituted result. The application helpers below derive it for common cases. The proof certifies the exact function inference and argument check selected by a successful worker run. Lambda synthesis has no successful cases. The checking theorem handles lambda arguments directly. For a nondependent arrow, `apply-body` proves that substituting into the weakened codomain restores the original result, even in an open context.

[PolyApply.call](../src/Agda/Core/Metatheory/PolyApply.agda) specializes all five arguments in an arbitrary context. Given argument coverage for the level, types and value, plus checking coverage for the function at the indicated arrow, every successful inference returns exactly B at the supplied level. [PolyCompose](../src/Agda/Core/Metatheory/PolyCompose.agda) and [PolyHigherRank](../src/Agda/Core/Metatheory/PolyHigherRank.agda) certify the declarations in arbitrary contexts. The first requires checking an application as an argument. The second requires using a type application as a function. Its inner binder shadows the outer type name.

The [audit](../src/Agda/Core/Metatheory/PolyApplyAudit.agda) checks a closed call, infers an open call from Level to a distinct type B, and certifies complete calls to composition and specialization. It tests rejection of a non-function, a wrong value and a monomorphic argument at the higher-rank parameter. Success theorems use explicit body and argument evidence. The automatic recognizer is unchanged. The negative tests concern the concrete checker runs at fuel 20.

### Substitution in polymorphic bodies

For a function with type `(A : Set ℓ) → A → A`, specializing A to `Level → Level` leaves one original parameter. The resulting type `(Level → Level) → Level → Level` accepts two arguments. The proof needs two different counts. `Chain` counts remaining declaration parameters. `Body` counts leading arrows in the actual result type.

[PolyStrengthening](../src/Agda/Core/Metatheory/PolyStrengthening.agda) recovers membership of a known type in the polymorphic grammar from membership of its weakening along a context embedding. The proof reconstructs level positions from lookup, including through lets, and recovers stored sorts by injectivity of weakening. This gives `apply-body` the original codomain evidence even for computed arguments to nondependent functions.

[PolySubstitution](../src/Agda/Core/Metatheory/PolySubstitution.agda) proves closure under simultaneous substitutions mapping entries to correctly typed variables, level expressions or polymorphic types at the specified finite universe. Lifting under a binder preserves these conditions. From `Poly Γ a n` and such an environment into Δ, the theorem produces a count j and `Poly Δ (substType σ a) j`. The count can change. In [PolyChecking](../src/Agda/Core/Metatheory/PolyChecking.agda), `apply-variable` and `call-code` use the single substitution case. The latter also obtains checker coverage from the argument syntax.

The [audit](../src/Agda/Core/Metatheory/PolyClosureAudit.agda) starts with an open variable of polymorphic identity type. It passes the maximum of two zero levels, the function type above, an identity lambda and a zero level. The certified counts are 3, 2, 2, 1 and 0. At fuel 20 the checker infers Level, rejects Level itself as the last input, and certifies a separate specialization using a level variable under a let. The structural theorems take input evidence, which the recognizer below reconstructs for supported syntax. Computed levels outside the expression grammar still require a separate argument for formation.

### Automatic recognition of polymorphic bodies

[PolyRecognition](../src/Agda/Core/Metatheory/PolyRecognition.agda) reconstructs input proofs from syntax. Given a context and term, `infer-body` synthesizes a type, its arrow count and a body witness. Given an expected type, `check-body` also handles lambdas. The recognizer looks up variables, checks stored sorts, descends under binders, and checks annotated terms at their annotation. For applications it tries explicit level or type arguments first. Otherwise it checks the argument at the domain and recognizes the substituted result type.

The erased Agda wrappers `infer` and `check` use the original public checker with its supplied environment and fuel. A successful result contains the original derivation, an equality witnessing the run, and its recursive certificate. A checker error is returned unchanged. A recognition miss is `Nothing`, which says nothing about whether the checker accepts the term.

[PolyRecognitionComplete](../src/Agda/Core/Metatheory/PolyRecognitionComplete.agda) proves recognition for all `Expr`, `Poly` and `Code` witnesses. For a `Body` witness, `Ready` excludes a bare lambda in function position anywhere in the body. Under this condition `check-complete` proves that projecting out the additional evidence gives exactly the original checker result. For `infer-complete` the term itself must also have a synthesizable head. These statements hold for every checker environment. They establish completeness relative to this grammar, which requires exact binder names, quantities and stored sorts.

The [audit](../src/Agda/Core/Metatheory/PolyRecognitionAudit.agda) automatically certifies polymorphic application, composition, higher-rank specialization, a returned function applied again, an open function variable and an annotated lambda in function position. It distinguishes fuel exhaustion from a recognition miss. A let-computed level falls outside the body grammar and now succeeds through the application fallback. The runtime checker is unchanged.

### Computed levels in polymorphic calls

Let `k = let i = 0 in i`. The two complete calls below illustrate how the public wrappers in [PolyRecognition](../src/Agda/Core/Metatheory/PolyRecognition.agda) now handle computed levels.

```
id k       Level   0       : Level
id (suc k) (Set k) Level   : Set k
```

The first call stores k as the level of the result type Level. The second infers Set k and also checks against Set 0. Both preserve the original syntax in inference. The checker supplies the conversions.

When structural recognition misses an application, `spine` looks for a recognized prefix with a remaining parameter. [PolyComputedArguments](../src/Agda/Core/Metatheory/PolyComputedArguments.agda) uses its residual to establish the domain and recover the function sort. It transports the checker conversion through context weakening. Level and universe codes get separate formation proofs. A public target at a finite universe can use the checker's independent validation of its stored level and type code.

[PolyRecognitionComplete.computed-complete](../src/Agda/Core/Metatheory/PolyRecognitionComplete.agda) covers a ready, synthesizable body whose next domain is Level, with a simple-fragment argument whose free variables have simple lookup types. The earlier `level-complete` theorem follows for wholly simple contexts. Removing the recursive certificate recovers the exact public inference result for every environment, including failures. The more general `extend-hit` proves that recognition continues whenever a prior spine has a remaining Pi and the argument recognizer succeeds.

The [audit](../src/Agda/Core/Metatheory/PolyComputedAudit.agda) checks exact inferred types, conversion, a beta redex, shadowing, invalid inputs, wrong targets and fuel exhaustion. The mixed-context call described below now succeeds through the fallback. No executable checker rule changed.

### Computed arguments in mixed contexts

Suppose f has polymorphic identity type and k is `let i = 0 in i`. The application `f k` needs the type of f to recognize the head. Certifying k uses only the local binding of i. The recognizer now treats these as separate questions, so a polymorphic declaration elsewhere in scope no longer blocks k.

[SimpleAccess](../src/Agda/Core/Metatheory/SimpleAccess.agda) defines `Input Γ u` as a fragment witness together with evidence that each free variable used by u has a simple lookup type. The proof follows scoped positions, including beneath lambdas and lets. The syntax scan admits a new local position. The worker establishes the actual simple type of that binder before using the position. Simple type annotations and numeric universe indices are closed by construction.

[SimpleValidity](../src/Agda/Core/Metatheory/SimpleValidity.agda) proves both worker results under this weaker premise, including typing after weakening. The regular entry points also certify the returned formation witness. [SimpleRecognition](../src/Agda/Core/Metatheory/SimpleRecognition.agda) proves that the scan finds every such input and that removing the added evidence recovers the original checker result. Whole-context clients retain their original theorems.

[SimpleAccessAudit](../src/Agda/Core/Metatheory/SimpleAccessAudit.agda) uses a simple level and a polymorphic function with identical names. It reads the older level through a lambda and a let, checks scope-sensitive misses, and preserves fuel and type errors. [PolyComputedAudit](../src/Agda/Core/Metatheory/PolyComputedAudit.agda) certifies the original mixed-context example, a complete application and a computed Set target. Its `nested-result` witness also covers the former miss where a computation calls a polymorphic variable beneath a shadowing let.

### Polymorphic calls inside level computations

Consider the following closed calculation, where id is an annotated universe-polymorphic identity.

```
k = let f = id in f 0 Level 0
id (suc k) (Set k) Level : Set k
```

[PolyMobility](../src/Agda/Core/Metatheory/PolyMobility.agda) proves that a body in the polymorphic grammar has a certified typing after every context weakening. This includes annotated lambdas, explicit type and level arguments, and dependent applications. In the application case the proof transports the formation evidence across the equality between weakening a substituted type and substituting the weakened argument.

[PolyLevels](../src/Agda/Core/Metatheory/PolyLevels.agda) combines this typing with the exact result of inference for a let binding. The worker's inferred type determines the context used to check the body. The two workers follow different paths. Inference also checks formation of the inferred body type. Checking passes the expected type under the binder and finishes with a conversion. Both proofs certify the actual derivation returned by the worker.

[PolyRecognitionComplete](../src/Agda/Core/Metatheory/PolyRecognitionComplete.agda) defines `Nested` using level-valued bodies satisfying `Ready`, zero, successor, maximum and lets binding either a synthesizable ready body or another nested level. The theorems `nested-inference` and `nested-checking` recover the original public result at every fuel after removing the certificate. The theorem `nested-complete` covers the same computations as level arguments to ready, synthesizable functions with a Level domain.

[PolyLevelsAudit](../src/Agda/Core/Metatheory/PolyLevelsAudit.agda) certifies both lines above and checks that inference retains k in the result. A deeper shadowing example returns a checker error with fuel 20 and succeeds with fuel 48. A malformed argument fails in the checker.

### Functions returned by let

The certificate wrapper now infers and checks `(let f = id in f) 0 Level 0` at `Level`. It can also check a returned function as a higher-rank argument. The core checker is unchanged.

For inference, [infer-let](../src/Agda/Core/Metatheory/PolyLevels.agda) takes exact certificates for the binding and body, plus formation of the substituted result. If the body has type B in the extended context, the whole expression has type B[u/x]. For checking, `check-let` weakens the expected type under the binder, then proves that substituting the binding back into that weakened type restores the target. This permits a bare lambda in checking mode.

The number of arguments can change during substitution. Consider

```text
let A = Level → Level in (λ x → x : A → A)
```

The body exposes one arrow. The result exposes two, with type `(Level → Level) → Level → Level`. [tracks-let](../src/Agda/Core/Metatheory/PolyRecognitionComplete.agda) recovers the substituted type and its arrow count whenever both subterms are tracked and that type belongs to `Poly`. Given a tracked arrow and a recognized argument offer, `tracked-application` preserves the checker's inference result at any fuel, including failure.

[PolyLetAudit](../src/Agda/Core/Metatheory/PolyLetAudit.agda) checks both applications, dependent substitution, higher-rank use, bad arguments, incompatible targets and exhausted fuel. [PolyLevelsAudit](../src/Agda/Core/Metatheory/PolyLevelsAudit.agda) now also certifies `id ((let f = id in f) 0 Level 0)`.

### Weakening for returned functions

A level argument may occur in a later type under additional binders. [PolyMobility](../src/Agda/Core/Metatheory/PolyMobility.agda) reconstructs the typing in any weakened context. For a dependent let it keeps the definition in the weakened body context, then commutes weakening with substitution as the binder closes. [PolyLevels](../src/Agda/Core/Metatheory/PolyLevels.agda) pairs this evidence with exact inference or checking. A let checked against a function domain receives the weakened domain as its target.

[PolyMovingComplete](../src/Agda/Core/Metatheory/PolyMovingComplete.agda) proves that a let whose binding and body have mobile inference witnesses preserves recognition when its substituted type is in `Poly`. Applications extend the proof for codes, ready bodies and other recognized arguments while their substituted types remain in that family. If the result is a level, `returned-complete` recovers the original inference result at every fuel for an enclosing tracked function taking a level.

For `k = (let f = id in f) 0 Level 0`, the audit checks that `id (suc k) (Set k) Level` retains `Set k` as its inferred type. Separate examples exercise rebinding, an extra arrow exposed by substitution, a higher-rank let argument and exhausted fuel. This does not establish weakening for arbitrary checker output. Intermediate result types need formation evidence. The following construction supplies it for computed level substitutions.

### Computed levels in intermediate function types

Consider a level computation `k = let t = 0 in t` and the partially applied identity

```text
f = let l = k in id l
f : (A : Set k) → A → A
```

The level expression grammar excludes lets, so recognizing the displayed type directly fails. The type before substitution uses a variable and belongs to the grammar. [PolyResidual](../src/Agda/Core/Metatheory/PolyResidual.agda) defines `Stable Γ B n` as evidence that after any weakening of Γ the weakened B is formed and supports the remaining n declared arguments. The proof weakens each entry of the substitution environment, instantiates the original family and transports the result along commutation of weakening with substitution. For a let, the image of the bound term extends the identity environment. For an application, `apply-stable` advances the remaining telescope under every weakening.

[PolyRecognition](../src/Agda/Core/Metatheory/PolyRecognition.agda) first attempts to count arrows after substitution, retaining any extra arrows it discovers. If that fails for a computed level with the required typing evidence, `close-result` uses the family in the let context. [tracks-residual](../src/Agda/Core/Metatheory/PolyRecognitionComplete.agda) preserves the exact substituted type and the source argument count in this case.

[PolyResidualAudit](../src/Agda/Core/Metatheory/PolyResidualAudit.agda) checks the syntax miss, the exact intermediate type, weakening evidence for the let and direct application, and inference and checking of `f Level 0`. Inference retains `El (STyp k) TLevel`. Checking at `levelType` succeeds by conversion. The audit distinguishes exhausted fuel and an invalid value from missing recognition. Automatic recovery still needs a recognized source family and suitable evidence for the argument.

### Reusing a dependent application as a level

For the computed level k and function f above, the call `f Level 0` infers the type `El (STyp k) TLevel`. An enclosing call can check that result at `levelType` using conversion. [PolyMobileChain](../src/Agda/Core/Metatheory/PolyMobileChain.agda) extracts the conversion from a successful worker check and weakens it alongside the typing.

The predicate `Run Γ u A n` states that successful inference recovers A exactly, certifies the worker derivation, supplies a typing in every weakened context and preserves the remaining n declared arguments. For each application, `consume` takes a witness for the next argument. It obtains formation of the argument type from the remaining telescope in each context and uses the argument's image to instantiate the codomain. The proof can repeat for as many declared arguments as the witnesses support. It does not require the intermediate types to be recognized syntactically.

[PolyMovingComplete](../src/Agda/Core/Metatheory/PolyMovingComplete.agda) connects this proof to recognition. `follow-application` consumes one argument, `follow-level` exposes its result to a level check and `follow-complete` preserves the worker outcome for a tracked outer call at every fuel. The successor and maximum lemmas allow further level computations. This is conditional coverage. Finding a starting telescope and constructing each argument witness remain requirements.

[PolyResidualAudit](../src/Agda/Core/Metatheory/PolyResidualAudit.agda) exercises a completed call reused as a level, a second nested call, successor and maximum inside a universe, incompatible levels and exhausted fuel. The checker itself is unchanged.

### Let bindings whose evidence comes from inference

Suppose `k` computes zero and the binding `partial-id` has the inferred type `(A : Set k) → A → A`. The wrapper can now check

```text
let f = partial-id in f Level 0
```

at `Level` and use the entire let as a level argument. The local lookup type can contain a computation that the family grammar cannot recognize. [PolyRunLet](../src/Agda/Core/Metatheory/PolyRunLet.agda) waits for successful inference of the binding, then passes the resulting formation and application evidence to the body proof. Weakening this evidence under the new definition provides a typing for the variable, even after further context extensions. The proof for a body that returns the variable directly uses substitution after weakening to recover the exact original type and argument count.

[PolyMovingComplete](../src/Agda/Core/Metatheory/PolyMovingComplete.agda) proves recognition of the local variable, extension by supported arguments and acceptance by the level recognizer. These compose with the existing result agreement theorem for the enclosing call. Separately, `convert-run` extends the argument path to ordinary terms with a recognized run and the required type formation evidence. This includes a polymorphic identity application computing a type that serves as a later function domain.

[PolyRunLetAudit](../src/Agda/Core/Metatheory/PolyRunLetAudit.agda) checks exact rebinding, level arithmetic, local function use, dependent arguments, invalid values and fuel exhaustion. It now certifies standalone inference of the displayed let, preserving its stored universe level. The checking proof uses the expected type from the outer context. Inference needs formation of the substituted result in that context.

### Standalone inference after a local call

With `k = let t = 0 in t` and `partial-id = let l = k in id l`, the result of `let f = partial-id in f Level 0` is exactly `El (STyp k) TLevel`. The conversion to `levelType` is needed only for a later check. The formation proof for the inferred result must live outside the definition of f.

[PolyRecognition](../src/Agda/Core/Metatheory/PolyRecognition.agda) now passes the binding's evidence to local applications during inference. It first tries to recover the substituted type's full argument count. For a level binding it can instead instantiate the original family in the body context when the worker supplies the binding's typing under weakening. [escape-level](../src/Agda/Core/Metatheory/PolyMovingComplete.agda) proves this path succeeds for every recognized source family, independently of the search budget.

For other supported types `El (STyp l) v`, [PolyEscape](../src/Agda/Core/Metatheory/PolyEscape.agda) checks l at Level and v at Set l in the outer context. The level typing and the type image together give formation under every weakening. The lemma `recheck-hit` proves that with the required recognition witnesses, two successful checks suffice. This last path proves formation with zero tracked arguments. It uses a separate search budget of 48. Exhaustion leaves the expression unrecognized by this path. The original worker still uses its caller's budget.

[PolyEscapeAudit](../src/Agda/Core/Metatheory/PolyEscapeAudit.agda) separates a failed outer search, an incompatible stored sort, a bad value and an exhausted worker. The second positive example binds the successor of a local call, returns an identity function with two remaining arguments and applies both. General substitution of arbitrary conversion derivations remains open.

### Applying a function after leaving a let

Consider `(let f = partial-id in f Level) 0` with the computed level k above. The worker already accepts this expression. The certificate for the intermediate result must retain the arrow from Level to Level, including the stored sort `STyp k`. A proof that the intermediate type is well formed on its own does not license the next application.

[PolyReplay](../src/Agda/Core/Metatheory/PolyReplay.agda) pairs a worker certificate inside the let with stability of the substituted type outside it. Both carry the same remaining argument count. At the bound variable, substituting into the weakened type recovers the original type. For each application, `advance` consumes the inner argument and uses the outer domain's formation proof to obtain an image of the substituted argument. Commutation of substitution with top substitution aligns the two resulting codomains. Closing the let keeps the resulting count.

[PolyMovingComplete](../src/Agda/Core/Metatheory/PolyMovingComplete.agda) proves recognition at the variable and after each application given successful inner supply and outer image search. [PolyRecognition](../src/Agda/Core/Metatheory/PolyRecognition.agda) attempts this path after earlier routes miss. It covers application chains headed by the current binding. Outer checks use the separate 48-unit search budget. The proof does not give unrestricted substitution for conversion or completeness for every worker success.

[PolyReplayAudit](../src/Agda/Core/Metatheory/PolyReplayAudit.agda) compares applying the type argument inside and outside the let. Both placements preserve the exact stored result. It also checks a wrong universe, a wrong final argument, an unrelated head and exhausted worker fuel.

### Universe levels in explicit annotations

[AnnotationValidity](../src/Agda/Core/Metatheory/AnnotationValidity.agda) recovers `WfSort Γ (typeSort a)` and `WfType Γ a` from any typing of `TAnn u a`, even through outer conversions. The first premise of `TyAnn` checks the level expression in `Set`, `Prop` or `SSet` at `Level`. Infinite sorts carry a natural number tag and use zero as a uniform trivial witness. The new premise participates in weakening, substitution, certificate traversal, erasure and completeness. The latter accounts for its own recursive budget and conversion sites.

[SortValidityAudit](../src/Agda/Core/Metatheory/SortValidityAudit.agda) uses a checked signature and the empty context. Set `l = let unused = result in 0` where `BranchAudit.untypable` rules out any typing for `result`. Write `bad = El (STyp l) TLevel`. Conversion reduces the unused let away when comparing universe levels. The original annotation `TAnn TLZero bad` has no raw typing after the repair. Checking at any type and inference both fail at all budgets. Replacing the unused value by zero makes both calls succeed.

### Caller-supplied expected types

Checking against a type supplied by the caller bypasses the explicit annotation rule. Inference can also obtain a type from a context entry. Both paths use `checkFormationF` to type the original level expression at `Level` before checking the type against its declared sort. This order matters because conversion can erase the unused right-hand side of a let.

In [Regularity](../src/Agda/Core/Metatheory/Regularity.agda), `checked-formation` and `inferred-formation` derive `WfSort Γ (typeSort a) × WfType Γ a` from a successful run. These results concern the outer type. A proof for every intermediate judgment would also have to follow each recursive worker call.

[ExpectedSortAudit](../src/Agda/Core/Metatheory/ExpectedSortAudit.agda) proves that in the empty context no term checks against `bad` or infers it at any budget. Replacing the ill-typed binding by zero restores direct checking at fuel 20. The extracted tests exercise checking and variable lookup with both bindings.

### Function domains under infinite sorts

The sort of a dependent function can discard one of its component levels. For example, `(x : A) → Setω` has sort `SInf 1` when `A` has a finite level. A well-formed result sort alone gives no evidence that the level of `A` is a valid term.

`TyPi` and `inferPiF` now require four proofs in order. The first two type the original domain and codomain levels at `Level`. The next two check the domain and codomain at their declared sorts. Both codomain checks use the context extended by the domain. [AnnotationValidity.pi-valid](../src/Agda/Core/Metatheory/AnnotationValidity.agda) recovers both `WfSort` and `WfType` for each component through arbitrary outer casts. Recursive certification traverses all four premises. Completeness combines four fuel thresholds and tracks the corresponding conversion sites.

[PiSortAudit](../src/Agda/Core/Metatheory/PiSortAudit.agda) excludes an invalid domain under an infinite codomain and an invalid codomain under an infinite domain. Neither expression has a raw typing at any type. Public checking and inference reject both at every fuel budget. The audit also accepts a reducible level with a well-typed unused binding and a codomain whose level refers to the bound variable.

The extracted `TyPi` proof format changed. Regenerate extracted sources and any stored certificates. Both Haskell verification paths replay all four premises. Universe reflection checks the two sorts when constructing `tokPi` and translates those witnesses into the two level proofs.

### Reusable proof interfaces

See the [proof reuse guide](proof-reuse.md) for what to supply when adding a substitution interpretation, a derivation property, a logical relation, a unification trace, a recursive postcondition or a compiler target. The two existing substitution interpretations share one environment construction. The two termination interpreters for mixed arities share one accessibility proof. The two supported backend targets consume a common theorem about erased observations.

For a fixed pair of unification traces, [BranchFactor.Compare](../src/Agda/Core/Metatheory/BranchFactor.agda) computes the only possible exact factor in any target scope. Its `complete` theorem obtains the reconstruction and typing obligations from any typed factor satisfying the same equation. Its `build` theorem produces a square from those obligations. The open test in LocalSubstitutionAudit retains a free variable while the trace changes from a solution to a deletion. With both traces given, `synthesize` now attempts exact reconstruction and image checking. It can fail on valid inputs. For automatic selection, LocalSearch invokes the existing unifier on the target equations.

[SubstitutionImages](../src/Agda/Core/Metatheory/SubstitutionImages.agda) proves `Fits Δ Γ σ → CtxSubst σ Γ Δ` for arbitrary contexts. Each image needs typing stable under weakening at its instantiated type. Let images must agree with their instantiated definitions. [SubstitutionSearch](../src/Agda/Core/Metatheory/SubstitutionSearch.agda) checks these conditions conservatively. [DirectInspection](../src/Agda/Core/Metatheory/DirectInspection.agda) decides the exact directness predicate for each supplied derivation. Ordinary and reduction-based cases can now serve as images. Branches using unification or a conflict trace still lack directness. [ProofAutomation](../src/Agda/Core/Metatheory/ProofAutomation.agda) builds evidence in Agda proofs, including for dependent field telescopes. See the [usage examples](proof-reuse.md#building-substitution-evidence).

[WeakeningImages](../src/Agda/Core/Metatheory/WeakeningImages.agda) captures the exact obligation for adding an ordinary variable to a typed substitution. Given a typed prefix, `extend` suffices to add a stable image and `newest` recovers stability from any such extension. For a let, `define-as` requires the definition equation as well. The [audit](../src/Agda/Core/Metatheory/WeakeningImagesAudit.agda) supplies local evidence for the indexed case across arbitrary weakenings. The same source derivation fails directness. The syntax-only search still decides directness and a separate proof supplies the broader stability witness.

[FreshSolution.Field](../src/Agda/Core/Metatheory/FreshSolution.agda) constructs a source trace and replays its equation after lifting any typed substitution through the newest variable. The single non-Prop equation may put that variable on either side. Its solution may mention the entire older context. The target trace returns exactly the substituted solution and leaves the ambient substitution as the typed factor. Weakening follows by specialization. A separate deletion lemma handles a substitution that already supplies the solution. This result certifies declarative traces for this family. It does not assert that the executable unifier chooses them or solve arbitrary sequences of equations.

[TraceComposition](../src/Agda/Core/Metatheory/TraceComposition.agda) proves that appending any two compatible unification traces induces the composition of their substitutions. The proof accounts for the identity and final-step optimizations. Given replay proofs for adjacent segments, `chain` composes their exact equations. The `prepend` theorem reuses the typed factor of a solved suffix.

[DependentReplay](../src/Agda/Core/Metatheory/DependentReplay.agda) constructs the prefix proof for a newest-variable solution with a remaining dependent telescope. [TraceCompositionAudit](../src/Agda/Core/Metatheory/TraceCompositionAudit.agda) transports the original two-step computed-index case into an extended context with an explicit older-variable prefix. With newest-first binder order, the audit derives both steps for arbitrary ambient contexts. These results leave automatic prefix construction for general traces open.

### Substitution with local evidence

Given a derivation `h : Γ ⊢ u ∶ a`, [TyTerm-local](../src/Agda/Core/Metatheory/LocalSubstitution.agda) takes a typed substitution `CtxSubst σ Γ Δ` and evidence `NeedsTerm σ Δ h`. It produces `Δ ⊢ substTerm σ u ∶ substType σ a`. Mutual induction covers terms, argument lists, individual branches and branch lists. It lifts σ under binders, into the motive and through field telescopes. No global conversion or open unification assumption occurs in the statement. This is a raw typing theorem. The older unrestricted claim remains blocked.

* For a cast, transport a supported comparison, show that the substituted types coincide, or use a supported sort comparison and a common reduct. A structural chain with one terminating substituted endpoint also suffices. The `rechecked` alternative records that the existing converter returned a proof for the substituted types in the target context. This only establishes conversion for that instance.
* Ordinary and reduction-based branches recurse on their bodies. Reduction-based absurdity reuses the scrutinee reduction. An open conflict needs a conflict trace for the target equations.
* For a unified branch, let δ extend σ through the fields, τ solve the original equations, and υ solve the new ones. A typed substitution ρ between refined contexts must satisfy `composeSubst τ ρ ≡ composeSubst δ υ`. This equality transports the body and its dependent return type together. Recursion handles the original refined derivation at ρ. The equality is sufficient and can be stronger than typed equality of individual terms.

[LocalEvidence](../src/Agda/Core/Metatheory/LocalEvidence.agda) builds units, pairs, reflexive equalities and structurally supported casts by Agda instance search. For transparent derivations, `persistent h (λ _ → auto)` can establish validity under all typed substitutions. Search can get stuck on opaque terms or residual obligations. [LocalSearch](../src/Agda/Core/Metatheory/LocalSearch.agda) can also attempt these obligations given the source derivation and substitution. A single traversal in LocalSubstitution computes both the proof type and the search procedure. When unification solves the target equations, BranchFactor checks exact reconstruction and image typing before search enters the refined body. An absurd branch needs a certified conflict. Stuck outcomes supply neither proof. The search is partial and uses the existing typing rules. [LocalContraction](../src/Agda/Core/Metatheory/LocalContraction.agda) gives open beta and zeta substitution for weakening-stable arguments and bodies with the corresponding local evidence.

### Automatic discharge after specialization

[ReplayImages.replay-images](../src/Agda/Core/Metatheory/ReplayImages.agda) takes a derivation, a target context, a substitution and a fuel budget. Success supplies intrinsic typing under every further environment respecting the target equations. Search checks each image against its declared type after applying the preceding images. At a let binder it also checks literal agreement with the instantiated definition. The resulting mapping preserves equations and extends every future environment, even when no identity environment for the target is supplied.

[ReplayDischarge.after](../src/Agda/Core/Metatheory/ReplayDischarge.agda) first tries structural transport. Otherwise it specializes the pending obligation of a supported cast chain, reduces its shared term and checks that the resulting head survives further substitution. A neutral variable alone cannot discharge this obligation. For a fixed obligation with a run to a stable head, `complete` proves success of `finish` at every budget at least as large as the witnessed run. Image checking and cast recovery have separate conditions.

[ReplayDischargeAudit](../src/Agda/Core/Metatheory/ReplayDischargeAudit.agda) checks a three-cast derivation with a type variable replaced by an annotated Level and a value replaced by an ambient variable. The resulting proof can be instantiated again at zero. Negative tests cover insufficient fuel, a neutral head, an ill-typed image and a well-typed image that violates its let equation.

### Uniform replay of intrinsic casts

[UniformReplay](../src/Agda/Core/Metatheory/UniformReplay.agda) turns a supported chain of casts into a single reduction obligation. For every environment σ from Γ to Δ respecting the local equations, `Under Γ t a b` takes any completed reduction of σ(t) and returns intrinsic typing of σ(a) at σ(b). The first replay step selects t. Each later step transfers the completed run from its source to its target using ReductionReplay.transfer. Adjacent casts can expose different intermediate terms. Each cast separately requires sort transport and formation of its target.

There are two ways to finish. Supply `Ready Γ t` for all environments, or specialize the obligation along an equation-preserving substitution whose images are stable under further substitution. Specialization can be repeated. In [UniformReplayAudit](../src/Agda/Core/Metatheory/UniformReplayAudit.agda), a variable A becomes an annotated Level. That expression reduces uniformly, so the specialized typing holds under every further environment without assuming normalization of arbitrary type variables.

The audit also recovers three successive casts through A with one pending run. When the target returns to the original type, its stable inhabitant supplies formation after literal comparison of the entire type. Both a mismatched universe and an invalid annotation fail recovery. The search is partial and requires a supported reduction path at each subsequent step.

### Replaying casts through a shared reduct

Suppose the two sides reduce to the same variable A. After substitution, σ(A) may itself compute. LocalSearch.pivot reads the reductions on either side of a type comparison and builds two continuations. Given the equations of the typed substitution, each continuation turns a completed run of σ(A) into a run of its endpoint with the same result. The shared term can be arbitrary. The search checks sort transport separately and runs the shared term once. LocalSubstitution.convert supplies the equations when consuming the certificate.

LocalSearch.replay-ok proves eventual success given successful sort and pivot inspection and a completed reduction of the substituted shared term. The bound comes from that reduction alone. The solver tries structural transport first and retains convertType as a fallback. This is a local result for one substitution. Uniform stability still requires evidence across all environments.

In LocalSubstitutionAudit, A becomes an annotated Level. At fuel 2 the solver succeeds while convertType fails on the same types. A second comparison puts an annotation and a let on opposite sides. These are fuel tests for erased proof search, with no claim about production checker speed.

[LocalSubstitutionAudit](../src/Agda/Core/Metatheory/LocalSubstitutionAudit.agda) exercises all five branch rules. In the example from BranchAudit, the original trace solves x = no. Substituting no changes the target trace to deletion. Substituting yes cannot satisfy the obligations, by the existing impossibility theorem. The audit also proves persistence for a case nested inside a lambda and let, and for a cast through a local type alias. These results leave unrestricted subject reduction and automatic certification of arbitrary worker runs open.

### Structural substitution

[IntrinsicSpines](../src/Agda/Core/Metatheory/IntrinsicSpines.agda) proves two separate results for any length of dependent telescope. `transport-spine` transports a source argument list with pointwise stability proofs. `instantiate` extends a let-respecting intrinsic environment with an already certified target argument list. The latter requires no future stability of those arguments. `specialize-body` applies this to a stable open body.

[IntrinsicConstructors](../src/Agda/Core/Metatheory/IntrinsicConstructors.agda) reconstructs the type of a constructor application. Parameters instantiate the declaration context, fields instantiate its extension, and the index proof is transported through both. The weakened index telescope loses exactly the field extension. Both records and datatypes require a stable declaration sort. Indexed constructors also require typed, stable index expressions in the original declaration context. These premises are shared across uses. The result type’s formation is derived.

[StructuralSubstitution](../src/Agda/Core/Metatheory/StructuralSubstitution.agda) recursively derives intrinsic stability from a raw typing derivation and `Supports`. It covers variables, levels, universes, primitives, literals, annotations, data and record types and constructors, definitions with formation evidence, dependent applications and supported casts. The depth counts typing nodes, including hidden parameter derivations. Lambda and Pi introduction, lets, case splits and projections remain outside this predicate. The separate let-law and contraction theorems remain available. No theorem here asserts that every checker result satisfies `Supports`.

[IntrinsicSpineAudit](../src/Agda/Core/Metatheory/IntrinsicSpineAudit.agda) checks a signature with `k (x y : A) : D A x`. After specializing A to Level, arbitrary intrinsically typed x and y in any target context yield a result at index x. The checker accepts the expected index, rejects a different one and accepts the corresponding swapped example. A nullary record with a malformed hidden type parameter has a raw derivation but cannot satisfy `Supports` at any depth.

### Head preservation in open contexts

[ConversionHeads](../src/Agda/Core/Metatheory/ConversionHeads.agda) proves that a raw type term comparison survives weak-head reduction of either or both endpoints in the same context. Determinism identifies competing runs. In the neutral case each side reduces to itself, even when the arguments differ. This gives `preserve` for sorts, Level, primitive types, functions with their quantity, datatypes and records. The theorem needs a head observation on the left. It makes no termination claim for arbitrary inputs.

`spine` supplies the canonical form premise for every raw typing derivation. The former closed and structural interfaces now call it. [IntrinsicSpineAudit](../src/Agda/Core/Metatheory/IntrinsicSpineAudit.agda) excludes a universe typing for level zero in an arbitrary context. [TypedErasure](../src/Agda/Core/Metatheory/TypedErasure.agda) uses head preservation directly for its canonical form calls. Other erasure steps still depend on inversion hypotheses.

[TypedCastHeads](../src/Agda/Core/Metatheory/TypedCastHeads.agda) follows a known head from the synthesized type of a certified derivation to its final type. For functions, `Pi.recover` retains each domain comparison and each dependent codomain comparison under the preceding domain. [TypedCastHeadsAudit](../src/Agda/Core/Metatheory/TypedCastHeadsAudit.agda) checks a two-step chain through an annotation on a dependent function type.

[ApplyCastPath](../src/Agda/Core/Metatheory/ApplyCastPath.agda) transports a weakening-stable argument and an already typed result along this path. Each edge needs a local cast at the actual argument for the dependent codomain. The solver can supply these casts when its checks succeed. Instantiation commutes with binder renaming even when the argument is open. The audit applies this to level zero under a renamed binder.

Changing the context by substitution can still turn a neutral function into a lambda. This proof supplies neither unrestricted conversion substitution nor transitivity.

### Beta reduction through function casts

[CastBeta.At.contract](../src/Agda/Core/Metatheory/CastBeta.agda) consumes a typing derivation for an application with a syntactic lambda as its operator. On success it constructs a typing derivation for the substituted body at the original application type, including outer casts. The context can be open. It traverses casts on the function, retaining a proof of reduction to a product and a function that consumes the actual argument typing. At each product comparison the argument travels backwards through the domain. The contracted body travels forwards through the instantiated codomain.

[ReverseDomain](../src/Agda/Core/Metatheory/ReverseDomain.agda) reverses recorded reductions, sort comparisons, reflexivity, Level and matching primitive heads. For a dependent product it reverses the domain and builds a reusable reverse comparison of the codomain. Other heads can use syntactic equality. If structural replay fails, the solver tries rebuilding neutral comparisons at the target types before requesting a fresh reverse comparison. Local substitution still needs successful body and codomain checks. The automatic wrapper checks direct weakening evidence for the argument. The lower-level `beta` accepts a supplied weakening-stability proof and an observed function head.

[CastBetaAudit](../src/Agda/Core/Metatheory/CastBetaAudit.agda) contracts the polymorphic identity applied to a free type B, preserving an annotated B → B through a computed product, a domain cast and binder renaming. Recorded evidence suffices at zero checker fuel. Nested domains, a product inside a codomain and a higher-order beta step now succeed at zero as well. The bare-variable comparison succeeds by replay at zero, even though a direct converter call fails at the same budget. This is conditional preservation for beta reduction. It leaves general conversion symmetry and arbitrary reduction steps open.

### Reversing dependent function comparisons

A forward product comparison checks the codomains under the left binder. A reverse comparison must instead use the right binder. [EquationConversion.rebind](../src/Agda/Core/Metatheory/EquationConversion.agda) lifts an equation-preserving substitution through ordinary binders with different names and domains. Neither fresh variable has a local definition. The lifted substitution preserves older equations. This is a statement about local definitions alone. Typing an arbitrary substituted term still requires separate evidence.

[ReverseDomain.portable](../src/Agda/Core/Metatheory/ReverseDomain.agda) takes a forward comparison. A successful result provides the reverse comparison under every substitution preserving those equations. `switch` composes the binder renaming with the eventual substitution and cancels the paired renamings. `function` assembles the reversed product. Recursion can therefore cross multiple binders without inspecting proof terms produced by earlier transports. Supported reductions must have stable heads in the portable fragment. The outer `replay` only requires portability where the context changes.

### Completed reductions under binder renaming

[NeutralImages.preserve](../src/Agda/Core/Metatheory/NeutralImages.agda) transports every successful weak-head reduction under a substitution satisfying two premises. Local definitions must be inlined or retained with their equations. Each variable without a local definition must map to a variable without one. Names and positions may change. The second premise is closed under identity, composition and lifting across ordinary binders of different names and domains.

The proof simulates the source run and establishes that its last machine state stays stuck. In particular a pending elimination cannot fire on a variable image. Reading the state back gives the substituted answer. The theorem requires a completed source run and makes no normalization claim.

The two instances of `EquationConversion.Transport` share the rules for levels, sorts, types, heads, terms and spines. `ReverseDomain.Rename` uses the stronger environment only where a product comparison changes binders. [CastBetaAudit](../src/Agda/Core/Metatheory/CastBetaAudit.agda) verifies both the original example and one with changed binder names and domains. [NeutralImagesAudit](../src/Agda/Core/Metatheory/NeutralImagesAudit.agda) checks a local closure with a pending argument, a dependent universe comparison, and exclusion of the substitution sending a free function to the identity lambda.

### Rebuilding neutral comparisons after rebinding

[ReverseDomain.Target](../src/Agda/Core/Metatheory/ReverseDomain.agda) reconstructs the inferred type as it reverses a neutral comparison. If the new prefix has type `(x : D) → E`, comparing `f v` with `f u` requires a comparison of `v` with `u` at `D` and returns `E[v/x]`. Both the prefix type and the argument used for instantiation can change. A projection similarly requires a matching record head and computes its result from the new receiver and parameters.

[NeutralReplayAudit](../src/Agda/Core/Metatheory/NeutralReplayAudit.agda) checks a family sending each level ℓ to a type in Set ℓ. Reversing the applications to zero and max(zero, zero) gives the latter universe index. After rebinding the family to a function from levels to levels the result is Level. Rebinding it to a level makes the application fail. Reversal under a renamed binder succeeds at zero converter fuel where direct conversion fails.

For a case, replay recovers the datatype, parameters and indices from the rebuilt scrutinee. It checks datatype identity and uses the new parameters to instantiate the index and constructor field telescopes. The same binder lemma handles product codomains and motives. Each ordinary branch is compared at the result type computed from the new left motive. Absurd branches retain their shape. The final type instantiates that motive with the new scrutinee and indices.

[CaseReplayAudit](../src/Agda/Core/Metatheory/CaseReplayAudit.agda) changes the index from zero to its successor and renames both binders. The reversed comparison preserves the new left annotation and the new index. The test checks both endpoints independently with the ordinary checker. Replay uses zero additional fuel for this example and rejects both Level and a distinct datatype with the same index telescope.

This is a partial procedure producing evidence on success. The converter can still be needed for motive and argument comparisons and to expose a computed head. General symmetry and algorithmic completeness remain open.

### A fuel-independent guarantee for reverse conversion

[ReplaySuccess.backward-ok](../src/Agda/Core/Metatheory/ReplaySuccess.agda) proves that for a forward derivation `p : Γ ⊢ A ≅ᵀ B` satisfying `Guaranteed p`, every checker environment ρ admits a derivation `q : Γ ⊢ B ≅ᵀ A` with `runTCM (backward p) ρ ≡ Right q`. The hypothesis is structural. It contains no successful solver calls, fuel choices or reverse derivations.

The proof follows nested products through the same change of binder as the algorithm. It permits recorded reductions on either side, reflexivity, Level, sort arithmetic without neutral inequality leaves, and variable or definition heads with arbitrarily many applications. Each target prefix must have an exposed product type. The proof predicts the dependent result by substituting the new left argument and checks the next prefix against this result. Arguments can themselves contain such spines. Proof irrelevance requires a proposition in the target.

[NeutralReplayAudit.all-budgets](../src/Agda/Core/Metatheory/NeutralReplayAudit.agda) instantiates the theorem with different binder names and distinct level arguments. Computed products, projections and cases can succeed operationally but are outside this sufficient condition. The following result derives compatibility for a restricted class of typing derivations.

### Deriving replay compatibility from typing

[TypedReplay.backward](../src/Agda/Core/Metatheory/TypedReplay.agda) takes a forward comparison in `Fragment` and a typing derivation for the right endpoint satisfying `Surface`. It guarantees a reverse comparison at every checker budget. A caller no longer needs to supply lookup equations, application domains or dependent results. Inverting the right application typing gives exactly the target product and the argument used for instantiation. Inverting a product formation derivation gives the two component typings. Cancellation of the paired binder renamings puts the codomain derivation in the context required for replay.

Outer conversions can be discarded because the theorem only needs some type for the right endpoint. In the zero-budget fragment, internal casts must preserve the type exactly or expose the same visible product head. The checker inserts a reduction cast for functions even at a visible product. Determinism proves that this cast preserves the product. Recorded argument type reductions are handled by replaying the inner evidence at the actual target domain, with fresh checking still available on failure.

The comparison fragment permits reflexivity, nested products, supported sorts, left reductions, right reductions with unchanged endpoints and neutral applications. Arguments include nested neutral comparisons and arithmetic comparisons whose right endpoint introduces a level. The direct typing condition still excludes casts that genuinely change internal types. Projections, cases and general typed symmetry remain outside this theorem.

[NeutralReplayAudit](../src/Agda/Core/Metatheory/NeutralReplayAudit.agda) obtains both the comparison and target typing from the ordinary checker at fuel 32. Preparing the certificate once proves reverse success at every budget, including zero. A type annotation hiding a product fails the internal cast test and is accepted as an outer conversion.

### Reverse conversion with computed function types

[TypedReplay.replay-above](../src/Agda/Core/Metatheory/TypedReplay.agda) extends the preceding guarantee to checker casts that expose a product by reduction. Given a forward comparison `p` and a typing derivation `d` for the right endpoint, if `plan p d` returns a certificate then `backward p` returns reverse evidence in every environment with at least `threshold d` fuel. Preparing a certificate does not invoke reverse conversion.

The application rule uses the type before the function cast to reconstruct the prefix. A separate witness shows that this type exposes the product used by the typing derivation. [ReplayExposure.trim](../src/Agda/Core/Metatheory/ReplayExposure.agda) follows a completed reduction, counting one unit per transition and one for the final observation. Monotonicity transfers the resulting equation to larger budgets. A syntactically visible product costs zero. Independent reductions share a reader environment, so the bound combines their costs by maximum.

[NeutralReplayAudit](../src/Agda/Core/Metatheory/NeutralReplayAudit.agda) uses forward checking at fuel 32. One hidden function needs two units, with failure at zero and one. A chain with costs two and three succeeds from three onward and fails at two. These checks do not imply global minimality. The theorem still requires a supported comparison and successful certificate preparation. It does not cover arbitrary casts between different product domains.

### From Core typing to numeric evaluation

[TypedLevelEvaluation](../src/Agda/Core/Metatheory/TypedLevelEvaluation.agda) extracts a local level program from a Core typing derivation. It handles variables, zero, successor, maximum, lambdas, applications, lets, annotations and casts. It records function structure and checks that variable lookup, casts and dependent instantiation preserve that structure. The computational part excludes global references. The extracted derivation itself establishes the local typing judgment.

[LevelTermination.Model](../src/Agda/Core/Metatheory/LevelTermination.agda) shares the interpretation of higher-order functions between two observations at ground type. The original observation gives evaluation and a depth bound, allowing opaque leaves. The numeric observation requires zero, successor or maximum with numeric subexpressions. It retains a proof of evaluation to that head. This supplies both the lambda exposure needed for application and the numeric heights needed for comparison.

Given two closed typings at Level, `classify` returns one of three outcomes. Outside the recognized fragment it returns `Nothing`. Equal heights yield a threshold for successful term comparison at every sufficiently large environment and recursion budget. Unequal heights refute declarative conversion using numeric soundness. For a neutral application substituted into the empty context at Level, `At.recover` derives the frame steps, both evaluations and the answer comparison from supported endpoint typings, or refutes conversion of the images.

[TypedLevelEvaluationAudit](../src/Agda/Core/Metatheory/TypedLevelEvaluationAudit.agda) obtains the typing of a higher-order application from the checker. Applying successor twice to zero converts to two and cannot convert to one. The nested identity application also receives a recovery bound without supplied runs or inequalities. These results concern weak-head evaluation and numeric comparison in a closed fragment. They leave termination of arbitrary typed terms and general strong normalization open.

### Checked global level functions

[GlobalLevelFunctions](../src/Agda/Core/Metatheory/GlobalLevelFunctions.agda) interprets applications in level-only and mixed contexts. At a global head it obtains the closed body typing from the full signature. It recognizes that body at the requested simple shape and transfers its interpretation across one delta step. A function supplies both a reduction to a lambda and an action on every interpreted argument. Consequently a partially applied function may itself be passed to another function.

The shared program syntax indexes global evidence by simple shape. The numeric proof specializes this to `Ground`, which has a constructor only at Level. The open interpreter can instead supply a function action. The same recognizer checks the caller and all reached bodies, including references under binders. It checks shapes at conversion and after dependent instantiation.

`At.descend` follows computational dependencies in either declaration order. Each path starts with one slot per signature entry and consumes one per definition. Sibling branches inherit the same remaining slots and active set. They can reuse a definition. The theorem `reject-active` proves that revisiting a name on the current path yields `Nothing`. Axioms, exhausted slots and unsupported code also yield no decision. The bound controls proof construction only. It does not bound machine evaluation. Success proves the interpretation at the requested shape. Completeness for every acyclic signature and termination of recursive functions remain open.

On success, `At.classify` returns the conversion decision and a threshold above which the symbolic search always returns a decision. Every variable leaf is declared at Level by induction on the target context. `At.recover` takes the substituted endpoint typings, substitution equations, source neutral comparison and result type exposure. It derives both lambda exposures and both trees, yielding the recovery decision and eventual search success. `At.recover-source` accepts the original typings and a context substitution instead. It interprets only the images demanded by free occurrences. The search threshold concerns discovery of evidence. A positive decision separately supplies the production checker bound.

[GlobalLevelFunctionAudit](../src/Agda/Core/Metatheory/GlobalLevelFunctionAudit.agda) checks a higher-order iterator and successor in one raw signature. It proves that twice inc i converts to suc (suc i), refutes conversion to suc i and derives eventual discovery. It also checks recovery after replacing a neutral function by twice inc and verifies that an axiom yields no decision. A further test defines four using two calls to double, which applies twice to inc. It checks both declaration directions, shared dependencies, recovery from source typings, a transitive axiom and a simulated back edge.

### Inferring local comparison budgets

[LevelLookupBudget](../src/Agda/Core/Metatheory/LevelLookupBudget.agda) lifts an eventual success proof for each requested variable to the whole interpreted program. The required evidence follows the existing `Needs` predicate. Variables bound by a lambda or let are discharged locally. Applications, maxima and lets combine their children’s thresholds by maximum. Unused context entries contribute no obligation.

[MixedLevelBudget](../src/Agda/Core/Metatheory/MixedLevelBudget.agda) instantiates this result with a declaration exposing Level and a finite tree with declared leaves per used variable. `At.spine-ok` gives a threshold for mixed evaluation. `At.compare-levels-ok` gives one for the two-sided decision at literal Level. At every larger budget that comparison returns either eventual production checker success or a refutation. The threshold is sufficient and need not be minimal. This theorem concerns `compare-levels`, which does not request the separate direct-search certificate of `Mixed.classify`.

`At.certify` tries to construct the evidence and returns the answer together with the threshold theorem. It interprets the supplied trees directly to compute the answer. The automatic route handles literal Level slots, including chains of aliases built from variables, zero, successor and maximum. The context length bounds the number of references on each path. Constructor depth is handled structurally. Axioms, used free functions and unsupported alias bodies can return no evidence. For richer declarations or computations the explicit `Demand` route remains available.

[MixedLevelAudit](../src/Agda/Core/Metatheory/MixedLevelAudit.agda) derives budgets for a global call and an alias captured under a lambda. The automatic route proves inc i converts to z = suc i, rejects conversion of z to i and checks w = max z i against z. The unrelated g needs no evidence. Using g as a function makes the obligation impossible.

### Acyclic functions in mixed contexts

`GlobalLevelFunctions.Check.Mixed` shares the global resolver and application interpreter with `At`. Free occurrences request their values from the target context on demand. A local alias may reduce to a symbolic expression, and unrelated declarations need no proof. A used free function is still unsupported. The budget limits local variable evaluation and declaration inspection. The shape-indexed interpretation supplies the enclosing computation.

`LevelTreeSearch.leaves` walks an existing tree and inspects the declarations of the variables in its result. Given valid declarations, `leaves-ok` supplies a threshold for this pass by combining the bounds for both children of a maximum. An accepted comparison or recovery includes a separate eventual discovery guarantee for direct search. This does not imply success for every well-typed input.

[MixedFunctionAudit](../src/Agda/Core/Metatheory/MixedFunctionAudit.agda) uses a free level i, a free function g and the alias z = suc i. The checked definition double calls inc twice. Direct search for double z with reduction budget 6 and depth 12 fails. With budget 6 the mixed interpreter proves double z converts to suc (double i) and refutes conversion to double i. It also recovers a source comparison after substituting a lambda that captures z and calls double. Budget 1 and a request for the value of g both yield no evidence.

### Mixed contexts and symbolic search

`TypedGlobalLevels.Check.classify-mixed` and `recover-mixed` allow arbitrary target declarations. Only free computational occurrences in recognized local programs request an interpretation. For a requested level variable the classifier inspects its declared type and searches for a symbolic value. A context let may expose a computation. Only a variable with no let binding and a relevant type reducing to Level may become an atomic leaf. A free function used as a function still lies outside this interpretation.

[LevelTreeSearch](../src/Agda/Core/Metatheory/LevelTreeSearch.agda) reads the production evaluator's weak-head result at each node. A successor or maximum prompts recursive searches of its children. The depth budget decreases at each descent. The reduction budget bounds each individual machine run and each leaf type inspection. The theorem `complete` takes a symbolic tree and evidence that each free leaf has a relevant type reducing to Level. It gives separate thresholds for the two budgets. At or above both thresholds the search returns a tree with the same symbolic result.

[LevelSearchRecovery](../src/Agda/Core/Metatheory/LevelSearchRecovery.agda) combines these searches for arbitrary endpoint syntax. A successful decision provides eventual checker success or refutes conversion. The theorems `classify-ok` and `At.recover-ok` guarantee a decision for sufficiently large search budgets given the trees, leaf conditions and type exposure. Recovery also needs the two functions to reduce to lambdas. These premises describe finite computations. They do not prove normalization from well-typedness. An exhausted budget or unsupported head yields no decision.

[MixedLevelAudit](../src/Agda/Core/Metatheory/MixedLevelAudit.agda) checks a context containing i at Level, an unrelated function g and a local definition z = suc i. Recovery handles a lambda capturing z. The checked global inc takes one argument. Direct search proves that inc i converts to z, refutes conversion to i and supplies a recovery bound when inc replaces a neutral function. Tests also cover insufficient fuel, insufficient depth and rejection of g as an atomic level.

### Recovery at computed level types

[ComputedLevelType](../src/Agda/Core/Metatheory/ComputedLevelType.agda) checks that the result type reduces to Level and that its sort is computationally relevant. The sort check matters because proof irrelevance can admit conversion independently of the values being compared. A different head, a proposition sort or insufficient inspection fuel yields no decision. The theorem `inspect-ok` shows that any successful exposure supplies a threshold for all larger inspection budgets.

The generic `lift-head` theorem transfers sufficient fuel for comparison at an exposed type head to the production checker at the original type. In the other direction, `reflect` uses determinism of reduction to rule out incompatible type-directed conversion rules. This lets the symbolic level comparison refute conversion at the original type.

[ComputedLevelTypeAudit](../src/Agda/Core/Metatheory/ComputedLevelTypeAudit.agda) checks the family B(x) = let unused = x in Level. The two applications have types B(max(0, 0)) and B(0). Recovery uses the left index required by the neutral rule and accepts the original right typing. The audit also covers unequal levels, exhausted fuel, proposition sorts and a different type head.

### Recovering open level applications

[OpenLevelRecovery](../src/Agda/Core/Metatheory/OpenLevelRecovery.agda) connects the symbolic interpreter to the existing application recovery search. A function interpretation now retains a run to a lambda and its action on interpreted arguments. The first component supplies a machine step. The second yields the tree of the complete application. Each tree exposes its residual head while keeping its symbolic result index. This lets the positive branch build a frame certificate and the negative branch refute conversion of the original applications.

For a checked signature, `TypedGlobalLevels.Check.Recovery.from-source` accepts a neutral application comparison at Level, both source typings, an equation-preserving substitution, typings for substitution images at matching simple shapes and a target context of level variables. It interprets the images once and uses the resulting environment for both endpoints. No typing derivation of either substituted application is required. Shape agreement alone does not establish dependent substitution for arbitrary types.

When a Core `CtxSubst` proof is available, `Check.recover-typed` and `Check.recover-computed` extract the equation law and ask for evidence only at free computational occurrences in the two recognized programs. The shared interpreter tracks local variables under lambdas and lets. Each requested image still needs a compatible simple shape and a successful interpretation. The traversal checks both application children and both parts of a let, including unused initializers. It does not predict which arguments evaluation will force.

The global audit uses a substitution sending f to the identity and z to an opaque constant. Building a full environment fails. Recovery succeeds for f(let y = 0 in y) compared with f(0). Changing the body to z makes the result inconclusive, even beneath the binder.

For example, substitute f = λ x → max(x, max(two, i)) into the comparison of f(max(0, 0)) with f(0). The global audit derives eventual success of the original recovery search from both source and destination typings in separate tests. A function image containing an opaque global gives an inconclusive result. The open audit separately refutes conversion between the identity function applied to distinct free variables. These are erased proofs for supported computations. The general recovery problem remains open.

### Computing across checked definitions

[TypedGlobalLevels](../src/Agda/Core/Metatheory/TypedGlobalLevels.agda) consumes a full signature certificate and two Core typings in a context of free level variables. The certificate supplies both the body typings and the termination graph. The proof visits computational references in the requested terms. Unrelated entries may remain opaque.

At a body reference the traversal checks that the callee has zero leading lambdas before extracting the graph link. Accessibility justifies recursion even when declarations point forward. Each resolved occurrence carries a symbolic evaluation tree in the caller's context. A delta step connects the global to its closed body there. Local higher-order functions use the same interpretation as in TypedOpenLevels.

[TypedGlobalLevelsAudit](../src/Agda/Core/Metatheory/TypedGlobalLevelsAudit.agda) obtains the certificate from the raw signature checker. The definitions of two and one refer forward to one and zero respectively. The audit derives eventual conversion of max(two, i) to max(i, suc(suc(zero))) and refutes conversion of two to one. It checks that an axiom and its successor hidden inside a definition both yield an inconclusive result.

The classifier is an erased proof construction. It supplies no runtime change to the checker. Axioms, positive-arity global calls and unsupported body syntax can prevent classification. General normalization remains open.

### Computing with free level variables

[TypedOpenLevels](../src/Agda/Core/Metatheory/TypedOpenLevels.agda) interprets supported Core typing proofs in contexts of arbitrary length whose declarations are level variables. Local lambdas, applications, annotations and lets can occur between level constructors. The interpretation of a function describes its action on every interpreted argument. Contextual replay carries this property through further applications.

[LevelTree](../src/Agda/Core/Metatheory/LevelTree.agda) records a weak-head run at each node and indexes the tree by its original term and symbolic result. The proof uses reduction determinism to reflect declarative conversion into the symbolic grammar. In the other direction it reconstructs the checker's comparison paths on the original terms. Consequently a decision gives either eventual checker success or a refutation of declarative conversion.

[TypedOpenLevelsAudit](../src/Agda/Core/Metatheory/TypedOpenLevelsAudit.agda) checks a higher-order call on i and a local binding of j under a maximum. Their result converts to max(j, suc(i)). Dropping j changes the result for some valuations. The theorem does not cover arbitrary globals, free function variables or unrestricted casts.

### Sufficient fuel for conversion recovery

Two independent proofs give sufficient conditions for `ComputingApplication.recover` to succeed after equation-preserving substitution. For a fixed signature singleton, each produces a threshold N and a proof that every fuel budget i ≥ N yields a conversion derivation at the substituted result type. Neither requires a previous successful run of recovery.

[FrameCompleteness.At.recover-ok](../src/Agda/Core/Metatheory/FrameCompleteness.agda) covers applications, projections and cases that compute on both sides. Each head reduces and takes a machine step under its frame. Provide evaluation evidence for each whole expression or its remainder. The latter can give a directly computable bound. The answers must have a supported argument comparison or a type comparison in `ConversionFragment` at a shared sort. For types as terms, `type-ok` budgets two extra recursive steps above the type comparison bound.

The bound combines head evaluation, remainder evaluation and comparison by maximum. The checker reuses its budget across these calls. At a larger budget the witnesses may change while the result terms stay fixed. A successful fallback suffices regardless of what the earlier neutral or shared-lambda searches do.

[NeutralSearchBound.At.Bound.recover-ok](../src/Agda/Core/Metatheory/NeutralSearchBound.agda) handles a neutral root that stays free at a syntactically recognized type, or a definition already known to be opaque. Static argument evidence costs zero fuel. Nested arguments contribute their own bound. Resumed arguments require a recognized connection and a run of the substituted left endpoint. Projections preserve the bound. Cases also require successful structural inspection of the motive and branches.

The audits prove all larger budgets work from zero for a nested neutral application and a neutral indexed case, four for a delayed argument, and seven for a dependent universe comparison. The field-bearing case, projection and nested computing application also have eventual success proofs. These are sufficient bounds for these particular examples. General normalization, complete recognition of convertible answers and mixed stuck and computing endpoints remain open.

### Dependent cases under substitution

[CaseTransport](../src/Agda/Core/Metatheory/CaseTransport.agda) preserves a supported motive comparison and an entire list of branch comparisons. The substitution crosses the index telescope and then the scrutinee binder for the motive. Each ordinary branch instead crosses its constructor fields. The proof commutes renaming of the right motive with substitution, then uses the branch return type equation to recover the expected type of each pair of bodies. Absurd branches carry no body comparison.

For a scrutinee that stays neutral, `NeutralTransport.At.replay` combines these results with the transported scrutinee and datatype reduction. The result index is exactly the image of the original left case return type. The motive and ordinary branches need `TypesOK` and `TermsOK` evidence respectively. The same certificates work in the uniform cast proof.

For a scrutinee that becomes a constructor, `ComputingApplication.fire` records a successful machine step under a frame. The connection ends at the readback of the resulting state, including any saved fields. `frames` compares the two remainders at the expected type and lifts the comparison to the original terms. Applications and record projections share this proof. This route needs successful computation and local conversion. It yields term conversion and makes no claim that the endpoints are well typed.

[CaseReplayAudit](../src/Agda/Core/Metatheory/CaseReplayAudit.agda) substitutes one for a free level index, renames the scrutinee and transports the comparison at zero checker fuel. A stale target index is rejected. Two closed substitutions select a field-bearing constructor and a nullary constructor. Both pairs of closed endpoints also pass separate typing checks.

### Conversion after a function starts computing

[LambdaTransport](../src/Agda/Core/Metatheory/LambdaTransport.agda) shares a single open-body proof across two calls. Suppose f and g are connected to instances of λx.b in environments σ and τ preserving local equations. If b is connected to t under the binder, then

    f u  ↔  t[σ, x ↦ u]         g v  ↔  t[τ, x ↦ v]

Here ↔ is `ReductionReplay.Connected`. The two environments can differ. The proof uses `IntrinsicLets.bind-law` to install each argument and carries the open proof across both substitutions. `Calls.lift-answers` transports any relation on completed answers to the original calls. This permits different suspended fields in data and record constructors when field comparisons are available. For a body returning the parameter, `Calls.connected` transports connected arguments without requiring completed evaluation.

[ComputingApplication.recover](../src/Agda/Core/Metatheory/ComputingApplication.agda) first attempts neutral transport. For a shared function that computes to a lambda it evaluates the open body once. When the body returns the parameter at the expected type, it tries to reuse the argument comparison recursively. Otherwise it can run both instantiated remainders and invoke the converter on their answers at the substituted left result type. The conclusion is term conversion. Neutrality of the substituted function is no longer required.

[ComputingApplicationAudit](../src/Agda/Core/Metatheory/ComputingApplicationAudit.agda) recovers the nested example rejected by neutral transport alone. It checks delayed identity, successor and the universe family λl.Set l applied to max(0,0) and 0, including the endpoint typings. It checks rejection with insufficient fuel and a nonfunctional substitution. The algorithm is partial. Syntactic agreement of the function images, successful reduction and supported comparisons can all limit recognition. There is no general termination or completeness claim.

### Transporting distinct neutral arguments

[NeutralTransport](../src/Agda/Core/Metatheory/NeutralTransport.agda) proves that a supported neutral comparison at type A transports along an equation-preserving substitution σ at exactly σA. At each application the function type may reduce to a dependent product. Replay transports that reduction and commutes substitution with instantiation by the left argument. The projection rule similarly transports the record parameters and preceding field projections.

For a particular substitution, `At.transport-spine` checks the image of each variable root for a free variable of the expected type. `At.replay` also accepts explicit neutral evidence. Arguments can use structural conversion, recursive neutral comparison or a connection and one completed run. Failure of recognition is inconclusive.

`Uniform.inspect` can certify supported opaque roots once for all intrinsic environments. `Uniform.stable-cast` additionally needs supported sort conversion, stable source typing and target formation. Both recognizers support case frames with certified motives and branches. A variable instantiated by a lambda also falls outside the neutral proof.

[NeutralTransportAudit](../src/Agda/Core/Metatheory/NeutralTransportAudit.agda) checks that substituting G for F and zero for n in F(max n n) versus F(n) retains the result indexed by max zero zero. It also checks nested applications, a delayed let, rejection of a lambda image and a parametric opaque definition.

### Conversion under open elimination stacks

[StackReplay](../src/Agda/Core/Metatheory/StackReplay.agda) lifts a finite machine path through an arbitrary pending stack. Each allocation weakens the pending frames. Reading them back through the extended environment recovers the original stack. This lets the proof remove the prefix from a completed run or put it back, even when the last state retains bindings.

Given `Connected Γ u v`, an equation-preserving substitution σ into Δ and any stack K in Δ, `contextual` proves

    K[σu] ⇓ w   iff   K[σv] ⇓ w

K can mention fresh variables introduced in Δ. Applications place the hole in function position, projections in record position and cases in scrutinee position. The result supports repeated substitution and elimination. Both sides use identical frames.

[ContextualConversion](../src/Agda/Core/Metatheory/ContextualConversion.agda) builds connections for beta, zeta and changes inside a let body. Its inspectors recover connections from recorded reductions and syntactic agreement. They can decline other conversions. One completed run of the whole elimination suffices to obtain a join. Existence of that run remains a separate obligation.

### Replaying reductions after substitution

[ClosureReplay](../src/Agda/Core/Metatheory/ClosureReplay.agda) proves that a machine state and the term reconstructed from it have exactly the same completed weak-head results. This holds in open contexts with arbitrary saved environments and pending eliminations. The fuel required for the two runs can differ.

For a reduction u ⇓ v and a substitution σ respecting local let equations, the following equivalence holds for every w.

    σ(u) ⇓ w   ⇔   σ(v) ⇓ w

The prefix simulation reaches a state whose readback is σ(v). The forward implication uses `residual` to remove the prefix and flatten the remaining run. The reverse implication uses `resume` to restore the saved environment and prepend the prefix. Neither direction establishes that a run exists.

[ClosureLookup](../src/Agda/Core/Metatheory/ClosureLookup.agda) distinguishes initial bindings that were inlined from later bindings shared by both machines. Lookup through initial bindings terminates by recursion on the older environment. [ClosureMirror](../src/Agda/Core/Metatheory/ClosureMirror.agda) synchronizes the remaining steps and proves that matched states have equal readbacks. This includes extending both environments with all fields of a selected case branch.

[ReductionReplay.extract](../src/Agda/Core/Metatheory/ReductionReplay.agda) now returns a continuation directly for every source reduction. After the stable and unchanged shortcuts, `At.replay` evaluates only the substituted answer. `At.replay-ok` and `At.replay-source-ok` guarantee eventual success given termination of either image. `Connected` combines reductions in both directions with structural alignments. One completed endpoint suffices for the chain. For intrinsic casts, `stable-cast` requires uniform weak-head termination at one endpoint, supported sort conversion, stable source typing and target formation.

[LevelReplay](../src/Agda/Core/Metatheory/LevelReplay.agda) uses a common result as a zero-offset inequality on either side of an arbitrary offset. Cut elimination uses determinism even for neutral results. The resulting evidence applies in the destination context. A further substitution may require replay. For a recognized local certificate, `Budget.necessary` and `sufficient` characterize success by the individual reduction calls. The sort versions are `invert-sort` and `build`. Recognition can decline distinct neutral spines before this theorem applies.

[LevelReplayAudit](../src/Agda/Core/Metatheory/LevelReplayAudit.agda) substitutes the identity function for f under successor and maximum. The original comparison involves (f annotated with its function type) applied to zero. The persistent inspector declines it. The local procedure succeeds at fuel four, when direct reduction of the substituted annotated application still exhausts its budget. The same fuel separation holds for a let-bound argument. A nested example follows two old bindings after a fresh beta step and transfers the result through a mixed chain. These are machine fuel results, independent of wall-clock speed.

### Computed universe levels

[LevelCut.align](../src/Agda/Core/Metatheory/LevelCut.agda) now handles two modes with the same induction. Plain evidence uses only structural rules. Computed evidence can also reduce either endpoint to a stable weak head normal form. If both premises reduce the middle term, determinism equates their results. If one side already sees zero, successor or maximum, that constructor reduces to itself. Substitution of computed evidence requires preservation of local let equations. The original structural theorem still accepts arbitrary substitutions.

[ComputedLevelCut.complete-sort](../src/Agda/Core/Metatheory/ComputedLevelCut.agda) proves that the automatic inspector succeeds on every existing sort conversion between covered endpoints. The grammar admits free variables, zero, successor and maximum, with reductions to stable heads at any depth. The analogous level theorem accepts every offset. Both return evidence and an equation identifying the inspector result. This proves completeness of certificate recovery on this grammar. It assumes the comparison derivation and makes no claim that the converter finds one.

[UniverseJoinAudit.changed-head](../src/Agda/Core/Metatheory/UniverseJoinAudit.agda) checks zero at two types whose annotations compare zero with a maximum containing an annotated zero. The annotation must reduce inside the maximum. The proof composes through that target and produces a substitution-stable cast. The persistent inspector declines an annotation reducing to a neutral application. The local replay procedure above handles this example after substitution.

### Composition of open universe comparisons

[LevelCut.compose-bound](../src/Agda/Core/Metatheory/LevelCut.agda) eliminates the intermediate level in two structural comparisons. Given u + i ≤ v and v + j ≤ w it constructs evidence for u + (i + j) ≤ w. The proof follows the two derivations, selects the matching branch at a maximum and accounts for successor offsets. Its output translates to the existing level judgment. Structural proofs survive arbitrary substitutions, including substitutions that replace variables by computed terms.

[OpenLevelCut.recover](../src/Agda/Core/Metatheory/OpenLevelCut.agda) covers every derivation whose endpoints belong to the open grammar of free variables, zero, successor and maximum. Reduction determinism removes reduction wrappers and neutral comparisons reduce to variable identity. This gives transitivity for the original level judgment on this grammar. The corresponding sort theorem covers Type, Prop, SSet and the infinite sorts. Substitution preserves a recovered comparison even when the new endpoints leave the grammar.

[UniverseJoin](../src/Agda/Core/Metatheory/UniverseJoin.agda) pairs two structural inequalities with a stable join of the underlying type terms and formation of both endpoints. Symmetry and transitivity yield casts in the original rules. [UniverseJoinAudit](../src/Agda/Core/Metatheory/UniverseJoinAudit.agda) recovers the changed universe target declined by the exact-sort test below. It also checks a nested let against a different term and composes through the changed target. The automatic inspector has a separate completeness theorem for covered computed levels.

### Typed agreement from recorded reductions

[TraceJoin](../src/Agda/Core/Metatheory/TraceJoin.agda) reads the reductions in a converter proof. When consecutive reductions occur on one side, idempotence identifies the two results. When only one side reduces, the other side must already be a stable weak head normal form to use the common reduct rule. Exact syntactic agreement can also close a comparison. The proof transports these joins through substitutions respecting let equations. The trace route needs just the innermost comparison, since the weakening of a checked target cancels with let substitution.

[DerivationJoin](../src/Agda/Core/Metatheory/DerivationJoin.agda) also works without inference. Each scan descends through casts and lets independently, accumulating substitutions. It returns an earlier type and evidence relating that type to the endpoint. If the two earlier types agree syntactically, reversing the first join and composing with the second yields a join between the endpoints. Their formation proofs come from the public checks. No type uniqueness or general transitivity of raw conversion is assumed.

[TraceJoinAudit](../src/Agda/Core/Metatheory/TraceJoinAudit.agda) verifies both directions of substitution-stable conversion with three fuel settings, compares a nested let against zero, and handles a bare identity lambda that cannot be inferred. A convertible target with a different universe annotation falls outside the exact-sort criterion. Failure is inconclusive. The theorem relates types and says nothing about equality of the terms.

### Deciding replay certificates across casts

[ReplayInference.Budget.decide](../src/Agda/Core/Metatheory/ReplayInference.agda) decides the proposition `ReplaySuccess.Budget.Guaranteed` for a fixed forward comparison and fuel bound. Positive evidence gives a reverse derivation at every budget above the bound, including the bound itself. Negative evidence excludes every certificate of this form at that bound. The general converter may still succeed.

The search reconstructs the type before an internal cast by looking up the actual head in the destination context. At each application it exposes the product, checks the argument evidence at that domain and substitutes the new left argument in the original codomain. A cast can change both the domain and the dependent index assigned by typing. The proof of `At.infer-ok` recovers the exact index of any existing certificate, allowing the induction to continue through the next application. Consequently `At.unique` proves that all certificates for this spine in this environment at this bound agree on the result type. This is a local uniqueness theorem for replay.

[TypedReplay.plan-ok](../src/Agda/Core/Metatheory/TypedReplay.agda) gives completeness at the threshold selected from the typing derivation. The direct typing method still runs first. If it fails, search checks the actual domain and result independently. [NeutralReplayAudit.cast-reversal](../src/Agda/Core/Metatheory/NeutralReplayAudit.agda) changes a Level domain to an annotated Level, renames the binder, and changes the result universe from ℓ to max(ℓ, 0). It proves that direct inspection fails, that replay cannot infer the cast index, and that reversal succeeds at every budget. The hidden product example separately excludes a zero-budget certificate.

This covers casts whenever the reconstructed spine satisfies the structural rules. It does not derive general typed symmetry or completeness of conversion. Computed domains may require further reduction. Projections and cases still lack structural certificates.

### Operational conversion under substitution

[EquationConversion](../src/Agda/Core/Metatheory/EquationConversion.agda) transports supported level, sort, type, type head, term and spine comparisons. The substitution must respect local definitions by inlining them or retaining their equations. This requirement survives lifting under an ordinary binder. The conversion proof alone needs no image typing. For general equation-preserving substitutions, each reduction must reach a substitution-stable weak head. With free-variable preservation the head restriction drops. Neutral comparison rules still require identical endpoints in both versions. This proves transport of derivations. Whether the conversion algorithm rediscovers them remains open.

[IntrinsicApplication](../src/Agda/Core/Metatheory/IntrinsicApplication.agda) extends the typed environment with the argument to derive formation of the instantiated codomain. Structural substitution requires supported formation under the binder, which still excludes a bare type variable. For a cast it requires supported target formation and conversion evidence.

[IntrinsicApplicationAudit](../src/Agda/Core/Metatheory/IntrinsicApplicationAudit.agda) checks application of a variable of type (l : Level) → Set l to the successor of zero, an annotated type cast and a two-sided comparison after inlining a let. It also proves that reduction to a stuck variable falls outside the current sufficient conditions.

### Resumed computation

[ResumedConversion](../src/Agda/Core/Metatheory/ResumedConversion.agda) complements the stable-head proof. For every successful reduction and equation-preserving substitution, `prefix` constructs a finite machine path whose final state reads back to the substituted answer. That state may take further steps.

- `resume` restarts from the substituted answer given a source path ending with an empty environment and arbitrary pending frames, plus a terminating run of that answer.
- `share` allows nonempty environments. Two source paths must meet at the same state, including the environment and stack. One successful target run then gives the other with the same result.
- `Chain` composes structural comparisons in both directions. It covers annotations along the evaluated side of eliminations, matching lets, and beta versus let. These comparisons survive arbitrary substitution. Conversion follows from one terminating image. `stable-cast` additionally needs uniform weak-head termination on one side, supported sort equality, stable typing and target formation.

[ResumedConversionAudit](../src/Agda/Core/Metatheory/ResumedConversionAudit.agda) replaces f in f 0 with the identity lambda, checks a local argument in a shared closure, transports a run both ways through a chain and instantiates a uniform cast. These are separate sufficient conditions. They do not prove termination of arbitrary images, alignment of unequal convertible arguments, or completeness of the conversion algorithm.

### Checker completeness and recursive certificates

[ConversionCompletenessAudit](../src/Agda/Core/Metatheory/ConversionCompletenessAudit.agda) retains the counterexample to the former `ConvCheckCompleteHyp`. Its unrestricted conversion field alone implies a contradiction for any signature. In the empty context, wrap `TAnn TLZero levelType` and `TLZero` as types with the same sort. Annotation reduction and reflexivity give a raw conversion. The converter rejects the reduced level value as a type head for every fuel bound. The old interface has been removed.

[CheckerCompleteness](../src/Agda/Core/Metatheory/CheckerCompleteness.agda) now separates the conversions made by checking (`Sites`) from those made by inference (`Subsites`). Checking adds one comparison between the synthesized and expected types. Inference skips the final casts. Both public wrappers also check the level and the type. `LevelSites` records the level derivation and its comparisons. `formation-complete` combines the level and type budgets. The typed interface packages the level evidence as `LevelReady`. The scheduling lemmas combine local fuel bounds and require eventual success only at these sites.

[TypedCheckerCompleteness](../src/Agda/Core/Metatheory/TypedCheckerCompleteness.agda) proves `typed` for the whole certified bidirectional fragment. Each comparison has a recursively valid context and a chain of raw conversions with recursively formed endpoints and intermediate types. This includes comparisons under dependent binders and inside telescopes. The proof uses no global transitivity assumption. [IntrinsicFormation](../src/Agda/Core/Metatheory/IntrinsicFormation.agda) expands stored formation evidence into a certificate for its exact derivation, including the finite universe boundaries.

[ConversionFragment](../src/Agda/Core/Metatheory/ConversionFragment.agda) supplies the concrete solver. Its coverage rules use syntactic equality tests, reduction witnesses and structural evidence for the comparisons of supported heads. [ConversionReduction](../src/Agda/Core/Metatheory/ConversionReduction.agda) shows that the reduction fallback suffices even when a neutral comparison is tried first. The solver handles Level, universes, products with renamed codomains, stuck variables, axioms, neutral applications, indexed datatypes and record types. [ConversionArguments](../src/Agda/Core/Metatheory/ConversionArguments.agda) uses the left argument when instantiating the remaining telescope or result type. Argument comparisons currently cover successful syntactic equality tests, proof irrelevance and supported level equalities. Neutral projections, stuck cases and unrestricted dependent arguments remain open.

Use `Complete.check-stored` or `Complete.infer-stored` with a valid context, a certified bidirectional derivation, and fragment coverage of the visited comparisons and stored formation. The result includes a recursive certificate for the exact public output. Inference additionally returns the synthesized type and a chain to the reference type. [TypedCompletenessAudit](../src/Agda/Core/Metatheory/TypedCompletenessAudit.agda) checks a genuine annotated alias of Level, inference past stacked casts, a dependent product with different binder names and exclusion of the old counterexample. The proof does not establish normalization, completeness for arbitrary formed types or bidirectional coverage for applications, lets, lambdas, projections, cases and constructor terms.

[CheckerTransfer](../src/Agda/Core/Metatheory/CheckerTransfer.agda) derives recursive certificates for the exact results of successful public checks and inferences given a certified `BidirComplete` reference. Successful inferences agree on the synthesized type across fuel bounds and environments. The height bound measures certificate depth. These results require no conversion completeness.

[CheckerCoverage](../src/Agda/Core/Metatheory/CheckerCoverage.agda), [IntroductionCoverage](../src/Agda/Core/Metatheory/IntroductionCoverage.agda) and [LetCoverage](../src/Agda/Core/Metatheory/LetCoverage.agda) also construct certificates from local premises. These include formed lookup types, universe levels, covered subterms and, for data constructors, a certified generated index spine. Successful workers supply the hidden parameter typings, lambda domain and codomain formation, and formation of the actual let-bound type. Applications, projections and cases still lack general coverage rules. [CheckerCoverageAudit](../src/Agda/Core/Metatheory/CheckerCoverageAudit.agda) exercises both paths on successful public calls. The executable interface is unchanged.

### Numeric levels and universe checking

[LevelComparison](../src/Agda/Core/Metatheory/LevelComparison.agda) constructs fuel bounds for the production inequality algorithm. [NumericLevels](../src/Agda/Core/Metatheory/NumericLevels.agda) computes a unique height from evidence that the expression reduces recursively to zero, successors and maxima. Different terms may have the same height. On these endpoints, every declarative level inequality respects the offset and gives eventual algorithmic success. The proof handles both reduction rules by determinism and excludes the neutral rule using [NeutralReduction](../src/Agda/Core/Metatheory/NeutralReduction.agda) in arbitrary contexts. It rules out `suc ℓ ≤ ℓ` for numeric levels. Conversion at Level forces equal heights, and unequal heights exclude a successful comparison at any fuel.

[NumericUniverses](../src/Agda/Core/Metatheory/NumericUniverses.agda) derives comparison coverage from declarative equality for finite Set, Prop and SSet universes. [ArithmeticChecker](../src/Agda/Core/Metatheory/ArithmeticChecker.agda) supplies the typing and coverage evidence directly for expressions built from zero, successor and maximum. It proves eventual certified checking and inference of levels, and both directions of the Set checking result above. [ArithmeticAudit](../src/Agda/Core/Metatheory/ArithmeticAudit.agda) exercises a nested maximum, rejects a lower universe, and excludes conversion of Set to Prop even at matching numeric heights.

[SymbolicLevels](../src/Agda/Core/Metatheory/SymbolicLevels.agda) proves soundness for zero, successor and maximum over stuck neutrals, including free variables. It derives `EvalRespecting` for every valuation of the variables. Other neutral atoms evaluate to zero under the existing interpretation. Positive self-offsets and successor cycles are impossible for this grammar. The proof covers sort predicativity for these finite levels and the three infinite sort families. The public checker rejects `Set ℓ : Set ℓ` at every fuel for these symbolic levels. A regression distinguishes `max ℓ 0` from zero by assigning ℓ the value one. Normalization of arbitrary level computations remains open.

### Open levels and universe checking

[OpenLevels](../src/Agda/Core/Metatheory/OpenLevels.agda) decides whether `u + k ≤ v` holds for every assignment of natural numbers to free level variables. Split maxima on the left and accumulate successors in `k`. A variable needs a matching path on the right with enough successors. If the search fails, assign that variable one more than the value of the right side at all zeros and assign zero to the others. A failed constant bound needs only zeros. Successful paths yield eventual checker success. This argument excludes variables with let definitions and does not model arbitrary neutral applications as independent variables.

[OpenLevelChecker](../src/Agda/Core/Metatheory/OpenLevelChecker.agda) requires a valid context and free variables declared at `Level`. It certifies inference for level expressions. For `Set u : Set (suc v)`, pointwise equality yields certified success at every sufficiently large budget. A separating valuation rules out success at every budget. The audit compares `suc (max x y)` with `max (suc x) (suc y)`. Dropping the second successor fails at `x = 0, y = 1`.

[OpenIndexLevels](../src/Agda/Core/Metatheory/OpenIndexLevels.agda) classifies a single equation when both heads route to conversion. A separating assignment forces stable fallback. It cannot justify an absurd branch since other assignments may still solve the equation. Bare variable heads can trigger substitution and are outside this classification.

### Raw level cycles

[ArithmeticAudit](../src/Agda/Core/Metatheory/ArithmeticAudit.agda) gives a closed raw counterexample. With `δ = λ x → suc (x x)` and `L = δ δ`, weak-head reduction yields `suc L`. Right reduction and reflexivity derive `suc L ≤ L`, and the converse yields raw sort conversion between `Set (suc L)` and `Set L`. No valuation can satisfy `EvalRespecting` for this derivation. The conditional theorems in CoreMetatheory remain valid. The public checker rejects both `L : Level` and `Set L : Set L` at every fuel. The witness lies outside both proved fragments. Extending predicativity to all accepted levels requires a typed argument ruling out such cycles.

### Predicativity of the checker and of typing derivations

[CheckerPredicativity](../src/Agda/Core/Metatheory/CheckerPredicativity.agda) proves that the public checker cannot accept `TSort s` at `sortType s` for any of the six sort families, at any fuel, even in arbitrary contexts and signatures. The converter rejects both `suc u ≤ u` and every positive self-offset. A positive offset disables the syntax shortcut. Successful comparison then traverses every successor and both children of every maximum on the left. This yields a finite depth witness. These results concern direct checks. They do not prove normalization or exclude all indirect casts.

[LevelDepth](../src/Agda/Core/Metatheory/LevelDepth.agda) measures the maximum number of successors along a level expression after weak-head reduction. Atoms need only exclude reduction to successors and maxima. A diverging computation with no weak-head result can satisfy this condition. The measure is unique, closed downwards under declarative inequality and preserved by mutual inequality. [TypedPredicativity](../src/Agda/Core/Metatheory/TypedPredicativity.agda) uses this invariant to exclude declarative self-typing across arbitrarily many casts for every sort with a rank, including numeric and symbolic levels and all infinite sorts.

[PredicativityAudit](../src/Agda/Core/Metatheory/PredicativityAudit.agda) shows why a local recursive typing certificate alone is insufficient. In the scoped signature `bad : Level = suc bad`, local checking of the definition table and of the level succeeds at fuel 12. The witness `certified-self` derives `Set bad : Set bad` with a recursive certificate. The direct checker rejects this judgment. The termination checker and `checkRawSignature` reject the signature for every fuel. No globally accepted counterexample follows. The remaining obligation is to derive finite depth for every typed level under appropriate context and global signature hypotheses, or to obtain an equivalent semantic guarantee.

### From termination certificates to finite depth

[GlobalLevels](../src/Agda/Core/Metatheory/GlobalLevels.agda) extracts definition coverage from the production termination table. `Levels.from-signature` takes a full signature certificate and produces an evaluation to weak-head form and a finite successor depth for each expression in a selected group of closed level constants. The selection must include all computational references in those bodies. Unrelated definitions are unrestricted. [LevelTermination](../src/Agda/Core/Metatheory/LevelTermination.agda) defines the fragment by simple typing over Level and function types. It includes local higher-order functions, applications, lets, annotations, zero, successor, maximum and named levels. Axioms at level type remain stuck. The proof requires no ordering of the selected names, evaluation traces or depth bounds as input.

[LevelCalls](../src/Agda/Core/Metatheory/LevelCalls.agda) recovers the relevant edges from the call coverage derivations, including arguments and function bodies in application spines. [CallAccessibility](../src/Agda/Core/Metatheory/CallAccessibility.agda) proves accessibility for calls whose matrix consists of a single non-strict guard row with unknown argument entries. Graph membership compares matrices and endpoints but ignores stored source arity. Squaring a loop of this shape either gives an idempotent edge with no strict diagonal, or increases its width. Finiteness excludes indefinite growth. A logical relation then handles local functions and substitutions. The resulting depth rules out declarative self-typing through arbitrary casts.

[GlobalLevelsAudit](../src/Agda/Core/Metatheory/GlobalLevelsAudit.agda) checks a signature with a local higher-order function, shared dependencies and references in both declaration orders. It also proves that the locally checked cycle `a = b`, `b = (λ x → suc x) a` admits no full signature certificate. [PredicativityAudit](../src/Agda/Core/Metatheory/PredicativityAudit.agda) additionally excludes any termination witness for the original one-name cycle. Global functions with arguments, general case analysis, projections, open substitutions and arbitrary dependent computations still require a broader semantic argument.

### Limit of natural-valued structural sizes

[BranchingRankAudit](../src/Agda/Core/Metatheory/BranchingRankAudit.agda) checks a full signature with `Tree` constructors `leaf`, `step : Tree → Tree` and `lim : (N → Tree) → Tree`. The function `grow n` constructs a chain of length n. The definition `root = lim grow` contains branches of unbounded finite length. The level-valued consumer chooses a branch under a lambda. The checker treats both taking the field of `step` and applying the function field of `lim` as strict descent.

The theorem `no-uniform-rank` rules out a single map from closed tree terms to natural numbers satisfying those strict inequalities for all typed parents and children in this accepted signature. The size of `grow n` would be at least n. Choosing n equal to the size of the root contradicts strict descent. The abstract branch relation is accessible, as proved by `accessible-root`. This example leaves the conditional `SatMat` results intact. It does not refute measures specialized to individual executions or establish nontermination. A general proof must account for unbounded branching, for example by interpreting descent in a well-founded relation and justifying how actual calls realize the matrix entries.

### Well-founded interpretation and execution

[SizeDomain](../src/Agda/Core/Metatheory/SizeDomain.agda) defines strict and weak comparisons, their composition laws and constructive accessibility. It supplies the natural-number instance and a construction for any accessible step relation, using nonempty paths for strict descent. [CoreMetatheory](../src/Agda/Core/Metatheory/CoreMetatheory.agda) now proves matrix, edge and path composition, strict-diagonal descent and exclusion of infinite repetitions of an idempotent edge in `Measures D`. The original natural-number names remain available through `open Measures natural public`.

[MeasuredCalls](../src/Agda/Core/Metatheory/MeasuredCalls.agda) derives accessibility for an execution relation when each step realizes an emitted matrix with a strict entry between tracked arguments. Their positions can vary across functions. A segment recovers the actual graph edges and the comparison between the endpoint vectors. Composition uses the source arity stored in the graph.

[BranchingRankAudit](../src/Agda/Core/Metatheory/BranchingRankAudit.agda) applies the path domain to the branching tree. Its rank is independent of the branch selector. `step-present` and `limit-present` verify both distinct matrices against production call extraction. `execute` recurses on accessibility obtained from the matrix interpretation, using Core evaluation rules for definitions, application and case analysis. For every natural n, `computes` proves that `run root n` evaluates to exactly n successors of level zero. `numeric` transfers this to the production reducer. `no-cycle` and `predicative` exclude a successor cycle and universe self-typing at that result. `full-path` and `full-descent` cover the recursive calls from branch selection to the leaf.

For a fixed positive path length, `Blocks.Tracked.accessible` also permits individual edges with no strict entry. Every path of that length must supply a satisfied graph path whose product decreases the tracked argument. [MatrixAudit](../src/Agda/Core/Metatheory/MatrixAudit.agda) uses the original natural-number API to justify alternating weak and strict calls. Both orders of the two-edge product give strict descent.

### Computed function fields

[FieldObservations](../src/Agda/Core/Metatheory/FieldObservations.agda) defines the rank of a field applied to pending arguments by evaluating the application and ranking the exposed value. A field contract requires every ranked observation to descend and every designated input to produce an observation of the specified rank. Two-way preservation of evaluation transports both obligations under pending arguments.

[TreeFieldAudit](../src/Agda/Core/Metatheory/TreeFieldAudit.agda) instantiates the contract for a field returning a finite chain of height h(n) on numeral n. [FieldExecution](../src/Agda/Core/Metatheory/FieldExecution.agda) reuses the production certificate for the open call. Selection descends from the limit rank to h(n), then each step removes one constructor. Every path from this start to a terminal state has length h(n) + 1.

[ConsumerTrace](../src/Agda/Core/Metatheory/ConsumerTrace.agda) records the constructors exposed by evaluation independently of the graph. The proof of `path` uses determinism at each constructor to recover an edge from the trace. The proof of `sound` builds an exact Core evaluation with h(n) output successors. The count excludes evaluation inside the field and the initial invocation.

[ComputedFieldAudit](../src/Agda/Core/Metatheory/ComputedFieldAudit.agda) transports evidence through a let and through a case with two possibly different height functions. The production type checker accepts both examples at selector 2. Selecting the constant field yields 0 in one recursive transition. Selecting the let-bound grow function yields 2 in three. The constant field descends strictly yet cannot satisfy the identity height specification.

### Field evidence search

[FieldSearch](../src/Agda/Core/Metatheory/FieldSearch.agda) takes a primitive recognizer and a way to transport its evidence backwards through evaluation equivalence. Given a closed Core term, it removes annotations, substitutes lets, evaluates function heads to contract applications and selects case bodies by constructor lookup. Every step carries a proof in both evaluation directions. At fixed head evaluation fuel, success is equivalent to reaching a recognized term within the wrapper budget. Increasing that budget preserves the returned evidence. This completeness statement is relative to the supported steps and primitives.

[TreeFieldSearch](../src/Agda/Core/Metatheory/TreeFieldSearch.agda) recognizes grow and functions whose bodies are a finite prefix of step constructors over leaf or grow applied to a numeric expression. For any argument, every successful body evaluation exposes leaf or step. For numeral inputs the proof also constructs the whole chain. Evaluation determinism implies pointwise agreement of any two successful height certificates.

[NumericFieldArguments](../src/Agda/Core/Metatheory/NumericFieldArguments.agda) specializes [FiniteCases](../src/Agda/Core/Metatheory/FiniteCases.agda) to unary naturals. The expression grammar admits variables, natural constructors, annotations, lets, direct lambda applications and complete case trees. In the successor case the predecessor may still be a computation. The proof follows its finite evaluation witness recursively. Thus a natural of depth m gives exactly m steps of grow.

For every expression a in that grammar and every k, `covers` proves that recognition of `λ n → step^k (grow (a n))` succeeds and predicts k + m, where m is the depth after substituting n into a. The application still goes through the production type checker. Recognition alone makes a semantic claim.

[FieldSearchAudit](../src/Agda/Core/Metatheory/FieldSearchAudit.agda) checks nested branch choices producing 0 and 7 on input 7. A branch adding two steps to grow gives 5 on input 3. The audit also covers an annotated identity application, a renamed binder, both search budgets, and an ill-typed dead branch. Additional tests cover grow applied to 1, an annotated let under a successor, and two nested predecessor cases. The latter computes max(n − 2, 0) for every n.

### Certified unary calls

[FiniteCases](../src/Agda/Core/Metatheory/FiniteCases.agda) now supports a table indexed by scoped definition names. Each entry must take any finite input from the chosen datatype to a finite output of that same datatype, with evidence for the actual Core application. An entry can change depth. The recognizer checks the argument recursively and requires an entry at each named call. Closure under substitution, recognition completeness for this syntax and eventual matrix certification carry over. Existing clients use an empty table by default.

[CallTableExtension](../src/Agda/Core/Metatheory/CallTableExtension.agda) proves that extending the set of registered names preserves successful recognition, including calls inside branches and constructor fields. On any shared expression and finite environment two tables give the same depth, even when neither table includes the other. The proof uses evaluation determinism and uniqueness of constructor depth.

[CertifiedNumericCalls](../src/Agda/Core/Metatheory/CertifiedNumericCalls.agda) checks a separate signature containing recursive double and identity. The proof registers double by induction on finite input evidence. For every n, the recognized expression double(suc(double(n))) has depth 4n + 2. At 3 it gives 14. The empty table rejects the same expression. The populated table also rejects double(identity(3)) even though it typechecks.

[DeriveCallTable](../src/Agda/Core/Metatheory/DeriveCallTable.agda) reads a stored lambda and checks its body against the previous table. If the check succeeds, closing the body with any finite input and replaying definition unfolding and beta reduction supplies the new entry. Every round preserves the previous entries. One round recovers identity, so double(identity(3)) now computes 6. Starting from an empty table, two rounds still leave recursive double unavailable. Staging alone needs a seed for this cycle. The graph-based construction below removes that requirement for supported signatures.

The tree field recognizer takes an optional table for its own signature. The branching fixture retains its original definitions and empty table. The arithmetic example exercises the common finite-expression machinery separately. Turning arbitrary successful signature checks into table entries remains open.

### Recursive table synthesis

[RecursiveCallTable](../src/Agda/Core/Metatheory/RecursiveCallTable.agda) starts with a successful raw signature check and runs the existing whole-program result recognizer. The resulting totality proof recurses using accessibility from the checked size-change graph. For a selected datatype D, an entry is available when the stored body has one argument and both the domain and result tags are D. A failed whole-program or datatype check returns no table. A missing entry in a successful table means the individual definition failed the interface checks.

[HomogeneousShapes](../src/Agda/Core/Metatheory/HomogeneousShapes.agda) checks all constructor telescopes of D. Every field must carry the same datatype tag D. This permits translating a finite input tree into the field-by-field evidence required by the result theorem, then translating its output back. Both translations preserve depth exactly. [HomogeneousShapeAudit](../src/Agda/Core/Metatheory/HomogeneousShapeAudit.agda) accepts unary naturals and rejects the branching tree because its limit constructor stores a function.

[RecursiveCallAudit](../src/Agda/Core/Metatheory/RecursiveCallAudit.agda) checks the combined derivation on the arithmetic signature and constructs the table from its two computed witnesses. The new table recognizes both double(suc(double(n))) and double(identity(3)). The independent induction proof is used only afterwards to establish the first result's depth of 4n + 2 via table agreement. Changing the recursive call to use the whole input leaves the successor branch well scoped but causes the production termination checker to reject the cycle.

### Accessibility for arbitrary graph paths

[GraphTermination](../src/Agda/Core/Metatheory/GraphTermination.agda) proves `Certified.accessible` and `Certified.no-run`. Let a finite graph have correctly sized rows, pass `isClosedGraph` and pass `isTerminatingGraph`. Assign each operational state a function name and a vector over a well-founded size domain. If every transition satisfies some graph edge between the corresponding names, every state is accessible. There is no prescribed coordinate or bound on the number of steps between decreases of a particular argument.

[MatrixProduct](../src/Agda/Core/Metatheory/MatrixProduct.agda) proves associativity when the rightmost matrix has the declared width. [MatrixPowers](../src/Agda/Core/Metatheory/MatrixPowers.agda) constructs a repeated positive power of each self-loop using finiteness of the graph. The period persists at later powers. Doubling a period until its index lies in the periodic part yields an idempotent, whose strict diagonal gives accessibility for repetitions of the original edge. An edge between different names cannot follow itself.

[Disjunctive](../src/Agda/Core/Metatheory/Disjunctive.agda) implements a constructive H-closure argument. Matrix composition and graph closure make the union of edge relations transitive. Combining the individual proofs gives accessibility of this union, including paths that alternate between different decreasing coordinates. Background on the argument appears in [Berardi and Steila](https://www.sciencedirect.com/science/article/pii/S0168007215000731).

[GraphWidths](../src/Agda/Core/Metatheory/GraphWidths.agda) proves the width invariant for `buildCallMat` under a sized local environment and for successful `closeGraphF` given a sized input graph. [CollectionWidths](../src/Agda/Core/Metatheory/CollectionWidths.agda) proves that each successful collector preserves widths, including calls under binders, cases and application spines. [CertificateWidths](../src/Agda/Core/Metatheory/CertificateWidths.agda) starts with the empty graph, traverses the definition table and follows the actual closure result into the full certificate.

[SignatureTermination](../src/Agda/Core/Metatheory/SignatureTermination.agda) derives accessibility from successful checking and local simulation via `Run.from-raw` or `Run.from-termination-check`. Independently supplied certificates still take a width check because edge comparison ignores source arity. Its direct-call lemma derives edge satisfaction from a covered call and semantic argument evidence without a local strictness premise.

[GraphTerminationAudit](../src/Agda/Core/Metatheory/GraphTerminationAudit.agda) runs production closure on a countdown with arbitrary resets and on a self-loop that swaps arguments. It checks rejection of an unclosed graph and of a weak identity loop. [SignatureTerminationAudit](../src/Agda/Core/Metatheory/SignatureTerminationAudit.agda) uses [StoredCalls](../src/Agda/Core/Metatheory/StoredCalls.agda) to project both recursive calls directly from the definition table in the branching certificate. It checks a missing path in the leaf branch and combines the two stored coverage proofs with semantic argument observations to simulate both transitions. The separate width computation serves only as a regression test.

[SelectedCalls](../src/Agda/Core/Metatheory/SelectedCalls.agda) connects evaluation to the stored coverage of direct cases. For either a variable or a computed scrutinee, `Select.enter` takes the scrutinee evaluation and a successful lookup in the substituted branches. It recovers the open body, its precise coverage and the branch position. Instantiating that body with the original substitution extended by the actual fields gives exactly the evaluator's next term. This requires no evaluation of the branch body. Given a completed case evaluation, `Case.follow` also recovers the corresponding body evaluation.

For a covered lambda, `apply-body` extends the closing substitution with the supplied argument and proves evaluation in both directions between the application and its instantiated body. The branching audit takes coverage directly from both selected arms, applies their lambdas to the actual selectors, then recovers the recursive sites. The leaf test uses a completed case evaluation and rejects a missing successor. A level successor is already a weak-head value. The separate `observe-suc` operation returns its evaluation and the coverage of the argument for deeper numeric observation. Using this simulation, `stored-root` proves that the example computes exactly n successors for every natural selector n. The call relation and semantic size evidence remain specific to this program.

### Matching a closed call to its destination

[ClosedCalls](../src/Agda/Core/Metatheory/ClosedCalls.agda) proves that substitution preserves the global head and substitutes every argument in a definition-headed spine. This requires a global head because substituting for a variable may expose new applications. `Edge.connect` identifies the entire closed target with the destination term. It uses the destination's name and ranked arguments from `Ready` and the stored call's substitution, environment evidence, guard and support for its open arguments to derive a satisfied graph edge. Ranking covers supplied arguments up to syntactic arity. Equality of the closed call includes the remaining arguments.

[InvocationAudit](../src/Agda/Core/Metatheory/InvocationAudit.agda) recovers the branching state from its term. The selector can vary without changing the measure. The actual term determines it uniquely. [SignatureTerminationAudit](../src/Agda/Core/Metatheory/SignatureTerminationAudit.agda) instantiates the two directions of correspondence between its observed direct targets and `Call`.

[ClosedTraceAudit](../src/Agda/Core/Metatheory/ClosedTraceAudit.agda) proves that every returned target is in the image of the state encoding, rejects a changed selector and derives accessibility of the induced relation on closed terms. Its `compute` recurses on the returned term to prove the exact answer. This relation covers the example's selected observation points, including a demand under a level successor. General evaluation still needs a construction of the observation points and local semantic evidence for arbitrary checked programs.

### Cases with pending arguments

[SpineReplay](../src/Agda/Core/Metatheory/SpineReplay.agda) proves that evaluation is equivalent in both directions across a selected branch, beta step, let or annotation under the same remaining applications. [SpineFrames](../src/Agda/Core/Metatheory/SpineFrames.agda) follows a supplied route through a `TCSpine` certificate. Each pending argument carries its coverage, closing environment and size row. A lambda consumes one argument. Selecting an arm preserves the pending list. When the checker falls back to checking the head with unknown guard, the evaluation statement retains the remaining arguments.

[EvaluationFuel](../src/Agda/Core/Metatheory/EvaluationFuel.agda) assigns each finite closed evaluation derivation a fuel bound. At or above that bound, evaluation returns the same result and proof. This also proves uniqueness of the dependent pair by running two derivations at a common bound.

[SpineRoutes](../src/Agda/Core/Metatheory/SpineRoutes.agda) follows the coverage tree and selects branches by evaluating only their scrutinees. For every supplied plan, `AutomaticRecovery.complete-exit` recovers the same exit at any fuel at least the maximum scrutinee cost on its path. This bound depends on an existing plan. Constructing the local support, rank and strict field descent evidence for arbitrary checked programs remains open.

[SpineEdges](../src/Agda/Core/Metatheory/SpineEdges.agda) connects a direct residual call to the stored graph and proves evaluation equivalence. The destination must match the entire closed application, including any pending suffix. The proof uses destination ranks for the covered prefix, guard satisfaction and local argument support.

[SpineAudit](../src/Agda/Core/Metatheory/SpineAudit.agda) checks argument order, variable and annotated scrutinees and fallback. [SpineEdgeAudit](../src/Agda/Core/Metatheory/SpineEdgeAudit.agda) checks a raw signature whose call receives its only argument from outside a case. One fuel step is insufficient and two suffice. Dropping or changing that argument contradicts the destination equality.

### Finite constructor data

[ConstructorRanks](../src/Agda/Core/Metatheory/ConstructorRanks.agda) defines finite data by evaluation to a constructor whose fields are themselves finite data. Nullary constructors have height zero. Other constructors have height one plus the maximum field height. Determinism gives unique heights, and an exposed constructor cannot evaluate as a lambda. Together these prove strict descent for every field observation, including the obligation quantified over application spines. Pattern reconstruction transports field heights. The frame carries the lower bound for nullary constructors through variable and computed matches.

The proof-level search `scan` builds a witness and recovers any existing finite-data derivation at sufficient fuel. `At.certify` calculates the tracked argument heights and proves the corresponding production matrix for a supplied frame and guard. [FiniteInputs](../src/Agda/Core/Metatheory/FiniteInputs.agda) gives an independent source of finiteness. With finite variable bindings, variables, constructors, annotations, lets and immediate lambda applications in the fragment yield finite data by structural induction. `Call.eventual` obtains a destination vector and a bound above which certification succeeds for the tracked prefix.

[ConstructorRankAudit](../src/Agda/Core/Metatheory/ConstructorRankAudit.agda) reconstructs heights 0, 1, 2 and 3 from nested matches on 2 and verifies the matrix with an extra missing argument. It exercises automatic branch replay, insufficient fuel and a function-valued field. [FiniteCalls](../src/Agda/Core/Metatheory/FiniteCalls.agda) derives argument support for a direct closed site from its frame. [FiniteCallAudit](../src/Agda/Core/Metatheory/FiniteCallAudit.agda) proves accessibility for actual targets of the finite arm of the checked branching example for all depths and selectors.

A successful raw check alone does not provide finite data. The structural fragment excludes global calls. The finite interpretation excludes function-valued fields such as `lim grow`, which still require the well-founded interpretation above. Search failure is inconclusive.

### Termination of unary recursive definitions

[FiniteCases](../src/Agda/Core/Metatheory/FiniteCases.agda) tracks finite constructor trees from one datatype throughout the input and its fields. For this fragment, every structural case has a body for every constructor. The scoped constructor index supplies membership. Lookup selects the matching body and extends its substitution with finite fields. The recognizer recovers every expression derivation in the fragment. Nested cases can occur in the tracked argument, and matrix certification eventually succeeds given a valid frame, family inputs and the guard comparison.

[UnaryTermination](../src/Agda/Core/Metatheory/UnaryTermination.agda) uses the graph from a successful raw signature check. For an explicit list of unary definitions sharing one input datatype, `Group.Checked.certify` inspects every stored lambda body against the whole list. Success gives finite evaluation, including all output constructor fields, for every listed function on every finite input tree of that family. The output family may differ. `invoke` checks entry membership and recognizes a closed structural argument. `Run.Checked.certify` specializes the theorem to a singleton. This proof-level procedure leaves kernel acceptance unchanged.

The body may return a structural expression, construct output data, bind a structural let, strip an annotation, split a variable, or call a listed function on a structural argument. Each call needs the exact caller, callee and matrix in the checked graph. The argument height and current frame establish matrix satisfaction. Recursion uses graph accessibility at the pair of scoped name and height, so a call can preserve height when the cycle decreases. Higher-order inputs, calls outside the group and absurd branches remain outside this result.

[UnaryTerminationAudit](../src/Agda/Core/Metatheory/UnaryTerminationAudit.agda) certifies the stored `grow` function from the branching signature. For every numeral, a sufficient budget exists for the entire resulting tree. The audit checks two nested predecessor cases at every depth and rejects an unchanged self-call in this graph, a constructor from another family and a branch table with an absurd arm.

[MutualTerminationAudit](../src/Agda/Core/Metatheory/MutualTerminationAudit.agda) certifies `copy n = visit n` and `visit (s n) = s (copy n)` with a zero base case. Both entry points terminate on every numeral. Either ordering of the group works. Omitting `visit` fails certification. Passing the entire successor back to `copy` instead of its field fails the raw termination check.

### Termination of binary recursive definitions

[BinaryTermination](../src/Agda/Core/Metatheory/BinaryTermination.agda) shares the structural traversal with the unary proof. Its `Group.Checked.certify` inspects an explicit group of two-lambda definitions. Each recursive call supplies two structural arguments from one family. The proof tracks the scoped name and both input heights, checks the full matrix in application order, and reconstructs both beta steps. Successful certification gives finite evaluation including output fields for every pair of finite inputs. This specialized interface requires two arguments throughout the group.

[BinaryTerminationAudit](../src/Agda/Core/Metatheory/BinaryTerminationAudit.agda) proves totality of `keep x (s y) = keep x y` and `turn x (s y) = turn y x`, each returning x at zero. The first call decreases only the second argument. The second call has no strict diagonal, but composing its matrix with itself produces two strict parameter entries on the diagonal in the checked graph. The raw checker rejects `turn x (s y) = turn (s y) x`.

### Termination across different arities

[SpineTermination](../src/Agda/Core/Metatheory/SpineTermination.agda) reads the number of leading lambdas from each stored body. `Group.Checked.certify` accepts an explicit group. `Whole.certify` enumerates the termination table from a successful raw signature check and proves that every scoped definition occurs. If certification succeeds, every definition on exactly its required number of finite family inputs evaluates to data with recursively finite fields. `Whole.invoke` recognizes closed arguments and checks the length. A missing body fails inspection.

The state contains a scoped name and a vector of heights. The guard occupies column zero. `Aligned` relates the unconsumed arguments to the remaining columns as `Step.apply` extends the substitution one binder at a time. At each recursive call the proof derives the callee vector from the actual argument expressions and checks the rectangular matrix against the graph. The proof allows zero arguments and gives no fixed upper bound on arity.

[SpineTerminationAudit](../src/Agda/Core/Metatheory/SpineTerminationAudit.agda) certifies an entire four-definition signature. A unary function calls a binary function that calls back on a predecessor and uses a nullary base. A ternary function rotates its arguments with a decrease visible on the diagonal only after three steps. Pure rotation fails raw checking. Omitting the base fails group certification. Short and long argument lists fail invocation.

This remains a separate proof-level check. It requires a single input datatype throughout the group, structural argument expressions and fully applied global calls. It does not cover every accepted signature, arbitrary higher-order inputs or strong normalization.

### Different datatypes in the same call

[FamilyShapes](../src/Agda/Core/Metatheory/FamilyShapes.agda) uses `TypedSubstitution.run` to expose function types, parameter datatypes, constructor fields and case motives. Search uses depth 16 per head. The proof `tag-sound` gives a uniform evaluation to the reported datatype under every closing substitution. An unresolved head or exhausted budget can prevent certification. A finite tree records the expected datatype at the root and recursively follows the constructor telescope. Each branch extends the environment with the field datatypes in telescope order. This checks constructor shape only. Parameters, indices and conversion are outside this check.

[MixedTermination](../src/Agda/Core/Metatheory/MixedTermination.agda) carries these expectations alongside the height vector. `Whole.certify` inspects every definition and `Whole.invoke` checks a closed argument list. A successful certificate gives finite evaluation including output fields for every fully applied call on matching finite inputs. Structural arguments may include nested cases. Each arm must have a body and produce the motive’s datatype. For a split in a recursive body, only a bare variable supplies a reconstruction equation. Other structural expressions supply their size row and finite constructor fields. Higher-order arguments and general acceptance remain open.

[MixedTerminationAudit](../src/Agda/Core/Metatheory/MixedTerminationAudit.agda) certifies a traversal for every flag, natural counter and finite list of bits. The recursive call uses the head as the next flag, increases the counter and consumes the tail. The audit rejects swapped arguments, a natural in the list head, a bit in the tail and swapped variables at the recursive argument check.

[InlineCaseAudit](../src/Agda/Core/Metatheory/InlineCaseAudit.agda) certifies a recursive call with an inline bit flip and a decreasing natural counter. The parameter type reduces by a let and the split uses an annotated counter. The audit checks a beta-reduced type and nested cases, rejects a bad scrutinee and a wrong result in a skipped arm, and leaves a type blocked on a variable unresolved.

### Result datatypes and nested calls

[ResultTermination](../src/Agda/Core/Metatheory/ResultTermination.agda) adds a stronger whole-signature certificate. `Whole.family` follows the declared type through as many domains as there are stored lambdas, then requires a uniform result datatype. When `Whole.certify` succeeds, every fully applied definition on matching finite inputs evaluates to a finite constructor tree of that family. Each field follows its constructor telescope. `forget` recovers the earlier finite evaluation guarantee.

For a nested call, `In.invoke-edge` checks the callee’s result family against the expected argument slot. Both calls descend from the current caller. Argument calls use the unknown guard from the collector. The outer call uses its own guard and its matrix is interpreted with the heights of the actual argument results. A large inner result is allowed when another position supplies the required decrease. For externally supplied terms, `Whole.closed` and `Whole.invoke` compose the certified functions directly.

[NestedCallAudit](../src/Agda/Core/Metatheory/NestedCallAudit.agda) proves finite natural output for every pair of numerals in `nest x zero = x` and `nest x (s n) = nest (s (nest x n)) n`. The two relevant matrices occur in the accepted graph. Independently retaining the whole successor in either call fails raw termination checking. With the same frame and edge, asking for a bit instead of a natural fails result recognition. The audit also rejects an undersaturated inner call.

The stronger certificate is optional. It checks datatype heads and field shapes. It does not establish equality of dependent indices or full subject reduction. Recognition uses the raw check budget for syntax depth and depth 16 for uniform head search. These bounds do not limit the inputs quantified over by the theorem. Higher-order calls remain outside the fragment.

### Open result calls

[OpenResultCalls](../src/Agda/Core/Metatheory/OpenResultCalls.agda) checks an expression before substituting its free variables. It uses a whole-signature result certificate to justify calls from outside the recursive interpreter. The argument list must match the stored arity exactly. Each argument uses its own declared datatype tag and each constructor field uses its telescope entry. Rebuilding the application before substitution avoids assuming substitution preserves its syntactic head.

The result of successful inspection is a function. Given any closing substitution with finite evidence at every variable's tag, it supplies a finite evaluation tree of the substituted expression in the requested family. The inspection fuel bounds the search. Running the resulting proof needs no additional search. A tag gives no evidence that specific datatype indices agree.

[OpenResultAudit](../src/Agda/Core/Metatheory/OpenResultAudit.agda) checks a recursive function last that returns its default on an empty list and recurses on the tail with the head as the new default. One plan covers last n (cons (last n xs) xs) for every finite natural and list of naturals. Other tests recognize calls in a case branch and a let. Swapped, missing and excess arguments, a list in the head field and a wrong result tag all fail inspection.

[OpenIndexedCalls](../src/Agda/Core/Metatheory/OpenIndexedCalls.agda) obtains the whole-signature certificate and prepares the open proof. After substitution its bounded check validates the closed source at the requested datatype, parameters and indices, replays preservation and connects the finite tree to constructor reachability. [IndexedResultAudit](../src/Agda/Core/Metatheory/IndexedResultAudit.agda) instantiates one proof for pack (suc i). The uniform theorem uses the existing preservation proof for pack. The executable check at i = 1 accepts Box 2 and rejects Box 1.

### Dependent constructor calls

[ConstructorCalls](../src/Agda/Core/Metatheory/ConstructorCalls.agda) proves preservation for a definition with declared type `(x : A) → B` and stored body `λ x → c us`. The two lookup equalities ensure that both pieces of evidence describe the same function. The constructor fields may depend on x. The body must be stable under typed substitution in the formal context.

For an open argument u and closing substitution θ, `Unary.instantiate` uses substitution composition to identify `(B[u/x])[θ]` with `B[u[θ]/x]`. Stability of u supplies the intrinsically typed argument. Substitution in the body supplies both the type of the resulting constructor and formation of that type. Definition unfolding and beta give the evaluation trace. No assumption about termination of constructor fields enters this head evaluation.

[OpenIndexedCalls.specialize](../src/Agda/Core/Metatheory/OpenIndexedCalls.agda) combines this preservation proof with the separate finite-tree plan. It substitutes the parameters and indices chosen in the open type. [IndexedResultAudit.shifted-input](../src/Agda/Core/Metatheory/IndexedResultAudit.agda) obtains `Box (suc t)` for every intrinsically typed finite natural t. The annotation example keeps the syntax of t in the index while its tree witnesses evaluation to zero. This route needs no closed checker invocation. The bounded check remains useful for a separately requested index. Automatic extraction of stability from general accepted bodies remains open.

### Dependent case branches

[IntrinsicCases](../src/Agda/Core/Metatheory/IntrinsicCases.agda) connects open branch typing with the branch selected by evaluation. Given a closing substitution θ and constructor fields us, `branch-type` proves that closing under the field binders and then substituting us has the same effect on a type as extending θ with us. The corresponding term equation and lookup under substitution justify `Selected.run` for any evaluation of the instantiated branch.

`Selected.specialize` uses a typed field spine and stability of the branch body to obtain intrinsic typing at the motive applied to the constructor and its declared indices. For a visible constructor, `Direct.close` derives the substituted field spine and index equation from an open field proof. It requires source typing, branch lookup, a typed closing environment and a branch result that evaluates to itself. Intrinsic validity supplies result formation.

For a computed scrutinee, `Selected.computed` uses an evaluation witness, a typed field spine, explicit conversion between motive instances and regular typing of the closed source. These two entry points specialize the more general rules below to self-evaluating branch results.

[IndexedResultAudit](../src/Agda/Core/Metatheory/IndexedResultAudit.agda) matches n with zero returning box zero and successor j returning box (successor j). The motive is Box n. Both branches share stability proofs across direct and computed tests. For an annotated successor the audit proves the indexed result for every intrinsically typed finite predecessor. Conversion retains the original annotated scrutinee in the result type.

### Computing branches

[IntrinsicCases](../src/Agda/Core/Metatheory/IntrinsicCases.agda) now supports a selected branch that takes further evaluation steps. A preservation proof for the instantiated branch supplies a typed result and the trace to that result. `Selected.exact` transports both across an exact motive equality. `Selected.resume` uses regular source typing and an explicit conversion from the constructor motive to the requested motive. The earlier self-evaluation rules are special cases.

`Selected.execute` extends the outer closing environment with the dependent field spine and instantiates a preservation proof for the open branch. `Direct.continue-with` combines this with field transport for a visible constructor. [IndexedResults.through](../src/Agda/Core/Metatheory/IndexedResults.agda) carries the resulting finite tree through an enclosing evaluation. It derives reachability again at the outer indices, which may have different syntax.

[IndexedResultAudit.dispatch-all](../src/Agda/Core/Metatheory/IndexedResultAudit.agda) proves the result at Box t when the zero branch calls pack zero and the successor branch calls pack (successor j). The inputs are preservation of t at N and a finite N tree. The tree selects the branch. Scrutinee preservation types the reconstructed successor, so no separate typing of j is needed. The annotated tests exercise both branches. `call-computes` proves that neither instantiated call can evaluate to itself. The general rule still needs a preservation proof for the branch computation. Recursive calls require an independently justified induction hypothesis.

### Recursive call preservation

[RecursivePreservation](../src/Agda/Core/Metatheory/RecursivePreservation.agda) gives a call family a source and result type for each input at each state. A local step receives preservation hypotheses only for states reachable by an edge. `Calls.prove` discharges recursion by accessibility. `binary` connects an actual stored two-lambda body with its simultaneous instantiation, and `rewind` carries a preserved result back to a typed call.

[RecursivePreservationAudit](../src/Agda/Core/Metatheory/RecursivePreservationAudit.agda) uses the checked signature from OpenResultAudit. Its function returns the accumulator on an empty list and calls last m ms on a cell with head m and tail ms. The state records the remaining list length. The accumulator coordinate is constant zero, so changing the accumulator is unrestricted. The proof checks membership of the concrete matrix in the stored graph and satisfies its strict comparisons at each tail call. SignatureTermination.from-raw supplies accessibility. The same proof excludes a transition from a state to itself.

`last-preserved` requires preservation of the initial accumulator and each head, typing of each list spine term and evaluation exposing each cell or the empty list. These premises allow suspended inputs. The step uses Selected.resume with the graph induction hypothesis. A separate recursion on the input evidence defines the selected value and proves its evaluation. Determinism identifies this value with the one in the preservation certificate. For finite argument trees, `indexed-last` also connects to the whole-signature result interpreter. Nested examples cover arbitrary pairs of list lengths.

The graph and its accessibility come from ordinary acceptance. The step, matrix simulation and input evidence are supplied explicitly. General synthesis of these proofs for other accepted definitions remains open.

### Typed tree replay

[TypedTreeReplay](../src/Agda/Core/Metatheory/TypedTreeReplay.agda) indexes typing evidence by the finite evaluation tree used by the termination proof. At each node it records the source typing, the typing of the evaluated constructor, and its own parameters and field derivation. Inversion follows any final conversions to the constructor introduction. Recursing over the field derivation preserves the dependent telescope tail instantiated by the preceding field.

For constructor evaluations with annotation steps, `derive` obtains this evidence from the tree, its shape proof and root typing. For more general evaluations, `Replay.tree` invokes the partial preservation validator on the supplied traces. This can fail. The finite shape alone cannot establish typing.

[RecursiveInputAudit](../src/Agda/Core/Metatheory/RecursiveInputAudit.agda) derives the spine length and Items witness for last. Only tails contribute to this length. The height of an element can exceed the length of the list. The bounded proof-producing check accepts an annotated list and a let-bound element. It rejects zero annotated as a list, even though the shape recognizer succeeds. The production checker is unchanged.

`all-literals` constructs the indexed result for every natural seed and list of naturals without a search bound. `certified-result` identifies the value in that certificate with the encoded output of an independent Agda function. Its proof evaluates the stored body and uses determinism. The local recursive step and its graph simulation remain specific to last.

### List folds

[OpenResultAudit](../src/Agda/Core/Metatheory/OpenResultAudit.agda) now checks last and lengthAcc together. Both return the accumulator on the empty list and recurse on the tail. The former takes the head as the new accumulator. The latter increments the old accumulator. The stored comparison of the new accumulator with the old list is strict in the first case and unknown in the second.

[ListFoldAudit](../src/Agda/Core/Metatheory/ListFoldAudit.agda) reads a candidate update from the recursive argument. The update grammar allows the head, the seed and repeated successors. A candidate is only a hint. The Match record requires the declared type, the stored case body and exact branch lookups, including the recursive target. The graph search also checks membership of a matrix with a strict tail entry. The negative proof excludes the head update for lengthAcc.

ListFoldPreservation.Checked.Run.step uses the same graph induction for both functions. It measures the list spine and assigns zero to the accumulator coordinate. The recursive hypothesis applies to the updated accumulator after proving preservation of the update and the stored graph edge. The proof transports evaluation across the two applications and the selected case, using source typing at the whole call. It does not derive typing for every intermediate machine state.

For all literal seeds and lists, table-correct equates each certified result with the corresponding mathematical fold. The specializations prove agreement with last or the seed plus the list length. For computed inputs, the shared partial validator accepts a let-bound element and rejects a malformed annotation for either name. The table is exhaustive for this two-definition signature. The generic scan below also recognizes a separate signature with the constructor order reversed.

### Folds across signatures

[ListFoldPreservation](../src/Agda/Core/Metatheory/ListFoldPreservation.agda) takes a checked signature and a function with a closed type A → L → A. The typing proof uses substitution composition to remove the two weakenings introduced by the binders. A Scheme identifies the constructor fields and gives two equations for the substituted branch bodies. Branch lookup uses the supplied constructor names. It also requires a stored graph edge and a proof that the update preserves A given the specified head evidence.

For each typed input spine, preserve uses accessibility of the checked graph. Independently, simulate follows the spine and relates the call to the sequence of accumulator updates in both evaluation directions. Each cell carries evaluation to the selected constructor, so a computed expression can serve as input. Raw acceptance alone does not construct a Scheme or prove the existence of a finite spine.

[ReorderedFoldAudit](../src/Agda/Core/Metatheory/ReorderedFoldAudit.agda) checks a second raw signature. The list comes before its element type and the nonempty constructor and branch come first. The accumulator is a list of bits. Pushing the head onto it requires only typing of the head. For all finite bit lists xs and ys the certified value of revAcc ys xs equals the encoding of reverse(xs) ++ ys, where the independent specification reverses by appending singletons. The round-trip theorem feeds the actual inner application into the outer call. The preservation proof uses finite output evidence from the first call. The independent value proof uses the evaluation of that call to identify the resulting bits. Determinism identifies the certified result with the original encoding.

### Recovering a fold from a declaration

For a checked signature, a definition name and an update language, `Checked.Auto.Scan.run` reads the first domain from the declaration and the datatype and constructor names from the stored case. It tries both orientations. The supported list has no parameters or indices, one empty constructor and one two-field constructor. The field scopes determine where the seed, head and tail occur. The scanner reconstructs the closed binary type, constant motive and case on the second argument. It checks the stored syntax, including the lambda names and recursive target, and searches the checked graph for a strict tail edge.

The update reader receives the seed, head and candidate expression in the actual branch scope. Even an unconditional guess must pass comparison of the entire reconstructed recursive arm. The numeric audit proves that guessing the head for lengthAcc fails. The reversal audit recovers the nonempty-first orientation and separately rejects swapped constructor roles and an incorrect accumulator type.

`Auto.Result.build` derives the branch substitution equations from the recovered layout and stability of the update under substitution. Custom update languages supply stability and preservation. The constructor fragment below derives both. The caller still needs a preserved seed and a typed finite input spine. This is an erased partial proof procedure. Failure can mean unsupported syntax. No claim of completeness or change to runtime acceptance follows.

### Synthesizing constructor updates

`Checked.Automatic.infer` starts with a checked definition. It reads the element type from the first field of the nonempty constructor and tries two sufficient input predicates in order. With weak evaluation, lengthAcc and revAcc need only a typed head. The last function can return a head directly, so the procedure asks for evaluation and preservation of that head. The audits prove the inferred predicates by equality. They also show that typing alone fails the last check.

[FoldUpdate](../src/Agda/Core/Metatheory/FoldUpdate.agda) represents an update by a term with two variables for the seed and head. Applying an update is simultaneous substitution. Stability follows from substitution composition. The reader admits these two variables and nested datatype constructors. The type checker currently handles constructors without parameters and compares types syntactically. It checks each field against the telescope instantiated with preceding fields. The substitution laws for constructor results and telescopes transport these checks to every closed instance. This proof only needs typing of the variables at field positions.

The reversal audit checks a nested update that pushes the head twice. It rejects a list in the bit position, a bit in the list position and an error inside a nested push. The numeric model remains independent of the generic update reader. Successful synthesis returns a Scheme for use with graph induction. It leaves the preserved seed and a typed finite spine as input obligations. Evaluation here stops at the outer constructor and does not normalize all fields.

### Finite outputs of recursive list folds

[Automatic.output](../src/Agda/Core/Metatheory/ListFoldPreservation.agda) checks that the accumulator and list types agree and that the open update is exactly the nonempty constructor applied to the current head and the old accumulator. This rules out last and lengthAcc. The proof uses the field layout to turn the open equality into an equation for every closed update.

A Finite certificate supplies both preservation of the original term and a spine of known length. Given a seed of length j and an input of length k, Output.produce constructs a certificate for the application itself with length k + j. Each step adds a cell to the accumulator spine. The simulation transfers its final constructor evaluation back to the application, preserving the tail evidence. Output.produce-heads proves that the observed heads are the input heads in reverse order followed by the seed heads. This statement concerns terms and does not require the heads to be normal forms. Output.iterations preserves length for any number of repetitions from an empty seed.

[ReorderedFoldAudit](../src/Agda/Core/Metatheory/ReorderedFoldAudit.agda) supplies the empty constructor proof and a checker for bit literals. Output.Search.recover traverses constructors and saturated calls to the same recognized fold. A nested example computes both arguments and a tail. Its four recovered heads are False, True, False, True. Placing a list in the head position or a bit in the seed position fails the search. The transfer below extends this result to a distinct consumer. Recovery through more expression forms remains open.

### Composition across list folds

[FoldComposition](../src/Agda/Core/Metatheory/FoldComposition.agda) links two recognized definitions in one checked signature. Alignment compares the list type, the empty constructor and the open two-field template. Comparing the template once allows arbitrary computed tails. A compatible link also maps the producer’s head evidence to the consumer’s. Transfer preserves the expression, length and order of all heads. The link can forget evaluation evidence but cannot manufacture it.

[FoldCompositionAudit](../src/Agda/Core/Metatheory/FoldCompositionAudit.agda) checks reverse, lengthAcc and last together. Reverse supplies typed heads. This suffices for lengthAcc. The direct link to last fails because that function can return a head. The failed link says nothing about whether a particular head terminates.

[FoldLengthAudit](../src/Agda/Core/Metatheory/FoldLengthAudit.agda) proves that for every input with a certified spine of length k, lengthAcc zero (reverse nil xs) evaluates to the numeral k and the certified result equals that numeral. No intermediate literal encoding is required. The partial input search calls the ordinary checker on the heads. A computed head and a computed tail pass with length three. A list in head position fails.

[FoldSelectionAudit](../src/Agda/Core/Metatheory/FoldSelectionAudit.agda) supplies the missing evidence by evaluating each observed head and checking its result. The concrete two-element test separates spine recovery and head validation, then transports the evidence along an exact head sequence equality. One unit of fuel is insufficient for the computed head. Sixteen suffice and the certified last value is one. This example does not give a general fuel bound or a theorem that all typed heads evaluate.

### Mixed producers and checked head evaluation

[FoldPipeline](../src/Agda/Core/Metatheory/FoldPipeline.agda) returns a finite spine together with its length, an ordered list of head terms and a proof that this list agrees with the spine. Each entry is indexed by the actual definition it certifies. The scanner can use a registered call as the seed, input or tail of another call. Ordinary push folds can be discovered using bidirectional evidence transfer. A mapped producer instead supplies a head transformation, preservation of head evidence and an equation for the substituted update.

[MixedFoldAudit](../src/Agda/Core/Metatheory/MixedFoldAudit.agda) checks reverse and revInc, which reverses and increments each element. The latter fails the plain push test. The checker extracts the first field of the update and reconstructs the full constructor with the old accumulator as tail. It derives preservation for the extracted transformation and rejects an omitted increment. With both entries available the nested calls produce three heads in order, 0, 1, 1. Removing the second entry makes the same search fail. This fixture uses zero leaves. The audit still selects the registry entries explicitly.

[FoldSelectionAudit.run](../src/Agda/Core/Metatheory/FoldSelectionAudit.agda) recovers a reversal spine and computes a cheap preview of the heads directly from the source. It evaluates and type-checks these terms and requires syntactic equality with the recovered sequence before attaching the resulting evidence. Unsupported comparisons may fail. The automatic call succeeds with fuel 16, returns one and fails with fuel 1. The proof uses evaluation determinism to compare the automatic result with the independently staged certificate. The ordinary reversal preview remains separate from mixed selection.

[MixedSelectionAudit](../src/Agda/Core/Metatheory/MixedSelectionAudit.agda) uses a certified sequence equality to stage the mixed result. It checks each numeric constructor head at the required type and attaches its evaluation proof to the original spine. This yields a preservation certificate for last on the mixed sample. The consumer currently requires the staged equality and constructor heads.

### Ordinary acceptance and result certification

The [premise map](termination-acceptance.md) separates graph facts from value assumptions. A successful head check gives the edge needed by a semantic call plan once arguments are realized. Raw acceptance now yields local runs on selected traversal paths, including both recursive sites of walk. Closed let replay recovers one class of missed definitions. The acceptance audit rules out unrestricted constructor-tree output and unrestricted evaluation with axioms.

### Recursive lets and dependent results

[LetCallAudit](../src/Agda/Core/Metatheory/LetCallAudit.agda) certifies `walk x (s n) = let y = walk x n in walk (s y) n` for all numeral pairs. The head proposed by `hint` must pass full inspection of the bound expression with the unknown guard. The body keeps the enclosing guard. The bound value supplies both a finite height and a family witness. The audit checks both edges, removes each decrease independently and tests repeated use of a closed let variable.

[IndexedResults](../src/Agda/Core/Metatheory/IndexedResults.agda) relates the finite tree to the type of the original closed call. `At.connect` combines preservation with a reduction of the result type to a datatype. Evaluation determinism identifies the constructor and fields with those in the finite tree. `ReachableIndices.Family.recover` gives typed fields and a path of typed conversions from the constructor indices to the requested indices. This path need not be syntactic equality.

`At.replay` uses the evaluation trace in a transparent finite tree. `At.check` and `infer` support opaque trees through bounded evaluation and typed replay. These procedures may fail. The general termination certificate alone does not establish type preservation for every call.

[IndexedResultAudit](../src/Agda/Core/Metatheory/IndexedResultAudit.agda) proves the indexed result for `pack n = box n` at `Box n` for every closed, typed, finite natural input. It exercises inference, explicit checking and direct replay at one, and rejects `pack 1` at `Box 0`.

### From direct call certificates to descent to descent

[MeasuredArguments](../src/Agda/Core/Metatheory/MeasuredArguments.agda) interprets the size environment under a closing substitution. An observation gives the size of a term with a particular list of arguments. A function field can have a different size at each application. For example, `grow n` has size n and each such result is below the root. The proof never needs a single finite bound for all the results of `grow`.

`InScope.branch` extends the checker environment and the runtime substitution with the same fields. It requires each observed field result to be smaller than the scrutinee. `let-body` carries a computed row into a let binding. Given a valid environment, guard comparison and argument evidence, `matrix-sound` proves satisfaction of the actual `buildCallMat` result. `Checked.At.realize` uses the destination, definition body, arguments and edge membership from a `TCFunCall` certificate. The caller still supplies a strict position and the observations for that call.

In [BranchingRankAudit](../src/Agda/Core/Metatheory/BranchingRankAudit.agda), `cover` runs the call checker on the two reconstructed recursive expressions against the collected graph. The accessibility proof uses those certificates for every selector. [ArgumentAudit](../src/Agda/Core/Metatheory/ArgumentAudit.agda) checks nested pattern equations for 2, strict comparisons for 0 and 1, a weak comparison for the reconstructed 2, and unknown entries for 3 and a missing argument. It also checks an annotated let binding and a two-field extension.

### Replaying pattern equations

[PatternReplay](../src/Agda/Core/Metatheory/PatternReplay.agda) proves that a successful `findPatEq` lookup selects an equation with the requested datatype, constructor and ordered list of field variables. Under a closing substitution, extending a branch preserves the values of earlier variables and assigns the actual fields to `rScopeVars` in order. The proof follows the production matcher. Its local decisions in [Termination](../src/Agda/Core/Rules/Termination.agda) now use explicit pattern matching and `maybe` so that the general proof can split on intermediate results.

[PatternReduction](../src/Agda/Core/Metatheory/PatternReduction.agda) validates a new equation from a closed reduction of its scrutinee to a constructor. Given valid equations, `replay` proves that a term recognized by `evalTermVar` and the selected variable have a common reduct after substitution. Each field can take a different number of parallel reduction steps.

[MeasuredPatterns](../src/Agda/Core/Metatheory/MeasuredPatterns.agda) derives argument rows from observations when the size relation respects the replayed equations. [NormalPatterns](../src/Agda/Core/Metatheory/NormalPatterns.agda) proves this compatibility by confluence for observations defined by reduction to designated normal forms. Its `Frame` combines the closing substitution's size evidence, validity of the equation table and bounds for nullary constructors. Parameters, let bindings and case branches preserve these properties under their stated local hypotheses. The resulting `matrix` theorem takes a guard comparison and observations of the supplied arguments up to the callee arity.

[PatternAudit](../src/Agda/Core/Metatheory/PatternAudit.agda) splits the numeral n + 2 twice, then reconstructs it with an annotation around the inner successor. For every n, `different` rules out syntactic equality and `recovered` supplies a common reduct. The derived matrix records equality or decrease for the reconstruction and strict descent for n + 1 and zero. The audit also covers a shifted equation under a let, a computed scrutinee with an annotated field, and a nullary match.

General termination still needs a size interpretation for arbitrary typed values. The normal-form construction requires observations of the relevant arguments, strict descent for the fields and their applications, and a lower bound for nullary values. It cannot assume that every program normalizes in order to prove termination. The branching example uses a separate path domain. A whole-program proof still has to construct the local simulation for all evaluated calls. Guarded productivity requires a separate interpretation.

## 2. Audit of the twelve original obligations

**Agda proves `CoreMetaHyp → ⊥` for every signature** in [ObligationAudit.agda](../src/Agda/Core/Metatheory/ObligationAudit.agda). The same holds for the older `CoreSRHyp`. A theorem with either premise remains a checked implication, but cannot certify a program. Four original fields still have counterexamples. Head preservation is proved independently of all eleven remaining fields in the four legacy records.

[AuditSupport.agda](../src/Agda/Core/Metatheory/AuditSupport.agda) defines `FieldType`. It extracts the statement of a single projection without assuming the enclosing record. The signature-specific examples compute successful `checkRawSignature` results. A checked signature does not ensure every raw conversion used in a proof relates well-typed terms.

| Original field | Status after the repair |
|---|---|
| `cs-convType-subst` | [type-substitution-refuted](../src/Agda/Core/Metatheory/ObligationAudit.agda) substitutes the identity for a neutral function. The applications reduce to distinct primitive type heads. |
| `cs-convTerm-subst` | [term-substitution-refuted](../src/Agda/Core/Metatheory/ObligationAudit.agda) rules out the resulting term conversion independently by inversion. |
| `ci-convHeadSafe` | Proved in all contexts by [ConversionHeads.preserve](../src/Agda/Core/Metatheory/ConversionHeads.agda). |
| `ci-convType-trans`, `ci-convType-sym` | Open. [CheckedObligations.agda](../src/Agda/Core/Metatheory/CheckedObligations.agda) excludes the old neutral application. |
| `ci-con-tel`, `ci-rec-proj`, `ci-case-motive` | Open. [TransportAudit.agda](../src/Agda/Core/Metatheory/TransportAudit.agda) excludes the old operator comparison via a neutral head. |
| `us-absurd-impossible`, `us-branch-unify-iota` | Open. [BranchAudit.agda](../src/Agda/Core/Metatheory/BranchAudit.agda) excludes the conflicting constructor typing. |
| `ous-tyBranch-unify` | [open-unify-refuted](../src/Agda/Core/Metatheory/BranchAudit.agda) substitutes against the solution of an open equation and excludes all three typings of the resulting branch. |
| `ous-tyBranch-absurd` | [open-absurd-refuted](../src/Agda/Core/Metatheory/OpenCycle.agda) substitutes opaque constants in a typed context. The syntactic cycle `s x = x` becomes `s f = f`. The branch is still unreachable, but no available rule can certify it. |

### Executable fix and positive results

* The checker used to accept a function from an inhabited type to an empty type by declaring a reachable constructor absurd. For `p q : P` in Prop and `c : D p`, proof irrelevance gives `c : D q`. Constructor discrimination on that index was unsound. The unifier now uses conversion for proof equations. The rules require a non-Prop head for solutions, injectivity, cycles and constructor conflicts. The independent verifier checks the same restriction. [Regression tests](../test-hs/Main.hs) cover the invalid function, a forged certificate, and the valid inhabitant.
* [proof-indices-cannot-conflict](../src/Agda/Core/Metatheory/ProofIndices.agda) proves that no sequence of unification steps can derive a conflict from a telescope consisting entirely of proof equations. This covers dependent tails and swaps. It leaves mixed telescopes open.
* [CheckedOutput1 through CheckedOutput5](../src/Agda/Core/Metatheory/Examples.agda) compute successful `eraseSignatureFromWf` results. Each proof transports the production theorem along equality of optimized outputs and applies verified lowering. Equality here is specific to those examples.

### Rules for reusable evidence

[PersistentTyping.agda](../src/Agda/Core/Metatheory/PersistentTyping.agda) defines `Valid Γ g` for typing, typed equality and conditional branch judgments. A certificate carries a derivation now and a way to produce one after any `CtxSubst`. The latter is a local obligation. The direct typing and equality constructors discharge it using existing substitution lemmas. Symmetry, transitivity, casts and proof irrelevance construct new certificates from certified premises. Proof irrelevance requires a well-formed proposition and two inhabitants.

A single instantiation uses `later`. For repeated instantiation, `Env` provides evidence that the chosen substitution composes with subsequent context substitutions. The module proves composition, constructs the empty environment and provides extension with a weakening witness. It makes no claim that every raw substitution has this property.

[CheckedReduction.agda](../src/Agda/Core/Metatheory/CheckedReduction.agda) uses `certify-typing` to obtain reusable typing derivations, including supported cases. The Agda procedures `certify-types` and `certify-terms` inspect endpoint derivations and reject unsupported cases. [ProofObservationAudit.agda](../src/Agda/Core/Metatheory/ProofObservationAudit.agda) checks proof inhabitants, an invalid level argument and annotation reduction.

A branch guarded by `under a u v g` can produce `g` only when supplied with typed equality of the instantiated indices. Guards can nest. [BranchAudit.agda](../src/Agda/Core/Metatheory/BranchAudit.agda) derives the matching body and rules out the conflicting equation. [OpenCycle.agda](../src/Agda/Core/Metatheory/OpenCycle.agda) proves the concrete equation `s f = f` impossible after substitution. This is a result about the conservative equality relation. Using it to eliminate kernel branches still requires a proof that every reachable case supplies the corresponding equality. Failure of the comparison procedure alone never proves impossibility.

### Dependent transport

[DependentTransport.agda](../src/Agda/Core/Metatheory/DependentTransport.agda) constructs local evidence for a change of type. Syntactically identical types need no cast. Other comparisons check the formation of both types at a common sort and use either a shared stable reduct or argument comparisons for matching datatype and record heads. Each argument comparison checks both inhabitants at the type obtained from the preceding left arguments. This includes proof arguments.

The `push` lemma transports an argument comparison under a context substitution. The `after` theorem proves the resulting cast survives substitution, and `reusable` transports a persistent typing certificate. These results concern the supported comparisons. They do not establish transitivity of arbitrary raw conversions.

[SubstitutionCongruence.agda](../src/Agda/Core/Metatheory/SubstitutionCongruence.agda) proves that a supported type family maps pointwise related substitutions to convertible types. Each pair of images must be identical or reduce to a shared stable weak head normal form. The relation survives further context substitutions. For a typed argument comparison, `typed-joins` derives this relation when every successive domain is non-propositional. The current comparator uses proof irrelevance for propositions, so the derived path declines those comparisons and leaves them to the local checks.

The family recognizer `derive` supports variables, rigid atoms, nullary constructors, universes, and datatype and record heads with atomic arguments. Fixed universe levels can use zero, successor and maximum, including the levels produced by function formation. Infinite sorts are also supported.

For dependent functions, `lift-related` weakens each common reduct into the extended context and assigns the same fresh variable on both sides. `pi-head` uses the left domain for the codomain comparison. The recognizer handles nested functions and the following forms of application.

- A definition without a body can take a sequence of atomic arguments. Each step needs an explicit function type and substitutes the left argument into the codomain to find the next domain.
- The newest bound function variable can take a sequence of atomic arguments directly in the codomain. Each intermediate type must expose a function type. `Bound` records that the variable stays fresh. This proof applies to the whole function type. It cannot justify treating a free function variable as permanently neutral.
- A literal lambda applied to an atomic argument is supported when the body has a stable outer constructor and admits a head congruence proof. `beta-reduce` follows the two Krivine transitions into the body. `beta-congruent` permits different captured substitutions as long as their images are related. For example, applying `λ i → D i` to two related indices yields convertible types even if the resulting indices differ syntactically.

For a free function variable, the case validator uses `motive-inputs` and `compare-images` to check the actual substitutions. If both functions are lambdas, determinism of reduction turns their computational comparison into equality of the lambdas. The validator then compares the arguments and uses the body proof. This gives a conversion at those particular substitutions. It does not give a uniform `Family` certificate for the open application. The erased comparison in `StableConversion` accepts identical lambda binders with syntactically matching bodies. It does not decide alpha equivalence or change the production converter.

The identity lambda has a variable body, so the machine must also evaluate its argument. The separate closed theorem `identity-join` requires evaluations of both arguments to the same stable value. `identity-results-apart` in the obligation audit proves this conclusion impossible for the earlier example with distinct primitive types.

### Typed substitutions and open terms

[TypedSubstitution.agda](../src/Agda/Core/Metatheory/TypedSubstitution.agda) packages two `CtxSubst` derivations and computational agreement on every variable in `Pair`. The `telescope` theorem builds a pair from one comparison along the left telescope. It requires direct typing evidence for each endpoint and a family certificate for each domain. At each step the right argument is cast to the right instance of its domain. Proof-only comparisons are excluded.

The `keep` lemma lifts both substitutions under the same fresh binder even when the two domain instances differ. The right substitution uses a cast of the fresh variable. Weakening preserves the equations for let-bound variables. For a direct source typing with substitution evidence, `open-images` proves both endpoint typings and conversion of the codomain. In the example `f i x`, the type of `x` depends on `i`. The result remains neutral because `f` stays bound. The isolated application still has no unrestricted family certificate.

### Changing domains in open contexts

[BinderTransport.agda](../src/Agda/Core/Metatheory/BinderTransport.agda) constructs the identity context substitution, including the equations for let-bound variables. Given a substitution `σ` from `Γ` into `Δ`, `extend` lifts it under a source domain `A` and a target domain `B` using a conversion from `B` to `A[σ]`. This direction lets a lookup use the new variable where the old one was expected. For the identity substitution, `change` moves a persistent body derivation to the new context without changing the body syntax. Then `abstract-body` converts the result type in the new context and constructs `TyLam`.

[PairedBinders.agda](../src/Agda/Core/Metatheory/PairedBinders.agda) applies that construction twice per binder. Given a typed pair, `align` checks domain formation in the growing target context, checks equal quantities and compares each target domain to both source instances. The target domain can differ from both. The result retains computational agreement, both context substitutions and all the open variables. The theorem `both` instantiates any persistent goal, `at-left` puts both typings at the left result type given a reverse bridge, and `formed` derives formation of both type images and their conversion given a forward bridge.

[BinderAudit.agda](../src/Agda/Core/Metatheory/BinderAudit.agda) exercises a telescope with `z : B`, `w : D z` and `t : D x`. Two substitutions send `x` to `no` and `(no : B)`. The shared telescope uses a twice-annotated index. Both images of `t` can be typed at `D no`. The tests reject a different Boolean index and a changed quantity. They also derive formation and conversion of both images of `D x` from its source typing.

### Uniform evaluation

The fuel-bounded procedure `run` searches for a `Uniform` computation. Success supplies an evaluation to the corresponding result under **every** closing substitution. It can unfold definitions with bodies, contract applications and lets, erase annotations, project fields and select known branches. It stops when a computation demands an unknown variable. For instance, a known branch can return `D i` with `i` still open, while selecting a branch by inspecting `i` needs more evidence.

Given a typed pair, `evaluations` obtains both closed traces from a single uniform computation and a congruence proof for its result. `checked-images` also provides endpoint typings for direct source derivations with substitution evidence. The case validator uses the conversion-only procedure `compare-images` after comparing indices. Conversion evidence alone does not establish typing of either case.

### Case selection after substitution

When uniform evaluation requires an input, `paired` can resume a case using the two environments. For an atomic scrutinee such as a variable, `same-value` uses computational agreement and determinism to show that both closed evaluations expose the same value. When a constructor is already visible, `choose` can instead use related atomic field images. This permits fields that differ syntactically.

`branch-image` proves that binding the evaluated fields after substitution agrees with extending the substitution by those fields. `selected` then lifts a comparison of the selected body through both case evaluations. Search follows the selected branch, including nested matches and cases under a beta redex. Exhausting fuel, encountering an absent or absurd branch, or failing to relate the inputs yields no certificate.

`CheckedReduction.certify-typing` handles a separate obligation. For a supported `TyCase`, it builds a typing derivation valid under every `CtxSubst`. Ordinary branches use substitution under the constructor telescope. Branches justified by a constructor reduction transport that reduction, including evidence for unreachable alternatives. Certificates can nest under lambdas, applications, lets, annotations and supported casts. The direct fragment remains the fallback for other typing rules.

`certify-images` combines this typing certificate with conversion for a particular typed pair. The regression test instantiates one open case at `no` and `(no : B)` and obtains both typings and conversion. Other tests inspect a field in a nested match, reject conflicting indices, reject insufficient fuel and exclude an unguarded unification solution from structural replay. The structural proof does not cover `TyBBranchUnify` or `TyBAbsurd` based on a conflict. The existing guarded and instance-specific checks remain available for those branches.

### Applications and case selections during evaluation

`Evaluated` relates closed computations that evaluate to two instances of one stable head with related substitutions. `beta-evaluated` takes evaluations of the functions to lambdas and a certificate for their instantiated bodies. `case-evaluated` takes evaluations to the same constructor, both branch lookups and a certificate for the bodies instantiated with their respective fields. These rules compose through arbitrarily many finite steps. `evaluated` gives conversion and `evaluated-after` proves that conversion survives context substitution. These theorems require evidence for the selected computations. They do not prove termination or branch reachability.

The local validator also works in open contexts. `DependentTransport.compute` checks both types at a common sort and uses the production reducer. For different stable results headed by the same datatype or record it checks both results and compares their arguments at the appropriate telescope. The `computed` constructor of `Bridge` records the reductions and the result comparison. The proof of `after` transports both reductions under further substitution. Failure to reduce within fuel or to compare the results remains inconclusive.

The nested test evaluates a function that matches a Boolean and calls another function in the selected branch. The results are `D no` and `D (no : B)`. Agda proves they cannot be obtained as a single shared weak head result of the original computations. The validator derives conversion by comparing the indices. The other branch computes to `B` and fails the comparison with `D no`.

### Scope of transport

These are conversion proofs. The caller still needs typing evidence where the typing rules require it. The syntax recognizer alone still excludes general computation, variable universe levels and non-atomic arguments.

`constructor-fields` derives casts down a dependent telescope of any length from the parameter comparison. `motive` combines the index comparison with evaluation of the scrutinee. The validator tries these proofs first for constructor fields and ordinary branches, then falls back to local type comparisons.

`projection` derives conversion of the stored field type to the projection type from related parameters, record evaluation and stable evaluations of the preceding fields. It requires no evaluation of the selected field or later fields. The validator retains its local lookup path so that it can also handle records without evidence for the entire prefix.

[FieldTransport.agda](../src/Agda/Core/Metatheory/FieldTransport.agda) aligns the source and requested constructor telescopes at the actual field values. It compares field quantities and types, then substitutes the same value into both tails. Alignment implies the original `ConvTelEq` conclusion and preserves direct typing and substitution evidence. For projections, `project` recovers the actual record fields under casts, applies `TyTermS-lookup` and compares the resulting type with the requested projection type.

[TransportExamples.agda](../src/Agda/Core/Metatheory/TransportExamples.agda) exercises these proofs directly. Examples cover a record whose second field depends on the first, a constructor whose field depends on a parameter, and a case whose result type depends on the index. Each has a negative check for a conflicting Boolean index. The function examples change the outer index in `(x : D i) → F i x` and `(f : B → Set) → f i`. Negative checks cover an extra argument, a definition with a body, and the isolated open body `f i`. The beta tests also specialize that body with an actual function index, accept a change of annotation on the argument and reject a different lambda body.

### Case evaluation with constructor fields

[GuardedCase.agda](../src/Agda/Core/Metatheory/GuardedCase.agda) builds a context substitution for a dependent field telescope from field typings with `DirectTyS` evidence. It transports the tail at each extension. `Selected.iota` instantiates a certified body, discharges its guards using typed equalities at the actual fields and computes the motive at the constructor and its indices. This step uses neither the legacy global assumptions nor a second type check of the instantiated body.

`Selected.check` compares the computed result with the requested type using local transport evidence and tries to establish each guard. `Selected.branch` packages a typed instance and a scrutinee reduction as a kernel branch. In [BranchAudit.agda](../src/Agda/Core/Metatheory/BranchAudit.agda), the same open body passes for `wrap no` and fails the guard for `wrap yes`. The matching case evaluates to `no` and `safe-preservation` covers every evaluation of that case.

[CheckedReduction.agda](../src/Agda/Core/Metatheory/CheckedReduction.agda) uses this substitution proof for ordinary certified branches with no guards. For a branch already certified by scrutinee reduction, determinism identifies the selected fields. For a unified branch the validator first tries the derivation below. If a derivation cannot be reused, replay still checks the instantiated body independently.

### Replaying a unification solution

[UnificationReplay.agda](../src/Agda/Core/Metatheory/UnificationReplay.agda) translates the original telescopic equation into typed guards. Each successive index type is instantiated with the preceding constructor indices. The trace determines which fields survive each variable solution or swap. Let `θ` be the actual constructor fields, `τ` the substitution produced by the unifier, and `ρ` the surviving fields. Replay checks the guards at `θ` and validates the residual context.

[TraceFactor.agda](../src/Agda/Core/Metatheory/TraceFactor.agda) characterizes exact instances for arbitrary traces, including traces with a nonempty final equation. `Plan.Exact` asks for a local equality when a variable is eliminated. Kept variables are inherited, swaps permute fields, and reduction, deletion and injectivity leave the substitution unchanged. `Plan.factor` shows these equations imply `composeSubst τ ρ ≡ θ`. Conversely, `Plan.necessary` derives the equations from any exact factorization and `Plan.unique` proves that its residual equals the one computed by replay. This concerns the substitution induced by a trace. It does not show that the trace solved the index equations or that every reachable constructor is an exact instance.

`CheckedReduction.refined` now checks syntax only at eliminated fields for exact reconstruction. The checker may be inconclusive on unsupported syntax. `Trace.specialize` uses the resulting equality for both the body and its type. If the unifier solved every variable, replay can reuse the closed derivation, even for a nested case. Otherwise it validates the remaining context, including let equations, and uses the typing certificate. Both replay paths check the original guards.

When exact reconstruction fails, [BodyReplay.agda](../src/Agda/Core/Metatheory/BodyReplay.agda) tries to derive typing for the actual closed body. It reuses identical subterms and can replace a subterm when both sides are linked by a path of satisfied guards. The guard supplies typing for the replacement. Conversion adjusts its type. Replay descends through casts, applications, type annotations with checked conversions and matching data or record constructors. Each actual field determines the telescope for the remaining fields. Replay checks conversion back to the original result type before the final cast to the requested type.

[GuardChain.agda](../src/Agda/Core/Metatheory/GuardChain.agda) searches in both directions. Each discovered endpoint carries a `TermEq` proof from the starting term. The intermediate terms must match syntactically. If the edge types differ, `DependentTransport.carry` uses a bridge to move the incoming equality to the next edge’s type before applying `chain-term`. It retypes both endpoints and uses sort preservation for proof irrelevance. The audit constructs a path through a term typed at both `D no` and `D (no : B)`. It scans at most once per equation for each starting term, allowing edges listed in reverse order without unbounded recursion on cycles.

Under matching lambda binders, replay first derives the changed body in the original context. It compares both body leaves with the images of closed guard endpoints in the extended context. `CheckedReduction.lift-closed` uses typed substitution from the empty context to derive typing there. Replay can fail if it cannot certify that substitution. To recognize identical function types, `DependentTransport.same-type` compares the sort, binder name, quantity, domain and codomain.

Replay then tries `BinderTransport.rebind` when the expected function type changes. The audit exercises this operation directly, through unification replay and inside a changed annotation. It rejects a wrong codomain even when the new domain is convertible. A nested test compares `(z : B) → (w : D z) → D i` at two convertible indices and rejects a different Boolean. A separate path casts a whole function. For two syntactic Pi types with equal binder names, sorts and quantities, `DependentTransport.bridge` checks formation of both types and compares codomains in the left extension as required by `CTPi`. The resulting conversion survives further context substitutions by `DependentTransport.after`.

The audit proves that exact replay accepts a surviving lambda and a swapped solution. The old whole-substitution comparison fails on that lambda. The `guard-only` and `no-factor` proofs still exhibit an annotated Boolean that satisfies the guard even though no residual can reconstruct its syntax. Replaying the derivation now succeeds for the variable itself, an application to that variable, and a constructor whose field and result index both change. A guard for `no` and `(no : B)` cannot authorize a replacement with `yes`.

A three-edge test uses reversed equations in non-path order. Replay succeeds both at the root and beneath a lambda. Removing the middle equation blocks the replacement even though the endpoints compute to the same Boolean. A separate test rejects replacing the closed Boolean with a locally bound variable of the same type.

This gives typing on success. It does not derive equality of arbitrary bodies or guarantee replay for every satisfied guard. Different binder names, bodies without substitution evidence and conversions outside the supported comparisons may still require separate validation.

[BranchAudit.agda](../src/Agda/Core/Metatheory/BranchAudit.agda) tests dispatch without fallback. The branch checker produces a unification trace that replay accepts. A nested branch accepts `wrap no` and rejects `wrap yes`. A separate right-hand solution leaves a field that the body reads. Replay accepts a Boolean there and rejects a level even when the solved field agrees.

### Recovering equations from constructor typing

[ReachableIndices.agda](../src/Agda/Core/Metatheory/ReachableIndices.agda) inverts a closed constructor typing at a declared datatype through arbitrary casts. `Family.reachable` recovers the original parameters, typed fields and a path from the constructor indices to the declared indices. Each step retains the left parameters used to type its index comparison. The proof allows opaque definitions. A closed neutral stays stuck under its elimination stack.

`Observe.propagate` follows a selected index through this path. Its type must expose the same computational datatype for every parameter spine and earlier index prefix. The remaining indices may depend on it. Constructor tags and bare opaque constants survive the comparison. Distinct tags give a contradiction. For a nullary constructor, the tag determines the entire value, so `Observe.equation` gives typed equality when supplied with type formation and endpoint typings. Raw comparisons alone do not supply those typings.

[BranchAudit.agda](../src/Agda/Core/Metatheory/BranchAudit.agda) uses this result to exclude `wrap yes : D no` and derive the generated guard for any `wrap u : D no`, including reducible fields. [OpenCycle.agda](../src/Agda/Core/Metatheory/OpenCycle.agda) proves that `k : D f f` while `c : D f f` is impossible. Whatever hidden parameter `c` uses, its index starts with a successor and cannot reduce to the opaque constant `f`. This proof survives the loss of the original syntactic cycle.

### Constructor fields and finite cycles

`Project.index-chain` and `Project.parameter-chain` extract comparisons at a computational slot. When both ends reduce to the same constructor, `inject` recovers the field comparisons at each step's own parameter spine. `Project.field-chain` can select another computational slot inside those fields, so the argument iterates through nested constructors. The selected datatype head must be uniform over all left prefixes. `chain-equation` recovers typed equality for a chain ending at a nullary constructor given endpoint typings and type formation.

In `OpenCycle`, the constructor `c` has type `D u (s u)` for a hidden parameter `u`. The theorem `finite-cycle` excludes `c : D v v` whenever `v` computes to a finite numeral. The parameter and index paths would force `u` and `s u` to have the same depth. This argument needs no normalization assumption because the theorem takes a numeral witness for `v`.

For `c : D v (s zero)`, `recover-predecessor` shows that the original parameter computes to zero and retains its comparison to `v`. The positive tests type `c` at `D (zero : N) (s zero)` and recover typed equality for the annotated predecessor. This checks a cast whose endpoints differ inside the successor.

### When a field stores the type of another field

[DependentIndices.agda](../src/Agda/Core/Metatheory/DependentIndices.agda) handles a telescope containing a type `A` and an element `x : A`. The type of `x` may have a different head for different choices of `A`. The proof reads both comparisons from the same telescope step using its actual left prefix. It requires a computational universe for the type comparison and a fixed non-proof sort for the payload.

`move` transports the original payload typing forward, one cast at a time. `Recover.rewind-trace` works backwards from the final datatype head to recover the earlier heads and the payload comparison chain. `Recover.equation` combines these results for a nullary constructor endpoint with a well-formed final type and a typed final value. This covers fields and indices with the required paired comparisons. It leaves arbitrary computed type families and changing universe levels open.

[DependentIndexAudit.agda](../src/Agda/Core/Metatheory/DependentIndexAudit.agda) checks a signature with `pack (A : Set) (x : A) : Dyn` and `wrap A x : D (pack A x)`. Given any typing of `wrap A x` at `D (pack B no)`, the audit derives that `A` reduces to `B` and that `x` is typed and equal to `no` at `B`. It accepts annotations on both fields, excludes a wrong type or a wrong value through arbitrary casts and checks that proof payloads cannot use this argument.

These results start with a typing of the constructor. Obtaining that typing from arbitrary scrutinee evaluation remains part of subject reduction.

### When a field computes the type of the next field

[CaseContext.agda](../src/Agda/Core/Metatheory/CaseContext.agda) preserves the old selector interface. Its proof now uses `StackReplay.direct` and only instantiates the branch premise at the empty environment. The computed index example calls the general theorem directly and supplies one concrete run per constructor.

`DependentIndices.Computed` follows a selected constructor backwards through a chain of field or index comparisons. If the family computes a common result type on that constructor, the proof constructs a type comparison for each payload step. `payload-guard` derives equality at the original left type for a nullary payload endpoint. It transports the declared value using the family computation. Other constructors may select different datatypes.

[ComputedIndexAudit.agda](../src/Agda/Core/Metatheory/ComputedIndexAudit.agda) checks a family where `choose no` reduces to `B` and `choose yes` reduces to `U`. The constructor `wrap x u` has indices `x` and `u : choose x`. From any typing of this constructor at `D no no`, `guards` derives both equations generated by the unifier. The branch returning the second field is typed by two unification solutions. Its instantiated body has type `B` and every evaluation of the elimination returns `no`. Tests exercise a beta redex, an annotated payload, the other datatype head and mismatches at both positions.

For this elimination, `case-step` lifts preservation for the scrutinee to preservation for the whole case. General subject reduction still requires handling other constructors, motives and unification traces, including families that inspect fields inside the selected constructor.

### Comparing constructors with computed fields

[ConstructorEquality.agda](../src/Agda/Core/Metatheory/ConstructorEquality.agda) certifies two applications of one constructor at a common datatype. The certificate records formation, both typings and a typed comparison of the fields at each left prefix. It gives a raw conversion that survives context substitution. The separate `compare-fields` procedure checks these premises. It leaves the kernel converter and the weak-head relation `TermEq` unchanged.

[GuardSpine.agda](../src/Agda/Core/Metatheory/GuardSpine.agda) translates in both directions between satisfaction of the generated guards of an open telescopic equation and a typed comparison of its two spines after closing substitution. The substitution lemma for telescope tails keeps the types of later fields aligned.

[ConstructorAudit.agda](../src/Agda/Core/Metatheory/ConstructorAudit.agda) uses the computed family above. Two `wrap` values with distinct annotated fields cannot have a common weak-head reduct. The field comparison succeeds and discharges both generated guards. Conversely, constructor typing at `D no no` yields a certificate against `wrap no no`. The audit excludes even a raw computational comparison chain from `wrap no yes` to `wrap no no`. This comparison depends on the selected first field. The certificate alone does not establish that an arbitrary unification trace factors through the actual substitution.

### Repair order

1. Require typed intermediate casts and neutral arguments throughout the declarative rules and checker. The open variable case still allows raw proof comparisons without membership evidence.
2. Extend case certification through more enclosing typing rules and handle computed scrutinees beyond atomic inputs and visible constructors. Cover variable universe levels. General well-typed conversions still need transport for dependent arguments checked at different types and a sound treatment of proof-only comparisons.
3. Handle families that depend on constructor arguments and changing universe levels. Recover typed equations beyond nullary endpoints and handle general cycles and definitionally equal field substitutions.
4. Prove coverage of the optimizing erasure path independently of the conservative compiler, including proof-valued definitions.


## 3. Module Breakdown

| Module | Lines | Role |
|---|---:|---|
| `Assumptions.agda` | 365 | Assumption records and regression proofs for quantity, local definitions and untyped congruence |
| `CoreSyntaxAlgebra.agda` | 766 | Weakening & substitution algebra |
| `CoreMetatheory.agda` | 1,118 | Universe laws and size-change semantics over well-founded domains |
| `CoreTypingMetatheory.agda` | 2,100 | Conversion weakening & universe-level algebra |
| `CoreSubjectReduction.agda` | 2,507 | Canonical forms, repaired `CtxSubst.substLet`, direct substitution with local cast evidence, `CoreSRHyp` |
| `ConversionSubst.agda` | 1,871 | `TyTerm-subst-full`, `evalC-reduces`, `proved-ci-pi-inj`, conditional `case-transport`, `EvalC-SR` and `mkCoreSRHyp` |
| `ErasedCorrectness.agda` | 1,825 | `λ□` big-step semantics & Pass 1 `optETerm` correctness |
| `ErasureCorrectness.agda` | 1,387 | Core `EvalC`, QTT non-interference & erasure simulation |
| `TypedErasure.agda` | 1,809 | Type-indexed `TErases` (`Prop+Type+Level+@0`, zero `IsQOmegaFn`) + `TErases-to-Erases` |
| `OptimizePassesCorrectness.agda` | 1,697 | Pass 2 (`SpecRel`) & Pass 3 (`StripRel`) simulation |
| `OptimizerAnalysisCorrectness.agda` | 1,674 | Unconditional certification of production `SatAt`, `StripLamSafe`, `ConMaskCompat`, `FieldsSafe` |
| `ObservableCorrectness.agda` | 454 | Deep `ObsVal` (literals, `Nat`/`List`/`Vec`, records) & higher-order `ObsShape` |
| `ProductionCorrectness.agda` | 1,060 | Certified compilation through optimization and Core-Haskell lowering, including `compileCertified` |
| `QuantityPolicy.agda` | 148 | Evidence for type syntax and erased applications independent of conversion |
| `ErasureCertificate.agda` | 127 | Structural certificate synthesis and preservation of deep observations |
| `Examples.agda` | 1,288 | Five compiler theorem instantiations and positive and negative certification checks |
| `Conservative.agda` | 215 | Full-arity translation and simulation |
| `TotalCompiler.agda` | 164 | Total compilation and optional validated entries |
| `PersistentTyping.agda` | 143 | Reusable typed equality, substitutions and guarded branches |
| `StableConversion.agda` | 255 | Typed comparison and substitution-safe cast replay |
| `DependentTransport.agda` | 237 | Typed argument comparison, stable casts, computed results and projections |
| `TypedSubstitution.agda` | 363 | Paired substitutions, open endpoint typing and uniform evaluation |
| `SubstitutionCongruence.agda` | 690 | Related substitutions, dependent functions, neutral applications, paired evaluations, telescopes, projections and motives |
| `FieldTransport.agda` | 83 | Constructor field telescope alignment |
| `TransportExamples.agda` | 488 | Positive and negative transport examples |
| `GuardedCase.agda` | 139 | Dependent constructor substitution and guarded case reduction |
| `BinderTransport.agda` | 99 | Changing a domain in an open context and rebuilding lambdas |
| `PairedBinders.agda` | 76 | Paired substitution under an open dependent telescope |
| `BinderAudit.agda` | 202 | Changed domains, annotations, guard paths and open telescope checks |
| `GuardChain.agda` | 83 | Finite guard search with typed composite equalities |
| `BodyReplay.agda` | 134 | Guard endpoint reuse and structural replay of closed branch bodies |
| `BranchFactor.agda` | 58 | Necessary and sufficient obligations for fixed unification traces |
| `TraceFactor.agda` | 232 | Exact instance characterization, residual uniqueness and local reconstruction |
| `UnificationReplay.agda` | 105 | Guard generation and verification of unifier substitutions |
| `CheckedReduction.agda` | 559 | Dependent beta and let contraction, evaluation and validation |
| `ProofObservationAudit.agda` | 109 | Certificate coverage and proof irrelevance regressions |
| `ReductionExamples.agda` | 118 | Five closed subject reduction proofs |
| `RuntimeIR.agda` | 170 | STG-style lazy thunk & closure Runtime IR (`RTerm`, `RVal`, `REnv`, `lowerToR`) |
| `RuntimeIRCorrectness.agda` | 518 | Unconditional big-step & deep observable preservation (`lowerToR-sim`, `lowerToR-preserves-obs`) |
| `CoreHaskell.agda` | 193 | Unscoped, flat integer-tag Core-Haskell AST (`HExpr`, `HAlt`, `HSig`, `HEnv`, `HVal`, `lowerToH`, `lowerSigToH`) |
| `CoreHaskellCorrectness.agda` | 423 | Unconditional scope-erasure round-trip, big-step simulation (`lowerToH-sim`), deep observable preservation (`lowerToH-preserves-obs`, `eTerm-to-core-haskell-preserves-obs`) |
| `SemanticFunction.agda` | 35 | Function interpretation shared by normalization and level evaluation |
| `Normalization.agda` | 329 | Unconditional Tait reducibility normalization, adequacy & consistency for STLC + Gödel System T (`Bool`, `Nat`, `RedNat-elim`) + `⊥` |
| `Reflection.agda` | 721 | Bidirectional MetaAgda (`quoteToRawMacro`, `unquoteFromRawMacro`, `simplifyAndUnquoteMacro`, `quoteDefinitionTC`, `quoteDefMacro`, `compileToCoreHaskell`, `runVerifiedPass`) |
| `Reflection/Checked.agda` | 109 | [Checked revisions](checked-reflection.md), dependency registration and unquotation |
| `Reflection/Queries.agda` | 83 | Closed inference, checking and conversion under a checked signature |
| `Reflection/Compare.agda` | 51 | Typed local comparison for single and batch rewrites |
| `Reflection/Discover.agda` | 365 | Budgeted discovery with indices, explicit small types and disjoint matches |
| `Reflection/ParameterAudit.agda` | 218 | Constructor parameter prefixes, field order, recursive specializations and invalid inputs |
| `Reflection/RecordAudit.agda` | 237 | Record projections, constructor patterns, binder order, installation and rejection tests |
| `Reflection/DiscoverAudit.agda` | 96 | Shared recursive dependencies, case order, conversion and rejection tests |
| `Reflection/Install.agda` | 86 | Generate single declarations and mutually recursive groups |
| `Reflection/InstallAudit.agda` | 89 | Requote generated recursion and check two-field binding order |
| `Reflection/Batch.agda` | 52 | Whole-program rechecking and ordered interface preservation |
| `Reflection/BatchAudit.agda` | 64 | Constant folding, helper replacement and conversion failures |
| `Reflection/Evidence.agda` | 63 | Conservative compilation and optional per-slot preservation certificates |
| `Reflection/EvidenceAudit.agda` | 58 | Reflected constant certificate, exact output and missing slot |
| `Reflection/GroupAudit.agda` | 65 | Mutual calls, requotation and rejection of circular aliases |
| `Reflection/IndexAudit.agda` | 113 | Parameter and index separation, motives and incompatible indices |
| `Reflection/PatternAudit.agda` | 125 | Nested splits, forced variables and impossible branches |
| `Reflection/Patterns.agda` | 211 | Disjoint clause compilation and reconstruction |
| `Reflection/PolyAudit.agda` | 82 | Explicit small type arguments and higher-order mapping |
| `Reflection/CheckedAudit.agda` | 140 | Live round trip, type and conversion tests, invalid source and recursive rejection |
| `DeclarativeConversion.agda` | 267 | Declarative simultaneous parallel reduction (`ParRed`/`ParRed*`) & RST+η+`Prop` declarative conversion (`DConv*`) |
| `DeclarativeUnification.agda` | 83 | Substitution-invariant declarative index constraints (`DeclEqTel`) & head conflicts (`DeclConflict`) |
| `ParallelReduction.agda` | 936 | Unconditional `parRed-weaken`, `parRed-subst`, Takahashi `completeDev`, `parRed-triangle`, `parRed-diamond`, **Church-Rosser `parRed*-confluence`**, `declConflict-subst`, `declTermConflict-not-joinable` |
| `ConfluenceBridge.agda` | 341 | Unconditional Krivine-machine `step-closed-parRed*`, `reducesTo-closed-parRed*`, `evalC-parRed*`, `reducesTo-parRed*-confluence`, `evalC-parRed*-confluence` |
| `DependentCompleteness.agda` | 184 | Thresholds for application, renamed lambda, dependent function types, annotations and lets. |
| `ConstructorCompleteness.agda` | 117 | Dependent spine, family and constructor checking thresholds. |
| `EliminationCompleteness.agda` | 192 | Projection and known-constructor indexed case thresholds. |
| `EliminationCompletenessAudit.agda` | 191 | Checked signature, uniform public runs, evaluation and rejection control. |
| `IndexOutcome.agda` | 139 | Recursive constructor matching and conflict trees yield eventual unifier outcomes. |
| `IndexSolution.agda` | 619 | Solved, clashing and stalled plans with finite swap sequences, constructor cycles and conversion deletion. |
| `IndexCycle.agda` | 87 | Completeness of constructor cycle search and characterization of failure. |
| `IndexCycleAudit.agda` | 114 | Public checker proof for a cycle after reordering dependent binders. |
| `IndexLevels.agda` | 53 | Numeric level deletion in a dependent telescope. |
| `IndexFallback.agda` | 156 | Conversion dispatch and stable refuted level comparisons with arbitrary residual equations. |
| `IndexStuckAudit.agda` | 120 | Public checker proof using the original binder after a delayed mismatch. |
| `IndexClassification.agda` | 71 | Exact eventual classification for a single numeric level equation. |
| `IndexLevelAudit.agda` | 85 | Public checker proof with both convertible and stuck level indices. |
| `IndexSwapAudit.agda` | 165 | Swaps in both orientations, exact two-swap images and delayed cycle stops. |
| `IndexConflictAudit.agda` | 121 | Public inference and checking with a contradiction after two solutions. |
| `IndexChainAudit.agda` | 114 | Mixed solutions with an explicit final substitution and dependent return type. |
| `IndexSolutionAudit.agda` | 97 | Dependent case whose body and return type both use the solved variable. |
| `NeutralCompleteness.agda` | 163 | Branch checking after the scrutinee reduces to a variable. |
| `NeutralCompletenessAudit.agda` | 106 | Public inference and checking for ordinary and indexed open cases. |
| `DependentFragment.agda` | 276 | Structural synthesis and checking with soundness, uniqueness and eventual completeness. |
| `DependentCompletenessAudit.agda` | 119 | Uniform threshold for a dependent let with distinct binder names. |
| `InferencePrincipality.agda` | 190 | All successful inference runs return principal derivations with a unique result type. |
| `CrossFuelAgreement.agda` | 118 | Recover checking traces at the independently inferred type. |
| `CrossFuelAudit.agda` | 62 | Different budgets and a fuel exhaustion control. |
| `CheckerAgreement.agda` | 207 | Exact trace characterization and non-let certificate transfer. |
| `EquationInspection.agda` | 96 | Partial recognition of conversion proofs that respect equations. |
| `ComputedLevelCut.agda` | 150 | Prove inspector completeness and composition for levels with stable reductions |
| `ClosureLookup.agda` | 166 | Resolve saved variable bindings by finite lookup chains. |
| `ClosureMirror.agda` | 245 | Synchronize visible machine steps and preserve readback. |
| `ClosureReplay.agda` | 133 | Transfer evaluation both ways between closures and their readbacks. |
| `LambdaTransport.agda` | 139 | Share open body simplification and compare distinct answers. |
| `ComputingApplication.agda` | 144 | Recover term conversion after application, projection or case computation. |
| `ComputingApplicationAudit.agda` | 152 | Check nested calls, dependent universes and search boundaries. |
| `CaseTransport.agda` | 83 | Lift equation-preserving substitutions through dependent motives and branch lists. |
| `FrameCompleteness.agda` | 203 | Derive sufficient fuel for computing eliminations and type-valued results. |
| `NeutralSearchBound.agda` | 149 | Bound structural and resumed searches for neutral spines. |
| `NeutralTransport.agda` | 186 | Transport neutral applications and projections at the exact substituted type. |
| `NeutralTransportAudit.agda` | 107 | Check dependent results, nested arguments, resumed reductions and the lambda boundary. |
| `StackReplay.agda` | 266 | Transport finite prefixes through open elimination stacks. |
| `ContextualConversion.agda` | 81 | Build and observe connections under beta, zeta and local definitions. |
| `StackReplayAudit.agda` | 79 | Exercise retained bindings, fresh destination names and repeated images. |
| `ReductionReplay.agda` | 153 | Recover continuations from reductions and replay the substituted answer. |
| `LevelReplay.agda` | 134 | Replay local level comparisons at arbitrary offsets and characterize success. |
| `LevelReplayAudit.agda` | 102 | Exercise resumed evaluation, retained local bindings and fuel limits. |
| `LevelCut.agda` | 289 | Compose structural universe inequalities with arbitrary offsets. |
| `OpenLevelCut.agda` | 66 | Recover structural evidence for every open level comparison. |
| `UniverseJoin.agda` | 71 | Compare typed endpoints across convertible universe annotations. |
| `UniverseJoinAudit.agda` | 96 | Exercise composition, substitution and independent checks at distinct levels. |
| `TraceJoin.agda` | 127 | Extract stable joins directly from checker traces. |
| `DerivationJoin.agda` | 93 | Compare types across independent casts and lets. |
| `TraceJoinAudit.agda` | 70 | Check unequal budgets, nested lets, bare lambdas and sort rejection. |
| `TraceConversion.agda` | 68 | Transport through nested lets using the innermost conversion. |
| `CheckerAgreementAudit.agda` | 90 | Dependent lets, universe arithmetic and an unstable neutral. |
| `StablePrincipality.agda` | 162 | Open synthesis, intrinsic stripping and stable endpoint agreement. |
| `StablePrincipalityAudit.agda` | 72 | Public runs, open dependent application, let and lambda boundary. |
| `PrincipalTypes.agda` | 428 | Complete `TyConv`-stripping typing inversion (`inv-Ty*`, `inv-Ty*-open`) & closed + **open-context** Principal Types (`principal-type-unique`, `principal-type-unique-open`, 15/20 forms incl. `TVar`, `TProj`, `TCase`) |
| `TypingValidity.agda` | 388 | Sort and lookup lemmas, legacy validity with a refuted premise |
| `Intrinsic.agda` | 165 | Recursive formation and typing premises in Rules |
| `IntrinsicFormation.agda` | 57 | Certification of stored type formation |
| `TypedCheckerCompleteness.agda` | 204 | Valid contexts, formed conversion chains and certified public results |
| `ConversionReduction.agda` | 55 | Stability under increased fuel and fallback success |
| `NeutralReduction.agda` | 56 | Stuck neutral spines under open contexts |
| `ConversionArguments.agda` | 180 | Neutral applications and dependent parameter and index comparisons |
| `OpenLevels.agda` | 181 | Comparison paths or separating valuations |
| `OpenUniverses.agda` | 85 | Completeness for finite sorts within each universe family |
| `OpenIndexLevels.agda` | 105 | Single open level equations on the conversion path |
| `OpenLevelAudit.agda` | 96 | Ordinary branches and absurd rejection |
| `OpenLevelChecker.agda` | 130 | Certified level inference and public Set comparison |
| `OpenUniverseAudit.agda` | 63 | Two-variable positive and negative checks |
| `LevelComparison.agda` | 210 | Eventual success for level inequalities and sort paths |
| `NumericLevels.agda` | 260 | Numeric soundness, completeness and absence of successor cycles |
| `NumericUniverses.agda` | 91 | Comparison of finite universes from declarative equality |
| `ArithmeticChecker.agda` | 142 | Public checker theorems from arithmetic syntax |
| `SymbolicLevels.agda` | 145 | Soundness for open levels and rejection of self-typing |
| `LevelDepth.agda` | 165 | Finite successor depth, downward closure and preservation |
| `CheckerPredicativity.agda` | 191 | Unconditional rejection of direct universe self-typing at every fuel |
| `TypedPredicativity.agda` | 119 | Predicativity through arbitrary casts at finite depth and certified self-typing from a cycle |
| `PredicativityAudit.agda` | 88 | Local certification versus whole-signature termination |
| `CallAccessibility.agda` | 191 | Well-foundedness of the non-strict calls used by level constants |
| `LevelCalls.agda` | 130 | Recover call edges under application spines and local bindings |
| `TypedGlobalLevels.agda` | 373 | Resolve level definitions from checked body typings and graph accessibility. |
| `TypedGlobalLevelsAudit.agda` | 204 | Audit multi-hop conversion, inequality and direct and indirect opaque dependencies. |
| `ComputedLevelType.agda` | 139 | Transfer level comparison through type reduction. |
| `ComputedLevelTypeAudit.agda` | 119 | Verify computed dependent codomains and inconclusive cases. |
| `OpenLevelRecovery.agda` | 65 | Recover applications from typed open computations and refute unequal results. |
| `GlobalLevelFunctions.agda` | 202 | Interpret checked function spines and derive symbolic search thresholds. |
| `MixedFunctionAudit.agda` | 153 | Check acyclic calls and substitution images capturing a local alias. |
| `GlobalLevelFunctionAudit.agda` | 187 | Check higher-order iteration, partial application, recovery and an opaque function. |
| `LevelTreeSearch.agda` | 149 | Search symbolic trees with separate reduction and depth thresholds. |
| `LevelSearchRecovery.agda` | 95 | Derive comparison and application recovery decisions from bounded search. |
| `LevelLookupBudget.agda` | 81 | Combine eventual lookup bounds through applications, lets and lambdas. |
| `MixedLevelBudget.agda` | 199 | Derive mixed comparison thresholds from evidence for used variables. |
| `MixedLevelAudit.agda` | 193 | Check aliases, unrelated declarations and a global function applied to a level. |
| `LevelTree.agda` | 189 | Reflect declarative comparisons and rebuild symbolic checker paths. |
| `TypedOpenLevels.agda` | 226 | Interpret supported Core typings with free level variables. |
| `TypedOpenLevelsAudit.agda` | 82 | Check higher-order calls and independent free variables. |
| `TypedLevelEvaluation.agda` | 225 | Extract numeric evaluation and conversion bounds from supported Core typings. |
| `TypedLevelEvaluationAudit.agda` | 86 | Check higher-order computation, unequal heights, local bindings and the global boundary. |
| `LevelTermination.agda` | 216 | Evaluation and depth for named levels with higher-order local computation |
| `GlobalLevels.agda` | 36 | Extract evaluation from whole-signature termination |
| `GlobalLevelsAudit.agda` | 108 | Checked higher-order example and rejection of an indirect cycle |
| `SizeDomain.agda` | 98 | Well-founded size domains, natural numbers and path orders |
| `MeasuredCalls.agda` | 95 | Accessibility for individual calls and fixed-length paths |
| `MatrixAudit.agda` | 69 | Alternating weak and strict calls using the natural-number instance |
| `ConstructorRanks.agda` | 322 | Finite constructor heights, strict field descent and matrix certification |
| `FiniteInputs.agda` | 121 | Structural finiteness and eventual matrix certification for a call-free fragment |
| `ConstructorRankAudit.agda` | 136 | Nested reconstruction, automated case replay and fragment boundaries |
| `FiniteCalls.agda` | 49 | Derive direct call support from a finite-data frame |
| `DeriveCallTable.agda` | 49 | Staged synthesis from unary lambda bodies and retention of earlier entries |
| `CallTableExtension.agda` | 59 | Recognition under table extension and depth agreement |
| `HomogeneousShapes.agda` | 76 | Constructor field checks and depth-preserving shape conversions |
| `HomogeneousShapeAudit.agda` | 26 | Unary naturals and a negative function-field example |
| `RecursiveCallTable.agda` | 56 | Unary table synthesis from graph-based result certificates |
| `RecursiveCallAudit.agda` | 90 | Unseeded recursive recognition, independent agreement and rejected cycle |
| `CertifiedNumericCalls.agda` | 154 | Checked recursive doubling, nested calls and missing entries |
| `FiniteCases.agda` | 256 | Homogeneous case expressions, branch lookup and finite substitutions |
| `UnaryTermination.agda` | 288 | Shared body traversal and unary group certification |
| `BinaryTermination.agda` | 162 | Binary group certification using both argument heights |
| `FamilyShapes.agda` | 211 | Uniform datatype heads and inline case expressions |
| `MixedTermination.agda` | 405 | Heterogeneous arguments and structural case splits |
| `MixedTerminationAudit.agda` | 155 | Flag, growing counter, list descent and mismatched input rejection |
| `ResultTermination.agda` | 351 | Declared result families, nested calls and recursive let bindings |
| `CheckedCalls.agda` | 80 | Ordinary head check to graph membership and semantic call plan |
| `LetReplay.agda` | 73 | Bounded substitution for nullary definitions with leading lets |
| `AcceptanceAudit.agda` | 155 | Accepted level, stuck axiom application and automatic closed let recovery |
| `CallRuns.agda` | 178 | Extract checker runs from raw acceptance through definition tables, lambdas, branches and lets |
| `CallRunAudit.agda` | 82 | Inner and outer recursive plans from the original walk check given realized arguments |
| `LetCallAudit.agda` | 175 | Recursive let bindings, repeated use and independent descent |
| `IndexedResults.agda` | 97 | Recover typed fields and index conversion paths from preserved evaluations |
| `OpenResultCalls.agda` | 108 | Family-specific argument and field checks before closing substitution |
| `OpenResultAudit.agda` | 155 | Recursive list traversal, nested calls and arity controls |
| `RecursivePreservation.agda` | 57 | Call preservation induction and binary application replay |
| `RecursivePreservationAudit.agda` | 254 | Graph induction for last, exact selection and nested finite results |
| `TypedTreeReplay.agda` | 99 | Typed field recovery and replay of finite constructor trees |
| `RecursiveInputAudit.agda` | 190 | Shared input replay and agreement with a reference function |
| `FoldComposition.agda` | 151 | Compatibility and transfer between distinct list folds |
| `FoldCompositionAudit.agda` | 110 | Three checked functions and head requirements |
| `FoldLengthAudit.agda` | 148 | Exact length after reversal for finite inputs |
| `FoldPipeline.agda` | 225 | Indexed producer registry and exact head sequences |
| `MixedFoldAudit.agda` | 173 | Nested reversal and incrementing reversal |
| `MixedSelectionAudit.agda` | 102 | Staged selection from mixed producers |
| `FoldSelectionAudit.agda` | 214 | Automatic head evaluation and selection after reversal |
| `FoldUpdate.agda` | 134 | Constructor update typing and substitution stability |
| `ListFoldPreservation.agda` | 624 | Fold recognition, preservation and evaluation simulation |
| `ListFoldAudit.agda` | 329 | Update recognition and exact results for two natural-number folds |
| `ReorderedFoldAudit.agda` | 312 | List accumulator reversal and nested round trips |
| `ConstructorCalls.agda` | 54 | Preservation under substitution for unary constructor bodies |
| `OpenIndexedCalls.agda` | 63 | Preparation, index validation and typed specialization |
| `IntrinsicCases.agda` | 184 | Branch computation, dependent field substitution and motive conversion |
| `IndexedResultAudit.agda` | 504 | Dependent packing, computing branches and wrong-index rejection |
| `NestedCallAudit.agda` | 169 | Nested recursion, output mismatches and separate descent tests |
| `InlineCaseAudit.agda` | 139 | Computed heads, nested cases and an inline recursive argument |
| `SpineTermination.agda` | 260 | Mixed arities and automatic coverage of the scoped definition table |
| `SpineTerminationAudit.agda` | 178 | Rectangular calls, zero arguments, three-step descent and saturation |
| `BinaryTerminationAudit.agda` | 142 | Second-argument descent, permutation and rejection of the pure swap |
| `MutualTerminationAudit.agda` | 139 | Weak forward call, strict return and rejection of the unchanged cycle |
| `UnaryTerminationAudit.agda` | 101 | Automatic certification of grow, nested matches and rejection tests |
| `FiniteCallAudit.agda` | 76 | Accessibility for finite targets of the stored branching example |
| `MeasuredArguments.agda` | 270 | Interpretation of argument rows and direct function call certificates |
| `ArgumentAudit.agda` | 138 | Nested constructor reconstruction, let bindings, multiple fields and missing arguments |
| `PatternReplay.agda` | 173 | Exact lookup, substitution, weakening and semantic replay of pattern equations |
| `PatternReduction.agda` | 75 | Common reducts from actual case reductions |
| `MeasuredPatterns.agda` | 93 | Argument matrix satisfaction from observations and valid equations |
| `NormalPatterns.agda` | 178 | Confluence for normal-form observations and preservation across branches |
| `PatternAudit.agda` | 219 | Nested matches with an annotated reconstruction for every natural number |
| `Disjunctive.agda` | 69 | Constructive H-closure for finite unions of well-founded relations |
| `MatrixProduct.agda` | 131 | Width preservation, linearity and associativity of call matrices |
| `MatrixPowers.agda` | 158 | Finite repetition, idempotent powers and strict diagonals for loops |
| `GraphWidths.agda` | 161 | Widths of constructed matrices, closure and independent size checking |
| `GraphTermination.agda` | 94 | Accessibility for all paths satisfying a sized closed accepted graph |
| `GraphTerminationAudit.agda` | 131 | Unbounded countdown resets, swapping arguments and rejected graphs |
| `CollectionWidths.agda` | 215 | Matrix widths through all recursive call collectors and definitions |
| `CertificateWidths.agda` | 77 | Widths of the stored graph from successful termination and raw signature checks |
| `SignatureTermination.agda` | 81 | Accessibility from a termination or signature certificate with local simulation |
| `StoredCalls.agda` | 74 | Projection of coverage through peeled definitions, case branches, lambdas and level successors |
| `SelectedCalls.agda` | 206 | Evaluation and branch lookup recover open coverage, path and instantiated body |
| `ClosedCalls.agda` | 116 | Match closed invocations to covered direct calls and transfer destination rank observations |
| `InvocationAudit.agda` | 69 | State recovery, selector preservation and equivalence of branching transitions |
| `SpineReplay.agda` | 131 | Evaluation equivalence under pending applications |
| `SpineFrames.agda` | 240 | Coverage, substitution and row alignment through application spines |
| `EvaluationFuel.agda` | 79 | Exact recovery and uniqueness of finite closed evaluations |
| `SpineRoutes.agda` | 279 | Derive routes from coverage and recover each supplied plan at sufficient fuel |
| `SpineEdges.agda` | 91 | Match residual direct calls with their full pending suffix |
| `SpineEdgeAudit.agda` | 132 | Checked raw signature, fuel failure and exact destination regressions |
| `SpineAudit.agda` | 115 | Checked branch, argument order and fallback regressions |
| `ClosedTraceAudit.agda` | 82 | Accessibility and exact execution by recursion on closed observation targets |
| `SignatureTerminationAudit.agda` | 195 | Branching example using the graph stored in the full certificate |
| `FieldSearch.agda` | 102 | Proof-producing exposure, depth stability and bounded route characterization |
| `NumericFieldArguments.agda` | 48 | Exact grow ranks from finite natural expressions |
| `TreeFieldSearch.agda` | 155 | Lambda body analysis, checked certification and height agreement |
| `FieldSearchAudit.agda` | 159 | Nested selections, shifted heights and negative controls |
| `FieldObservations.agda` | 55 | Rank observations under pending arguments |
| `TreeFieldAudit.agda` | 107 | Finite chain witnesses and open call measurements |
| `FieldExecution.agda` | 95 | Field selection, accessibility and exact path length |
| `ConsumerTrace.agda` | 112 | Constructor traces, exact results and path reconstruction |
| `ComputedFieldAudit.agda` | 138 | Let and case fields with distinct checked costs |
| `BranchingRankAudit.agda` | 437 | Unbounded branching, measured execution and exact level computation |
| `ArithmeticAudit.agda` | 134 | Arithmetic universe acceptance and rejection examples |
| `ConversionFragment.agda` | 255 | Fuel stability and concrete solver for covered type comparisons |
| `TypedCompletenessAudit.agda` | 197 | Positive and negative tests of the repaired interface |
| `ConversionCompletenessAudit.agda` | 42 | Refutation of unrestricted raw conversion completeness |
| `CheckerTransfer.agda` | 262 | Certificate transfer and agreement of successful inferences |
| `CheckerCoverage.agda` | 245 | Local rules for recursive checker certification |
| `CheckerIntroductions.agda` | 155 | Recovery of hidden introduction premises |
| `CheckerCoverageAudit.agda` | 232 | Public checker certification examples |
| `IntrinsicUniverses.agda` | 114 | Formation of universe and product sorts |
| `IntroductionCoverage.agda` | 195 | Constructor, spine and lambda certificates |
| `LetCoverage.agda` | 129 | Bound type formation and let certificates |
| `LevelFamilies.agda` | 167 | Open universe indices, lifting, strengthening and family formation |
| `LevelSpines.agda` | 126 | Nested level abstraction, partial applications and regular checking |
| `LevelSpinesAudit.agda` | 135 | Shadowing, open product sorts and computed final arguments |
| `DependentApplication.agda` | 105 | Exact application synthesis and checking |
| `LevelFunctions.agda` | 127 | Typed substitution and coverage for level families |
| `LevelFunctionsAudit.agda` | 86 | Computed, open, constant and rejected calls |
| `SimpleFormation.agda` | 184 | Simple type formation and closure under weakening and substitution |
| `ProductFormation.agda` | 40 | Recover type annotations and assemble dependent products from formation evidence. |
| `ComputedSyntax.agda` | 70 | Prove literal syntax equality through nested lets, lambdas, products and computed levels. |
| `ConversionFormation.agda` | 106 | Transfer formation across certified changes of universe and independently typed targets. |
| `UniverseLookupAudit.agda` | 104 | Check converted variables at universes and Level, including exhausted fuel and malformed declarations. |
| `ProductTransferAudit.agda` | 95 | Check nested product casts and application, including malformed computations and incorrect binder selection. |
| `ConversionFormationAudit.agda` | 138 | Test computed casts, distinct sort annotations and rejection of ill-typed erased arguments. |
| `DeclarationFamilies.agda` | 252 | Recover families from certified product formation or a checked codomain and specialize at individual arguments. |
| `CastFamiliesAudit.agda` | 119 | Test structural recovery under casts, substituted levels and malformed targets. |
| `DeclarationFamiliesAudit.agda` | 135 | Test abstract function application, nested uses and universe boundaries after substitution. |
| `BodyFamilies.agda` | 45 | Recover result families from structural derivations and compose them through applications and lets. |
| `BodyFamiliesAudit.agda` | 150 | Check automatic family recovery, parent obligations and rejection of malformed casts. |
| `MobileFamilies.agda` | 75 | Use stable declarations and substitution families to form application and let results under weakening. |
| `ContextInstantiationAudit.agda` | 126 | Check surviving type and level variables, shadowing and arbitrary mobile arguments. |
| `MobileInstantiation.agda` | 107 | Build formation stable under weakening from an open result family and mobile images. |
| `MobileInstantiationAudit.agda` | 96 | Check computed types and levels under binders, arbitrary later weakening and a mismatched use. |
| `MobileContext.agda` | 86 | Keep stable lookup types through variable and let extensions and derive ContextOK. |
| `MobileContextAudit.agda` | 124 | Exercise beta-computed declarations, shadowing, level lookup and dependent replay. |
| `MobileFormation.agda` | 221 | Recognize types and sorts that stay formed under arbitrary context weakening. |
| `MobileFormationAudit.agda` | 116 | Exercise polymorphic identity, computed universe levels and invalid annotations. |
| `SimpleWeakening.agda` | 167 | Certified typing under context weakening |
| `ComputedFamilies.agda` | 145 | Formation and repeated instantiation with mobile level images |
| `ComputedSpines.agda` | 75 | Computed level arguments at every position |
| `ComputedSpinesAudit.agda` | 81 | Open beta redex and let arguments under repeated binders |
| `ImageEnvironment.agda` | 62 | Substitution environments from variables and weakening |
| `PolyImages.agda` | 79 | Type and level images under context weakening |
| `PolyFamilies.agda` | 137 | Formation and substitution through mixed binders |
| `PolyStrengthening.agda` | 97 | Recovery of polymorphic types from weakening |
| `PolySubstitution.agda` | 96 | Simultaneous substitution with a new result arity |
| `PolyClosureAudit.agda` | 85 | Function-valued specialization and open level arguments |
| `PolyChecking.agda` | 303 | Recursive checker certificates for polymorphic calls |
| `PolyIdentity.agda` | 113 | Exact specialization of universe-polymorphic identity |
| `PolyApply.agda` | 152 | Specialization of polymorphic application at all five arguments |
| `PolyCompose.agda` | 62 | Nested application under seven binders |
| `PolyHigherRank.agda` | 52 | Specialization of a polymorphic function argument |
| `PolyAuditSupport.agda` | 35 | Shared witnesses for concrete successful runs |
| `PolyApplyAudit.agda` | 107 | Application, composition and higher-rank regression checks |
| `PolyResidual.agda` | 74 | Remaining argument and formation evidence under weakening |
| `PolyResidualAudit.agda` | 132 | Computed level substitution outside the family grammar |
| `PolyMobileChain.agda` | 160 | Certified applications and conversion under weakening |
| `PolyEscape.agda` | 57 | Formation of an inferred result in the outer context |
| `PolyEscapeAudit.agda` | 77 | Outer formation, search fuel and remaining arguments |
| `PolyReplay.agda` | 82 | Preserve argument counts across substitution in local calls |
| `PolyReplayAudit.agda` | 110 | Partial applications across a let and negative cases |
| `PolyRunLet.agda` | 139 | Inference-dependent let proofs and argument conversion |
| `PolyRunLetAudit.agda` | 135 | Rebinding, local applications and computed type arguments |
| `PolyMovingComplete.agda` | 214 | Recognition of returned functions used in level arguments |
| `PolyMobility.agda` | 100 | Certified polymorphic typing under weakening |
| `PolyLevels.agda` | 177 | Exact let inference, checking and nested levels |
| `PolyLetAudit.agda` | 123 | Dependent results, higher-rank uses and additional arguments after substitution |
| `PolyLevelsAudit.agda` | 134 | Nested bindings, stored levels and fuel-sensitive calls |
| `PolyComputedArguments.agda` | 194 | Converted arguments, residual advancement and computed targets |
| `PolyComputedAudit.agda` | 131 | Computed calls, retained levels and nested polymorphic uses |
| `PolyRecognition.agda` | 727 | Bidirectional body recognition and certified public results |
| `PolyRecognitionComplete.agda` | 317 | Recognition completeness and preservation of checker output |
| `PolyRecognitionAudit.agda` | 96 | Automatic certificates, annotation boundaries and misses |
| `PolyCheckingAudit.agda` | 105 | Open, computed, higher-order and rejected calls |
| `TypeSchemes.agda` | 115 | Formation and lifted substitution for Set 0 variables |
| `SchemeChecking.agda` | 119 | Certified type and value applications |
| `SchemeCheckingAudit.agda` | 135 | Open and closed identity and two-type constant function |
| `SimpleAccess.agda` | 158 | Scoped lookup requirements, binder lifting and scan completeness |
| `SimpleAccessAudit.agda` | 83 | Mixed contexts, repeated names and checker failures |
| `SimpleValidity.agda` | 330 | Recursive certification and weakening from successful simple worker runs |
| `SimpleRecognition.agda` | 186 | Complete syntax recognition and exact public result projection |
| `SimpleValidityAudit.agda` | 114 | Higher-order iteration, check-only binders and recognition boundaries |
| `WorkerFormation.agda` | 159 | Exact formation evidence at checker boundaries |
| `TraceValidity.agda` | 142 | Shared obligations and certificate transfer through nested lets |
| `CheckPath.agda` | 175 | Recovery and certification of checking paths through binders |
| `TraceValidityAudit.agda` | 119 | Different targets, check-only lambda and depth controls |
| `IntrinsicChecker.agda` | 141 | Check exact derivations, argument spines and branch bodies |
| `IntrinsicDepth.agda` | 104 | Monotonicity and merging of certificate depths |
| `AnnotationValidity.agda` | 49 | Sort and type formation under casts |
| `SortValidityAudit.agda` | 67 | All-budget rejection of the malformed annotation |
| `PiSortAudit.agda` | 90 | All-budget rejection of malformed domain and codomain levels |
| `ExpectedSortAudit.agda` | 40 | All-budget exclusion of a malformed expected or inferred type |
| `MobileImages.agda` | 100 | Carry typed substitution images through weakening and binder shadowing. |
| `DerivationMobility.agda` | 139 | Recover weakening-stable intrinsic typings by inspecting supported derivations. |
| `MobileImagesAudit.agda` | 130 | Check computed arguments under nested binders and reject mismatched uses. |
| `OpenFormation.agda` | 142 | Search arbitrary result types structurally using the available typing premise and target context. |
| `OpenFormationAudit.agda` | 117 | Exercise nested universes, arbitrary level arguments, invalid lookups and zero-depth let validation. |
| `FamilyUses.agda` | 118 | Form a polymorphic family under arbitrary substitutions from evidence at actual occurrences. |
| `FamilyUsesAudit.agda` | 139 | Test unused images, alignment under a binder, mixed levels and reduced validation depth. |
| `TypeReadback.agda` | 116 | Recover type formation from aligned intrinsic typing, including under weakening. |
| `TypeReadbackAudit.agda` | 91 | Test computed type arguments, negative cases and unbounded conversion chains. |
| `ResultFormation.agda` | 209 | Recognize result families for dependent applications and lets. |
| `ResultFormationAudit.agda` | 96 | Check zero-depth certification, sort alignment and substitution under a binder. |
| `FormationObligations.agda` | 244 | Reconstruct exact certificates from reduced local obligations and search for the remaining evidence. |
| `FormationObligationsAudit.agda` | 85 | Verify dependent checking, constant search depth under casts and rejection of hidden invalidity. |
| `RecursiveValidity.agda` | 377 | Local characterization and certified premise selection |
| `BinderValidity.agda` | 77 | Hereditary validity of open and instantiated types |
| `RecursiveValidityAudit.agda` | 99 | Cast depth, let contexts, Pi inversion and public inference |
| `IntrinsicInversion.agda` | 102 | Constructor, lambda and let introduction and inversion |
| `IntrinsicSubstitution.agda` | 180 | Stable typed images, composition, weakening and substitution |
| `IntrinsicLets.agda` | 242 | Equation-respecting environments, composition, contraction and type aliases |
| `IntrinsicSpines.agda` | 83 | Dependent argument transport and simultaneous instantiation |
| `IntrinsicConstructors.agda` | 163 | Data and record formation from declaration evidence |
| `ResumedConversion.agda` | 264 | Machine prefixes, shared closures and structural chains |
| `ResumedConversionAudit.agda` | 131 | Changing function heads, local arguments and casts |
| `ConversionHeads.agda` | 105 | Reduction of either endpoint and unconditional head preservation |
| `NeutralImages.agda` | 122 | Completed reductions under substitutions preserving free variables and local equations |
| `NeutralImagesAudit.agda` | 58 | Pending application, negative lambda image and dependent universe replay |
| `CaseReplayAudit.agda` | 228 | Indexed case reversal, forward substitution, computed branches and rejected scrutinees |
| `NeutralReplayAudit.agda` | 243 | Reversed dependent index, changed function and rejected non-function |
| `TypedReplay.agda` | 340 | Derive replay compatibility from endpoint typing and recognize supported checker derivations |
| `ReplayExposure.agda` | 72 | Trim unused reduction fuel and prove product exposure at larger budgets |
| `ReplayInference.agda` | 246 | Decide bounded replay certificates and prove uniqueness of the inferred spine index |
| `ReplaySuccess.agda` | 248 | Structural sufficient conditions for reverse conversion at every fuel budget |
| `ReverseDomain.agda` | 374 | Reverse domain comparisons by replay or a checked fallback |
| `CastBeta.agda` | 107 | Open beta contraction through function casts |
| `CastBetaAudit.agda` | 202 | Polymorphic identity under casts and a nested function domain |
| `TypedCastHeads.agda` | 65 | Head transport and dependent function inversion through typed casts |
| `ApplyCastPath.agda` | 94 | Instantiation through renamed binders and local result casts |
| `TypedCastHeadsAudit.agda` | 80 | A computed intermediate type with a level-dependent codomain |
| `EquationConversion.agda` | 235 | Operational conversion under let equations |
| `IntrinsicApplication.agda` | 137 | Formation of dependent application results |
| `IntrinsicApplicationAudit.agda` | 84 | Dependent application and cast boundaries |
| `ReplayDischarge.agda` | 92 | Recognize stable heads and prove eventual discharge |
| `ReplayDischargeAudit.agda` | 88 | Check open specialization, further substitution and rejected images |
| `ReplayImages.agda` | 79 | Build persistent substitutions from checked images |
| `UniformReplay.agda` | 105 | Intrinsic cast chains under one shared reduction obligation |
| `UniformReplayAudit.agda` | 106 | Dependent specialization and negative formation tests |
| `LocalSearch.agda` | 118 | Proof search for casts, refined branches and conflicts |
| `LocalSubstitution.agda` | 424 | Typed substitution through casts and dependent branches |
| `TraceComposition.agda` | 109 | Induced substitution of appended traces and composition of replay proofs |
| `DependentReplay.agda` | 108 | Replay a fresh solution with a dependent suffix |
| `TraceCompositionAudit.agda` | 123 | Transport a computed payload case and replay two dependent solutions |
| `FreshSolution.agda` | 219 | Replay a newest-variable equation across typed substitutions |
| `WeakeningImages.agda` | 129 | Stable substitution images and preservation of let equations |
| `WeakeningImagesAudit.agda` | 105 | Indexed substitution and contraction under a binder |
| `LocalContraction.agda` | 71 | Open beta and zeta with local evidence |
| `LocalEvidence.agda` | 50 | Structural evidence synthesis and persistent typing |
| `ProofAutomation.agda` | 84 | Build typed environments and dependent fields by instance search |
| `SubstitutionImages.agda` | 56 | Direct images, equality transport and typed substitutions |
| `DirectInspection.agda` | 77 | Decide directness of terms, fields and branch derivations |
| `SubstitutionSearch.agda` | 48 | Check images in arbitrary target contexts |
| `LocalSubstitutionAudit.agda` | 398 | Positive and negative substitution tests across all branch rules |
| `StructuralSubstitution.agda` | 164 | Mutual derivation of stability for terms and arguments |
| `IntrinsicSpineAudit.agda` | 171 | Indexed constructor, record and malformed hidden parameter |
| `IntrinsicLetAudit.agda` | 136 | Retained and inlined aliases, incompatible same-universe replacement and open annotation |
| `IntrinsicContraction.agda` | 66 | Closed beta and let contraction with dependent examples |
| `IntrinsicReduction.agda` | 87 | Certification of all definition entries and preservation on validated traces |
| `Regularity.agda` | 80 | Type and sort formation from public success |
| `RegularSubstitution.agda` | 82 | Persistent typing and formation under context changes |
| `EnvironmentComposition.agda` | 102 | Characterization of composable typed substitutions |
| `ConversionValidityAudit.agda` | 124 | Raw counterexample and rejection proofs |
| `ConversionConfluence.agda` | 345 | Unconditional `convSort-sym`, WHNF-identity lemmas, open-context `TPi`/`TData`/`TRec`/`TSort` injectivity (`ConvTypeTerm-*-inv`), closed `ReducesTo` conflict non-joinability |
| `DeclarativeConversionMetatheory.agda` | 322 | Unconditional full substitution (`dLevelLeq/dConvSort/dConvType/dConvTerm/dConvTermS-subst` incl. η + `Prop`), weakening, `ParRed*`/`ReducesTo`/`EvalC` embedding, closed algorithmic soundness |
| `ReductionSubst.agda` | 792 | **UNCONDITIONAL** Krivine-machine reduction substitution under repaired `CtxSubst.substLet` (`step-subst`, `reduceState-subst-whnf`, `ReducesTo-subst-TDataCon/TSort/TLevel/TPi/TData/TRec`) — **permanently deletes 3 fields from `ConvSubstHyp`!** |
| `CheckerCompleteness.agda` | 686 | Worker and public completeness conditions, uniqueness before final casts |
| `AuditSupport.agda` | 22 | Individual field types and checked example helpers |
| `ObligationAudit.agda` | 134 | Raw conversion and assumption bundle refutations |
| `CheckedObligations.agda` | 124 | Closed conversion and proof-index examples |
| `ConstructorEquality.agda` | 52 | Typed constructor comparison and stability of its conversion |
| `GuardSpine.agda` | 43 | Equivalence of instantiated spine comparisons and generated guards |
| `ConstructorAudit.agda` | 144 | Dependent constructor comparison and guard recovery |
| `CaseContext.agda` | 38 | Evaluation under a pending frame stable under weakening |
| `ComputedIndexAudit.agda` | 242 | Computed branch guards and preservation for a two-index elimination |
| `DependentIndices.agda` | 229 | Transport and inversion for dependent type and value comparisons |
| `DependentIndexAudit.agda` | 141 | Checked dynamic package with an indexed wrapper |
| `ReachableIndices.agda` | 277 | Constructor inversion, index observations and conflicts across casts |
| `ProofIndices.agda` | 72 | Proof-only telescopes cannot produce unification conflicts |
| `TransportAudit.agda` | 138 | Constructor, record and case transport regression checks |
| `OpenCycle.agda` | 345 | Opaque and finite numeral cycles, successor injectivity and matching casts |
| `BranchAudit.agda` | 557 | Open branch counterexample, unification replay and reachable guards |
