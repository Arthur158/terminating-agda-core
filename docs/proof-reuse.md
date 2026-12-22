# Reusing Agda Core proofs

The useful test for an abstraction is what a new proof author must supply. This guide lists the existing clients and the parts a new client still has to prove. All source links refer to modules under `src/Agda/Core/Metatheory`.

## When a substitution exposes a stable head

Use `ReplayImages.replay-images f Δ σ d` and project `DeclarationFamilies.Persistent.typing` on success. In a concrete proof unfold `ReplayImages.search` and `ReplayImages.image` along with the source derivation. To diagnose failure, inspect the prefix with `search`, then the cast with `UniformReplay.recover`. If the law and persistent images are already proved, call `ReplayDischarge.after` directly. A neutral pivot can be carried to another specialization with `UniformReplay.specialize`. Increasing fuel only helps when the run was incomplete.

## When the cast must survive further substitutions

Try `UniformReplay.recover d` on the cast derivation. A successful result gives a term t, a continuation for the current endpoint and an `Under` proof. Use `discharge` with `ResumedConversion.Ready Γ t`. If t is an unconstrained variable, use `specialize` with a let law and persistent images first. Prove readiness for the specialized term only. A run at a single environment gives only that instance of intrinsic typing. See `UniformReplayAudit.pending`, `specialized` and `one-run`.

## When a variable starts computing after substitution

For one substitution use `LocalSearch.apply-typed` with a typed substitution or `apply-images` to validate the images first. For a cast alone use `replay-cast`. With `CType p q`, inspect the sorts in p and use `pivot q` to expose the shared reduct. For eventual success apply `replay-ok` to the two inspection equations and a run of the substituted reduct. No run of either enclosing expression is required. Keep target formation separate for intrinsic typing.

## When the derivation contains a cast

Use `BodyFamilies.derive d` to obtain stability under substitutions respecting local equations. Use `DeclarationFamilies.structural-at n d` for an explicit bound. To diagnose a miss, test `EquationInspection.inspect-types cv` and `DeclarationFamilies.target n Γ a` separately. The former certifies transport of a comparison. The latter must establish stable formation of the target, including computed levels. A successful raw type check alone cannot supply either guarantee.

## When the function body is unavailable

Use `DeclarationFamilies.certified` on an intrinsic function typing for a uniform family. For a particular argument, `result` can check the substituted boundary even if the uniform route fails. Use `certify` to preserve the application tree. These latter operations require ContextOK. For a raw derivation use `BodyFamilies.codomain` to check a supported declaration or `BodyFamilies.derive` for substitution stability of a supported application. A result-family proof alone does not establish that the function is typed.

## When the open body has a typing derivation

Try `BodyFamilies.body d` for a let body or `BodyFamilies.codomain f` for a function derivation. A successful `evidence h` supplies the family expected by `MobileFamilies.result`. For nested applications and lets the inner argument needs substitution stability, whereas the outer argument only needs mobility. Failure leaves the existing searches available. A result family alone cannot certify the child derivations.

## When free variables survive result substitution

With a proof of `IntrinsicApplication.Family`, use `MobileFamilies.result` for both sites. It needs `Entries Γ` and a mobile argument. Use `MobileFamilies.apply` or `let-in` to build a typing directly. For automatic recovery use `MobileInstantiation.result-in` with a supplied context. The more general `instantiate-in` keeps two inputs separate. The image table follows the substitution and the context evidence follows the target telescope.

## When the context already has formation evidence

Start with `MobileContext.empty`. Use `extend` for a stable domain or `define` for a mobile let value. Pass the resulting entries to `DerivationMobility.infer-in` or use `MobileFormation.with-source Γ (supplied entries)`. Use `MobileContext.current` for the older ContextOK interface. Closed replay supplies the empty table automatically. A proof of formation only in the current context cannot by itself fill a table that promises formation under every weakening.

## When lookup returns a computed type

Use `MobileFormation.lookup-at fl prove Γ i a h` with stable target evidence h and a provider for the declared type. The result packages a mobile typing of the variable. Use `search n fl` for formation. Each non-exact type variable lookup can recurse into its declaration with one fewer layer. Product nesting costs no layers. Level variables use the computed leaf provider directly. Both conversion paths use fl. The default `extended` uses one layer and 24 units of fuel per comparison. Search failure is inconclusive.

## When computations occur inside a product

Use `MobileFormation.extended` for a type that must stay formed under weakening. To add another source of formation evidence, supply a `Provider` to `Search.recognize`. The provider handles residual leaves. The traversal owns binder extension and product sort checks. Use `ConversionFormation.independent` to package a stable target as a transfer. For a cast you still need the conversion derivation.

## When the target of a conversion contains computation

Try `ConversionFormation.plan cv`. Use `here` to transfer existing formation in the current context or `move` to carry a mobile typing through the cast. With an unchanged expression, `change` takes the sort conversion, stable target kind and boundary alignment. With a distinct expression, `from-target` accepts its mobile typing and alignment. A common reduct alone cannot certify the target. For literal equality through binders try `ComputedSyntax.same-type`. Failure leaves the comparison open.

## When the instantiated result must survive further weakening

Use `MobileInstantiation.result m c` with the mobile argument m and open codomain c. It first tries the instantiated type directly, then reuses m at occurrences of the bound variable. For simultaneous substitution use `MobileInstantiation.instantiate σ Δ table c`. Use `MobileImages.recover` to keep the weakening proof available. Its companion `use` projects a typing in the current context. See the [audit](../src/Agda/Core/Metatheory/MobileInstantiationAudit.agda) for a let-computed type used in both sides of an arrow.

## When an intermediate type is dependent

Use `MobileFormation.recognize Γ a` for formation after every weakening, or `MobileFormation.kinds Γ s` for an outer sort. Pass the witnesses to `SimpleWeakening.General`. For an annotation, the mobile term alone suffices. For a lambda, supply the domain, outer sort and mobile body. Its codomain comes from the body. If you have the full derivation, try `DerivationMobility.infer` first. The [audit](../src/Agda/Core/Metatheory/MobileFormationAudit.agda) gives an example where the old simple shape test fails.

## When an argument occurs below a new binder

Use `ResultFormation.from-typing site t c` with the original argument derivation t. If you already have `Mobile Γ v a`, use `ResultFormation.carried` directly. For several arguments, supply a `MobileImages.Table` to `OpenFormation.Build.carry` via `keep`. Each entry must support every context weakening. The fresh slot goes through ordinary lookup. Older entries retain their original indices shifted by one. In concrete audits unfold `MobileImages.single` and `MobileImages.lift` alongside the scope operations.

## When the result falls outside Poly

Use `ResultFormation.recognize` for applications and lets. Its structural fallback uses the actual argument certificate at matching occurrences. For a different premise H, instantiate `OpenFormation.Build` with a provider and call `derive σ Δ resolve C`. The resolver takes a source term and the required target type. Success gives a function from H to intrinsic typing of the image. Beneath another binder, use mobile evidence, fresh evidence or checked target lookups. The [audit](../src/Agda/Core/Metatheory/OpenFormationAudit.agda) demonstrates nested binders with an empty provider.

## When only some substituted variables matter

Given a `Poly` proof p, use `FamilyUses.instantiate σ p` with evidence for `Uses σ Δ p`. A level occurrence takes a Level typing. A type reference takes alignment and intrinsic typing. The codomain uses the lifted substitution. A variable absent from these obligations needs no evidence. For automatic collection try `ResultFormation.Selected.close σ Δ p`, or instantiate `FamilyUses.Search` with your own provider. For concrete reductions of product sorts you may need to unfold `LevelFamilies.lower`. Search failure is inconclusive.

## When a certified term denotes a type

Use `TypeReadback.readback` to form El s u from intrinsic typing at sortType s. Check `align` on the boundary first. Use `mobile-formation` when the typing survives weakening, or `mobile-image` for a finite Set parameter inside a telescope. Under general substitution use `stable-family` with alignment at each image. A source variable can become a sort, so its original alignment alone is insufficient. For a written sort use `written-family` to recover canonical formation through any certified conversions.

## When the result depends on a binder

Use `IntrinsicApplication.instantiate` with `argument` or `binding` for a single substitution. Use `at-identity` in a valid context with an already certified argument. Use `result-at` when you can establish argument stability and need the result under later substitutions. A stable body supplies a family via `from-body`.

For automatic reconstruction try `ResultFormation.recognize` on the open codomain. Its output consumes the argument certificate. `FormationObligations.specialize` handles both typing rules internally and keeps direct search as a fallback.

## When a typing derivation needs a certificate

Use `FormationObligations.validate n d` to search only for missing local facts. If the run equation matters, use `check ρ n Γ u a` or `infer ρ n Γ u`. The search depth n is independent of the worker fuel in ρ. A failed search is inconclusive.

For a proof independent of search, supply `Every Required d` and use `certify`. The converse is `reduce`. When several proofs reconstruct the same formation fact, add a local rule with extraction and reconstruction proofs. The `Using` traversal handles children in other contexts. Always retain hidden parameter evidence and require actual type equality before reusing a cast premise.

## When the endpoints have Core typings at Level

For checked global applications in a level-only context, use `GlobalLevelFunctions.Check.At.classify raw Δ wf levels rs p q`. The two typings suffice to try both the decision and eventual discovery proof. Use `At.recover` with the typings after substitution when a neutral function becomes a global application. Use `At.recover-source` with a context substitution and the two original typings to avoid reconstructing target typings. These routes follow acyclic dependencies through checked functions without a caller-supplied budget. An active dependency, unsupported body or opaque reference yields no evidence. For new interpretations specialize `LevelTermination.Program` by shape and reuse `TypedLevelEvaluation.Indexed` and `TypedOpenLevels.In.Indexed`.

For comparisons at literal Level try `MixedLevelBudget.At.certify raw Δ wf rs p q` first. It needs no local fuel argument and returns a decision paired with eventual success of `compare-levels`. For unsupported alias syntax provide `Demand` explicitly using `free` or `alias`, then use `decide` and `compare-levels-ok`. Use `LevelLookupBudget.For.attempt-ok` to lift per-variable bounds for a different substitution.

For acyclic global functions with local aliases use `GlobalLevelFunctions.Check.Mixed.classify raw Δ wf fuel rs p q` or `Mixed.recover-source raw Δ wf fuel cs rs n exposed p q`. The latter takes original endpoint typings. The budget covers local lookup and declaration checks. A successful result pairs the decision with eventual discovery by direct search. For an existing symbolic tree, use `LevelTreeSearch.leaves` to check only the surviving variables.

For mixed contexts, use `TypedGlobalLevels.Check.classify-mixed raw rs fuel wf d e` or `recover-mixed raw cs rs n fuel wf d e`. These check the free variables that occur, including aliases defined by context lets. They do not need a `Levels` proof for the target.

For terms outside the local grammar, try `LevelSearchRecovery.classify rs Γ u v a fuel` or `LevelSearchRecovery.At.recover eq rs n fuel`. This route can follow global applications directly. Its result concerns conversion only. Supply endpoint typing separately when a client needs it. A small budget can give `Nothing`. To establish a search threshold, use `classify-ok` or `At.recover-ok` with trees, leaf declarations, result-type exposure and, for recovery, lambda exposures.

When the result type computes to Level, use `TypedGlobalLevels.Check.recover-computed raw cs rs n fuel wf h d e`. The right endpoint can keep its own dependent result type. For two terms at a common computed type use `classify-computed`. The inspection budget controls only the initial type reduction. An inconclusive result can also indicate a proposition sort or unsupported term. For an existing exposure proof, use `OpenLevelRecovery.At.computed` directly.

For neutral applications at Level with a Core substitution proof, start with `TypedGlobalLevels.Check.recover-typed raw cs rs n wf h d e`. It extracts the equation law from `cs` and checks images at free occurrences in the recognized programs. Use `Check.At.from-typing` when you need a total environment for later reuse. If you have individual image typings instead, use `TypedGlobalLevels.Check.Recovery.from-source` when you have both original typings. Build `Images` with `empty` or `keep` and extend it with `bind-image` for each supplied typing. Carry the substitution equation law separately. Use `Recovery.recover` instead when the result type becomes Level after substitution and you already have both target typings. For local computations without global references, `OpenLevelRecovery.At.local` takes the target typings and support proofs directly.

For checked global level constants, use `TypedGlobalLevels.Check.classify raw rs wf h d e`. Pass the raw signature, signature singleton, full certificate, evidence that the context contains only free level variables and the two endpoint typings. The proof extracts body derivations and graph edges itself. Use `Check.At.evaluate raw Γ wf h d` for one endpoint. A result of `Nothing` is inconclusive, including when a referenced body depends on an axiom.

For contexts of free level variables, use `TypedOpenLevels.decide rs h d e a b`. Supply `Levels Γ`, two typings at Level and their `Supported` witnesses. Use `In.fundamental` directly for a substitution whose images have interpretations. For a different evaluator, build `LevelTree.Tree Γ u n` for each endpoint and reuse `LevelTree.decide`. This avoids repeating the symbolic search or proving a separate comparison procedure.

For closed local computations, try `TypedLevelEvaluation.classify rs d e`. A successful positive decision supplies eventual checker success. A negative decision supplies a refutation of declarative conversion. Treat `Nothing` as inconclusive. Use `numeric d h` for the numeric evaluation tree alone, or `At.recover` for the closed image of a neutral application. The latter needs an equation-preserving substitution, the original neutral comparison, the exact Level result index and supported endpoint typings.

To extend the ground observation while keeping higher-order functions, instantiate `LevelTermination.Model` with a predicate closed under evaluation expansion and proofs for zero, successor and maximum. The original depth observation permits opaque leaves, so it cannot establish a numeric value for a global by itself.

## When a fixed checker budget is too brittle

For `ComputingApplication.recover`, choose the proof by what happens to the head.

- If it stays neutral, give `NeutralSearchBound.At.Bound.recover-ok` a `Ready` certificate. Only resumed arguments need evaluation witnesses. See `NeutralTransportAudit.delayed-bound`.
- If both frames compute, use `FrameCompleteness.At.recover-ok`. Supply `fires` on each side and either `whole` or `remainder` per run. Use `runs` for supported arguments or `type-runs` for types at a common sort.

The first projection is the threshold. The second proves success at every larger budget including the threshold itself. When opaque transport prevents reduction of the threshold to a numeral, give direct remainder runs. See `ComputingApplicationAudit.from-seven`. No fuel monotonicity of the entire checker is assumed.

## When substitution changes a case or projection

Try `NeutralTransport.At.transport-spine` when you need the exact neutral result index. For a dependent case, `CaseTransport.inspect` certifies the ordinary branch bodies and skips absurd arms. Use `ReverseDomain.Under.telescope` to lift through the index or field telescope. The arbitrary mode needs only local equations. The rigid mode also preserves freeness.

Use `ComputingApplication.recover` for term conversion if the elimination may start computing. To derive a custom result from the chosen branch or projected field, use `fire` and the resulting connection. The two sides can take different machine steps. A successful step alone says nothing about conversion of their answers.

## When substitution exposes a lambda

Use `ComputingApplication.recover eq n` for a neutral comparison n when term conversion at the substituted result type suffices. For a proof independent of search, use `LambdaTransport.call` with an open connection from body to remainder. A finite prefix is enough. Instantiate `Calls` once for both functions. Use `connected` when the remainder is the parameter, `data-result` or `record-result` for suspended fields, or `lift-answers` for a custom relation on results.

## When the arguments differ

For a neutral comparison `p`, use `NeutralTransport.At.transport-spine eq p` to preserve the exact substituted result type. Keep the neutral judgment until all dependent eliminations have been reconstructed. Applying `CTNeu` too early discards the index needed for the next application.

For a stable cast try `Uniform.inspect p` once. If a connected argument requires evaluation, `Uniform.connected` accepts a uniform readiness proof for its left side. A variable that becomes a lambda needs an evaluation proof outside this interface.

## When the evaluator has a pending elimination

For a known reduction `r` of a scrutinee to a constructor, prove the case on that constructor by evaluation. Apply `StackReplay.backward (StackReplay.direct r (frame ∷ []))` to the result. See `ComputedIndexAudit.at-no` and `at-yes`. The same call accepts a whole stack.

For a partial run, start with `ReductionReplay.prefix`. Use `image` for substitution, `eliminate` for pending frames and `chain` for composition. Apply `ContextualConversion.observe` once a whole run is available. If the differing subterm occurs in an argument or a branch body, the common-stack hypothesis does not cover it.

## When substitution restarts evaluation

Given a source reduction and a substitution preserving let equations, use [ClosureReplay.resume](../src/Agda/Core/Metatheory/ClosureReplay.agda) to transfer a completed run of the substituted answer to the substituted source. Use `residual` for the converse. Both work with arbitrary environments. For an intermediate machine state, `flatten` and `restore` transfer completed runs to and from the readback.

[ReductionReplay.extract](../src/Agda/Core/Metatheory/ReductionReplay.agda) returns a continuation directly. Earlier callers can remove the `from-just` step and the extraction premise of `At.replay-ok`. Use `At.replay-source-ok` if you have a run of the source image instead. For multiple comparisons use `Connected` and `transfer`. One endpoint run supplies both sides of `At.connected`.

For a fixed substitution and evidence that it preserves let equations, use [LevelReplay.At.transport-sort](../src/Agda/Core/Metatheory/LevelReplay.agda) on the original sort derivation. Use `inspect-local` followed by `At.levels` for individual inequalities. Local results may require another replay after further substitution. Use `UniverseJoin` when you need a single certificate for all future images.

## Recovering computed level comparisons

Use [ComputedLevelCut.complete](../src/Agda/Core/Metatheory/ComputedLevelCut.agda) for a level inequality and `complete-sort` for a sort comparison. Supply endpoint grammar witnesses. Use `embed` for existing open levels and `via` for a reduction to a stable head with a covered result. Use `trans-level` or `trans-sort` to compose comparisons. For substitution use `substitute` with a proof that the substitution respects local definitions. The public `UniverseJoin.checks` uses this inspector automatically and needs no grammar witnesses.

## Comparing different universe annotations

Use [UniverseJoin.checks](../src/Agda/Core/Metatheory/UniverseJoin.agda) for two public checks. Use `embed` to reuse an exact-sort result and `stable` to extract a substitution-stable cast. Both search procedures share `DerivationJoin.Search`.

For open level expressions with explicit grammar witnesses use [OpenLevelCut.recover-sort](../src/Agda/Core/Metatheory/OpenLevelCut.agda) directly. It accepts every conversion derivation on these endpoints. Compose structural bounds with `LevelCut.compose-bound` and substitute before calling `emit` to avoid reconstructing grammar membership after substitution.

## Recovering typed equality from checks

Use [DerivationJoin.checks](../src/Agda/Core/Metatheory/DerivationJoin.agda) for two public checks in the same context. The terms may differ. For raw typing derivations supply formation of both endpoint types to `compare-types`. With a shared inference run, [TraceJoin.check-check](../src/Agda/Core/Metatheory/TraceJoin.agda) skips the outer let casts and uses the inferred type as the common endpoint. Neither procedure runs a fresh reduction search. On success use `StableConversion.symmetric`, `transitive` and `stable`. On failure keep the original conversion evidence.

## Following a type through casts

For a fixed context, use [ConversionHeads](../src/Agda/Core/Metatheory/ConversionHeads.agda) before asking for a stronger conversion property.

- Given `ct : Γ ⊢ u ≅ᵀᵐ v` and a run from u to w, `expose-left run ct` gives `Γ ⊢ w ≅ᵀᵐ v`. Use `expose-right` or `expose-both` when the right run is known.
- Given a type head on u, `preserve ct h` transports it to v. For a canonical form lemma on a typing derivation d, supply `spine d`. Both work without a certificate, transitivity or a substitution.
- Given a certified derivation, use [TypedCastHeads.synthesized](../src/Agda/Core/Metatheory/TypedCastHeads.agda) to cross all its outer casts. For dependent functions, `Pi.observe` takes a typed chain and one initial function head. Each `extend` stores the next reduction and comparisons of domains and codomains. Match on the path to work one binder at a time. A single comparison between the first and last codomains would require additional transport.

Use [ApplyCastPath.At](../src/Agda/Core/Metatheory/ApplyCastPath.agda) with a fixed argument v and result term t. The input pair contains weakening-stable typing for v at the first domain and typing for t at the first codomain instantiated with v. Supply `Needs` directly or use `solve` with `LocalSearch.solver`. Then `apply` returns the analogous pair at the final product. The proof uses the domain conversions in their original direction. An argument supplied only at the final domain needs a separate reverse comparison.

## Reversing dependent comparisons

Use [ReverseDomain](../src/Agda/Core/Metatheory/ReverseDomain.agda) with a forward comparison p.

- `replay p` tries to reverse the comparison in the same context. It does not invoke the converter.
- `backward p` tries replay first and runs the reverse converter if replay is inconclusive.
- `portable p` asks for a stronger guarantee. Given a successful witness h, `use h eq` reverses the comparison under the substitution justified by eq. Use `now h` for the identity substitution.

For nested products, carry the function that transports the proof. Inspecting the already transported comparison can block on opaque renaming equalities. [CastBetaAudit](../src/Agda/Core/Metatheory/CastBetaAudit.agda) checks this with `twice`, tests arbitrary equation-preserving substitutions with `later` and uses the result inside `higher-beta`.

## Preserving a stuck head across binders

For a known source reduction, call [NeutralImages.preserve](../src/Agda/Core/Metatheory/NeutralImages.agda) with `Equations` and `Free`. The latter maps each variable with no local definition to another such variable. Build it using `unit`, `compose` and `lift`. A lambda image fails this condition.

For comparisons under these substitutions, `ReverseDomain.Rename.Check` inspects existing evidence and `ReverseDomain.Rename.Push` transports supported derivations. Pass the pair of equation and free-variable proofs. To reverse a type comparison use `Rename.portable` and `Rename.use`. The ordinary `backward` entry point already selects this path for codomains. Use the original `portable` when future images may compute.

## Reversing a neutral application

Use `ReverseDomain.backward` for type comparisons. If a later proof needs the inferred result, call `Target.rebuild` with the equation and free-variable witnesses before wrapping the result in `CTNeu`. The first component of the result contains the new type. See [NeutralReplayAudit](../src/Agda/Core/Metatheory/NeutralReplayAudit.agda) for a test that would catch accidental reuse of the old index.

`Target.argument` reuses reflexivity, completed reductions, supported level comparisons at Level and recursively reconstructed neutrals. Proof irrelevance can be reused directly at a target Prop or Propω sort. Other unsupported argument comparisons request conversion at the actual target domain. An exposed product or record costs no fresh reduction fuel.

## Guaranteeing reverse conversion for every budget

Use [ReplaySuccess.backward-ok](../src/Agda/Core/Metatheory/ReplaySuccess.agda) with a single `Guaranteed p` witness and any checker environment. For a proof under substitution, use `succeeds` with equations and free-variable preservation. For a neutral result whose exact type matters, use `At.Run.success`. Its `Fits` premise records the target product at each application and its `Accepts` premise checks the argument at that domain.

For an existing forward comparison `p` and a typing derivation `d` of its right endpoint, try [TypedReplay.prepare](../src/Agda/Core/Metatheory/TypedReplay.agda) first. It derives `Guaranteed p` without executing the reverse solver. Supply the returned witness to `ReplaySuccess.backward-ok` at any budget. For symbolic proofs use `TypedReplay.backward` with `Fragment` and `Surface`, or `At.fits` for the inferred result of a neutral application.

The [all-budgets example](../src/Agda/Core/Metatheory/NeutralReplayAudit.agda) uses the results of `convertType` and `checkType` directly. The certificate is sufficient. Failure to build it gives no evidence that reverse conversion fails.

## Finding a sufficient replay budget

When the checker reduced an application prefix to expose a function, use [TypedReplay.plan](../src/Agda/Core/Metatheory/TypedReplay.agda) on the comparison and right typing derivation. Prove `Found (plan p d)` once. Then `replay-above p d` takes that evidence, the environment and a proof that its fuel covers `threshold d`. For a known budget use `TypedReplay.Budget.prepare` directly. The zero-bound specialization remains available as `prepare`.

An unsuccessful plan excludes structural certificates at that threshold by `TypedReplay.plan-ok`. The underlying solver may still succeed via another route. The budget counts abstract reduction observations and does not measure Agda type-checking time.

## Checking a replay certificate independently of typing

For a fixed budget `i`, use [ReplayInference.Budget.decide](../src/Agda/Core/Metatheory/ReplayInference.agda) with `i` and the forward comparison. The positive branch provides the certificate. The negative branch refutes its existence at that bound. For open terms instantiate `Budget.At` with the equation and free-variable witnesses. Use `infer` for the index, `infer-ok` to identify a specific result and `unique` to equate two candidate indices.

When the endpoint has been cast, `TypedReplay.from-typing` isolates the direct proof. The public `prepare` and `plan` also try inference. Avoid using the final typing index as the inferred index of a neutral application.

## Reusing comparisons across telescopes

Use `ReverseDomain.Target.telescope` to lift equations and free-variable preservation through two telescopes sharing a field scope. Field types can change with the parameters. This lemma gives no typing judgment for the resulting substitution.

Use `Target.binder` when the source compares a body against the other body renamed into the first scope. Supply both scope witnesses and the environment before the final binder. The result puts the second body on the left in the destination context. Products and case motives share this operation. For branches pass the new `branchReturnType` to `Target.argument`. See [CaseReplayAudit](../src/Agda/Core/Metatheory/CaseReplayAudit.agda).

## Contracting an application through casts

Use [CastBeta.At](../src/Agda/Core/Metatheory/CastBeta.agda) with the ambient context, lambda body and actual argument. Pass `LocalSearch.solver` and the complete application derivation to `contract`. A successful result already includes outer casts. For an argument with a separate weakening proof, use `beta` with the function derivation, a reduction to a product and the stable argument. See [the open example](../src/Agda/Core/Metatheory/CastBetaAudit.agda).

When building a proof-producing search, keep reductions as evidence and follow the conversion constructors directly. In `advance`, a reduction changes the recorded run. Only a product comparison asks the solver for new evidence. This avoids forcing a proof of determinism just to decide which comparison comes next.

## Working under binders

[ImageEnvironment.For](../src/Agda/Core/Metatheory/ImageEnvironment.agda) takes a predicate on a context, term and type, a variable rule at the lookup type, and preservation under context weakening. With those three arguments, it gives the pointwise environment relation, identity substitution, extension by a value, and lifting under an ordinary binder.

```agda
open E.For Image variable′ push public
```

[PolyImages](../src/Agda/Core/Metatheory/PolyImages.agda) uses this for semantic formation. [PolySubstitution](../src/Agda/Core/Metatheory/PolySubstitution.agda) uses the same operations for syntactic family membership. A third interpretation can reuse all four operations without proving facts about variable positions. An interpretation that preserves local equations still needs a let law. Pointwise typing alone does not give that law.

## Computing a property throughout a derivation

[RecursiveValidity.Fold](../src/Agda/Core/Metatheory/RecursiveValidity.agda) converts `Every P t` into `Every Q t`. Its step receives the derivation at the current node, its original subtree of P evidence and the computed Q evidence for its premises. It can therefore use information from below the current node. It visits motives, fields and branch bodies in their own contexts. The traversal follows explicit premises. Raw constructor parameters and lambda domain formation still need separate evidence when relevant.

Use `subtree` to retain all descendants when following a selector and `compose-select` to combine selectors. [RecursiveValidityAudit](../src/Agda/Core/Metatheory/RecursiveValidityAudit.agda) selects through a cast and into a let body. For a property obtained directly from a certificate at each node, the existing `Traverse` remains simpler.

## Transporting a unified branch

[TraceFactor.Open](../src/Agda/Core/Metatheory/TraceFactor.agda) works with substitutions ending in any scope. The previous closed API is the empty-scope instance. The computation of the projection and the exact reconstruction proof are independent of whether the images mention free variables.

For fixed source and target traces, instantiate [BranchFactor.Compare](../src/Agda/Core/Metatheory/BranchFactor.agda) with those traces and the substitution through the constructor fields. The module computes a candidate factor by projecting the composite target substitution through the source trace.

* `build` constructs the commuting square from exact reconstruction and a typed candidate.
* `complete` proves those two obligations necessary if any typed factor satisfies that same exact equation.
* `check` attempts reconstruction given typing of the candidate. A failed syntactic check can be inconclusive.

[LocalSubstitutionAudit](../src/Agda/Core/Metatheory/LocalSubstitutionAudit.agda) keeps a free variable while the trace changes from solving to deletion. It also retains the incompatible index test. The audit checks rejection of a wrong index with a well-typed image and a correct index with an ill-typed surviving image.

## Finding a target trace

Use [LocalSearch](../src/Agda/Core/Metatheory/LocalSearch.agda) when you have a typing derivation and the substitution changes the index equations. All four calls below run in TCM.

| Given | Call | Returns on success |
| --- | --- | --- |
| Source derivation `d` and concrete substitution | `LS.apply-images Δ σ d` | Typing of the substituted term at the substituted type |
| Source derivation and typed substitution `cs` | `LS.apply-typed cs d` | The same typing, without checking the initial images again |
| One branch derivation `b` | `LS.solve (planBranch σ Δ b)` | Evidence accepted by `TyBranch-local` |
| A source trace and target equations | `Solver.refine LS.solver source δ Θ eqs` | A commuting square including the target trace and typed factor |

[LocalSubstitution](../src/Agda/Core/Metatheory/LocalSubstitution.agda) describes each rule once. A goal exposes its proof type through `Evidence` and its search procedure through `attempt`. Keep using `NeedsTerm` and `NeedsBranch` for manual proofs. To extend conversion search, provide a new `Solver.cast` and reuse the other two fields. No new traversal is required.

For a unified branch the body can depend on the target scope. The solver first asks the unifier for a solution, then checks the square, then searches the body under its factor. For an absurd branch it requires a conflict proof. Search tries the trace returned by the unifier. It does not enumerate alternative traces. Failure is inconclusive, including when fuel runs out or the converter cannot establish the target cast.

See `indexed` and `inferred` in [LocalSubstitutionAudit](../src/Agda/Core/Metatheory/LocalSubstitutionAudit.agda) for a whole case with another case in a refined branch. The `computed-compatible` example checks search success. The `compatible` example uses the general deletion proof and `absurd-target` consumes computed conflict evidence.

## Checking casts and case images

`LocalSearch` tries to transport the source conversion structurally. If inspection fails, it calls `convertType` on the two substituted types in the target context. The `rechecked` constructor of `Cast` records the successful run. No target proof is assumed. The manual `same`, `meet` and `resume` routes remain available.

In `LocalSubstitutionAudit.converted`, the source type variable A becomes Level. An annotation on one side prevents syntactic equality. The source reduction ends at a variable, which the structural inspector cannot certify as stable. The target converter reduces the annotation and supplies the conversion proof. The zero-fuel test checks that an unsuccessful run cannot supply this evidence.

For an image with an existing typing derivation `t`, use `SubstitutionSearch.from-typing t`. It decides `DirectTy t` without consuming checker fuel. Use `SubstitutionSearch.inspect Δ u a` when only the syntax is available. The checker needs an annotation on a bare constructor used as a case scrutinee. See `known-case` and `case-image` for both paths.

[DirectInspection](../src/Agda/Core/Metatheory/DirectInspection.agda) provides `decideDirectTy` and the corresponding decisions for fields, branches and branch lists. A negative decision rules out directness for that particular proof. In particular, a case with a unification branch can still be transported by LocalSearch given local evidence, even though its derivation cannot itself be used as a direct image.

## Substituting a case with a unification branch

[WeakeningImages](../src/Agda/Core/Metatheory/WeakeningImages.agda) defines `Stable Γ u a` by requiring a typing derivation for the weakened term and type under every context weakening. To supply it, choose the evidence you already have.

* `W.direct t h` uses an existing `DirectTy t` proof. Instance search automatically converts direct images.
* `W.persistent h` restricts a persistent typing proof to weakenings.
* `W.local t replay` asks for the local substitution obligations only along renamings induced by context weakenings. In particular you can replay a solution in a larger context without proving stability under arbitrary substitutions.
* `W.entries cs k` recovers the image at a variable in a typed substitution. `W.push cw h` moves an existing certificate to a larger context.

[WeakeningImagesAudit](../src/Agda/Core/Metatheory/WeakeningImagesAudit.agda) solves the newest constructor field with `USolutionL`. The call `F.replay F.lhs ff ctxSubst-empty refl` constructs the whole square. The proof registers a local `Build (W.Stable CtxEmpty B0.safe-case bool)` so `instantiate` reuses it for ordinary and let variables. `beneath-result` uses the same witness to move the case under a lambda.

For contraction, call `L.beta-stable h body auto` or `L.zeta-stable h body auto`. To run search on the body use `LS.apply-typed` with the environment from `W.extend` or `W.define-as`. Raw `LS.apply-images` still uses the conservative directness decision. It cannot infer an arbitrary replay proof from syntax.

## Replaying a newest-variable solution

Use [FreshSolution](../src/Agda/Core/Metatheory/FreshSolution.agda) when the equation has the form x = u or u = x, x is the newest ordinary binder and u is scoped in the preceding context. The equation type must be outside Prop. The term u may depend on older variables.

* `F.solve` constructs the declarative trace. `Run.exact` proves that its substitution leaves the older variables intact and maps x to u.
* `F.replay` supplies the square for a goal already expressed using the source solution. Pass the orientation, u, the typed ambient substitution and the non-Prop proof.
* `F.Field.substitute` accepts a typed ambient substitution and handles literal substitution of the source equation under x. `F.Field.weakening` specializes it to a context weakening. The factor reduces to the ambient substitution, so dependent body proofs can use it without rewriting.
* `F.discharge` covers the separate situation where the mapping sends x to the substituted u. The remaining equation is reflexive. See `filled` in LocalSubstitutionAudit.
* `F.from-run` builds a square from any solved trace with a known substitution, a typed factor and a composition equality. It keeps the factor visible even when the proof of the equality is opaque.

In WeakeningImagesAudit, `Open` solves y = x in the context y, x. After inserting z between them, `skips-z` verifies that the target solution for x is still y. `specialize` also substitutes a constant for y. These proofs do not establish typing of an arbitrary proposed solution or replay of multi-equation traces.

## Composing dependent replay proofs

Use [TraceComposition](../src/Agda/Core/Metatheory/TraceComposition.agda) when later equations depend on the result of earlier ones. For a trace p write I(p) for its induced substitution. The theorem `append` gives

```agda
induced (appendSteps p q) ≡ composeSubst (induced p) (induced q)
```

A `Replay` records a target trace and exact commutation with the source segment. The end context, remaining equations and factor must match the next segment. Use `chain` to combine two segments. If you already have a square for the suffix q, use `prepend prefix q sq`. Only the final factor needs typing evidence for the body. Projecting it from the result reduces to projecting it from sq, even when sq is opaque.

[DependentReplay.Head](../src/Agda/Core/Metatheory/DependentReplay.agda) constructs the prefix for a non-Prop equation solving the newest binder in either orientation. Supply the left and right argument lists and the remaining telescope, which can depend on both the field and the head index. The head solution determines `rest`. Instantiate `At` with the ambient substitution and context. Use `At.continue` with a trace solving rest and a square for that trace. The proof handles both substitutions, one for the solved field and one for the dropped index in the telescope.

[TraceCompositionAudit](../src/Agda/Core/Metatheory/TraceCompositionAudit.agda) has two examples. In `concrete`, the selector is an older variable, so `across` explicitly supplies the first replay. The payload proof then uses `F.replay`. In `all-contexts`, the selector is newest. The second equation has a type computed by case analysis on the first index. `specializes` checks the resulting problem and `Select.At.continue` reuses `Value.substitute` for every ambient context.

This interface combines proofs of declarative traces. It does not choose an executable unifier path or establish that arbitrary source equations survive substitution.

## Building substitution evidence

For fixed traces, use `OpenCase.build auto` when the obligations reduce in Agda. For computed inputs, `OpenCase.discover` attempts both obligations in TCM and `OpenCase.synthesize` returns the square on success. A failure can reflect insufficient fuel, incomplete syntactic comparison or a limitation of the typing inspector. Images can contain ordinary cases and branches justified by scrutinee reduction. Use LocalSearch for automatic trace selection and conflict detection.

[SubstitutionImages](../src/Agda/Core/Metatheory/SubstitutionImages.agda) packages typing and directness together as `Image`. Use `align p q i` to rewrite the term and type together. Use `extend` or `define` to add one image to an abstract environment. For a concrete environment, `realize` builds the whole substitution from `Fits`. [SubstitutionSearch](../src/Agda/Core/Metatheory/SubstitutionSearch.agda) uses the same theorem after checking each image in the target context.

Open [ProofAutomation](../src/Agda/Core/Metatheory/ProofAutomation.agda) to opt into instance search. In an opaque proof unfold `SubstitutionImages.Fits` and the concrete contexts and derivations you expect to compute. For example, the audit uses these proof bodies.

```agda
open-square = OpenCase.build auto
packed-case = given good
lifted-case = weaken-typing (ctxWk-extend {x = "x"} CtxEmpty bool) good
boxed = construct CtxEmpty B0.wrap TSNil (TSCons ff TSNil)
```

* `instantiate Δ σ d` solves the environment and local obligations together. Use `substitute cs d` if you already have the environment.
* `given d` derives directness from a visible derivation. It can handle the ordinary case in the example. Unification branches still require explicit local reasoning.
* `construct` takes the context, constructor, parameters and fields. It follows the telescope, substituting each field into the remaining types. Supply a local `Build (Image Γ u a)` for a missing leaf. The boxed example registers the nullary constructor once. Variables, the level type and level zero have built-in instances.
* The dependent example sends A to Level and v of type A to zero. The same dependency is tested in a field telescope. A let assigning zero rejects its successor even though both have type Level.

## Interpreting functions

[SemanticFunction.Pi](../src/Agda/Core/Metatheory/SemanticFunction.agda) takes a predicate A on closed terms and a family B indexed by the argument. A function must evaluate to a lambda whose instantiated body meets B for every argument meeting A. The module supplies introduction, weak-head termination, expansion and application. Application needs the result predicate to be closed under expansion.

[Normalization](../src/Agda/Core/Metatheory/Normalization.agda) and [LevelTermination](../src/Agda/Core/Metatheory/LevelTermination.agda) both use constant families. New base interpretations can share the function proof. A logical relation for the full dependent calculus still needs universe interpretation, compatibility with conversion, and a fundamental theorem for the supported typing rules.

## Proving a property of recursive calls

[MixedTermination.Group.Induction](../src/Agda/Core/Metatheory/MixedTermination.agda) fixes a call graph, entry evidence and a postcondition on a function and its arguments. Supply one step that interprets a body with a continuation for smaller calls. The continuation requires callee evidence, realized inputs and a graph edge. The shared driver consumes accessibility. It never grants recursion just because the callee appears in a table.

The finite-data interpreter and [ResultTermination](../src/Agda/Core/Metatheory/ResultTermination.agda) use the same driver with different postconditions. A new interpretation with the same input and ranking conventions can reuse it. New ranking domains or evidence that arbitrary calls realize their input measures require additional work.

## Adding a compiler target

[TotalCompiler.Checked](../src/Agda/Core/Metatheory/TotalCompiler.agda) exposes the erased program selected by a compilation plan. The `front` theorem proves the chosen layout for both conservative and optimized translation. `Backend` accepts a lowering, an observation encoding, target evaluation and preservation of observations for erased global entries. Its `sound` theorem composes these with the plan. Runtime IR and Core Haskell are instances.

This interface applies to observation preservation at the erased program boundary. The individual optimization passes still need their own proofs for changing layouts and argument masks.
