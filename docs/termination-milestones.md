# Semantic termination milestones

Proposed scoring rubric from the 84% baseline at a709821 on 2026-12-20. Each point names a proof obligation. These are estimates of coverage, with unequal difficulty and no implied schedule. A theorem can discharge several points at once. A new example alone earns none. The [progress tracker](progress.md) records which results have landed.

## Target theorem

For an ordinarily accepted signature in the inductive computational fragment and a well-typed closed program, derive a finite evaluation to an appropriate typed result. For open terms, quantify over substitutions satisfying the semantic interpretation of the context. Specify a treatment of opaque constants and neutral applications, or explicitly restrict the signature. Exclude general corecursion from this target and track its finite observations under guarded productivity.

The [acceptance counterexamples](termination-acceptance.md) rule out using the current constructor-tree predicate for all results or demanding an EvalC result for every stuck application of a postulate. A successful auxiliary search, an assumed simulation, or an assumed finite result for every input cannot serve as the final premise.

## One point per verified obligation

| Score | Evidence required |
|---|---|
| 85% | Derive the mapped update from a stored constructor expression. Check a consumer of mixed producer output and reject an omitted transformation. |
| 86% | Synthesize compatible producer and consumer entries from a checked declaration table, without hand-selecting a registry for each example. Prove successful dispatch refers to the right stored bodies. |
| 87% | Derive the semantic input evidence for general nested constructor, let, annotation and case computations in the supported first-order fragment. Remove per-example leaf checkers. |
| 88% | Derive output evidence for first-order recursion beyond list folds, including branching constructors and several recursive results in one output. |
| 89% | Recover all relevant call checks from ordinary acceptance through the remaining expression forms. Preserve the correspondence across substitution and application spines. |
| 90% | Prove semantic decrease for those calls from realized runtime frames, covering arity, argument positions and the required strict comparisons. |
| 91% | Assemble the local simulations for complete first-order mutual blocks, including calls whose decreasing argument changes position. Discharge the simulation premise of graph accessibility. |
| 92% | Give a substitution-stable result interpretation for non-constructor results, including levels, types and allowed neutral values, with explicit signature assumptions. |
| 93% | Interpret functions, closures and partial applications. Prove that applying a related function to a related argument yields a related result. |
| 94% | Generalize higher-order recursive fields to the supported strictly positive families, including well-founded trees with unbounded finite branch lengths. |
| 95% | Prove semantic substitution for dependent telescopes, families and indices, so a constructor or recursive result inhabits the required instantiated family. |
| 96% | Prove stability of that interpretation under the admitted conversion rules. Transport across convertible types without assuming syntactic identity. |
| 97% | Prove typed reachability and result preservation for dependent case splits, including instantiated motives, unification evidence and exclusion of impossible branches. |
| 98% | Close the fundamental theorem for every typing rule in the target fragment, including projections and remaining eliminators, under related substitutions and a semantic global environment. |
| 99% | Construct the required global environment from ordinary signature acceptance, including recursive groups. Remove per-program plans, replay success and assumed termination witnesses. |
| 100% | Derive the closed-program theorem from the stated checker and typing premises, prove adequacy for the chosen evaluator, and audit the premises against positive witnesses and known counterexamples. No unproved semantic obligations may remain. |

The last three steps separate local reasoning, construction of the global assumptions, and the final implication for actual programs. The dependency order may change. In particular, work on conversion or dependent substitution may have to precede earlier milestones. The separate graph, productivity, normalization, typing and checker estimates do not increase automatically.
