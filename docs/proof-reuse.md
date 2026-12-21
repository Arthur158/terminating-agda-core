# Reusing Agda Core proofs

The useful test for an abstraction is what a new proof author must supply. This guide lists the existing clients and the parts a new client still has to prove. All source links refer to modules under `src/Agda/Core/Metatheory`.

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

[LocalSubstitutionAudit](../src/Agda/Core/Metatheory/LocalSubstitutionAudit.agda) keeps a free variable while the trace changes from solving to deletion. It also retains the incompatible index test. Choosing a target trace, establishing typing of the candidate and proving a target conflict remain separate tasks.

## Interpreting functions

[SemanticFunction.Pi](../src/Agda/Core/Metatheory/SemanticFunction.agda) takes a predicate A on closed terms and a family B indexed by the argument. A function must evaluate to a lambda whose instantiated body meets B for every argument meeting A. The module supplies introduction, weak-head termination, expansion and application. Application needs the result predicate to be closed under expansion.

[Normalization](../src/Agda/Core/Metatheory/Normalization.agda) and [LevelTermination](../src/Agda/Core/Metatheory/LevelTermination.agda) both use constant families. New base interpretations can share the function proof. A logical relation for the full dependent calculus still needs universe interpretation, compatibility with conversion, and a fundamental theorem for the supported typing rules.

## Proving a property of recursive calls

[MixedTermination.Group.Induction](../src/Agda/Core/Metatheory/MixedTermination.agda) fixes a call graph, entry evidence and a postcondition on a function and its arguments. Supply one step that interprets a body with a continuation for smaller calls. The continuation requires callee evidence, realized inputs and a graph edge. The shared driver consumes accessibility. It never grants recursion just because the callee appears in a table.

The finite-data interpreter and [ResultTermination](../src/Agda/Core/Metatheory/ResultTermination.agda) use the same driver with different postconditions. A new interpretation with the same input and ranking conventions can reuse it. New ranking domains or evidence that arbitrary calls realize their input measures require additional work.

## Adding a compiler target

[TotalCompiler.Checked](../src/Agda/Core/Metatheory/TotalCompiler.agda) exposes the erased program selected by a compilation plan. The `front` theorem proves the chosen layout for both conservative and optimized translation. `Backend` accepts a lowering, an observation encoding, target evaluation and preservation of observations for erased global entries. Its `sound` theorem composes these with the plan. Runtime IR and Core Haskell are instances.

This interface applies to observation preservation at the erased program boundary. The individual optimization passes still need their own proofs for changing layouts and argument masks.
