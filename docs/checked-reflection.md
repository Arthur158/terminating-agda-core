# Checking transformed Agda definitions

The [executable example](../src/Agda/Core/Reflection/CheckedAudit.agda) reads a Boolean function, replaces a call to a known identity function with its argument, and produces a live Agda value. Run it from the repository root with the project's Agda libraries available.

```sh
scripts/agda-limited -i src src/Agda/Core/Reflection/CheckedAudit.agda
```

## Discovering and installing a function

[DiscoverAudit](../src/Agda/Core/Reflection/DiscoverAudit.agda) starts with a closed function called `answer`. Its body calls a Boolean helper and a recursive parity function. The following excerpt from the [installation test](../src/Agda/Core/Reflection/InstallAudit.agda) shows how to make a recursive copy without specifying a name table.

```agda
paritySource : Program
paritySource = quoteProgram 64 parity

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  copy : Revision (dependencies paritySource) budget id (entry paritySource)
  copy = require (recheck (dependencies paritySource) budget id (entry paritySource)) tt

unquoteDecl parityCopy = install paritySource copy parityCopy
```

[quoteProgram](../src/Agda/Core/Reflection/Discover.agda) reads a function and walks references in function types, clause bodies and constructor types. It marks visited names before following references and assigns indices after discovery. The target function occupies the final definition slot. Its references to itself therefore retain their meaning when rechecking its replacement. The forward and backward name tables are available on the returned `Program`. Use `whole` for the raw signature including the target.

The discovery budget counts worklist entries, including repeated references. The kernel uses a separate fuel bound, here `budget = metaFuel 80`. Exhausting either bound is inconclusive. The recursive conversion test needed more fuel than rechecking did.

[install](../src/Agda/Core/Reflection/Install.agda) generates one fresh declaration in a closed context. It takes the original Agda type, uses the revised body, redirects direct recursion to the fresh name and leaves dependencies pointing at their original declarations. It reuses the source patterns and telescopes when rebuilding a case split. Agda checks the generated definition. The source remains available. This operation does not regenerate mutually recursive groups.

The audit checks the new code by quoting it again. It also checks field order using two different values of the same type. Run both discovery and installation tests together with

```sh
scripts/agda-limited -i src src/Agda/Core/Reflection/InstallAudit.agda
```

## Indices and dependent matches

[IndexAudit](../src/Agda/Core/Reflection/IndexAudit.agda) distinguishes uniform parameters from indices in constructor results. A constructor for one index fails at an incompatible index. [Patterns](../src/Agda/Core/Reflection/Patterns.agda) splits disjoint constructor rows, reindexes variables under binders and reconstructs native clauses using their original telescopes. Missing constructors give candidate absurd branches. Core checks impossibility. [PatternAudit](../src/Agda/Core/Reflection/PatternAudit.agda) demonstrates a reachable branch that cannot be discarded, forced arguments, nested matches and multiple scrutinees. This supports a subset of dependent pattern matching. It does not implement Agda’s general coverage algorithm.

## Rewriting a group

[Batch](../src/Agda/Core/Reflection/Batch.agda) supplies slot-specific passes, composition and a proof that every pass preserves the ordered declaration interface and leaves axioms fixed. The following example comes from [GroupAudit](../src/Agda/Core/Reflection/GroupAudit.agda).

```agda
parity = quoteProgram 96 evenBit

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  parity-ok : Batch parity budget (λ _ → id)
  parity-ok = require (recheckAll parity budget (λ _ → id)) tt

unquoteDecl oddCopy evenCopy = installAll parity parity-ok (oddCopy ∷ evenCopy ∷ [])
```

Supply one fresh name per function in `ueDefs (backward parity)` order. Installation declares the block before emitting any bodies. The audit requotes the result and checks both call directions. A circular rewrite without descent fails rechecking. The group installer rejects types referring to functions being replaced, since it reuses native declaration types.

[BatchAudit](../src/Agda/Core/Reflection/BatchAudit.agda) changes a helper and observes the effect at the root. Both programs type-check. [Group.compareAll](../src/Agda/Core/Reflection/Compare.agda) rejects the changed value and accepts two constant folds. Its evidence compares each pair at the declared type in the **source** environment. A proof about evaluation across different signatures would need an additional argument.

[BatchCompositionAudit](../src/Agda/Core/Reflection/BatchCompositionAudit.agda) applies two passes to a three-definition program. On the same slot, a constant rewrite overwrites its predecessor, while wrapping the previous body in a call uses that body. The tested edits to separate slots commute in both orders. All eight transformed programs pass rechecking. Four pass the source-environment comparison and four fail it. A failed comparison alone does not establish semantic inequivalence. Three additional compositions that leave a dangling reference fail rechecking.

For a sequence of edits, [verified reflection pipelines](reflection-pipelines.md) check the source and every intermediate signature. The checker reports the first failing pass by its zero-based index. Use `toBatch` to reuse the endpoint certificates for comparison or installation.

## Parameterized datatypes

[ParameterAudit](../src/Agda/Core/Reflection/ParameterAudit.agda) discovers and installs functions over concrete instances of datatypes with visible type parameters in Set. For example, these clauses are written in reverse constructor order.

```agda
data Option (A : Set) : Set where
  absent : Option A
  present : A → Option A

toggle : Option Bit → Option Bit
toggle (present x) = absent
toggle absent = present high

options : Program
options = quoteProgram 64 toggle
```

Discovery reads the parameter count from the datatype declaration. It checks the domains and the corresponding hidden prefix of each constructor type. The constructor result must apply the original datatype to those same parameters in order. When a field is added, it shifts the indices of earlier binders. The audit checks the resulting field types of a two-parameter pair and evaluates a swap between different types.

In constructor expressions the current Agda representation supplies hidden erased placeholders. Quotation consumes precisely the declared number of these placeholders. A visible argument, concrete syntax in a placeholder slot or an unknown payload is rejected. Constructor patterns already contain just the fields. Core receives the parameters through the datatype application, so the nullary constructor `absent` still has zero fields.

Use `reflectIn options t` for another reflected term in this program. It reads the parameter counts from the discovered declarations. The manual `reflectTerm` entry point retains its original zero-parameter behavior. The lower-level `Quotation.reflectTerm` accepts a caller-supplied count function.

[PolyAudit](../src/Agda/Core/Reflection/PolyAudit.agda) adds explicit small type arguments. For example, `mapOpt : (A B : Set) → (A → B) → Option A → Option B` survives checking and installation. The installed map equation holds for arbitrary A, B, f and x by reflexivity. For functions with level binders, see [universe-polymorphic discovery](reflection-universe-integration.md). Run the tests with

```sh
scripts/agda-limited -i src src/Agda/Core/Reflection/ParameterAudit.agda
```

## Records and projections

[RecordAudit](../src/Agda/Core/Reflection/RecordAudit.agda) checks these two definitions against the same expected Core body.

```agda
swap : Pair → Pair
swap p = pair (Pair.back p) (Pair.front p)

byPattern : Pair → Pair
byPattern (pair a b) = pair b a
```

Discovery takes the constructor telescope and ordered field names from Agda. It classifies projections by qualified name before assigning global function slots. This keeps two fields called `front` on different records distinct. The projection of a record literal gets an explicit Core type annotation because the checker needs an expected record type for the constructor.

A single flat record pattern becomes a lambda over the whole record. Field references become projections. Under another lambda, the generated projection refers to the outer record and local variables retain their indices. The audit checks both the generated syntax and live execution of a new declaration. Nested records and chained projections work. Nested record patterns and parameterized or dependent records remain outside this fragment. Supply a function applying a projection as the quotation root.

The reflected record description does not tell us the source eta and coinduction flags. Discovery sets both Core flags to false and rejects record cycles, including cycles through datatype fields. This mapping may lose source conversions that require record eta. It gives no productivity guarantee for coinductive programs.

Run the record audit with

```sh
scripts/agda-limited -i src src/Agda/Core/Reflection/RecordAudit.agda
```

### Environment compatibility

Existing calls to `MkQuoteEnv` and `MkUnquoteEnv` still build environments with the new tables empty. These names are now functions. Code that pattern matches on the old constructors must use the field projections or switch to `WithRecordConstructors` and `WithRecordNames`. For manual registration, `qeRecCons` maps record constructor names to record indices. The inverse environment carries `ueRecs`, `ueRecCons` and `ueProjs` in the same record order.

## Supplying a library by hand

1. Start a [Library](../src/Agda/Core/Reflection/Checked.agda) with matching names and raw declarations for the datatypes and constructors. The example uses the Boolean declarations in the existing reflection demo.
2. Use `quoteDependency` for each function dependency in dependency order. It reads a named Agda declaration, appends the entry and registers its name at the next global index. Duplicate function registrations fail. This step only quotes.
3. Use `quoteDefMacro` with the extended names to get the target entry. Supply a function of type `RawTerm → RawTerm` that rewrites just its body. The example recognizes slot zero because it registered the identity there.
4. Call `recheck` with the dependency signature, fuel, pass and entry. The result distinguishes source rejection, target rejection and an axiom without a body. Use `report` for the diagnostic. On success, `Revision.before` and `Revision.after` retain the checked signatures, derivations and erased proofs of checker success.
5. Use `result` for the transformed raw entry or `unquoteRevision` with a matching unquotation environment to elaborate the body into an Agda hole.

The critical part of the example is short.

```agda
original : RawDefEntry
original = quoteDefMacro (names deps) example

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  change : Revision base budget inline-id original
  change = require (recheck base budget inline-id original) tt

  executable : MBool
  executable = unquoteRevision demoUnqEnv change
```

The `tt` argument only type-checks when rechecking succeeds. For inputs that might fail, pattern match on the returned `Either`. Keep the kernel evaluation outside the reflection interpreter. The combined macro exhausted a 5 GiB heap during development.

## What a successful check means

Rechecking preserves the declared name, quantity and type by construction. The checker validates each complete signature independently. A different Boolean value can still pass. [compareBodies](../src/Agda/Core/Reflection/Compare.agda) asks for conversion of the exact old and new bodies at the declared type in the **original signature**. This gives a local conversion derivation. It leaves equivalence of whole programs across different signatures open, particularly when a body references the changed definition.

For independent queries, instantiate [Queries](../src/Agda/Core/Reflection/Queries.agda) with either checked signature. `infer` returns the inferred type, typing derivation and type formation evidence. `check` checks a supplied type. `convert` validates both operands at the proposed type before comparing them. All three keep the relationship between the raw inputs and their scoped representations. Failure can also mean insufficient fuel.

## Using reflected programs in metatheory

[Evidence](../src/Agda/Core/Reflection/Evidence.agda) takes an `Accepted` value, for example `Batch.after folded`. Its `output` computes the conservative full-arity target from the stored signature. The proof `agrees` links it to `TotalCompiler.compileFull`. Given a Core evaluation observation, `preserves` produces the corresponding target observation. The theorem does not supply termination or guarantee that native quotation preserved meaning.

Use `validate budget i` for additional proof evidence about slot `i`. A successful `Entry` links the scoped definition to that slot, exposes the evaluation and type of its result, and gives subject reduction for that definition under the Core evaluator. It also supplies `TotalCompiler.ValidatedEntry`. This extra validation can be inconclusive even after signature checking succeeds.

[EvidenceAudit](../src/Agda/Core/Reflection/EvidenceAudit.agda) constructs a certificate for a reflected constant. Separately, it checks that the two-fold rewrite emits exactly the low constructor at slot 2 and rejects lookup past the end. The stronger proof for the original helper chain remains open. Attempting to print the unreduced goal exhausted the bounded heap. Keep computational output tests separate from attempts to discharge proof obligations.

## Current scope

Automatic discovery supports visible and [implicit relevant arguments](reflection-implicit-arguments.md) and [universe-polymorphic functions and datatypes](reflection-universe-integration.md). Postulates, recursive records, strict sorts and overlapping clauses are outside the supported path. Installation requires a body the unquoter can reconstruct using the available native binders.

The manual library API remains available for explicitly mapped environments. Queries take closed terms. Neither API proves the reflection bridge faithful in general. An accepted revision establishes Core checks on both signatures. Use a separate comparison or a stronger proof when semantic preservation matters.
