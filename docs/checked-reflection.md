# Checking transformed Agda definitions

The [executable example](../src/Agda/Core/Reflection/CheckedAudit.agda) reads a Boolean function, replaces a call to a known identity function with its argument, and produces a live Agda value. Run it from the repository root with the project's Agda libraries available.

```sh
scripts/agda-limited -i src src/Agda/Core/Reflection/CheckedAudit.agda
```

## From quotation to a checked definition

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

## Current scope

Queries take closed terms. Dependencies must be supplied in order. The existing quotation bridge supports functions expressed as a single clause with no patterns and assumes small types in several positions. The user supplies matching datatype names and indices. The example unquotes a constructor, so the unquotation environment needs no global function entries. A surviving call needs a matching function entry. General pattern clauses, automatic dependency discovery, verified translation of names and types, and installation of new declarations remain open.
