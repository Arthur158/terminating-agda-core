# Public checker validity

[PublicRunValidity](../src/Agda/Core/Metatheory/PublicRunValidity.agda) states two open goals and proves four run decomposition and replay lemmas. The goals are types. No inhabitant for arbitrary terms is assumed.

## Applying the contract

Given an `Accepted rs fl` from `verify rs fl`, use its exact signature for the term checker. A term environment `ρ` has that signature as its singleton and supplies its own fuel. Let `d : Γ ⊢ u ∶ a` be the returned proof.

| Entry | Success | Exact evidence recovered |
| --- | --- | --- |
| `inferType Γ u` | `Right (a , d)` | `Runs.split-infer ρ d` recovers `inferTypeF` at `tcFuel ρ`, then `checkFormationF Γ a` |
| `checkType Γ u a` | `Right d` | `Runs.split-check ρ d` recovers `checkFormationF Γ a`, then `checkTypeF` at the same fuel |
| `inferRegular`, `checkRegular` | retain the respective output and a `WfType Γ a` | the public wrappers discard just that formation proof |
| `checkTermS` | a typing derivation for a telescope spine | calls `checkTermSF` directly. Parameter spines hidden in constructor rules need separate certification |
| `inferSort` | a sort and a cast derivation | calls `inferType`, reduces the head and compares sorts. The extra cast is outside the two goals |
| `verify rs fl` | `Right accepted` | `Accepted.success` records `checkCore`, which is `Scoped.checkRawSignature`. The latter returns the scoped signature and `WfFullSignature` |

Both replay lemmas reconstruct public success from the corresponding pair. Neither direction requires a valid context or any extra validation run. Formation checks the annotation level and the underlying term against its sort. [Regularity](../src/Agda/Core/Metatheory/Regularity.agda) already recovers both declarative results.

## What is still owed

The proposed `Contract.InferValidity` and `Contract.CheckValidity` each require `Valid Γ` and the respective success equation and would deliver `Certified d`. The context invariant certifies only earlier declarations, including the actual value at each let. It supplies no proof about the expression being checked. For open lookup one must still transport formation through intervening binders, preserving let equations. The empty context needs no declaration evidence.

The full signature contains data, ranks, constructors, records, definitions and termination evidence. Its definition table has ordinary well-formedness derivations. There is no recursive certificate for each declared type in that table. Any step requiring those certificates must construct them from declaration runs or state the additional invariant explicitly. The same issue arises for instantiated parameter telescopes. A type formation check at the root cannot certify hidden domains, intermediate casts, or terms inside a motive.

[PublicRunValidityAudit](../src/Agda/Core/Metatheory/PublicRunValidityAudit.agda) uses a verified empty signature, two dependent lets and a changed checking target. It reuses the existing concrete trace certificate solely to witness the positive example. The negative tests lift the unused-binder worker counterexample to both public interfaces and retain the invalid lambda domain example. Even under an empty context, arbitrary declarative typing would make the unrestricted `ValidityFoundation.certify-ty` in CheckerValidityBridge contradictory. The public equations exclude the specific bad derivations without ruling out good derivations of the same syntax.
