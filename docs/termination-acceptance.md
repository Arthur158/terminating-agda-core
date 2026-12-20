# What ordinary acceptance buys us

The ordinary checker already verifies a finite graph and checks calls against it. To prove that evaluation produces finite data, we also need to connect runtime arguments to that graph and explain which values count as results. The difference matters even for definitions with no recursion.

## Three tests for the statement

[AcceptanceAudit](../src/Agda/Core/Metatheory/AcceptanceAudit.agda) proves successful raw checking in each example.

| Example | What Agda proves | Consequence |
|---|---|---|
| `lo : Level = lzero` | `evaluates` reaches zero and `no-total` refutes `ResultTermination.Whole.Total` for the whole signature. | Even transparent definitions can return values outside the constructor-tree interpretation. |
| Postulate `h : Level → Level` and define `main = h lzero` | `no-eval` excludes every result of the current `EvalC` for main. Determinism forces h to evaluate to itself while application requires a lambda. | A general theorem needs neutral results, an interpretation of axioms, or a restriction on signatures. Getting stuck does not demonstrate infinite evaluation. |
| `ident x = x` on bits and `main = let f = ident in off` | `total` proves the original goal independently and `missed` proves the original recognizer fails. | The checked syntax can contain unsaturated names even when the entire signature meets the semantic specification. |

## Premise map

Read [ResultTermination](../src/Agda/Core/Metatheory/ResultTermination.agda) from `certify` back through `collect`, `peel` and `inspect`. Each row describes what would be needed to remove a separate check.

| Requirement | Evidence available | Remaining work |
|---|---|---|
| Enumerate declarations and identify their bodies | [ScopeCheck](../src/Agda/Core/Checkers/ScopeCheck.agda) stores definition and termination tables in `WfFullSignature`. `W.enumerate` covers the names. | An axiom has no stored body. Restrict or interpret axioms. |
| Accessible call graph | The termination certificate stores closure, the cycle test and coverage. [CertificateWidths](../src/Agda/Core/Metatheory/CertificateWidths.agda) recovers widths from the successful raw run. | Keep that run equality or carry widths explicitly. Graph accessibility still requires a simulation of calls. |
| Correct edge and arity | [CheckedCalls](../src/Agda/Core/Metatheory/CheckedCalls.agda) recovers membership from a successful ordinary function-head check and transports it to the callee's stored arity. | [CallRuns](../src/Agda/Core/Metatheory/CallRuns.agda) extracts runs through leading lambdas, variable cases, ordinary branches and lets. Generalize to the remaining syntax. An arbitrary `TCApp` covers two subterms separately. The new lemma does not assume it contains a whole-spine edge. |
| Semantic decrease | `FromCheck.plan` uses `invoke-edge` with the recovered edge, the runtime frame and the inductive hypothesis. | Supply `Args` for every substitution satisfying the frame. This includes exact saturation and finite data in the correct slots. |
| Input, field and result families | [FamilyShapes](../src/Agda/Core/Metatheory/FamilyShapes.agda) uses bounded exposure and a uniform datatype head. | Ordinary typing allows function and level values, and families that depend on inputs. Provide interpretations for those values and prove substitution stability. |
| Case evaluation | Existing plans handle finite scrutinees and ordinary branches. | Use typed reachability to exclude absurd arms and track the instantiated motive. |
| Index agreement | [IndexedResults](../src/Agda/Core/Metatheory/IndexedResults.agda) combines tree evidence with successful preservation replay. | Prove preservation for the intended fragment. A matching datatype name alone does not establish indices. |

## Current extraction boundary

[CallRunAudit](../src/Agda/Core/Metatheory/CallRunAudit.agda) extracts both recursive checks of walk from raw acceptance. The bound call uses the unknown guard, and the let body keeps its incoming guard. Both retain the predecessor evidence, including the shift under the let binder. The two plans still require realized arguments. The dispatcher bridge currently handles visible binary calls. Inlining can change the visible calls, so never transfer edges to a substituted term without checking the correspondence.

The broader goal of strong normalization quantifies over reduction sequences. A finite result under this evaluator alone cannot establish that goal.

## Closed let recovery

[LetReplay](../src/Agda/Core/Metatheory/LetReplay.agda) tries the original fetch first. If a nullary definition starts with a let, the fallback substitutes the binding into the body, spending fuel on each leading let. It checks the resulting term under the original caller and graph. The proof transports evaluation back across each let using `local-let`. It produces the same `Total` as before. Substitution can duplicate terms or change guard positions, so success remains conditional.

`Unused.recovered` certifies the missed signature automatically. `LevelResult.still-rejected` confirms the fallback preserves the result restriction. Both checks are proof-side only.

## Higher-order tree fields

The [computed field proof](metatheory-status.md#computed-function-fields) applies to the branching tree signature. For a supplied field contract it derives call accessibility, an exact evaluation and the count of recursive consumer calls. Production checking verifies the open recursive call and two concrete applications. Acceptance alone does not yet construct the field contract.

[Field evidence search](metatheory-status.md#field-evidence-search) now derives that contract for a restricted family. The proof-side `certify` checks the complete level-valued application at the supplied numeral and pairs that typing derivation with semantic evidence for all numeral inputs. Semantic search alone follows the selected branch and can succeed on an ill-typed term. The combined check rejects such a term in the dead-arm regression. Search failure can also mean insufficient fuel or an unsupported well-typed term. The production acceptance policy is unchanged.

## Recursive unary entries

[Recursive table synthesis](metatheory-status.md#recursive-table-synthesis) requires a successful raw signature check, successful result recognition for the signature, and a datatype whose constructor fields all have that datatype's tag. Only unary definitions with matching input and output tags receive entries. Each entry takes finite input evidence and supplies finite output evidence for the actual Core application. The construction proves no general validity or index preservation theorem. The exact height formula for doubling follows separately by comparison with the manual induction.

## Open multi-argument expressions

[Open result calls](metatheory-status.md#open-result-calls) operate on externally supplied expressions in a signature already covered by result certification. They retain each slot's family, including mixed constructor fields. The open proof still requires finite closing inputs. The indexed interface also requires successful closed typing and preservation checks. No change to production acceptance follows from this extension.
