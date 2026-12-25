# Core language profile for validity research

This profile describes the language at roadmap baseline `529d3a1`.
Changing the checker or adding syntax requires separate review. A feature
appearing in Core does not imply support at the host reflection boundary.

## Three judgments

* [Raw typing](../src/Agda/Core/Rules/Typing.agda) records a rule tree. It can omit formation inside a conversion or at an unused binder.
* [Intrinsic typing](../src/Agda/Core/Rules/Intrinsic.agda) pairs that same tree with a finite recursive certificate. This is the candidate relation for validity research. Its forgetful map is the first projection. [RecursiveValidity](../src/Agda/Core/Metatheory/RecursiveValidity.agda) gives a uniform introduction principle for every term constructor. Supply local result formation, the hidden premises and the recursively valid children to `build-term`. Its sibling functions traverse argument spines and branches. A cast requires independent target formation or a proved transfer. A comparison alone cannot establish that fact.
* [Public runs](public-run-validity.md) record the actual successful algorithmic return at a particular signature and fuel. General recursive validity of these runs, general substitution and subject reduction are open. Fuel exhaustion gives no declarative refutation.

## Feature manifest

The columns follow [quotation](../src/Agda/Core/Reflection.agda),
[raw syntax](../src/Agda/Core/Raw.agda) and [scope checking](../src/Agda/Core/Checkers/ScopeCheck.agda),
[typing](../src/Agda/Core/Checkers/TypeCheck.agda) and
[erasure](../src/Agda/Core/Checkers/Erasure.agda).

| Feature | Host and raw input | Scope and typing | Erasure |
| --- | --- | --- | --- |
| Variables and global references | Quoted indices, RVar and RDef | Separate local and definition scopes, TVar and TDef look up declared types | Relevant EVar or EDef. Relevant use of a Q0 entry fails |
| Functions and quantities | RLam, RPi, RApp with Q0 or QOmega on the product | Scoped codomain under a binder. Lambda checking exposes a product. Application substitutes the checked argument | Quantity governs argument erasure when a product is available. See the fallback in eraseRelevantF |
| Let and annotation | RLet and RAnn are explicit Core inputs and transformation outputs | CtxLet stores value and type. TAnn checks the sort index, type and term | ELet with retained or boxed value. Annotations disappear |
| Levels and sorts | Level, zero, successor and maximum have special quotation. Host sort reflection emits RSTyp, RSProp and RSInf. Raw input also has RSSSet, RSPropInf and RSSSetInf | TLevel, TLZero, TLSuc, TLMax, TSort. Finite sorts carry scoped terms. Infinite sorts carry natural indices | Checked types, levels and Prop proofs can become EBox. A computational use of a bare type or level can fail |
| Datatypes and indices | RData and RDataCon use discovered tables with parameter, index and field lists | Scope checking enforces telescope lengths. Constructors need expected parameters. Instantiate indices before comparison | Constructor arguments follow the field telescope and quantities |
| Records | RRec, RRecCon and RProj use record and field indices | Field types use earlier eta projections. Projection from Prop has an additional permission check | Constructor and projection rules use record metadata |
| Elimination | Supported pattern rows compile to RCase with a motive and branches | Scoped constructor branches, index unification, reduction and absurdity evidence | Case erasure includes a separate forced-branch path |
| Primitives | RPrimTy and RLit. Host literals include character, string, word64 and float | TLit uses litType. No general host primitive evaluator is assumed | Relevant literals become ELit |
| Definitions and opacity | RawSignature stores definition, datatype and record lists. RAxiomDef carries no body | WfFullSignature covers declaration checks and termination. Axiom references can remain neutral | Erased function definitions can be boxed. An axiom has no executable body |
| Recursion | Discovered calls become references. Recursive records are rejected by discovery | Global checking uses positivity, ranks and termination checks in addition to term typing | References remain subject to quantity checks. Erasure success does not prove execution terminates |

## Limits and assumptions

Host reflection reports errors for unresolved metas, unknown sorts or
terms, instance and irrelevant arguments, unsupported literals including
natural-number literals, and direct pattern lambdas. The separate
[pattern compiler](../src/Agda/Core/Reflection/Patterns.agda) rejects
literal and projection patterns on its split path. Hidden arguments use
the supported visibility and metadata paths. Names and de Bruijn slots
are distinct. A proof about renamed terms requires a specific transport
lemma. No quotient by arbitrary binder names is assumed.

Open theorems must list their context and signature assumptions.
`Valid` in the public contract certifies earlier declarations and actual
let values. Lookup transport additionally requires stable declaration
types. Signature acceptance provides global checker evidence, including
the applicable positivity and termination checks. It does not supply
recursive certification of every declaration. Opaque axioms must be
excluded or given a separate interpretation for a consistency claim.
No normalization oracle is part of the validity contract. Host reflection,
installation, compiler and runtime behavior remain outside these typing
theorems. See [the assumption inventory](checker-completeness-assumptions.md)
and [the recursive validity examples](public-run-validity.md).

## Definition extension

[RawSignatureExtension](../src/Agda/Core/Metatheory/RawSignatureExtension.agda)
allows an unchanged prefix of complete definitions and fixed data and record
tables. The prefix proof composes. Old numeric indices and scoped names
select the same raw declaration by `old-lookup` and `embed-lookup`.
This retains quantity, type, transparent body or axiom status and all
universe syntax. Reordering and replacing an old body are excluded.

`Extend.signature` transports scope evidence for every raw syntax constructor,
including motives, parameter and field telescopes, and branches. Only
the suffix needs new scope proofs. `scope-success` then obtains an actual
scope-checker result. Separately, `acyclic` reuses body dependency order
under the same ranking if the new entries respect it at their actual
indices. This does not certify dependencies introduced by transforming
existing types. [The audit](../src/Agda/Core/Metatheory/RawSignatureExtensionAudit.agda)
composes two extensions, checks the resulting order and rules out a
replacement with the same name, type and quantity but a different body.

These results concern scoped names, raw declarations and acceptance by the
scope checker. Transport of typing trees, reductions and conversions across
different scoped signatures remains open.

[PublicValidityNonVacuity](../src/Agda/Core/Metatheory/PublicValidityNonVacuity.agda)
instantiates the open checker contract with an accepted closed signature
for polymorphic list length. It takes the witness at the sufficient fuel
of `pos57-PolyLength-verify`. For any accepted instance of that program,
it extends the empty context by a free level and a let alias of the level.
The exported witness supplies context validity, the exact successful public
check at fuel 24, and recursive certification of that result. The example
uses the signature for the environment. It does not claim recursive
certification of the list program's own function body.

[LevelDeclarationExtension](../src/Agda/Core/Metatheory/LevelDeclarationExtension.agda)
derives intrinsic typing of an embedded reference at Level under any target
context. It inverts the scope checker's actual definition table and uses
the preserved raw entry. Its inputs are the old raw scope proof, an
append-only prefix, scope proofs for new entries and the source declaration's
raw Level type. The extension audit instantiates this theorem after two
insertions. It concerns a declaration lookup, not the behavior of unfolding
the referenced definition.

[ScopedSignatureExtension](../src/Agda/Core/Metatheory/ScopedSignatureExtension.agda)
embeds scoped terms, types, sorts, branches, telescopes and contexts along
a definition prefix with unchanged data and record tables. The embedding
commutes with local weakening, including under branch scopes. The
`variable-type` and `let-value` laws preserve lookup results for arbitrary
local contexts. These syntax laws leave global unfolding and typing
transport as separate obligations.

[GlobalSubstitution](../src/Agda/Core/Metatheory/GlobalSubstitution.agda)
commutes the embedding with simultaneous substitution on every syntax
category above that admits substitution, including branches and motives.
It preserves substitution lookup, lifting, composition and renamings.
`top` and `top-ty` specialize the result to one binder for beta reduction
and dependent application. These are equalities of scoped syntax. They
require no typing derivations and do not establish typed substitution.

[GlobalMachine](../src/Agda/Core/Metatheory/GlobalMachine.agda) compares the
actual evaluator under two scoped signatures. Its `Bodies` premise requires
the old body of each embedded definition to translate to the new lookup,
including `Nothing` for opaque definitions. The state map transports the
environment, focus and pending frames. `advance` preserves the result of
one step, including a stuck state. `reduce-exact` compares the two runs at
the **same** fuel and preserves exhaustion as well as successful results.
`preserves` exports the implication for `ReducesTo`. These proofs concern
evaluation and require no claim that the input type checks.

[GlobalBodies](../src/Agda/Core/Metatheory/GlobalBodies.agda) derives
`Bodies` by inverting the two scope checks at the preserved raw entry.
The two-insertion audit reuses the original two-step fuel witness for
unfolding the old global to level zero.

[GlobalScopeTransport](../src/Agda/Core/Metatheory/GlobalScopeTransport.agda)
preserves successful scope checking for every raw term constructor.
[AllRawSyntax](../src/Agda/Core/Metatheory/AllRawSyntax.agda) constructs
the traversal witnesses `Simple`, `SimpleType`, `SimpleSort`, `SimpleArgs`
and `SimpleBranches` for arbitrary inputs. Even rejected inputs have
witnesses. The theorem needs success in the source because a previously
invalid reference can become valid after insertion.
`GlobalBodies.Grow.stable` derives body stability from the scoped
extension alone. The nested audit unfolds a let-bound global through an
identity application with eight units of fuel. [FullScopeAudit](../src/Agda/Core/Metatheory/FullScopeAudit.agda)
checks a case containing a record projection under a field binder, and
tests rejection of swapped constructors and an escaping variable.

[GlobalLevelConversion](../src/Agda/Core/Metatheory/GlobalLevelConversion.agda)
transports level inequalities and sort conversion, including reduction in
either endpoint and every finite and infinite sort family. The sole extra
restriction on the source derivation is at neutral comparisons, where the
two terms must coincide. These leaves then use level reflexivity in the
target. The nested audit transports the equality between Set (alias ⊔ 1)
and Set 1 using the original unfolding proof for alias. Distinct neutral
applications, projections and cases still need conversion transport.

The same module's `types` and `codes` transport type conversion through
dependent products, universe codes, primitive types and reductions. At
data, record and neutral comparisons the present proof requires identical
endpoints. Product comparison allows different binder names because
`rename-codomain` commutes the embedding with the checker's renaming.
The audit compares the families (i : Level) → Set i and (j : Level) → Set j.

`GlobalBodies.Grow.lookup-type` derives lookup equality for any old
declaration using the witness computed by `GlobalBodies.Grow.declared`.
It inverts both scope checks, then commutes the empty substitution with
the embedding to work in any local context. `reference` uses that equality
to derive the raw definition rule at the translated type. The audit
checks an opaque A : Set f after a new declaration is appended. This
result does not provide the recursive formation certificate for Set f.

For declarations at Set l, `GlobalBodies.Grow.Valid.universe-reference`
also produces the intrinsic certificate when l is a `LevelExpr`. Its
leaves are zero and references to raw Level declarations, and successor
and maximum may be nested. Inputs are the old lookup equation and source
syntax evidence. It derives formation in the target without requiring a
target typing proof. `UniverseReference.certified` tests this for A : Set f
in an arbitrary target context.

[GlobalStrengthening](../src/Agda/Core/Metatheory/GlobalStrengthening.agda)
commutes the embedding with local strengthening along any scope inclusion.
The equality is on the entire Maybe result, so both success and failure
are preserved and reflected. The mutually recursive proof includes
constructor arguments, case branches and motives. Consequently `pi-sort`
preserves both ordinary products and products whose codomain sort depends
on the binder. In the latter case it preserves the choice among Inf,
PropInf and SSetInf.

[GlobalTyping](../src/Agda/Core/Metatheory/GlobalTyping.agda) transports
a source `TyTerm` derivation given body stability and `Supported` evidence.
The latter requires type lookup stability at each definition reference
and the existing conversion restrictions at casts. Local variables,
products, lambdas, applications, lets, annotations, all six sorts, levels,
primitive types and literals need no further premises. The audit moves
a dependent product at Inf and a let whose value refers to an old global.

All 26 term constructors now have transport clauses. For data and records,
[GlobalDeclarations](../src/Agda/Core/Metatheory/GlobalDeclarations.agda)
requires agreement of the declaration fields used by each rule, before
instantiation. It derives agreement after parameter substitution and
constructor index computation. The proof of `move-spine` recursively
transports each argument and substitutes it into the remaining telescope.
Projection transports the generated sequence of projections, dependent
field lookup and the Prop permission.

[GlobalCases](../src/Agda/Core/Metatheory/GlobalCases.agda) transports
motive contexts, case results and the substitutions for ordinary and
reduction-selected branches. The typing proof also preserves exclusion
by reduction and the Prop elimination guard.

[GlobalUnification](../src/Agda/Core/Metatheory/GlobalUnification.agda)
maps the initial index equations and replays reductions on either side
or the equation type, plus deletion using supported term conversion.
[GlobalTermConversion](../src/Agda/Core/Metatheory/GlobalTermConversion.agda)
handles reductions inside conversion on either side, function and
record eta, proof irrelevance, constructor spines and level comparisons.
It requires agreement of the relevant field telescopes and record eta
permission. Neutral comparisons require syntactically equal endpoints.
`play` proves that replay computes the embedded source substitution.
This equality lets `move-arm` transport the substituted right-hand side
and its dependent result type. Constructor conflicts and both cycle
checks transport after any supported sequence. Swaps, variable solutions,
injectivity steps and deletion using unsupported conversions remain outside
the proof. Intrinsic formation certificates are a separate obligation.

[RawTypingExtension.reuse](../src/Agda/Core/Metatheory/RawTypingExtension.agda)
instantiates that theorem for a scoped raw prefix and scoped additions.
The `reuse-automatic` variant computes all body and lookup witnesses.
No target definition lookup or body equality is needed.

[AutomaticTypingExtension.reuse](../src/Agda/Core/Metatheory/AutomaticTypingExtension.agda)
also supplies the declaration fields for terms, spines and branches.
[GlobalEntryLookup](../src/Agda/Core/Metatheory/GlobalEntryLookup.agda)
inverts successful signature scoping at every datatype, constructor
and record slot. [GlobalRawTelescopes](../src/Agda/Core/Metatheory/GlobalRawTelescopes.agda)
transports each entry checker through the prefix, including the argument
telescopes and constructor indices. [CheckedTableAgreement](../src/Agda/Core/Metatheory/CheckedTableAgreement.agda)
combines those results for the two scoped signatures. Thus the caller
supplies source scoping, scoped additions, the original typing derivation
and the remaining conversion and unification conditions. In particular
the caller need not prove equality of field telescopes for projections.

The `AnnotationDependency` syntax regression in
[RawSignatureExtensionAudit](../src/Agda/Core/Metatheory/RawSignatureExtensionAudit.agda)
drops a local binder successfully from a bare global. An annotation
mentioning that binder makes the same operation fail both before and
after extension. This test makes no typing claim about the annotation.

[GlobalDeclarationsAudit](../src/Agda/Core/Metatheory/GlobalDeclarationsAudit.agda)
checks both raw signatures at fuel 20, adding a Level definition to the
second. It instantiates transport for an indexed family, an inhabited
record whose second field depends on its first, and a projection of that
field. Case expressions test ordinary branches, selection and exclusion
by reduction, and matching a constructor index by reduction and deletion.
A separate branch test derives a conflict between distinct indices.
The example discharges the declaration field equalities by computation.

### Appending a definition

[FreshDefinition](../src/Agda/Core/Metatheory/FreshDefinition.agda)
provides the executable `tryInstall`. It checks an entry in the source
scope and appends it at the old definition count. Freshness refers to
the numeric slot used by `RDef`. Display names may repeat. The result
stores the output signature and erased proofs of its construction and
the entry's scope. `Success.output-scoped` derives scoping of the output
from source scoping. `Success.reuse` transports supported old typing
derivations to the canonical extension using the same body and lookup
conditions as `RawTypingExtension`. Dependency order additionally requires
the new body's references to respect the chosen order.

The raw extension audit adds a function referring to two old definitions,
reuses typing of a let that calls one of them, and checks rejection of
a reference to the fresh slot. The separate replacement regression
excludes an edit to a transparent body from the prefix relation. A
successful insertion alone does not certify typing of the new entry.


[InstalledDefinition.Function.certify](../src/Agda/Core/Metatheory/InstalledDefinition.agda)
derives `WfDef` for the fresh function. It uses successful source scope
checking of the type and body, the computed syntax witnesses for both, and
supported source derivations of type formation and body typing. It also
requires the existing body stability conditions on the source signature.
The proof identifies the actual final slot in the scoped table, transports
both derivations and removes the empty substitution in `getType`.
The raw extension audit certifies the new function computing the maximum
of two previously declared levels.

[CertifiedInstallation.Function.all-definitions](../src/Agda/Core/Metatheory/CertifiedInstallation.agda)
extends the result to every definition slot. For each old slot the caller
supplies a declaration traversal witness, source `WfDef` and support for its
typing derivations. [GlobalWellFormed](../src/Agda/Core/Metatheory/GlobalWellFormed.agda)
recovers the exact target definition from body stability for both
functions and axioms. [InstalledTable.cover](../src/Agda/Core/Metatheory/InstalledTable.agda)
shows that the embedded old slots and the fresh slot exhaust the target
table. No target `WfDef` is an input.

The public `certify-table` variant computes the traversal witnesses for
the entire source and the inserted function. It uses
`AutomaticTypingExtension` to discharge slot and declaration field
equations throughout the old and new proofs. The caller still supplies
source `WfDef` evidence, successful source scope checks for the new
function's type and body, their formation and typing derivations, and
any remaining conversion and unification conditions.

The [table audit](../src/Agda/Core/Metatheory/CertifiedInstallationAudit.agda)
installs a successor of a previously defined level and certifies every
entry through both interfaces. These certificates concern the definition table. The theorem
does not establish positivity, ranks or termination for the signature.
