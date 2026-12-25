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

## Recursive rule inventory

[ClassifiedValidity](../src/Agda/Core/Metatheory/ClassifiedValidity.agda) classifies all 26 term constructors without a wildcard. A closed branch must supply a function from the immediate certified premises to the local result. A pending branch records the following gap and a two-way rule. The count is by rule, independent of how often search succeeds on the examples.

| Rules | Count | Local evidence |
| --- | ---: | --- |
| TyInf, TyPropInf, TySSetInf, TyLevel, TyPrimTy, TyLZero, TyLSuc, TyLMax, TyLit | 9 | Fixed result. Successor and maximum still traverse their operands |
| TyType, TyProp, TySSet, TyAnn | 4 | Premise, including the actual annotation formation |
| TyTVar, TyDef | 2 | Local and global declaration formation after weakening |
| TyLam | 1 | Hidden domain and product kind |
| TyPi, TyData, TyRec | 3 | Kind of the resulting sort |
| TyDataCon, TyRecCon | 2 | Hidden parameter spine, plus result formation where needed |
| TyCase, TyProj | 2 | Instantiated motive or field type |
| TyApp, TyLet | 2 | Shared substitution solver, otherwise formation of the image |
| TyConv | 1 | Reflexivity, structural reflexivity or certified transfer, otherwise target formation |

This gives 13 closed rules, 10 with explicit obligations, and 3 with both paths. A failed transfer or substitution search leaves a positive formation goal. It proves no negative judgment. The classification deliberately keeps even simple lookup results visible.

The inherited `Using.reduce` reads each obligation from the original certificate. `Using.certify` reconstructs it for that same proof. The fold visits both fields of each telescope cons, the level and type premises of a product, the motive, scrutinee and branch list of a case, and each plain, unified or reduced branch body. Both absurd forms have no body. A telescope here is the index of the argument-spine judgment. Independent signature telescope well-formedness is outside this fold.

## Lookup and primitive fragment

[LookupRunValidity](../src/Agda/Core/Metatheory/LookupRunValidity.agda) requires one stable type per closed global declaration and one per local declaration. Stability means formation under every context weakening. Each let additionally carries an intrinsically typed value. `valid` forgets stability to recover the contract's `Valid`. The reverse implication remains open. Global lookup recursively transports from the empty context along both extension forms by `weaken-getType`. Local entries use the existing mobile context lookup equations.

`With.inferred` needs the environment, syntax membership and the actual inference equation. `With.checked` adds `TypeCovered` for the expected type, which recovers its formation from the public formation worker. At Level this is discharged by `C.level-domain`. Both preserve the original proof and require no search depth. The syntax includes local and global references, Level, zero, successor, maximum, primitive types and literals. [The audit](../src/Agda/Core/Metatheory/LookupRunValidityAudit.agda) checks both exits on an open maximum with two identically named entries, a let alias and an opaque global.

## Product inversion and checking

[ProductRunValidity](../src/Agda/Core/Metatheory/ProductRunValidity.agda) recovers both annotation-level derivations and the kind of the actual product sort from a recursively formed Pi. Inversion strips arbitrary outer casts and reads the TyPi children. The displayed sort need not equal the original product sort. The quantity is fixed by the Pi index.

`public-lambda` uses the actual public formation run to get this product evidence. Its code handlers certify the domain and codomain checks at their recovered universes. Its body handler receives the formed codomain, and the introduction lemma preserves the original conversion. The theorem requires a syntactic Pi with the same binder name, support for checking the expected type, and smaller code and body handlers. It does not derive product exposure for arbitrary aliases or unrestricted conversion.

[The audit](../src/Agda/Core/Metatheory/ProductRunValidityAudit.agda) instantiates the theorem on a dependent universe family and on nested lambdas using an outer variable. Neither calls a second validator. The malformed annotation and universe regressions remain in ConversionValidityAudit and SortValidityAudit.

## PR 5. Application and let images

`SubstitutionRunValidity.Frame` retains the exact argument derivation, the
site and a possible family recovered by `BodyFamilies.codomain` from the
function or `BodyFamilies.body` from the let body. Both classifier branches
use `now`. This tries direct result formation before asking for a family.
If it fails the classifier still reports the corresponding image obligation.

`resume` takes the same frame and a later `Mapping`. It runs
`ReplayDischarge.after` on the argument and uses `IntrinsicApplication.instantiate`
at each future image. The let site additionally requires the newest lookup
to agree with the substituted definition. The existing `enter` proof builds
that equation by extending with the very same value. Ordinary application
only requires typing. A neutral pivot, insufficient fuel or missing family
can still yield Nothing. F3 needs a general family theorem for derivations
outside BodyFamilies and transport of conversions beyond replayable heads.

The audit checks both sites with the open argument i and family Set (suc j).
The first image leaves Set (suc i) open. Substituting zero for i then gives
formation of Set (suc zero) through the replay path at both sites.

## PR 6. A recursive fragment

`RecursiveRunValidity.certify` takes a level family, source membership,
and the exact public run. Its conclusion certifies the returned derivation.
The mutually inductive source predicates contain neither checker equations
nor typing derivations. The recursive calls descend through their immediate
children. The worker inversion lemmas pass the smaller fuel used by the
actual child calls. Reduction determinism identifies the exposed product
and preserves the checker's inserted cast. Family substitution uses the
level expression grammar, so the resulting universe can depend on the
argument even underneath further products.

The fragment admits level expressions over known level slots, Set,
annotations, Level lambdas, applications of annotated Level functions to
level expressions, and checked lets. Results are Set families under zero
or more Level products. A general let body must belong uniformly at every
inferred binding type. An annotated Level binding can be used directly
via fixed-let. Conversion is the worker's comparison against the expected
family. No requirement of successful conversion occurs in membership.

The audit checks an open term in i : Level. It binds j to annotated i,
applies an annotated lambda returning Set k to j, and checks at Set (suc i).
It uses the exact certificate as the argument of intrinsic beta substitution.
The general substitute-run theorem also handles let sites with a stable
consumer family and a valid context.

General domains, unannotated application heads, arbitrary argument terms,
global calls, datatype and record constructs, case, projection, Prop and
strict universes are outside this grammar. PR 2's global table still applies.
General typed substitution would help application, let, motive and projection
images. The next expansion targets projection, where preceding fields can
occur in the projected type.

## Dependent projection expansion

`ProjectionRunValidity.Fields.From.certify` takes the certified receiver,
the projection permission, and a finite description of the instantiated
field type. Level indices can contain ambient level expressions, prior
level projections, successor and maximum. Types can be Level, universes
at those indices or elements of projected universes. Each referenced
field must have the indicated telescope lookup and its own projection
permission. The proof constructs its typing recursively from the same
receiver. It does not assume formation of the requested projection.
The audit checks the exact public inference result for p.x when p has
fields i : Level, A : Set i and x : A. Arbitrary telescope families and
automatic discovery of this description remain open.

[ClassifiedValidityAudit](../src/Agda/Core/Metatheory/ClassifiedValidityAudit.agda)
checks the exact gap labels for all thirteen pending paths. Its two failed
image searches use an unchecked cast with an ill-typed discarded let
value. Classification keeps the obligation visible. Failure of search
alone does not refute formation on any other input.

[ProductRunValidityBoundaryAudit](../src/Agda/Core/Metatheory/ProductRunValidityBoundaryAudit.agda)
reuses the impossible cast target and malformed level index. It also checks
that raising the displayed universe of Level without changing the code
fails in both public modes at fuel 24. The correctly annotated control
succeeds at that budget. The positive lambda audit retains nested casts.
