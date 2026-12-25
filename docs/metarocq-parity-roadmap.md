# Agda Core to MetaRocq parity

**Research and implementation roadmap · 25 December 2026**

Baseline `proofs/termination-spines` at `bd5b3c48dbd8ae20ef7c1876db5c62a8c1a95b1e` · Includes C05–C11

> **First deliverable.** Derive recursive evidence from the exact successful checker run for the shared variable, definition and binder rules. Use the existing formation fold. Keep a test where an unused binder hides an invalid conversion. This exposes the main remaining proof obligations early, before another round of elaborator work.

**Planning baseline** — 76 of 100 weighted points, with 24 still to earn. [Jump to the per-milestone contributions](#10-weighted-progress-and-the-value-of-each-milestone) or [the release sequence](#104-a-route-from-76-to-100).

## How to read this plan

| If you are working on… | Start here |
|---|---|
| Scope, guarantees and assumptions | [1. Define parity](#1-define-parity) |
| The current state and order of work | [2. Baseline and dependencies](#2-baseline-and-dependencies) |
| The next sequence of pull requests | [3. First working sequence](#3-first-working-sequence) |
| Kernel proofs | [4. Foundations](#4-foundations) |
| Reduction, recursion and logical consequences | [5. Evaluation and recursion](#5-evaluation-and-recursion) |
| Checking, elaboration and programs | [6. From a derivation to an executable checker](#6-from-a-derivation-to-an-executable-checker) |
| Reflection, erasure and compilation | [7. Tools people can use](#7-tools-people-can-use) |
| Cross-system tests and performance | [8. Evidence for release](#8-evidence-for-release) |
| Scheduling and acceptance | [9. Implementation order and sign-off](#9-implementation-order-and-sign-off) |
| Progress, percentages and review ledger | [10. Weighted scorecard](#10-weighted-progress-and-the-value-of-each-milestone) |

Each numbered work package below names an observable result. A **gate** is the evidence required to mark it done. Names inside mathematical statements are specifications for future results unless explicitly identified as existing definitions. Milestones describe engineering dependencies, not calendar forecasts. Links to files are relative to this document so they also work in a checkout.

## 1. Define parity

For a researcher, parity means being able to import a substantial Agda development, inspect it, reason about its typing, transform it, check the result, erase it and run it using documented, composable guarantees. For a metatheorist it means proving those guarantees over a precisely defined calculus with explicit assumptions. We need both.

### 1.1 Reference and limits

Use [MetaRocq 1.5.1 for Rocq 9.2](https://github.com/MetaRocq/metarocq/releases) as the comparison snapshot. Record the exact upstream tag `v1.5.1-9.2` and resolved commit in the future comparison suite. The [project overview](https://metarocq.github.io/) describes Template-Rocq, PCUIC, Safe Checker, erasure and examples. The [JACM paper](https://www.repository.cam.ac.uk/items/b1b9918d-fd25-4637-b55d-ff29c4527e32) is a useful account of what is proved relative to the formal specification. It describes an earlier development. Check discrepancies against the pinned source.

* **Template-Rocq.** Match quotation of terms, declarations and environments, denotation, queries, safe installation, checker access and useful verified plugins. Include recursive quotation with dependencies and universe metadata.
* **PCUIC.** Match context and global weakening, substitution, confluence, context conversion, validity, preservation, principality, bidirectional correspondence, strengthening, elimination restrictions and canonical forms. State exactly which reductions are admitted. The [project overview](https://metarocq.github.io/#pcuic) flags a case/cofix exception. Read the [formal subject reduction theorem](https://metarocq.github.io/html/MetaRocq.PCUIC.PCUICSR.html) against its actual reduction relation.
* **Safe Checker.** Match a usable decision procedure for reduction where required, conversion and fully specified term and environment checking. Include fast retyping of already typed terms. [MetaRocq's checker](https://metarocq.github.io/#safe-checker) relies on strong normalization. Keep the corresponding hypothesis visible in any conditional Agda result.
* **Erasure.** Match verified removal of types and proofs, verified simplifications and a usable extraction entry point. Compare with [MetaRocq erasure](https://metarocq.github.io/#erasure). A full verified GHC backend is a separate ambition.

Compare analogous user tasks and theorem quantifiers. Rocq uses a cumulative, universe-polymorphic calculus. Agda Core has term-level levels, quantities, dependent case refinements and size-change checking. Do not copy a Rocq feature into the kernel just to match a name. For every difference give the Agda analogue, a formal argument that the feature is unnecessary, or a visible gap.

### 1.2 Three deliverables with separate claims

| Deliverable | Required for parity | Stronger independent research |
|---|---|---|
| Formal calculus | General theorems for the stated Agda Core language, including dependent elimination, valid environments and admitted recursion | Prove strong normalization internally for the entire calculus |
| Usable verified kernel | Verified checking and rejection for explicitly annotated inputs under disclosed assumptions, plus a dependable path from actual Agda declarations | Infer every possible missing annotation from arbitrary surface syntax |
| Verified tools | Reusable reflection, checked plugins and semantics-preserving erasure through a specified executable representation | Prove GHC and its runtime correct, or reproduce an entire external ecosystem |

The verified source elaborator strengthens the second deliverable. It should proceed in parallel. Do not block a verified kernel on solving arbitrary Agda surface elaboration. Conversely, success on a curated first-order fragment cannot be advertised as language-wide parity.

### 1.3 Define the claim before counting progress

For each theorem publish its source language, target language, judgment, quantifiers, global assumptions, local evidence, proof module, executable path, permitted failures and one independently constructed instance. Use these statuses.

| Status | Meaning |
|---|---|
| Witness | A concrete program or derivation passes |
| Fragment | A general theorem covers an independently specified subset |
| Conditional | A theorem requires named hypotheses beyond the input judgment |
| General | The theorem holds throughout the agreed calculus under its published environment invariants |
| Integrated | The public command or API runs the verified path, with correspondence and regression tests |
| Refuted | An audit rules out the stated implication. Keep it as a negative test |

These labels can coexist. An integrated fragment is still a fragment. A claim conditional on a global normalization principle has a different cost from one conditional on a certificate that the caller must construct for every branch. Report both. Keep the labels visible when reporting the weighted delivery score.

## 2. Baseline and dependencies

The [theorem inventory](metatheory-status.md) and [progress tracker](progress.md) predate parts of C05–C11. Read them alongside the newer reports. The seven merges after `ff965f5` added 29,731 Agda lines across 111 changed Agda files. That is a measure of change volume only.

| Area | Reusable evidence today | What would materially change the assessment |
|---|---|---|
| Syntax and reduction | [Algebra](../src/Agda/Core/Metatheory/CoreSyntaxAlgebra.agda), [confluence bridge](../src/Agda/Core/Metatheory/ConfluenceBridge.agda), closure replay | An end-to-end account of the reductions the checker and typing rules actually use |
| Validity | [Regularity](../src/Agda/Core/Metatheory/Regularity.agda) gives outer formation. [Recursive validity](../src/Agda/Core/Metatheory/RecursiveValidity.agda) describes every premise | Recover the exact recursive certificate on successful public runs |
| Substitution and conversion | [Uniform replay](../src/Agda/Core/Metatheory/UniformReplay.agda) and [checked images](../src/Agda/Core/Metatheory/ReplayImages.agda) support persistent casts | Derive the necessary image and branch evidence from the chosen judgments |
| Preservation and types | [Checked reduction](../src/Agda/Core/Metatheory/CheckedReduction.agda) validates closed entries. [Inference principality](../src/Agda/Core/Metatheory/InferencePrincipality.agda) gives a starting point | Open preservation from typing plus reduction, and principality for all synthesis-eligible terms |
| Checking | [C05](dependent-signature-completeness.md), [C06](indexed-unification-completeness.md), [C07](declarative-checker-completeness.md) cover substantial families | Close the gap from an independent specification to an executable decision |
| Elaboration | [C08](verified-elaboration.md), [C09](general-dependent-elaboration.md), [C10](certified-executable-elaboration.md), [C11](source-program-certification.md) | Generate planned-body evidence, preserve recursion information and handle mixed signatures |
| Termination | [Acceptance audits](termination-acceptance.md) and [milestones](termination-milestones.md) distinguish graph checks from evaluation | Connect admitted calls to runtime descent and give a precise rule for opaque heads |
| Compilation | [Conservative compiler](../src/Agda/Core/Metatheory/TotalCompiler.agda) preserves supplied observations for accepted signatures | Obtain production erasure evidence automatically and expose a verified public pipeline |
| Reflection | [Checked transformations](checked-reflection.md) and [pipeline laws](reflection-pipelines.md) | Establish round trips for supported declarations and cross-environment semantics |

### 2.1 Four results that constrain every subsequent step

1. [Raw validity fails](../src/Agda/Core/Metatheory/ConversionValidityAudit.agda). A valid outer result can hide an invalid intermediate cast. Never assume every raw derivation admits a recursive certificate.
2. [Raw conversion substitution fails](../src/Agda/Core/Metatheory/ObligationAudit.agda). Reusing an implication that demands the refuted global hypothesis would make downstream statements vacuous. Prove stability for a justified judgment.
3. [Checking unchanged source terms is incomplete](../src/Agda/Core/Metatheory/CheckerSpecificationBoundary.agda). The checker cannot synthesize a lambda in function position merely by increasing fuel. State kernel completeness on sufficiently annotated terms and a separate theorem about inserting annotations.
4. [Typed equality can differ from exact reconstruction](../src/Agda/Core/Metatheory/BranchAudit.agda). A proof about a unifier's equalities cannot silently justify literal equality of reconstructed substitutions.

### 2.2 Order of proof dependencies

```text
Scope and assumptions → context and signature invariants → local formation rules
                                   ↓                          ↓
                     typed substitution ↔ typed conversion → recursive validity
                                   ↓                          ↓
                    branch transport and injectivity → open preservation
                                   ↓                          ↓
                      principality and bidirectionality → checker decision
                                                               ↓
                source elaboration and recursion → whole-signature verification
                                                               ↓
                 reflection and erasure → checked tools → release evidence
```

The two-way arrow marks a proof design problem. Resolve it by mutual induction on derivation structure, an independently justified typed relation, or a well-founded measure. A cycle in which two top-level theorems assume one another fails review. Decide the measure on the smallest example involving a converted application before implementing all cases.

### 2.3 What each team can start and what it needs to finish

| Work | Can start from | Required before closing |
|---|---|---|
| F1–F2 | Existing signature and context judgments | A reviewed language profile, a nonempty model of the concrete premises and stable lookup |
| F3–F5 | Current cast replay, level and branch APIs | A joint induction for substitution and comparison. F5 may first expose a branch interface, then F3 must instantiate its substitution premise |
| F6 | PR 1–6, alongside foundational work | Hidden formation, typed substitution and all branch evidence from the existing checking traces |
| R1 | Head contraction and validated reduction examples | F2–F5 and the chosen valid typing judgment. F6 connects that theorem to public runs |
| R2 | C11 negative audits | Collector proof plus acceptance and rejection tests on the production graph |
| R3–R4 | The reduction relation and acceptance examples | R1, a precise normalization interface and the relevant signature assumptions. Revisit R3 when K2 identifies its recursive measures |
| K1–K3 | Existing direction, coverage and comparison lemmas | F1–F6 and R1. K2 and K3 also need the relevant R3 interface. R4 can finish in parallel |
| K4–K5 | C08–C11 and explicitly annotated examples | F3–F5, K1–K3 and R2. Define signature validity independently of the algorithm before using it as a checking premise |
| T1–T2 | Current quotation and installation tests | F2 for extension, K3 and K5 for public verification, then plugin-specific semantics |
| T3–T4 | Current compiler and erasure simulations | F6 and R1 for valid terms, K5 for entry coverage, R4 only for evaluation-existence claims |
| V1–V2 | Current CI and corpus results | Continuous registration of the preceding gates, then a clean rebuild and external review |

A proof about a well-formed environment can precede the algorithm that validates such an environment. Prove the local theorem parametrically first, then construct the environment invariant from signature validation. In particular, avoid making K5 depend on itself through F6.

## 3. First working sequence

These are the first six proposed changes. Each should be a separately reviewable pull request. Build them in order. If a necessary premise is false, save the counterexample and revise the statement before extending the proof.

### PR 1 — Write the public validity contract

1. Inventory the public inference, checking and signature entry points. Record the exact returned derivation and the worker calls leading to it. Inspect [CheckerValidityBridge](../src/Agda/Core/Metatheory/CheckerValidityBridge.agda) and [assumption classifications](checker-completeness-assumptions.md).
2. State separate goals for inference and checking in a valid context under a checked signature. Quantify over actual successful runs, including their fuel and environment.
3. Audit whether declaration well-formedness suffices for hidden premises. If the context requires certified signatures, specify how successful signature checking constructs them. Include variables, definitions, let-bound values and constructor parameter spines.
4. Add a positive example with a dependent let and the existing unused-binder counterexample. Verify that restricting the context does not smuggle the wanted conclusion into the premises.

**Gate.** A reviewer can identify which theorem applies to a concrete checker return value and list every assumption still provided by the caller.

### PR 2 — Make the remaining obligations explicit

1. Use [FormationObligations.choose](../src/Agda/Core/Metatheory/FormationObligations.agda) to enumerate all 26 term typing constructors. Include the separate field, branch, telescope and motive traversals. Fail the audit when a constructor is added without a classification.
2. For each rule mark the needed evidence as available from a premise, from a worker trace, from the context, from substitution or still unresolved. Split distinct subcases of casts and introductions.
3. Reuse `Rule.read`, `Rule.rebuild` and the existing fold. Preserve both directions between recursive certification and the reduced obligations. A search procedure returning `Nothing` does not prove impossibility.
4. Publish one checkable table or indexed family with named unresolved fields. Give each field a failing or minimal successful example.

**Gate.** No fallback is hidden behind a catch-all proof search. Count unresolved obligations by rule, independently of examples.

### PR 3 — Close lookup and primitive cases together

1. Derive a reusable context lookup theorem that handles extension, weakening and let equations. Derive the corresponding signature lookup theorem once for a validated global environment.
2. Recover variable and definition formation without rechecking each lookup. Reuse the same result in synthesis and checking.
3. Factor level zero, successor, maximum and literal formation through their declared result types. Keep sort annotations and kind formation separate.
4. Exercise shadowed names, an open level, a let alias and an opaque definition. Check the original derivation is preserved.

**Gate.** Lookup and primitive obligations follow from the public run plus the stated environment invariants. No independent depth budget is supplied for these rules.

### PR 4 — Recover binder and conversion evidence

1. Follow the checker path that exposes a product. Export evidence for its domain, codomain, binder quantity and product sort.
2. At a lambda, extend the context with the certified domain. Reconstruct the hidden domain field and recursively certify the body.
3. At a cast, obtain the target formation from the expected-type check or a proved formation transfer. Log which path is used. Keep the original comparison proof.
4. Test malformed annotations with the same reduct as a valid annotation, a changed universe and a valid nested cast.

**Gate.** The positive examples no longer use caller-supplied formation for a binder or cast. Both malformed cases are still excluded.

### PR 5 — Unify application and let substitution

1. Give the worker trace a common interface returning a formed result family, a typed argument image and the equations needed to instantiate the family.
2. Use [BodyFamilies](../src/Agda/Core/Metatheory/BodyFamilies.agda) and [ReplayDischarge](../src/Agda/Core/Metatheory/ReplayDischarge.agda) for supported cases. Carry neutral obligations forward explicitly until a later substitution resolves them.
3. Compare a dependent application and a let with the same semantic substitution. Explain any extra equation needed by the let. Add a test whose result type computes only after two substitutions.
4. If the theorem still needs a stable family as input, record its precise origin and send it to F3 below. Do not add a recognizer per surface expression.

**Gate.** One instantiation lemma serves both rules, and the remaining conditions are visible in its type.

### PR 6 — Close a vertical slice

1. Combine the preceding results on an independently defined fragment with binders, dependent application, let and conversion.
2. Prove that public success on that fragment returns a certified derivation without a second successful validation premise.
3. Instantiate the theorem under a nonempty context and use the certificate in a preservation or substitution proof. Show where recursion over the checker trace decreases.
4. Compare the remaining rule table with PR 2. Choose the next missing general lemma by the number of blocked rules it would unlock.

**Gate.** A downstream theorem consumes the exact certificate produced by this bridge. Publish the exact excluded forms. The next expansion must include a dependent case or projection.

## 4. Foundations

### F1 — Fix the trusted boundary and language profile

**Inputs.** [Typing rules](../src/Agda/Core/Rules/Typing.agda), [intrinsic rules](../src/Agda/Core/Rules/Intrinsic.agda), [well-formedness](../src/Agda/Core/Rules/WellFormed.agda), public checker interfaces.

1. Freeze a feature manifest for terms, universes, contexts, quantities, declarations, records, inductive and indexed families, elimination, recursion, primitives and opaque constants. Include unsupported host features and their error behavior. Map each item to its representation at quotation, raw scope checking, Core typing and erasure.
2. Distinguish the raw judgment, a recursively well-formed typing judgment and the algorithmic checker. Choose the recursively valid relation as the initial candidate for metatheory. Test whether it is closed under the intended operations before calling it the official specification.
3. Prove a forgetful map to raw typing and an introduction theorem for each intended language rule. Require adequate independent premises for the new conversion rule. A judgment defined as “accepted by this checker” cannot independently specify checker completeness.
4. Isolate assumptions by purpose. Record global validity, positivity, termination or guard invariants, the treatment of postulates, normalization, quotienting of names and any host runtime assumptions. Make the assumption list part of each public theorem.
5. Produce one closed signature with constructors and recursion and one genuinely open environment satisfying the concrete assumptions. For external mathematical assumptions list their exact quantification and where they enter.

**Gate.** The specification admits the positive corpus, excludes the known raw counterexamples for a demonstrated reason and has no path through a refuted premise. Review changes to the accepted language separately from proof automation.

### F2 — Complete structural and environment transport

1. Prove weakening, renaming, exchange where legal and strengthening for the chosen valid contexts. Track free occurrences in types, bodies, branches, motives and let equations. Test a strengthening attempt where only the type depends on the dropped binder.
2. Treat global signature extension as a relation preserving old declaration lookups, bodies eligible for unfolding and relevant universe constraints. Define the allowed renamings when declaration indices change.
3. Prove weakening of terms, types, conversion, reductions and branch judgments under that relation. Derive weakening for a batch of new declarations by composition.
4. Prove change of context along compatible declarations. Carry typed equality of domains through a telescope, then transport spines and branches. Explicitly handle local definitions whose equations matter.
5. Build identity, weakening, lifted and composed substitutions for the valid-context relation. Prove each image has the instantiated lookup type and that every let equation is respected.

**Gate.** A verified plugin can insert a fresh definition and reuse a prior theorem in the extended signature. An extension that silently changes a transparent old definition fails.

### F3 — Prove dependent substitution and conversion together

**Starting point.** [LocalSubstitution](../src/Agda/Core/Metatheory/LocalSubstitution.agda), [EquationConversion](../src/Agda/Core/Metatheory/EquationConversion.agda), [UniformReplay](../src/Agda/Core/Metatheory/UniformReplay.agda), [proof reuse notes](proof-reuse.md).

1. State substitution for contexts, terms, types, levels, spines, equality, telescopes and branch bodies. Specify which forms need typing of both endpoints. Separate literal equality of syntax from propositional transport and typed conversion.
2. Choose one invariant for compatible substitutions. Include identity and composition, extension under a binder, and conversion of corresponding images. Prove the fundamental case for a variable before recursing under binders.
3. Establish typed reflexivity, symmetry and transitivity for equality. If comparison includes cumulativity, separate its directed transitivity from symmetry of equality. Prove congruence for every constructor, including dependent result types.
4. Handle a neutral that starts computing after substitution by replaying the recorded reduction. Keep a pending `Under` proof when appropriate. For unconditional results, prove readiness, use a reduction relation that does not demand completed evaluation, or list the remaining normalization assumption.
5. Generalize the current supported cast path to an arbitrary typed path. Transfer target formation separately. Test nested annotations and a changed universe with identical erased heads.
6. Prove context conversion for dependent codomains and the substitution lemma for equal arguments. Use this to relate the types obtained by substituting an argument and its annotated form. For a let, prove lookup and unfolding compatibility for later references.
7. Instantiate the same theorem in application, let, projection, constructor and case rules. Feed the branch obligations into F5. Check every recursive dependency against the proposed induction measure.

**Gate.** Under the agreed signature and context assumptions, a valid substitution and a valid derivation alone yield the substituted valid derivation. No per-use search result, unresolved `Ready`, general `CoreMetaHyp` or caller-provided case square remains implicit.

### F4 — Finish universes and type-head reasoning

1. Specify the exact universe expressions and constraints of the agreed calculus. Separate finite and infinite sorts, sort formation, successor, products, equality and any directed subtyping. Identify the corresponding Agda rules for proof irrelevance and restricted elimination.
2. Connect [symbolic levels](../src/Agda/Core/Metatheory/SymbolicLevels.agda) and [open universes](../src/Agda/Core/Metatheory/OpenUniverses.agda) to every level produced by admissible typing. Give a treatment of neutral computations such as a function returning a level. Prove stability under valid substitution.
3. Prove soundness and completeness of the level decision procedure for the declared constraint theory. If some comparisons require an oracle or normalization, expose that in the statement. Derive a countermodel or justified rejection for an inconsistent constraint.
4. Derive injectivity or inversion up to the correct conversion relation for sorts, products, data and record heads. Check products whose codomain changes under transport, and constructor parameters that differ only by conversion.
5. Audit the rules governing elimination from proof sorts and erased arguments into computational data. Include a legal singleton-like case if permitted by Core and an illegal observation of erased data.

**Gate.** Type formation, conversion and elimination use the same universe interface. Include open maxima, successor offsets, an unfolded alias, an opaque level, an inconsistent comparison and a sort mismatch. Never substitute equality of annotations for equality of underlying syntax.

### F5 — Generalize indexed branches and unification

1. Start with the [C06 capability matrix](indexed-unification-completeness.md). Separate correctness of discovered traces, completeness of witness discovery and validation at a particular fuel budget.
2. Prove a general factorization result for sequences of context swaps by induction on the sequence. Replace the depth-six dispatch with a recursively computed target view and prove it agrees with the existing target. Exercise lengths 0, 1, 6, 7 and a generated family.
3. Lift variable swapping under extension and let bindings. A small named helper may be needed to expose the checker's case split. Prove agreement with the old result on successes and errors before relying on it.
4. For deletion, decomposition, reduction, elimination, permutation and conflict, specify the relation between old and new solution spaces. Require literal commutation only where proved. Transport typed solutions through conversion where literal reconstruction fails.
5. Prove branch substitution from this factorization. Carry motive typing, constructor fields, refined equations and branch result types in the same statement. Prove impossible branches remain impossible after valid substitution. Keep stuck problems distinct from conflicts.
6. Lift `vappend`, `vzip`, `update` and the indexed evaluator from concrete acceptance to independent structural certificates and eventual verification. Use `vlookup` and `vecCast` as regressions. Add a negative witness with a wrong refinement that would pass if a guard were dropped.

**Gate.** Case preservation uses general solution-space lemmas and needs no manually reconstructed branch square. Report which constraints remain undecided. Parity does not require a solver for arbitrary higher-order unification.

### F6 — Recover recursive validity for all successful checks

1. Complete PR 1–6, then extend the fold to hidden datatype and record parameters. Reuse typed telescope traversal for declaration arguments, fields and indices.
2. For a projection recover the record head, parameters, preceding fields and instantiated field type. For a case recover motive, allowed elimination, branch context and all refined body results via F5.
3. Connect each internal worker's successful result to its local evidence. Combine the worker lemmas by induction on the existing execution or fuel structure. Cover inserted conversions as well as conversions written by users.
4. Prove the public statements below, or produce a minimal counterexample if the current evidence format is too strong. If a valid alternative derivation exists, state the weaker existence theorem separately and audit downstream demands for exactness.

```text
Validated signature Σ and context Γ
check Σ Γ t A env = Right d      ⇒ Certified d
infer Σ Γ t env   = Right (A,d)  ⇒ Certified d
```

5. At signature level derive the declaration evidence used in these statements. Use a staged signature invariant for mutually dependent declarations. Prevent the proof of a body's validity from assuming that very body's validity.

**Gate.** Public clients can obtain recursive evidence directly from success on every agreed rule. No `Covered`, `Checks`, `Every Required` or second validation success is left for the client to supply.

## 5. Evaluation and recursion

### R1 — Prove general subject reduction

1. Write down all computation rules for the chosen reduction relation. Map evaluator steps, closure readback, annotations and case refinements to those rules. Mark any omitted machine transitions and explain their treatment.
2. Prove head preservation for beta and zeta using F3. Prove annotation elimination using typed target formation, then global unfolding using checked declaration bodies and F2.
3. Handle projection and case contraction using F4 inversion and F5 factorization. For indexed cases, derive the branch's result at the scrutinee by transport along the motive.
4. Prove congruence and preservation under each allowed evaluation frame. Include open contexts, neutral heads and reductions in binder annotations where the specified relation permits them.
5. Combine one-step preservation into multi-step preservation. Transfer it to completed evaluations using the machine bridge. Replay the existing five closed examples without supplying a typed final value.

```text
WF Σ  ×  Valid Γ  ×  Γ ⊢ t : A  ×  t → t′     ⇒   Γ ⊢ t′ : A
WF Σ  ×  ∅ ⊢ t : A  ×  EvalC t v              ⇒   ∅ ⊢ v : A
```

**Gate.** A user supplies typing and the reduction alone under the declared invariants. [CheckedReduction.validate](../src/Agda/Core/Metatheory/CheckedReduction.agda) remains a useful diagnostic. Its successful result cannot serve as the missing premise of general preservation.

### R2 — Make termination analysis robust under elaboration

1. Reproduce [the annotated call-head audit](../src/Agda/Core/Metatheory/AnnotatedCallExtractionAudit.agda) with a well-typed function annotation. Compare the collected argument spine, guard information and size matrix with the unannotated call.
2. Initially constrain plan inference to proved safe placements. If a required annotation falls outside the safe set, return an explicit unsupported placement or rerun the production analysis on the result.
3. Design a call view that can look through computationally transparent head annotations. Visit the annotation types separately so their genuine dependency edges are retained. Audit arity changes under lambdas, partial applications, nested lets and mutually recursive groups.
4. Prove the call-view correspondence, including argument positions, descent and guards. Establish exact equality where appropriate and a documented safe refinement when annotations add dependency edges.
5. Prove the revised collector adequate for the semantics before accepting newly classified programs. Compare the old and new checker on unchanged inputs. Require the exact cycle error on self-calls, mutual cycles and the non-decreasing vector tests.

**Gate.** Safe annotation insertion preserves the termination justification, or a fresh successful check justifies the new graph. The current loss of precision is not evidence that a diverging program has been accepted.

### R3 — Keep the normalization assumption precise

1. Separate termination of the host implementation on finite fuel, termination of the object's recursive definitions, weak-head normalization needed by comparison and strong normalization of the whole reduction relation.
2. Define an explicit parameter for the weakest normalization facts needed by the checker. State stability under extension, substitution and conversion wherever the proof consumes them. Audit every import of this parameter.
3. Derive well-founded recursion for machine steps and recursive comparison calls under that parameter. A normalizing head alone does not justify recursion on arbitrary new comparison problems. Specify the combined descent measure and prove each recursive call smaller.
4. In parallel connect the [size-change graph proof](../src/Agda/Core/Metatheory/GraphTermination.agda) to runtime calls. Cover mutual recursion, partial applications and dependent arguments. Use accessibility for unbounded finite branching. Derive result evidence outside the current constructor-tree language.
5. For coinductive observations either prove productivity of every finite observation under the selected guard condition or exclude it explicitly from the release profile. Record the remaining gap separately.

**Gate.** A conditional checker may claim the exact proved implication with the named parameter. An unconditional normalization claim requires constructing the parameter. Never add an untracked postulate to make the executable reduce.

### R4 — Canonicity, consistency and evaluation strategy

1. Prove a classification of closed weak-head results by inductive, record, product, universe, level and primitive type. Use F4 and R1 to exclude incompatible heads.
2. State separately what happens under transparent signatures and signatures with axioms. The [acceptance examples](termination-acceptance.md) include a stuck postulated application. Admit neutral results where appropriate.
3. Combine normalization, preservation and inversion to obtain canonicity for closed inductive inputs under the transparent assumptions. Instantiate it at an empty type for the conditional consistency corollary.
4. Connect definitional reduction to the evaluation strategy used by the compiler on first-order results. Show the strategy reaches the specified constructor observation under the relevant hypotheses. Separate evaluation existence from preservation of a supplied observation.

**Gate.** State the corollaries for a concrete class of signatures, with examples at natural numbers, indexed data, levels and the empty type. Include a test showing why the same statement cannot be applied to an arbitrary postulate.

## 6. From a derivation to an executable checker

### K1 — Principality and bidirectional equivalence

1. Read [PrincipalTypes](../src/Agda/Core/Metatheory/PrincipalTypes.agda), [StablePrincipality](../src/Agda/Core/Metatheory/StablePrincipality.agda) and the [C07 boundary](declarative-checker-completeness.md). List the precise forms that synthesize and those that only check.
2. Define what “principal” means in Core. With a directed type preorder, find a least admissible type. With equality alone, prove uniqueness up to typed conversion. Never require literal equality between arbitrary typings.
3. Prove generation and inversion modulo final conversions. Handle variables and definitions from the environment, then applications and projections by inversion of their heads. Treat indexed motives and instantiated fields with F3–F5.
4. For check-only lambdas and constructors, quantify over a fixed expected type or a fully annotated representation. A bare identity lambda need not determine a unique domain. Give a counterexample to any overly strong uniqueness statement.
5. Establish soundness of the independent bidirectional rules into valid typing and the reverse direction for the explicit kernel language. Prove strengthening with relevance and dependency side conditions.

**Gate.** An annotated kernel term has a principal synthesis result or an explicitly specified checking judgment. The comparison with every alternative valid typing follows from the rules, not from running the same deterministic program twice.

### K2 — Verified conversion and reduction decision

1. Define the independent conversion specification and prove that its equality agrees with the type theory of F3. Cover beta, zeta, annotations, transparent definitions, pattern reduction, projections, levels and the precise eta and irrelevance rules admitted by Core.
2. Define weak-head and neutral-spine invariants. Show soundness of reduction, syntax fast paths, head comparison and recursive argument comparison. Respect binder renaming and dependencies on earlier arguments.
3. Prove completeness by typed inversion, injectivity, confluence and the normalization interface. A difference of raw heads only certifies inequality once relevant reduction and eta behavior have been accounted for.
4. Replace remaining `Fragment` premises in [conversion consumers](checker-completeness-assumptions.md) by derived coverage or a complete fallback. Test a comparison that crosses several reductions and an equality whose common result remains neutral.
5. Prove that a negative decision excludes the specification. Keep fuel exhaustion, unsupported features and genuinely unequal terms distinct in the public API.

**Gate.** For well-formed inputs in the profile, return a proof of comparison or a justified negative answer under the named assumptions. Derive agreement with the bounded converter whenever it gives a conclusive answer. Include a symbolic-level comparison and a dependent spine with a converted first argument.

### K3 — Decide annotated Core and provide fast retyping

1. Compare [GeneralCheckingCompleteness](../src/Agda/Core/Metatheory/GeneralCheckingCompleteness.agda) and [GeneralInferenceCompleteness](../src/Agda/Core/Metatheory/GeneralInferenceCompleteness.agda) with K1's specification. List every conversion, reduction and branch premise missing from direction-only coverage.
2. Construct those premises with K2 and F5. Prove success at all sufficiently large budgets and soundness for every successful run. Carry the original proof tree through F6.
3. Prove rejection completeness or construct a decision by well-founded recursion. An existential bound for positive inputs does not establish termination on negative inputs. A loop doubling fuel needs a termination proof for both outcomes.
4. Supply a public command that needs no user-selected fuel under the stated assumptions. If the total procedure uses an erased accessibility proof, document execution after extraction and check that no computational oracle is silently required. Keep bounded mode for diagnostics.
5. Implement fast retyping on already typed input. Identify which checks it skips, prove agreement up to the principal relation and prevent untrusted input from entering this path without its evidence.
6. Cross-check the Agda procedures, the generated executable and the public CLI on identical serialized inputs. Include an intentionally ill-typed program and an insufficient-fuel run.

**Gate.** A user can submit fully annotated terms and obtain a conclusive check without supplying derivations or search bounds. The soundness, completeness and totality statements have separate, reviewable dependencies.

### K4 — Bridge practical elaboration to verified checking

1. Connect the [C08 derivation translation](verified-elaboration.md) with the [C10 executable hints](certified-executable-elaboration.md). For each source form specify required user information, inserted annotations, the correspondence relation and conditions under which inference is complete.
2. Replace the seven separately composed C08 rule families by recursive cases or prove a total decomposition lemma for each. Handle dependent codomains beyond the seven C09 structural families through F3. Include a let whose definition is unfolded by its body.
3. Turn a scoped candidate into a checked plan. Require evidence for each inserted type, agreement with scope changes under binders, erased annotation correspondence and a typed relation to the original. Use independent checking when inference is heuristic.
4. Connect executable plan generation to the raw plan representation and source scope proof. Prove the commuting diagram between applying a raw plan before scoping and applying a scoped plan afterwards.
5. Derive C11's `UFCheck` on planned bodies from independent source evidence where possible. If unfolding is required, prove a stronger signature simulation than equality of declaration types. Acknowledge incomplete inference and allow checked explicit annotations.
6. Preserve the [candidate rejection audit](../src/Agda/Core/Metatheory/SourceProgramCertificationBoundaryAudit.agda). A proposed keep-plan for `TLevel` at `levelType` is insufficient. Verify that a plan capable of changing call shape goes through R2.

**Gate.** Demonstrate the raw beta example through the actual public pipeline with no handwritten plan. Demonstrate a dependent application, a let and a nested case. An invalid candidate is rejected before installation. This gate concerns an explicit practical source subset, with a fully annotated escape route for the rest.

### K5 — Whole-signature certification including recursive programs

1. Read the actual [C11 statement](../src/Agda/Core/Metatheory/SourceProgramCertification.agda). Its input includes plans, source scope, order, acyclicity and a specification for every definition. The source body proof concerns the planned term. Keep these premises visible while removing them one at a time.
2. Compute ordering and scope evidence for the acyclic route. Test mutual references in annotation types, dangling names and cycles in declared types. Provide cause-specific errors.
3. Extend the signature invariant to mixed data, record and function tables. Establish positivity and universe constraints for parameter and field telescopes. Transport the checks through elaboration or rerun and verify them, including references introduced by annotations.
4. Process recursive components as groups. Validate declared interfaces first. Check each body under the group interfaces, analyze size-change and guards, then commit the group. Prove that rejected groups leave the previous environment usable.
5. Connect [structural signatures](structural-signature-completeness.md), [graph checks](graph-structural-completeness.md), [source recursion](source-recursion-completeness.md) and C05–C06. Show that valid explicit signatures derive the necessary evidence independently of the verifier's return value.
6. Prove success, justified failure and stability of accepted earlier declarations under extension. Export a checked signature that supplies the assumptions consumed by F6, R1, K3 and erasure. Derive an end-to-end theorem for the supported source path.

**Gate.** Run the same command on acyclic definitions, polymorphic lists, indexed vectors, a record projection, a structurally recursive function and a mutual block. Require precise rejection of a positivity violation, an illicit elimination and a non-decreasing cycle. No custom proof module should be needed to run each example.

## 7. Tools people can use

### T1 — Faithful quotation, denotation and environment editing

1. Record a correspondence table from host Agda reflection to raw syntax, scoped syntax and validated Core. Cover names, binder order, quantity, visibility, implicit parameters, universes, constructors, indices, record projections, pattern clauses, defined bodies and axioms.
2. Implement recursive quotation of a declaration with its dependency closure. Prove freshness, dependency order and lookup preservation. Preserve sharing and handle cycles explicitly.
3. Extend [dependent fidelity](reflection-dependent-fidelity.md), [universe integration](reflection-universe-integration.md) and [discovery soundness](reflection-discovery-soundness.md) to a whole declaration correspondence. Define round trips modulo renaming, normalized metadata and any equation proved acceptable. Keep unsupported strict sorts, overlapping clauses or recursive records visible until resolved.
4. Specify the host trust boundary. Prove what follows from the quoted input and validate denotation by rechecking with the host. Distinguish a host acceptance test from a proof that host and Core semantics coincide.
5. Give a stable environment API for lookup, type queries, reduction, equality checks, checking, fresh names and batch installation. Use F2 to transport existing declarations. Reject collisions and partial batches before committing effects.

**Gate.** Quote and reinstall a universe-polymorphic indexed family and a consumer in a fresh namespace. Show lookup correspondence, type preservation and behavior on a representative input. A corrupted universe, field order or hidden parameter triggers a named failure.

### T2 — A practical metaprogramming library

1. Document one supported path from [checked reflection](checked-reflection.md) to [batch transformation](reflection-pipelines.md). Expose reusable traversal, binder lifting, substitution, checking and error handling. Separate pure proof-producing transformations from host effects.
2. Build three reference plugins. Start with a declaration inspector that prints dependencies and universes. Add a checked rewrite removing supported annotations or identities. Add a small verified decision tactic or derivation generator for an indexed family.
3. Prove each plugin's promised property. Rechecking proves well-typedness. A rewrite also needs an equality or observation theorem. A decision tactic needs a soundness theorem for the produced witness.
4. Test composition, fresh-name stability and repeated invocation. Include cross-signature equivalence when a rewrite changes a definition referenced by later declarations. Ensure failed installation has a documented recovery behavior.
5. Publish a clean-install tutorial, API reference, compatibility policy and one example maintained outside the implementation directories.

**Gate.** A second developer can create, install and use a plugin using only public interfaces. The tutorial is executable in CI. A declaration-level change cannot silently invalidate an earlier proof.

### T3 — Verified production erasure

1. Inventory source observations, erased observations and the relation between them. Cover proof sorts, level arguments, type arguments, zero quantities, irrelevant fields, primitives and definitions that become unreachable.
2. Read [ErasureCertificate](../src/Agda/Core/Metatheory/ErasureCertificate.agda) and [ProductionCorrectness](../src/Agda/Core/Metatheory/ProductionCorrectness.agda). For every extra premise, record who produces it. Include table evidence, entry relevance and specialization masks.
3. Derive erasure information from the validated typing and signature tree. Where derivations can disagree, prove coherence or specify a deterministic canonical choice with a preservation theorem. Audit erased dependence and informative elimination together.
4. Prove erasure simulation for closures, constructor fields, projections, dependent cases and recursion. Connect proof irrelevance to the operational semantics. Require evaluation existence separately when claiming total execution.
5. Compose the proved optimizer stages into a public production theorem. Generalize entry masks or generate a checked wrapper whose semantics is proved. Compare optimized output with the conservative route on the same observables.
6. Add a public erasure command that exposes erased code and records whether the verified optimizing route or a conservative fallback was used.

**Gate.** For every eligible accepted signature and entry, clients receive erasure evidence automatically. Demonstrate real removal of unused arguments and proofs. A theorem that preserves everything by retaining every field remains the conservative baseline.

### T4 — End-to-end extraction and execution

1. Reuse [TotalCompiler.compileFull-correct](../src/Agda/Core/Metatheory/TotalCompiler.agda). It gives a target for checked signatures and transports existing observations. Keep both clauses in the public API.
2. Compose K5, T3 and lowering to Core-Haskell. State precisely which entry-point wrappers, runtime primitives, calling convention and observation relation are covered.
3. Test the runtime IR, Core-Haskell and emitted Haskell on the same closed terms. Include partial application, higher-order returns observed by application, projected records and nested data. Use a typed observation harness instead of comparing printed closures.
4. Audit the trusted emitter, extraction process and host compiler. Add a translation validator if feasible. Publish the exact last proved intermediate language. Keep downstream execution tests separate from the formal theorem.
5. Exercise the checker or eraser on a supported part of its own implementation, then increase that subset. Report unsupported dependencies rather than silently replacing them.

**Gate.** One documented command verifies a program, produces the certified intermediate output and runs a differential check on the emitted artifact. The evidence identifies the boundary between the proved pipeline and empirical execution.

## 8. Evidence for release

### V1 — Maintain a common test and theorem matrix

1. Give each test an immutable identifier, feature list, expected result and reason. Track evidence levels separately for a concrete run, a theorem across all sufficient budgets, an independently derived certificate and a public executable end-to-end run.
2. Maintain paired examples in Agda Core and MetaRocq where the feature makes sense in both languages. Compare the property each system establishes. Syntax differences and compilation times across unrelated runtimes are poor proxies for proof strength.
3. For each changed theorem inspect its transitive assumptions. Check for holes, postulates, unsafe pragmas, ignored termination checks, contradictory premises and evidence that encodes the desired answer. Include a positive instance and an independent negative control for every generalization.
4. Pin the toolchain and corpus revisions. Start from the [compatibility matrix](compatibility-matrix.md). Separate scope failures, unsupported syntax, positivity, termination, conversion, resource exhaustion and backend errors. Run every previously passing case.
5. For performance run a cold build, a warm rebuild and a repeated command benchmark. Record median, slowest case, peak RSS and timeouts on the same host. Investigate a proposed threshold of a 20% repeated median regression or loss of a previous pass. Rebaseline only with an explanation.

#### Mandatory comparison cases

| ID | Positive example | Negative control | Required evidence |
|---|---|---|---|
| A01 | Open context and shadowed let | Wrong let image of the right type | Image equation and persistent substitution |
| A02 | Nested converted application | Hidden malformed cast | Exact successful derivation certified |
| A03 | Open level maximum under substitution | Same head with wrong universe | Level decision and target formation |
| A04 | Three casts with a changing intermediate head | Neutral head treated as permanently stable | One obligation survives specialization |
| A05 | Annotated beta redex | Unannotated redex rejected at every fuel | Keep the distinction between source and kernel |
| A06 | Dependent let whose body unfolds a variable | Changed definition under the same name | Conversion under lets |
| A07 | Vector lookup and impossible cases | Contradictory guard used as reachable | Branch transport and public verification |
| A08 | More than six context swaps | Reversed dependency order | General discovery theorem |
| A09 | Strictly decreasing recursive call | Non-decreasing self or mutual cycle | Reason-specific termination outcome |
| A10 | Annotated recursive head with a real decrease | Extra dependency in annotation type | Collector correspondence |
| A11 | Indexed record projection | Malformed field telescope | Inversion and preservation |
| A12 | Transparent closed inductive value | Stuck application of an axiom | Correct canonicity assumptions |
| A13 | Erasure of unused proofs and fields | Computational dependency on erased data | Erasure simulation and exclusion |
| A14 | Quoted polymorphic family installed twice | Name collision or failed second declaration | Freshness and failure behavior |
| A15 | Verified transformation followed by compilation | Well-typed rewrite changing behavior | Independent semantic preservation check |
| A16 | Existing stdlib, PLFA and TypeTopology cases | Known unsupported feature | Reproducible corpus report with denominators |

**Gate.** Every public claim links to source, an assumption entry and an executable or mechanized test. A concrete successful `verify` run alone cannot close a general completeness task.

### V2 — Package, reproduce and audit the release

1. Provide one supported installation path, one checker tutorial, one reflection tutorial and one extraction tutorial. Pin dependencies and record the versions actually used in CI.
2. Rebuild proof modules from a clean checkout. Ensure new umbrella modules and all negative audits occur in the CI import closure. Make a separate bounded job for expensive corpus checks.
3. Rebuild generated Haskell and test the public binary. Compare representative success and failure results with the formal entry points. Confirm the executable contains the intended checker and optimization path.
4. Ask a reviewer to select an unfamiliar dependent program, follow its public execution and trace the result back to the theorem. Save uncovered assumptions and missing API steps as release blockers.
5. Publish the release manifest, tested feature matrix, trust boundary, reproducible benchmark data, remaining exceptions and scorecard with evidence links.

**Gate.** A clean environment reproduces the advertised path. Each major feature is reachable through a maintained public interface. Installation and smoke tests are part of the release, independent of the development machine.

#### Existing verification entry points

Run in the configured project environment from the repository root. Start with the narrowest changed module. These are existing commands to reuse, not a claim that the full suite ran during roadmap preparation.

```sh
scripts/agda-limited -i src src/Agda/Core/Metatheory/FormationObligationsAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/RecursiveValidityAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/ReplayDischargeAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/CheckerSpecificationBoundary.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/SourceProgramCertificationAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/SourceProgramCertificationBoundaryAudit.agda
scripts/agda-limited -i src src/Agda/Core/Metatheory/AnnotatedCallExtractionAudit.agda
scripts/agda-limited -i src src/Agda/Core/Reflection/CheckedAudit.agda
git diff --check
```

The [Linux wrapper](../scripts/agda-limited) serializes Agda checks and selects a 5 or 8 GiB heap based on available memory. Avoid concurrent memory-heavy builds on one machine. For release checks follow the [CI workflow](../.github/workflows/ci.yml), including `make lib`, Cabal builds and tests, Haskell emission and the explicit termination rejection. Keep the metatheory job and the executable job distinct.

## 9. Implementation order and sign-off

### 9.1 Suggested parallel ownership

| Owner | Initial allocation | Owns | Handoff |
|---|---:|---|---|
| Foundations | 45% | PR 1–6, F1–F6, R1 | Validated contexts, substitution, preservation |
| Checker and recursion | 25% | R2–R4, K1–K3 | Explicit checking decisions and recursion assumptions |
| Elaboration and signatures | 15% | K4–K5 | Checked source-to-signature path |
| Tools and release | 15% | T1–T4, V1–V2 | Public API, erasure, corpus and release |

Allocation concerns effort. The scorecard below concerns delivered capability. A high-risk proof can consume months for one point. One owner should integrate shared typing rules and the main CI list. Other contributors should first add separate modules and focused import tests. Prefer working against a reviewed record interface with a concrete instance. A record containing an unproved theorem is a dependency, never evidence of completion.

### 9.2 Work that can start immediately

* **Foundations.** Take PR 1 and PR 2 together as the first review. Begin the lookup and binder slice. Use the actual worker paths to challenge the public contract.
* **Independent proof work.** Generalize C06 swap planning to arbitrary sequences and produce length-seven and length-twelve audits. Preserve exact and conversion-based goals separately.
* **Elaboration.** Audit annotation placement in call heads and definition types. Implement a conservative placement filter first. Keep any change that accepts new recursive programs in a separately reviewed change.
* **Tooling.** Build the A01–A16 manifest and register the existing proofs. Mark missing tests as missing. Add no new foundational assumptions. The [delegation queue](delegable-tasks.md) has smaller bounded tasks.

### 9.3 Stop conditions and recovery

| Finding | Required response |
|---|---|
| A proposed foundation admits the malformed cast or derives every proposition | Stop dependent work, minimize the example, trace the first invalid rule and revise the specification |
| A needed global premise is refuted or only follows from the target theorem | Mark the implication unusable and replace it before building clients |
| A new elaboration changes termination acceptance | Preserve old behavior by default, classify lost precision versus possible unsoundness, prove the intended change separately |
| Search fails on a valid input | Save the trace, determine whether the cause is missing information, insufficient fuel or missing mathematics, and retain the independent specification |
| A proof needs a new soundness assumption or broad kernel refactor | Document affected statements, alternatives, migration cost and counterexamples before changing the trusted boundary |
| A general theorem closes but the executable uses another path | Keep the integration gate open and prove correspondence or route the public API through the verified path |

### 9.4 Release sign-off

- [ ] The feature manifest lists every supported and excluded language construct, including opacity, coinduction and primitive semantics.
- [ ] All agreed general judgments have public theorem statements and independently checked examples. No refuted premise is reachable.
- [ ] Successful public checking yields valid evidence. Rejection, unsupported input and timeout are distinct outcomes.
- [ ] The annotated kernel is decidable under exactly the published assumptions. The source elaborator states its own completeness domain.
- [ ] Reflection, plugin installation and optimized erasure work from a clean installation and are tied to the proved semantics.
- [ ] The paired corpus, external library runs, resource report and negative controls are reproducible.
- [ ] An independent review has reconciled every remaining assumption with the pinned MetaRocq comparison.

A high weighted score cannot override an unchecked item. If the agreed profile excludes a material analogue of an upstream capability, publish a narrower claim such as “parity for the inductive fragment” and keep the full gate open.

## 10. Weighted progress and the value of each milestone

**Proposed starting score of 76 / 100 with 24 percentage points remaining.** The previous qualitative estimate was 75–82%. This ledger fixes a single planning baseline inside that range. It is not a measured percentage of MetaRocq's code, a forecast of hours remaining or an official MetaRocq metric. A quarter point is a bookkeeping unit. The underlying estimates are much less precise.

### 10.1 Weighting and arithmetic

Foundations receive the most weight because they support several clients. Evaluation and recursion have their own budget so general preservation cannot be hidden inside a checker score. Kernel checking and program verification receive the next largest share. Tools and release evidence reserve credit for usability. Existing credit reflects reusable proofs and working examples from the baseline. The largest deductions are for a missing general theorem, a certificate supplied per program or an absent public route.

| Area | Weight out of 100 | Already credited | Area now | Area gain to 100% | Overall gain |
|---|---:|---:|---:|---:|---:|
| Foundations | 32 | 26.50 | 82.8% | +17.2 pp | +5.50 pp |
| Evaluation and recursion | 17 | 10.50 | 61.8% | +38.2 pp | +6.50 pp |
| Checking and programs | 26 | 20.00 | 76.9% | +23.1 pp | +6.00 pp |
| Tools | 20 | 15.50 | 77.5% | +22.5 pp | +4.50 pp |
| Release evidence | 5 | 3.50 | 70% | +30 pp | +1.50 pp |
| **All areas** | **100** | **76.00** | **76%** | **+24 pp** | **+24.00 pp** |

Here pp means percentage points. The weight of an area equals the sum of its package ceilings. Within an area, divide the new overall points by that area's weight and multiply by 100. For instance, R1 earns 3 overall points and lifts evaluation and recursion by 3 / 17 × 100 ≈ 17.6 points. The other categories keep their scores until their own gates pass.

### 10.2 Contribution of every work package

The ceiling is the package's full share of the 100-point target. The two gain columns show exactly what completing its remaining work buys. Area gains are rounded. Sum the overall column for exact planning arithmetic.

| ID | Deliverable | Ceiling | Earned at baseline | Gain in its area | Gain overall |
|---|---|---:|---:|---:|---:|
| F1 | Trusted language and non-vacuity | 3 | 2.50 | +1.6 pp | +0.50 pp |
| F2 | Structural and global transport | 5 | 4.50 | +1.6 pp | +0.50 pp |
| F3 | Typed substitution and conversion | 8 | 6.50 | +4.7 pp | +1.50 pp |
| F4 | Universes and inversion | 5 | 4.50 | +1.6 pp | +0.50 pp |
| F5 | Indexed branches and unification | 5 | 4.25 | +2.3 pp | +0.75 pp |
| F6 | Recursive public validity | 6 | 4.25 | +5.5 pp | +1.75 pp |
| R1 | General preservation | 7 | 4.00 | +17.6 pp | +3.00 pp |
| R2 | Termination under annotations | 3 | 2.50 | +2.9 pp | +0.50 pp |
| R3 | Normalization interface and descent | 4 | 3.00 | +5.9 pp | +1.00 pp |
| R4 | Canonicity and consistency | 3 | 1.00 | +11.8 pp | +2.00 pp |
| K1 | Principality and bidirectionality | 5 | 3.00 | +7.7 pp | +2.00 pp |
| K2 | Conversion decision | 6 | 4.75 | +4.8 pp | +1.25 pp |
| K3 | Kernel checker and retyping | 6 | 5.00 | +3.8 pp | +1.00 pp |
| K4 | Practical elaboration | 4 | 3.00 | +3.8 pp | +1.00 pp |
| K5 | Whole signatures | 5 | 4.25 | +2.9 pp | +0.75 pp |
| T1 | Quotation and environments | 6 | 4.50 | +7.5 pp | +1.50 pp |
| T2 | Plugin library and examples | 4 | 3.00 | +5 pp | +1.00 pp |
| T3 | Verified production erasure | 6 | 4.50 | +7.5 pp | +1.50 pp |
| T4 | Extraction and execution | 4 | 3.50 | +2.5 pp | +0.50 pp |
| V1 | Comparison and regression matrix | 3 | 2.25 | +15 pp | +0.75 pp |
| V2 | Reproducible release and audit | 2 | 1.25 | +15 pp | +0.75 pp |
| **Total** | **21 packages** | **100** | **76.00** | — | **+24.00 pp** |

Largest individual gains are **R1 (+3.00)**, **R4 and K1 (+2.00 each)**, **F6 (+1.75)** and **F3, T1 and T3 (+1.50 each)**. These are the remaining benefits, not the order of implementation. R1 depends on several smaller steps.

### 10.3 The first six changes, without double counting

This finer allocation comes out of the parent packages. Each row is earned once on review of the stated evidence. A proposed theorem alone earns no credit.

| PR | Reviewed output | Parent | Overall gain | Cumulative if done first |
|---|---|---|---:|---:|
| 1 | Tested contracts and non-vacuity examples | F1 | +0.25 | 76.25% |
| 2 | Exhaustive checked obligation classification and fold | F6 | +0.25 | 76.50% |
| 3 | Lookup and primitive obligations derived | F6 | +0.25 | 76.75% |
| 4 | Hidden binder and cast evidence reconstructed | F6 | +0.25 | 77.00% |
| 5 | Shared substitution lemma used by both application and let | F3 | +0.25 | 77.25% |
| 6 | Public theorem for the vertical slice consumed downstream | F6 | +0.25 | 77.50% |

After these changes F1 has 0.25 points remaining, F3 has 1.25 and F6 has 0.75. The other packages are unchanged. If a PR is only a design note, keep its points pending. The individual numbered tasks within each package are joint prerequisites for the package gate. Splitting a theorem into more tasks does not earn more credit.

### 10.4 A route from 76 to 100

This is one possible order for closing gates. Work may start earlier on any independent step. Where gates interact, develop the proofs together and sign off only when their prerequisites are available.

| Review | Gates closed at this review | New points | Running total |
|---|---|---:|---:|
| Baseline | C05–C11 and preceding proof work | — | 76.00% |
| 1 | PR 1–6 partial credits | +1.50 | 77.50% |
| 2 | Rest of F1 plus F2, F4, F5 (develop substitution alongside) | +2.00 | 79.50% |
| 3 | Remainders of F3 and F6 | +2.00 | 81.50% |
| 4 | R1, R2 | +3.50 | 85.00% |
| 5 | R3, R4, K1 | +5.00 | 90.00% |
| 6 | K2, K3 | +2.25 | 92.25% |
| 7 | K4, K5 | +1.75 | 94.00% |
| 8 | T1, T2 | +2.50 | 96.50% |
| 9 | T3, T4 | +2.00 | 98.50% |
| 10 | V1, V2 and independent sign-off | +1.50 | 100.00% |

### 10.5 Update rule for future batches

1. Record the baseline commit, changed theorem and old and new premises. Identify one parent package for each distinct result.
2. Enter credit only for a closed gate or an agreed partial milestone with its own acceptance test. For a new subdivision, allocate within the remaining parent budget before work starts. A helper with no new guarantee can legitimately earn zero.
3. Recompute overall score as 76 plus accepted gains minus reopened credit. Recompute area scores from unrounded point totals. Never add the area gain to the overall gain.
4. If a counterexample invalidates previously credited work, reopen affected gates and explicitly debit the lost credit, even below the baseline if needed. If upstream changes the target, version the scorecard and preserve the historical one.
5. Present the score next to evidence, outstanding assumptions and any failed sign-off item. A score of 100 denotes closure of this pinned comparison profile. It does not imply equivalence of Agda and Rocq or an unconditional proof of consistency.

Suggested entry for each subsequent review:

| Date and commit | Gate | New general guarantee | Evidence and negative control | Remaining assumptions | Area delta | Overall delta | Total |
|---|---|---|---|---|---:|---:|---:|
| 2026-12-25 · `bd5b3c4` | Baseline | C05–C11 included | Sections 2 and 8 | See package gates | — | 0.00 | 76.00% |
