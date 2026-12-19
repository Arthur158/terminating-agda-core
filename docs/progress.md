# Agda Core progress tracker

Baseline on 2026-12-19 at `73511b7` on `proofs/termination-spines`. The [theorem inventory](metatheory-status.md) records exact assumptions and counterexamples. These percentages estimate how much of each stated goal is covered. They are judgments with substantial uncertainty, especially for open research problems. They do not measure hours spent, remaining effort or parity with another system.

## Current estimates

| Area | Estimate | Evidence and remaining scope |
|---|---:|---|
| Syntax, weakening and substitution algebra | 95% | General structural laws are established. Keep coverage aligned with the full language. |
| Reduction and confluence | 95% | Parallel reduction is confluent and connected to operational evaluation. Extend the bridges across all intended open judgments. |
| Universes | 80% | Numeric conversion is covered. General symbolic levels and their constraints remain. |
| Typing foundations | 55% | Public outputs have formation evidence. Generalize recursive validity, dependent substitution, preservation and principality for the repaired judgments. |
| Conversion and unification | 60% | Stable comparisons and exact trace factorization work. Generalize typed transport, branch replay and conversion completeness. |
| Verified type checker | 65% | Derivation production and fragment completeness work. Cover the full intended declarative system. |
| Size-change graph mathematics | 95% | Graph accessibility is proved given a simulation. Maintain full coverage of the production graph invariants. |
| Semantic termination of recursive programs | 62% | Certified result families support nested calls and constructor fields. Extend to dependent results and higher-order programs and discharge the extra recognition step. |
| Guarded productivity | 10% | Matrices track guards. Prove that every finite observation of accepted corecursive data terminates. |
| Strong normalization | 10% | Finite evaluations and structural fragments are available. Prove every allowed reduction sequence of a well-typed term terminates in the intended calculus. |
| Canonicity and consistency | 15% | Canonical-form lemmas cover selected heads. Establish general closed canonicity and exclude closed inhabitants of the empty type under explicit signature assumptions. |
| Verified erasure and compilation | 75% | Conservative translation covers all accepted signatures through Core-Haskell. Generalize correctness of the optimizing path. |
| Reflection and MetaAgda | 35% | Quotation and pass examples exist. Expand environment operations, declaration support and verified transformations. |

## Reporting rules

After each batch, update the estimates and append a dated entry with the revision, affected areas, old and new scores, signed percentage-point changes, supporting theorem or test and remaining limitations. Report the same changes to the user. Preserve earlier entries and explain any revised scope or correction. Use zero for unchanged coverage, including maintenance or a new example of an existing guarantee. Record decreases when evidence invalidates a claim.

Count a general theorem only with usable premises. A fragment earns partial credit. Reserve 100% for verified coverage of the stated goal. Overlapping areas should not be added or averaged. In particular, proving one terminating execution does not establish strong normalization.

## History

- 2026-12-19 · `73511b7` · Baseline above, including the [unary termination audit](../src/Agda/Core/Metatheory/UnaryTerminationAudit.agda). No earlier comparable measurement.
- 2026-12-19 · `c7695b7` and `0dd1d0e` · Semantic termination 35% → 40% (+5 percentage points). `Group.Checked.certify` now covers explicit groups of unary definitions. The [mutual audit](../src/Agda/Core/Metatheory/MutualTerminationAudit.agda) proves finite output for both entries on every numeral and checks rejection when neither edge decreases. All 144 metatheory modules checked together. One shared input family and separate recognition are still required. All other areas +0 points, including size-change mathematics (95%), guarded productivity (10%) and strong normalization (10%).
- 2026-12-19 · `ae40481`, `81aab9d` and `64b809b` · Semantic termination 40% → 45% (+5 percentage points). Binary group certification tracks both parameter heights. The [binary audit](../src/Agda/Core/Metatheory/BinaryTerminationAudit.agda) proves termination for every numeral pair under second-argument descent and argument exchange, and checks rejection of a pure swap. All 146 metatheory modules checked together. Uniform arity, one input family and separate recognition remain required. All other areas +0 points, including size-change mathematics (95%), guarded productivity (10%) and strong normalization (10%).
- 2026-12-19 · `d5eb009` and `11d4330` · Semantic termination 45% → 50% (+5 percentage points). `SpineTermination.Whole.certify` covers arbitrary and mixed arities without a supplied list. The [audit](../src/Agda/Core/Metatheory/SpineTerminationAudit.agda) certifies all four definitions, checks a unary/binary cycle and a ternary rotation, and rejects pure rotation. All 148 metatheory modules checked together. Separate recognition, one input family, structural arguments and fully applied global calls remain required. All other areas +0 points, including size-change mathematics (95%), guarded productivity (10%) and strong normalization (10%).
- 2026-12-19 · `42b5f5d` and `510d8dd` · Semantic termination 50% → 55% (+5 percentage points). [MixedTerminationAudit](../src/Agda/Core/Metatheory/MixedTerminationAudit.agda) certifies a growing counter with descent on a list of bits. The shape check tracks each argument and field independently. Fully applied calls, visible datatype heads and separate certification remain required. All 151 modules checked together. Other areas +0 points, including size-change mathematics (95%), guarded productivity (10%) and strong normalization (10%). The local memory wrapper in `da3c5d2` changes no proof coverage.
- 2026-12-19 · `4e50199`, `a955583` and `f956a30` · Semantic termination 55% → 58% (+3 percentage points). [InlineCaseAudit](../src/Agda/Core/Metatheory/InlineCaseAudit.agda) certifies an inline bit flip with a computed parameter type and an annotated case input. Head search is bounded at depth 16 and requires uniform evaluation. Unreachable arms, arbitrary dependent motives and higher-order arguments remain open. All 152 modules checked together. All other areas +0 points, including conversion (60%), size-change mathematics (95%), guarded productivity (10%) and strong normalization (10%).
- 2026-12-19 · Local tooling after `2354b8e` · Raised the serialized wrapper heap cap to 5 GiB, retaining the 8 GiB address-space cap. One forced mixed-input audit per setting took 55.49 s at 5 GiB and 82.06 s at 4 GiB. CPU time spent collecting garbage fell from 34.03 s to 24.77 s. Machine load varied. All proof areas +0 points.
- 2026-12-19 · `9d2b138` and `38d61fc` · Semantic termination 58% → 62% (+4 percentage points). [NestedCallAudit](../src/Agda/Core/Metatheory/NestedCallAudit.agda) proves natural output for nested recursion and verifies separate rejection of either missing decrease. Result families are uniform datatype heads. Dependent index agreement and general acceptance remain open. All 154 modules checked together. Other areas +0 points, including typing (55%), size-change mathematics (95%), guarded productivity (10%) and strong normalization (10%).
