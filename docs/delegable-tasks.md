# Small, independently checkable tasks

Pick one ID per session. These are isolated additions. The proofs, checker, compiler and CI must remain unchanged. Work from the repository root. Read the current files first and leave unrelated edits alone. If a target already exists, report that and pick another ID. Leave this list unchanged so separate sessions can work independently.

## Prompt to copy

> Complete task D01 from docs/delegable-tasks.md. Write only the listed files. Use the Python standard library, no network and no new dependencies. Run the stated checks, show the results and list the files you changed. Stop if a change outside the listed files seems necessary. Report any discrepancies without fixing the source or weakening a test.

Replace D01 with the desired ID. Each script should take a repository directory as its first argument, leave it untouched and produce deterministic, sorted output with repository-relative paths. Tests should use temporary fixtures and exercise the command as a subprocess. Keep generated output out of the checkout.

## D01 · Check local Markdown links

**Files** `tools/check_doc_links.py` and `tools/test_doc_links.py`.

Read inline Markdown links in `README.md` and `docs/**/*.md`. Resolve relative paths from each document, stripping fragments and decoding percent escapes. Ignore external URLs, fragment-only links, inline code and fenced code. Limit support to simple inline links. Print file, line and target for each missing path. Exit 1 for missing paths and 0 for a clean fixture.

Test a valid parent-relative link, a path containing a space, a broken link, two broken links in different files, fenced examples, an external URL and an anchor. Run both commands. Report existing broken links separately.

```sh
python3 tools/test_doc_links.py
python3 tools/check_doc_links.py .
```

## D02 · Compare the module table with the filesystem

**Files** `tools/check_module_table.py` and `tools/test_module_table.py`.

Read only the module breakdown section of [the status report](metatheory-status.md). Compare table basenames and decimal line counts with `src/Agda/Core/Metatheory/*.agda`. Allow thousands separators. Count lines with Python's `splitlines()`. Report missing rows, duplicate rows, stale names and count differences separately. Exit 1 for differences and 0 for a clean fixture. Never rewrite the table.

Test every discrepancy, an unrelated earlier table, a comma in a count, and a final line without a newline. Run both commands. Report existing differences separately.

```sh
python3 tools/test_module_table.py
python3 tools/check_module_table.py .
```

## D03 · Generate a temporary aggregate Agda module

**Files** `tools/list_metatheory.py` and `tools/test_list_metatheory.py`.

Print an Agda module named `AllMetatheory` with the erasure option and one qualified import for every direct `.agda` file under `src/Agda/Core/Metatheory/`. Sort by module name. Fail on an empty or missing directory. Do not run Agda inside the script.

Test sorting, ignored subdirectories, non-Agda files and empty input. In the project's Agda development environment run these commands. The final invocation may populate the normal Agda build cache.

```sh
python3 tools/test_list_metatheory.py
out=$(mktemp -d)
python3 tools/list_metatheory.py . > "$out/AllMetatheory.agda"
agda -i src -i "$out" "$out/AllMetatheory.agda"
```

## D04 · Report how proofs are reached from CI

**Files** `tools/ci_import_paths.py` and `tools/test_ci_import_paths.py`.

Read literal `agda -i src src/Agda/Core/Metatheory/*.agda` commands in `.github/workflows/ci.yml` as starting points. For each direct module in `src/Agda/Core/Metatheory/`, print a shortest path from a starting point through local imports or label it `unseen`. Break ties alphabetically. Follow plain `import` and `open import` lines including aliases and `using` clauses. Ignore commented lines. Document that this is a text inventory with limited syntax support. An unseen module is a review candidate. Never change CI based on this report alone.

Use fixtures for a direct root, a transitive import, an alias, a cycle, an unreachable file, a commented import and two equal-length paths. Fail on missing CI input or zero literal roots. Run both commands and include the reported path to `ClosedCalls` in your reply.

```sh
python3 tools/test_ci_import_paths.py
python3 tools/ci_import_paths.py .
```

## D05 · Check links in the reflection guide

Write only `tools/check_reflection_links.py` and `tools/test_check_reflection_links.py`. Check the repository-relative Markdown links in `docs/checked-reflection.md` against files in the supplied repository. Skip external URLs, fragments and fenced code. Reject paths escaping the root, including symlinks. Report missing or unsafe targets with source line numbers and return a nonzero exit status on errors. Cover valid parent-directory links, missing files, duplicate links, code blocks and a symlink outside the fixture in subprocess tests.

Run `python3 tools/test_check_reflection_links.py` and `python3 tools/check_reflection_links.py .`. The latter should succeed on this checkout. Report discrepancies without editing the guide.

## D06 · Check reflection audit paths in CI

Allowed additions are `tools/check_reflection_ci.py` and `tools/test_check_reflection_ci.py`. Compare the set of `src/Agda/Core/Reflection/*Audit.agda` files with explicit `agda -i src` commands in `.github/workflows/ci.yml`. Match the full path. A metatheory audit can have the same basename. Report missing, duplicate and stale reflection checks, exiting nonzero on any discrepancy. Ignore comments. Include fixtures for each failure, a same-basename collision and a clean run.

Run `python3 tools/test_check_reflection_ci.py` and `python3 tools/check_reflection_ci.py .`. Report failures without editing CI.

## D07 · Summarize bounded proof checks

Allowed additions are `tools/summarize_proof_logs.py` and `tools/test_summarize_proof_logs.py`. Accept a directory of saved logs as the first argument. Read top-level `*.log` files ending in the timing format `max RSS 844248 KiB, elapsed 8.75 s`. Output one TSV row per filename with peak KiB, elapsed seconds and observed status. Distinguish heap exhaustion, a reported nonzero exit, a timing line with no reported failure, and missing timing data. A log alone cannot certify that a module checked. Read incrementally and never run Agda.

Run `python3 tools/test_summarize_proof_logs.py`. Include fixtures for all four outcomes, a filename with spaces, a large diagnostic, and deterministic ordering. Have the test invoke the script on the temporary fixture directory only.

## Review before merging

Check that the diff contains only the two allowed additions, including any untracked files. Repeat the fixture tests. An inventory or a passing import check cannot establish that theorem premises are satisfiable. Keep changes to theorem statements, proof assumptions, conversion rules, termination measures, extraction and acceptance criteria out of this queue.

## R01 · Reflection batch composition audit

This independent Agda task has its own instructions. Work from revision `1f73343` in a separate worktree and branch. Add only `src/Agda/Core/Reflection/BatchCompositionAudit.agda`. Use [BatchAudit](../src/Agda/Core/Reflection/BatchAudit.agda) and [Batch](../src/Agda/Core/Reflection/Batch.agda) as references.

1. For a concrete dependency chain, compose two different constant rewrites of the same slot. Prove the result in each order and show that the results differ.
2. Repeat on disjoint slots and establish that the outputs agree in both orders.
3. Exercise `recheckAll` and `Group.compareAll` on the examples. Include a rejected out-of-scope reference.
4. Run `scripts/agda-limited -i src src/Agda/Core/Reflection/BatchCompositionAudit.agda`. Report the command result and local commit. No postulates, holes, shared file edits or pushes. Report unexpected behavior before changing any implementation.

## R02 · Verified reflection pipelines

Build a reusable Agda library for composing and checking arbitrarily many reflection passes. Work in a separate worktree and branch of the fork from `abe31b2` or its documentation-only successor. Keep the existing reflection implementation unchanged. Read [Batch](../src/Agda/Core/Reflection/Batch.agda), [Checked](../src/Agda/Core/Reflection/Checked.agda), [Install](../src/Agda/Core/Reflection/Install.agda) and [the composition audit](../src/Agda/Core/Reflection/BatchCompositionAudit.agda). The Python task instructions above apply only to D tasks.

Add only the following files under `src/Agda/Core/Reflection/` and one guide at `docs/reflection-pipelines.md`. Make separate local commits for the laws, checker, and audited examples with guide.

### 1. BatchLaws.agda

- Prove fusion for arbitrary passes and signatures. Start with `runFrom` at any starting slot and derive `transform (thenPass f g) s ≡ transform g (transform f s)`.
- Prove identity, associativity, same-slot composition and commutation of edits at unequal slots. State laws pointwise or on transformed signatures so they require no function extensionality.
- Define sequential execution and fusion of a list of passes. Prove agreement on every raw signature, including the empty pipeline. Derive preservation of the declaration interface using `preserves`.

### 2. CheckedPipeline.agda

- Build a checker using `verify` on the input and each successive signature at one fuel budget. Stop on the first failure. Distinguish invalid input from a failed pass and report the zero-based pass index and original diagnostic.
- Define an indexed certificate tying every intermediate `Accepted` proof to its actual prefix. From success, recover acceptance for any prefix and construct a `Batch p fl (fuse passes)` from the endpoints and fusion law, without rerunning the checker.
- Prove that a reported pass failure identifies an actual failing `verify` call with accepted earlier prefixes. Also prove success when all prefixes, including the source, verify. State these results about computed calls. Do not assume a global checker completeness theorem or equality of proof objects.

### 3. CheckedPipelineAudit.agda and guide

- Exercise an empty pipeline, a multi-step success that edits multiple definitions, and an invalid source. Check exact failure positions for an invalid first pass and a later invalid pass.
- Include a pipeline that introduces an out-of-scope reference and overwrites it with a valid body at the same slot. Prove that final-only `recheckAll` succeeds and the pipeline rejects at the earlier step.
- Use the derived `Batch` with `Group.compareAll` and `installAll` on a successful example. Prove an observable result for the installed root. Document the API, failure indexing, the cost of checking each prefix, and the limits of source-environment comparison. Do not claim general semantic preservation.
- From the worktree root, run `scripts/agda-limited -i src src/Agda/Core/Reflection/CheckedPipelineAudit.agda` with both new library modules imported. Run `git diff --check abe31b2 HEAD`. Report commit IDs, theorem signatures, test results and outstanding limitations. No holes, postulates, unsafe pragmas, shared file edits, pushes or changes to the kernel. If a foundation issue arises, report the smallest reproducer and stop before changing shared code.

## R03 · Verified incremental reflection pipelines

Start from the commit containing this brief on `proofs/termination-spines`, in a separate branch and worktree. Read [R02's guide](reflection-pipelines.md) and [CheckedPipeline](../src/Agda/Core/Reflection/CheckedPipeline.agda). Work only in the four new files named below. Use Agda and the existing dependencies. Leave R02, the kernel, CI and shared trackers untouched.

### 1. Reuse an accepted prefix

In `src/Agda/Core/Reflection/PipelineReuse.agda`, implement splitting and joining certificates at arbitrary pass boundaries. For a certificate on `fs ++ gs`, recover a certificate for `fs` and one for `gs` starting at `runPipeline fs s`. Prove the converse by construction. Include empty prefixes and suffixes. Use the same fuel throughout.

Implement `resume` accepting a `CheckedPipeline s fl fs` and fresh suffix `gs`. Return either a `PipelineFailure` or a certificate for `fs ++ gs`. Reuse the prefix certificate and check only new stages. Preserve global zero-based pass indices and exact diagnostics. Expose a way to replace a suffix by splitting a previous certificate and resuming from the shared prefix. Do not compare pass functions for equality.

### 2. Prove agreement with full checking

In `src/Agda/Core/Reflection/PipelineReuseCorrectness.agda`, define an observable outcome that keeps every failure field and forgets only the proof payload of success. For every well-indexed prefix certificate, prove observable equality of `resume` and `checkPipeline s fl (fs ++ gs)`. Derive the required success of earlier verifier calls from the stored evidence, including `Accepted.success`. Do not assume the full run succeeded. Derive first-failure bounds, earlier acceptance and the exact failing verifier equation. Show success gives a usable fused `Batch`.

Prove a cost statement about actual verification requests. Use an instrumented evaluator or a trace linked by proof to the implementation. For a suffix of length m, establish m fresh checks on success and j + 1 on failure at suffix index j. The empty suffix must incur zero checks. Distinguish verifier call counts from execution time and the cost of recomputing raw signatures.

### 3. Exercise the implementation

In `src/Agda/Core/Reflection/PipelineReuseAudit.agda`, include an empty suffix, empty prefix, a successful split and rejoin, two different suffixes sharing a prefix, a replacement suffix that repairs an earlier failure, and failures at both the first and a later new pass with nonzero prefix length. Verify original diagnostics, global indices and counts. Demonstrate rejection when a later edit would mask an intermediate error. Use a resumed certificate with `toBatch`, `Group.compareAll` and `installAll`, and prove a result about the installed root.

Document usage, the guarantee and remaining costs in `docs/reflection-pipeline-reuse.md`. Make separate local commits for the implementation, proofs and audits. Run `scripts/agda-limited -i src src/Agda/Core/Reflection/PipelineReuseAudit.agda` importing both new library modules, and `git diff --check c5bcddd HEAD`. Report commit IDs, signatures, test results and limitations. No postulates, holes, unsafe pragmas, pushes or changes outside these files. If a foundational issue arises, stop and give a minimal reproducer.

## D08 · Verify examples in the proof reuse guide

Check the links and symbol names in `docs/proof-reuse.md` against the stated Agda modules. Report which clients instantiate each interface and flag any stale names. Check that the closed API in TraceFactor still exposes `Plan` and `trace`, and that the open audit uses a nonempty target scope. Produce a read-only report with line references. No new proof assumptions or changes to the sources.

## D09 · Compare progress summaries with logged scores

**Files** `tools/check_progress_scores.py` and `tools/test_progress_scores.py`.

Read `docs/progress.md`. Match explicit category names in the estimates table to dated entries with an old score, arrow and new score. Report the latest unambiguous mismatch for each category with both line numbers. Skip free-form entries and flag ambiguous matches separately. Leave the tracker unchanged. Test half points, repeated dates, unchanged areas, decreasing scores and categories with no matching entry. Run the tests and the script against this repository.
