# Verified Reflection Pipelines

This guide documents the verified multi-pass reflection pipeline library built on top of [`Agda.Core.Reflection.Batch`](../src/Agda/Core/Reflection/Batch.agda), [`Agda.Core.Reflection.Checked`](../src/Agda/Core/Reflection/Checked.agda), [`Agda.Core.Reflection.Compare`](../src/Agda/Core/Reflection/Compare.agda), and [`Agda.Core.Reflection.Install`](../src/Agda/Core/Reflection/Install.agda).

The library consists of two modules and one mechanized audit:

- [`src/Agda/Core/Reflection/BatchLaws.agda`](../src/Agda/Core/Reflection/BatchLaws.agda): algebraic laws for passes, `atSlot`, `thenPass`, `transform`, and list pipelines (`Pipeline`, `runPipeline`, `fuse`).
- [`src/Agda/Core/Reflection/CheckedPipeline.agda`](../src/Agda/Core/Reflection/CheckedPipeline.agda): step-by-step pipeline checker (`checkPipeline`, `checkProgramPipeline`), indexed intermediate acceptance certificates (`Steps`, `CheckedPipeline`), `Batch` recovery (`toBatch`), and soundness/completeness theorems for computed `verify` calls.
- [`src/Agda/Core/Reflection/CheckedPipelineAudit.agda`](../src/Agda/Core/Reflection/CheckedPipelineAudit.agda): concrete positive and negative examples exercising empty pipelines, multi-step edits, invalid sources, exact pass-failure indices, overwrite-after-error rejection, `Group.compareAll`, and `installAll`.

---

## 1. API Overview

### Algebraic Laws (`BatchLaws.agda`)

- **`idPass : Pass`** — identity pass (`idPass _ = id`).
- **`Pipeline : Set`** — synonym for `List Pass`.
- **`runPipeline : Pipeline → RawSignature → RawSignature`** — executes a list of passes sequentially from left to right (`runPipeline (f ∷ fs) s = runPipeline fs (transform f s)`).
- **`fuse : Pipeline → Pass`** — folds a list of passes with `thenPass` and `idPass`.
- **Key laws** (all stated pointwise or on `RawSignature`s, requiring no function extensionality):
  - `runFrom-thenPass`, `transform-thenPass`: fusion of `thenPass f g` with sequential `transform`.
  - `transform-id`, `transform-thenPass-idL`, `transform-thenPass-idR`, `transform-thenPass-assoc`: identity and associativity of `thenPass`.
  - `atSlot-same`, `transform-atSlot-same`: composing two `atSlot n` passes composes their body functions at slot `n`.
  - `atSlot-commute`, `transform-atSlot-commute`: passes targeting unequal slots (`m ≡ n → ⊥`) commute.
  - `runPipeline-fuse`: `runPipeline fs s ≡ transform (fuse fs) s`.
  - `preserves-pipeline`: every pipeline preserves `SameInterface` (no insertion, permutation, declaration-kind change, or axiom replacement).

### Pipeline Checker & Certificates (`CheckedPipeline.agda`)

- **`stage k fs s = runPipeline (takePasses k fs) s`** — the `k`-th prefix signature (`stage 0 fs s = s`; `stage (listLen fs) fs s ≡ runPipeline fs s`).
- **`PipelineFailure`**:
  - `sourceFailed err` — the input signature `s` failed `verify s fl` with diagnostic `err`.
  - `passFailed idx err` — the input and prefixes `0 .. idx` were accepted, and the zero-based pass `idx` failed `verify (stage (suc idx) fs s) fl` with diagnostic `err`.
- **`Steps fl s fs`** and **`CheckedPipeline s fl fs`**:
  - `CheckedPipeline` stores `initial : Accepted s fl` and `steps : Steps fl s fs`, tying every intermediate `Accepted` certificate to its exact prefix signature.
- **`checkPipeline : RawSignature → Fuel → Pipeline → Either PipelineFailure (CheckedPipeline s fl fs)`** (and `checkProgramPipeline` for a `Program`):
  - Verifies the input signature first, then each transformed prefix in order at the same fuel budget `fl`, stopping at the first failure.
- **Certificate recovery**:
  - `prefixAccepted : CheckedPipeline s fl fs → ∀ k → Accepted (stage k fs s) fl`
  - `finalAccepted : CheckedPipeline s fl fs → Accepted (runPipeline fs s) fl`
  - `toBatch : CheckedPipeline (whole p) fl fs → Batch p fl (fuse fs)` — constructs a `Batch` for the fused pass directly from `initial`, `finalAccepted`, and `runPipeline-fuse` **without rerunning `verify`**.
- **Correctness theorems (about computed `verify` calls)**:
  - `checkPipeline-sourceFailed`: `checkPipeline s fl fs ≡ Left (sourceFailed err) → verify s fl ≡ Left err`.
  - `checkPipeline-passFailed`: `checkPipeline s fl fs ≡ Left (passFailed idx err) → PassFailureWitness s fl fs idx err` (proving `idx <ᴺ listLen fs`, `Accepted` for every earlier prefix `j ≤ᴺ idx`, and `verify (stage (suc idx) fs s) fl ≡ Left err`).
  - `checkPipeline-succeeds`: if `Verified (verify (stage k fs s) fl)` holds for all `k ≤ᴺ listLen fs`, then `checkPipeline s fl fs` returns `Right cp` for some `cp : CheckedPipeline s fl fs`.

---

## 2. Zero-Based Failure Indexing

Failure indices are **zero-based** on the pass list `fs`:

- `sourceFailed err` means the input signature (`stage 0 fs s`) failed before any pass ran.
- `passFailed 0 err` means `stage 0 fs s` succeeded and the first pass (`fs` element 0) produced an invalid signature at `stage 1 fs s`.
- In general, `passFailed k err` means prefixes `0, 1, …, k` all passed `verify`, and pass `k` produced a signature `stage (suc k) fs s` that failed `verify` with diagnostic `err`.

Because `checkPipeline` checks every intermediate signature, it is strictly stronger than final-only `recheckAll p fl (fuse fs)`: a pipeline that introduces an ill-scoped or ill-typed intermediate term (such as an out-of-scope `RDef 3`) and later overwrites the same slot with a valid term is **rejected** at the offending pass index by `checkPipeline`, even though `recheckAll` on the fused pass accepts the final signature (demonstrated by `overwriteBad` in `CheckedPipelineAudit.agda`).

---

## 3. Cost of Checking Every Prefix

For a pipeline of `n` passes, `checkPipeline` invokes `verify` up to `n + 1` times (once on the input signature and once after each pass), all at the single fuel budget `fl`:

- This gives immediate fault isolation to the first failing pass and guarantees every intermediate signature is well-formed.
- The trade-off is linear overhead in the number of passes (`O(n)` full signature verifications), whereas `recheckAll p fl (fuse fs)` invokes `verify` only twice (source and fused target).
- `toBatch` avoids any extra verification pass: once `checkPipeline` succeeds, converting to `Batch p fl (fuse fs)` is a pure proof transport along `runPipeline-fuse`.
- In the proof module, `checkPipeline` is defined via `checkPipelineWith` parameterized by an abstract `Verifier fl`, so Agda checks the generic soundness and completeness theorems without unfolding `checkCore`.

---

## 4. Integration with `Group.compareAll` and `installAll`

Once `cp : CheckedPipeline (whole p) fl fs` is obtained, `b = toBatch cp : Batch p fl (fuse fs)` plugs directly into existing reflection tools:

- **`Group.compareAll b`** checks body-by-body conversion of every function in `p` between its original body and its transformed body `fuse fs i t`.
- **`installAll p b freshNames`** installs the transformed mutually-dependent definitions under fresh Agda names, which Agda's native elaborator checks again.

---

## 5. Limits & Non-Claims

1. **No general semantic preservation**: `CheckedPipeline` certifies **well-formedness / typing** of the source and every intermediate signature at fuel `fl`, not semantic equivalence between the original and transformed programs.
2. **Limits of `Group.compareAll`**: `Group.compareAll (toBatch cp)` compares each original body `t` against `fuse fs i t` **inside the source signature's environment** (`Batch.before`), not via a bisimulation between the source and target global environments. It only checks local definitional conversion of each slot against the original definitions; a pipeline that changes a helper definition can still typecheck (`checkPipeline` succeeds) while failing `Group.compareAll`, or two mutually-dependent changes that preserve whole-program behavior while changing an individual helper's meaning will be rejected by `Group.compareAll`.
3. **Single fuel budget**: `checkPipeline` uses one fixed `fl : Fuel` for all `n + 1` prefixes; a pass that increases reduction depth may exhaust `fl` even if it would succeed at a larger budget.
4. **No global checker completeness assumption**: `checkPipeline-succeeds` is stated strictly about the computed `verify` calls for the given prefixes and fuel budget, without assuming completeness of `checkCore` with respect to declarative typing or proof irrelevance/equality of `Accepted` objects.
