{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; flipBit)
open import Agda.Core.Reflection.Install
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws
open import Agda.Core.Reflection.CheckedPipeline
open import Agda.Core.Reflection.Compare using (module Group)

module Agda.Core.Reflection.CheckedPipelineAudit where
open LiveMetaAgdaDemo using (isRightM)

budget : Fuel
budget = metaFuel 96

helper : Bit
helper = flipBit low

root : Bit
root = flipBit helper

chain = quoteProgram 96 root

order : ueDefs (backward chain) ≡ (quote helper) ∷ (quote flipBit) ∷ (quote root) ∷ []
order = refl

-- Reusable single-slot passes on `chain`:
--   slot 0: `helper : Bit` (original evaluates to `high` = `RDataCon 0 1 []`)
--   slot 1: `flipBit : Bit → Bit`
--   slot 2: `root : Bit` (original evaluates to `low` = `RDataCon 0 0 []`)
foldHelper : Pass
foldHelper = atSlot 0 (λ _ → RDataCon 0 1 [])

setHelperLow : Pass
setHelperLow = atSlot 0 (λ _ → RDataCon 0 0 [])

foldRoot : Pass
foldRoot = atSlot 2 (λ _ → RDataCon 0 0 [])

wrapRootDoubleFlip : Pass
wrapRootDoubleFlip = atSlot 2 (λ t → RApp (RDef 1) (RApp (RDef 1) t))

outOfScopeHelper : Pass
outOfScopeHelper = atSlot 0 (λ _ → RDef 3)

outOfScopeRoot : Pass
outOfScopeRoot = atSlot 2 (λ _ → RDef 3)

-- Predicates for inspecting exact `PipelineFailure` outcomes without
-- pinning opaque diagnostic strings.
IsSourceFailed : ∀ {A : Set} → Either PipelineFailure A → Set
IsSourceFailed (Left (sourceFailed _)) = ⊤
IsSourceFailed _ = ⊥

IsPassFailedAt : ∀ {A : Set} → Nat → Either PipelineFailure A → Set
IsPassFailedAt k (Left (passFailed i _)) = i ≡ k
IsPassFailedAt _ _ = ⊥

-- Pipelines under audit:
emptyPipe : Pipeline
emptyPipe = []

multiAgree : Pipeline
multiAgree = foldHelper ∷ foldRoot ∷ []

multiChange : Pipeline
multiChange = setHelperLow ∷ wrapRootDoubleFlip ∷ []

badFirst : Pipeline
badFirst = outOfScopeHelper ∷ foldRoot ∷ []

badSecond : Pipeline
badSecond = foldHelper ∷ outOfScopeRoot ∷ []

badThird : Pipeline
badThird = foldHelper ∷ foldRoot ∷ outOfScopeHelper ∷ []

-- Introduces an out-of-scope `RDef 3` at slot 0, then overwrites slot 0 with a valid body.
overwriteBad : Pipeline
overwriteBad = outOfScopeHelper ∷ foldHelper ∷ []

badSource : RawSignature
badSource = transform outOfScopeHelper (whole chain)

-- Law check: the fused `overwriteBad` pass coincides with `foldHelper` on `chain`.
overwriteBad-fused-eq : transform (fuse overwriteBad) (whole chain) ≡ transform foldHelper (whole chain)
overwriteBad-fused-eq = refl

------------------------------------------------------------------------
-- 1. Pipeline checking: empty, multi-step successes, invalid source,
--    exact pass-failure positions, and overwrite-after-error contrast.

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  emptyChecked : CheckedPipeline (whole chain) budget emptyPipe
  emptyChecked = requirePipeline (checkProgramPipeline chain budget emptyPipe) tt

  multiAgreeChecked : CheckedPipeline (whole chain) budget multiAgree
  multiAgreeChecked = requirePipeline (checkProgramPipeline chain budget multiAgree) tt

  multiChangeChecked : CheckedPipeline (whole chain) budget multiChange
  multiChangeChecked = requirePipeline (checkProgramPipeline chain budget multiChange) tt

  -- Invalid source signature is reported as `sourceFailed`, not a pass failure.
  invalid-source : IsSourceFailed (checkPipeline badSource budget emptyPipe)
  invalid-source = tt

  -- Invalid first pass fails at zero-based index 0.
  fails-at-0 : IsPassFailedAt 0 (checkProgramPipeline chain budget badFirst)
  fails-at-0 = refl

  -- Later invalid passes fail at their exact zero-based indices (1 and 2).
  fails-at-1 : IsPassFailedAt 1 (checkProgramPipeline chain budget badSecond)
  fails-at-1 = refl

  fails-at-2 : IsPassFailedAt 2 (checkProgramPipeline chain budget badThird)
  fails-at-2 = refl

  -- Contrast: final-only `recheckAll` accepts `fuse overwriteBad` because pass 1
  -- overwrites slot 0's dangling `RDef 3`, whereas `checkProgramPipeline` rejects at pass 0.
  final-only-accepts : Batch chain budget (fuse overwriteBad)
  final-only-accepts = require (recheckAll chain budget (fuse overwriteBad)) tt

  pipeline-rejects-at-0 : IsPassFailedAt 0 (checkProgramPipeline chain budget overwriteBad)
  pipeline-rejects-at-0 = refl

------------------------------------------------------------------------
-- 2. Intermediate prefix recovery and `Batch` derivation (no re-checking).

multiAgree-mid : Accepted (stage 1 multiAgree (whole chain)) budget
multiAgree-mid = prefixAccepted multiAgreeChecked 1

emptyBatch : Batch chain budget (fuse emptyPipe)
emptyBatch = toBatch emptyChecked

multiAgreeBatch : Batch chain budget (fuse multiAgree)
multiAgreeBatch = toBatch multiAgreeChecked

multiChangeBatch : Batch chain budget (fuse multiChange)
multiChangeBatch = toBatch multiChangeChecked

------------------------------------------------------------------------
-- 3. `Group.compareAll` on the derived `Batch` certificates.

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
            emptyChecked multiAgreeChecked multiChangeChecked

  empty-agrees : isRightM (Group.compareAll emptyBatch)
  empty-agrees = tt

  multiAgree-agrees : isRightM (Group.compareAll multiAgreeBatch)
  multiAgree-agrees = tt

  multiChange-disagrees : isRightM (Group.compareAll multiChangeBatch) → ⊥
  multiChange-disagrees ()

------------------------------------------------------------------------
-- 4. Installation via `installAll` and observable results for installed roots.

unquoteDecl foldedHelper foldedFlip foldedRoot =
  installAll chain multiAgreeBatch (foldedHelper ∷ foldedFlip ∷ foldedRoot ∷ [])

unquoteDecl changedHelper changedFlip changedRoot =
  installAll chain multiChangeBatch (changedHelper ∷ changedFlip ∷ changedRoot ∷ [])

original-root-low : root ≡ low
original-root-low = refl

installed-folded-root-low : foldedRoot ≡ low
installed-folded-root-low = refl

installed-changed-root-high : changedRoot ≡ high
installed-changed-root-high = refl

-- Keep the zero-based index and the verifier's original diagnostic.
report-index : reportPipelineFailure (passFailed 12 "bad reference") ≡
               "pipeline pass 12 rejected: bad reference"
report-index = refl

report-source : reportPipelineFailure (sourceFailed "bad reference") ≡
                "original signature rejected: bad reference"
report-source = refl
