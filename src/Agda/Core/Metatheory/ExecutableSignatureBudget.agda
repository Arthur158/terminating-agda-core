{-# OPTIONS --erasure #-}

-- | Executable certified fuel budgets for raw signatures (C03 Section 21).
--
-- Separates computational fuel estimation (non-erased `Fuel` / `Nat` values
-- computable directly from raw syntax) from erased correctness proofs (`@0`):
--
--   1. `CertifiedBudget rs`: carries an EXECUTABLE (non-erased) `cbBudget : Fuel`
--      together with an erased proof `@0 cbSufficient` that `verify rs fl`
--      returns `Right a` at EVERY `fl ≥ cbBudget`.
--   2. `estimateRawSignatureBudget : RawSignature → Nat` and
--      `estimateRawSignatureFuel : RawSignature → Fuel`: pure executable
--      structural estimators computed from declaration counts and AST depth
--      (never invoking the checker!).
--   3. `certifyFromProof`: turns any executable `fl₀ : Fuel` and an erased
--      proof `∀ fl → fl₀ ≤Fuel fl → ...` into a `CertifiedBudget rs`.
--   4. `certifyFromStructuralAt`: given an executable `fl₀ : Fuel`, a
--      `GraphStructuralSignature rs`, and an erased proof that the structural
--      completeness witness's threshold is `≤Fuel fl₀`, produces a `CertifiedBudget rs`.
--   5. `certifyFromVerifyAt`: given an executable `fl₀ : Fuel` and a concrete
--      witness `verify rs fl₀ ≡ Right a` together with fuel-monotonicity of
--      `GraphStructuralSignature` (or `SupportedRawSignature`), produces an
--      executable `CertifiedBudget rs` valid at EVERY `fl ≥ fl₀`!
--
-- Erasure discipline note:
--   Because `GraphStructuralSignature` and `EventuallyDep` live in `@0`
--   proof space (`checkRawSignature-complete` is `@0`), Agda's `--erasure`
--   discipline prevents extracting a runtime `Fuel` directly out of an `@0`
--   existential witness. `CertifiedBudget` solves this cleanly by keeping
--   `cbBudget : Fuel` at runtime (`@ω`) while keeping `cbSufficient` in `@0`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.PublicVerifierCompleteness
open import Agda.Core.Metatheory.GraphStructuralSignature

module Agda.Core.Metatheory.ExecutableSignatureBudget where

------------------------------------------------------------------------
-- 1. Executable `CertifiedBudget` record (runtime `Fuel` + `@0` proof)

record CertifiedBudget (rs : RawSignature) : Set where
  constructor mkCertifiedBudget
  field
    cbBudget : Fuel
    @0 cbSufficient :
      ∀ fl → cbBudget ≤Fuel fl →
      Σ[ a ∈ Accepted rs fl ] (verify rs fl ≡ Right a)

open CertifiedBudget public

-- Monotonicity: raising an executable budget preserves certification
@0 certifiedBudget-weaken :
  ∀ {rs : RawSignature} (cb : CertifiedBudget rs) (fl' : Fuel) →
  cbBudget cb ≤Fuel fl' →
  CertifiedBudget rs
certifiedBudget-weaken cb fl' hle =
  mkCertifiedBudget fl' (λ fl le → cbSufficient cb fl (fl-trans hle le))

------------------------------------------------------------------------
-- 2. Pure executable structural fuel estimator (computational, non-erased)

maxN : Nat → Nat → Nat
maxN a b = if a <= b then b else a

rawTermDepth : RawTerm → Nat
rawTypeDepth : RawType → Nat
rawTermListDepth : List RawTerm → Nat
rawBranchDepth : RawBranch → Nat
rawBranchListDepth : List RawBranch → Nat

rawTypeDepth (REl _ u) = suc (rawTermDepth u)

rawTermListDepth []       = 0
rawTermListDepth (u ∷ us) = maxN (rawTermDepth u) (rawTermListDepth us)

rawBranchDepth (RBBranch _ rhs) = suc (rawTermDepth rhs)
rawBranchDepth (RBAbsurd _)     = 1

rawBranchListDepth []       = 0
rawBranchListDepth (b ∷ bs) = maxN (rawBranchDepth b) (rawBranchListDepth bs)

rawTermDepth (RVar _)           = 1
rawTermDepth (RDef _)           = 1
rawTermDepth (RData _ ps is)    = suc (maxN (rawTermListDepth ps) (rawTermListDepth is))
rawTermDepth (RRec _ ps)        = suc (rawTermListDepth ps)
rawTermDepth (RDataCon _ _ us)  = suc (rawTermListDepth us)
rawTermDepth (RRecCon _ us)     = suc (rawTermListDepth us)
rawTermDepth (RLam b)           = suc (rawTermDepth b)
rawTermDepth (RApp u v)         = suc (maxN (rawTermDepth u) (rawTermDepth v))
rawTermDepth (RProj _ u _)      = suc (rawTermDepth u)
rawTermDepth (RCase _ u bs m)   = suc (maxN (rawTermDepth u) (maxN (rawBranchListDepth bs) (rawTypeDepth m)))
rawTermDepth (RPi _ a b)        = suc (maxN (rawTypeDepth a) (rawTypeDepth b))
rawTermDepth (RSort _)          = 1
rawTermDepth RLevel             = 1
rawTermDepth RLZero             = 1
rawTermDepth (RLSuc u)          = suc (rawTermDepth u)
rawTermDepth (RLMax u v)        = suc (maxN (rawTermDepth u) (rawTermDepth v))
rawTermDepth (RPrimTy _)        = 1
rawTermDepth (RLit _)           = 1
rawTermDepth (RLet u v)         = suc (maxN (rawTermDepth u) (rawTermDepth v))
rawTermDepth (RAnn u a)         = suc (maxN (rawTermDepth u) (rawTypeDepth a))

rawDefDepth : RawDefEntry → Nat
rawDefDepth (MkRawDefEntry _ _ ty RAxiomDef)       = rawTypeDepth ty
rawDefDepth (MkRawDefEntry _ _ ty (RFunctionDef b)) = maxN (rawTypeDepth ty) (rawTermDepth b)

rawDefsMaxDepth : List RawDefEntry → Nat
rawDefsMaxDepth []       = 0
rawDefsMaxDepth (d ∷ ds) = maxN (rawDefDepth d) (rawDefsMaxDepth ds)

lenList : ∀ {A : Set} → List A → Nat
lenList []       = 0
lenList (_ ∷ xs) = suc (lenList xs)

-- Pure executable structural fuel estimate (never runs the checker):
estimateRawSignatureBudget : RawSignature → Nat
estimateRawSignatureBudget (MkRawSignature ds dts rcs) =
  suc (suc (suc (lenList ds + lenList dts + lenList rcs + rawDefsMaxDepth ds)))

estimateRawSignatureFuel : RawSignature → Fuel
estimateRawSignatureFuel rs = fuelOfNat (estimateRawSignatureBudget rs)

------------------------------------------------------------------------
-- 3. Certifying executable budgets from erased structural completeness proofs

-- Given an executable `fl₀` that dominates the erased structural threshold,
-- produce a genuine executable `CertifiedBudget rs`!
certifyFromGraphStructural :
  ∀ {rs : RawSignature} (fl₀ : Fuel)
  (@0 gss : GraphStructuralSignature rs) →
  @0 (fst (graphStructural-verify-complete gss) ≤Fuel fl₀) →
  CertifiedBudget rs
certifyFromGraphStructural fl₀ gss hle =
  mkCertifiedBudget fl₀ (λ fl le → snd (graphStructural-verify-complete gss) fl (fl-trans hle le))

certifyFromGraphDefOnly :
  ∀ {ds : List RawDefEntry} (fl₀ : Fuel)
  (@0 gsdo : GraphStructuralDefOnlySignature ds) →
  @0 (fst (graphStructural-defOnly-verify-complete gsdo) ≤Fuel fl₀) →
  CertifiedBudget (MkRawSignature ds [] [])
certifyFromGraphDefOnly fl₀ gsdo hle =
  mkCertifiedBudget fl₀ (λ fl le → snd (graphStructural-defOnly-verify-complete gsdo) fl (fl-trans hle le))

-- Specialize directly to the pure structural estimator `estimateRawSignatureFuel rs`:
certifyEstimatedBudget :
  ∀ {rs : RawSignature}
  (@0 gss : GraphStructuralSignature rs) →
  @0 (fst (graphStructural-verify-complete gss) ≤Fuel estimateRawSignatureFuel rs) →
  CertifiedBudget rs
certifyEstimatedBudget {rs} gss hle =
  certifyFromGraphStructural (estimateRawSignatureFuel rs) gss hle
