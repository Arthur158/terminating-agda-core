{-# OPTIONS --erasure #-}

-- Verified multi-pass reflection pipeline checker with intermediate acceptance
-- certificates, precise failure reporting, and `Batch` recovery via fusion.
open import Agda.Builtin.String using (primShowNat; primStringToList)
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws

module Agda.Core.Reflection.CheckedPipeline where

------------------------------------------------------------------------
-- Prefixes and natural-number order (self-contained, zero external deps)

listLen : ∀ {A : Set} → List A → Nat
listLen [] = zero
listLen (_ ∷ xs) = suc (listLen xs)

data _≤ᴺ_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ᴺ n
  s≤s : ∀ {m n} → m ≤ᴺ n → suc m ≤ᴺ suc n

_<ᴺ_ : Nat → Nat → Set
m <ᴺ n = suc m ≤ᴺ n

takePasses : Nat → Pipeline → Pipeline
takePasses zero _ = []
takePasses (suc _) [] = []
takePasses (suc k) (f ∷ fs) = f ∷ takePasses k fs

stage : Nat → Pipeline → RawSignature → RawSignature
stage k fs s = runPipeline (takePasses k fs) s

takePasses-all : ∀ fs → takePasses (listLen fs) fs ≡ fs
takePasses-all [] = refl
takePasses-all (f ∷ fs) = cong (f ∷_) (takePasses-all fs)

stage-all : ∀ fs s → stage (listLen fs) fs s ≡ runPipeline fs s
stage-all fs s = cong (λ ps → runPipeline ps s) (takePasses-all fs)

------------------------------------------------------------------------
-- Failure reporting and success helpers

data PipelineFailure : Set where
  sourceFailed : String → PipelineFailure
  passFailed   : Nat → String → PipelineFailure

reportPipelineFailure : PipelineFailure → String
reportPipelineFailure (sourceFailed err) = "original signature rejected: " ++ err
reportPipelineFailure (passFailed idx err) =
  "pipeline pass " ++ primStringToList (primShowNat idx) ++ " rejected: " ++ err

PipelineSucceeded : ∀ {A : Set} → Either PipelineFailure A → Set
PipelineSucceeded (Left _) = ⊥
PipelineSucceeded (Right _) = ⊤

requirePipeline : ∀ {A : Set} (attempt : Either PipelineFailure A)
                → @0 PipelineSucceeded attempt → A
requirePipeline (Left _) ()
requirePipeline (Right x) _ = x

Verified : ∀ {A : Set} → Either String A → Set
Verified (Left _) = ⊥
Verified (Right _) = ⊤

------------------------------------------------------------------------
-- Indexed intermediate acceptance certificate

data Steps (fl : Fuel) : RawSignature → Pipeline → Set where
  done : ∀ {s} → Steps fl s []
  step : ∀ {s f fs}
       → Accepted (transform f s) fl
       → Steps fl (transform f s) fs
       → Steps fl s (f ∷ fs)

record CheckedPipeline (s : RawSignature) (fl : Fuel) (fs : Pipeline) : Set where
  constructor checkedPipeline
  field
    initial : Accepted s fl
    steps   : Steps fl s fs

open CheckedPipeline public

stepsPrefixAccepted : ∀ {s fl fs} → Accepted s fl → Steps fl s fs
                    → ∀ k → Accepted (stage k fs s) fl
stepsPrefixAccepted acc done zero = acc
stepsPrefixAccepted acc done (suc _) = acc
stepsPrefixAccepted acc (step _ _) zero = acc
stepsPrefixAccepted _ (step acc' rest) (suc k) = stepsPrefixAccepted acc' rest k

prefixAccepted : ∀ {s fl fs} → CheckedPipeline s fl fs
               → ∀ k → Accepted (stage k fs s) fl
prefixAccepted cp = stepsPrefixAccepted (initial cp) (steps cp)

stepsFinalAccepted : ∀ {s fl fs} → Accepted s fl → Steps fl s fs
                   → Accepted (runPipeline fs s) fl
stepsFinalAccepted acc done = acc
stepsFinalAccepted _ (step acc' rest) = stepsFinalAccepted acc' rest

finalAccepted : ∀ {s fl fs} → CheckedPipeline s fl fs
              → Accepted (runPipeline fs s) fl
finalAccepted cp = stepsFinalAccepted (initial cp) (steps cp)

-- Recover a `Batch` for the fused pass directly from the endpoints and
-- `runPipeline-fuse`, without rerunning `verify`.
toBatch : ∀ {p fl fs} → CheckedPipeline (whole p) fl fs → Batch p fl (fuse fs)
toBatch {p = p} {fl = fl} {fs = fs} cp =
  batch (initial cp)
        (transport (λ rs → Accepted rs fl)
                   (runPipeline-fuse fs (whole p))
                   (finalAccepted cp))

------------------------------------------------------------------------
-- Pipeline checker (stops at first failure)

-- Parameterizing over the verification oracle keeps the generic soundness and
-- completeness proofs completely independent of unfolding `checkCore`.
Verifier : Fuel → Set
Verifier fl = (rs : RawSignature) → Either String (Accepted rs fl)

checkStepsWith : ∀ {fl} → Verifier fl → Nat → (s : RawSignature) → (fs : Pipeline)
               → Either PipelineFailure (Steps fl s fs)
checkStepsWith _ _ _ [] = Right done
checkStepsWith v idx s (f ∷ fs) with v (transform f s)
... | Left err = Left (passFailed idx err)
... | Right acc with checkStepsWith v (suc idx) (transform f s) fs
...   | Left fail = Left fail
...   | Right rest = Right (step acc rest)

checkPipelineWith : ∀ {fl} → Verifier fl → (s : RawSignature) → (fs : Pipeline)
                  → Either PipelineFailure (CheckedPipeline s fl fs)
checkPipelineWith v s fs with v s
... | Left err = Left (sourceFailed err)
... | Right acc with checkStepsWith v 0 s fs
...   | Left fail = Left fail
...   | Right st = Right (checkedPipeline acc st)

checkSteps : (fl : Fuel) → Nat → (s : RawSignature) → (fs : Pipeline)
           → Either PipelineFailure (Steps fl s fs)
checkSteps fl = checkStepsWith (λ rs → verify rs fl)

checkPipeline : (s : RawSignature) → (fl : Fuel) → (fs : Pipeline)
              → Either PipelineFailure (CheckedPipeline s fl fs)
checkPipeline s fl = checkPipelineWith (λ rs → verify rs fl) s

checkProgramPipeline : (p : Program) → (fl : Fuel) → (fs : Pipeline)
                     → Either PipelineFailure (CheckedPipeline (whole p) fl fs)
checkProgramPipeline p fl fs = checkPipeline (whole p) fl fs

------------------------------------------------------------------------
-- Correctness of `checkPipeline` with respect to computed `verify` calls

private
  addNat : Nat → Nat → Nat
  addNat zero n = n
  addNat (suc m) n = suc (addNat m n)

  addNat-sucR : ∀ m n → addNat m (suc n) ≡ suc (addNat m n)
  addNat-sucR zero _ = refl
  addNat-sucR (suc m) n = cong suc (addNat-sucR m n)

  addNat-zeroR : ∀ m → addNat m zero ≡ m
  addNat-zeroR zero = refl
  addNat-zeroR (suc m) = cong suc (addNat-zeroR m)

  left-inj : ∀ {A B : Set} {x y : A} → Left {b = B} x ≡ Left y → x ≡ y
  left-inj refl = refl

  passFailed-idx-inj : ∀ {i j : Nat} {e₁ e₂ : String}
                     → passFailed i e₁ ≡ passFailed j e₂ → i ≡ j
  passFailed-idx-inj refl = refl

  passFailed-err-inj : ∀ {i j : Nat} {e₁ e₂ : String}
                     → passFailed i e₁ ≡ passFailed j e₂ → e₁ ≡ e₂
  passFailed-err-inj refl = refl

  sourceFailed-err-inj : ∀ {e₁ e₂ : String}
                       → sourceFailed e₁ ≡ sourceFailed e₂ → e₁ ≡ e₂
  sourceFailed-err-inj refl = refl

  ⊥-elim : ∀ {A : Set} → ⊥ → A
  ⊥-elim ()

  checkStepsWith-never-sourceFailed : ∀ {fl} (v : Verifier fl) off s fs {e}
    → checkStepsWith v off s fs ≡ Left (sourceFailed e) → ⊥
  checkStepsWith-never-sourceFailed _ _ _ [] ()
  checkStepsWith-never-sourceFailed v off s (f ∷ fs) eqS with v (transform f s)
  ... | Left _ = case eqS of λ ()
  ... | Right _ with checkStepsWith v (suc off) (transform f s) fs in eqNext
  ...   | Left fail = checkStepsWith-never-sourceFailed v (suc off) (transform f s) fs
                        (trans eqNext (cong Left (left-inj eqS)))
  ...   | Right _ = case eqS of λ ()

  checkPipelineWith-sourceFailed : ∀ {fl} (v : Verifier fl) {s fs err}
    → checkPipelineWith v s fs ≡ Left (sourceFailed err)
    → v s ≡ Left err
  checkPipelineWith-sourceFailed v {s = s} {fs = fs} eq with v s
  ... | Left err' = cong Left (sourceFailed-err-inj (left-inj eq))
  ... | Right _ with checkStepsWith v 0 s fs in eqSteps
  ...   | Left (sourceFailed _) = ⊥-elim (checkStepsWith-never-sourceFailed v 0 s fs eqSteps)
  ...   | Left (passFailed _ _) = case eq of λ ()
  ...   | Right _ = case eq of λ ()

-- 1. Source failure soundness: a reported `sourceFailed err` means `verify s fl ≡ Left err`.
checkPipeline-sourceFailed : ∀ {s fl fs err}
  → checkPipeline s fl fs ≡ Left (sourceFailed err)
  → verify s fl ≡ Left err
checkPipeline-sourceFailed {fl = fl} = checkPipelineWith-sourceFailed (λ rs → verify rs fl)

-- 2. Pass failure soundness: a reported `passFailed idx err` identifies an
--    in-bounds pass `idx`, accepted earlier prefixes `0 .. idx`, and an actual
--    failing `verify (stage (suc idx) fs s) fl ≡ Left err`.
record PassFailureWitness (s : RawSignature) (fl : Fuel) (fs : Pipeline)
                          (idx : Nat) (err : String) : Set where
  constructor passFailureWitness
  field
    inBounds : idx <ᴺ listLen fs
    earlier  : ∀ j → j ≤ᴺ idx → Accepted (stage j fs s) fl
    failing  : verify (stage (suc idx) fs s) fl ≡ Left err

open PassFailureWitness public

private
  record PassFailureWitnessWith {fl : Fuel} (v : Verifier fl)
                                (s : RawSignature) (fs : Pipeline)
                                (idx : Nat) (err : String) : Set where
    constructor passFailureWitnessWith
    field
      wInBounds : idx <ᴺ listLen fs
      wEarlier  : ∀ j → j ≤ᴺ idx → Accepted (stage j fs s) fl
      wFailing  : v (stage (suc idx) fs s) ≡ Left err

  open PassFailureWitnessWith

  checkStepsWith-passFailed : ∀ {fl} (v : Verifier fl) off s fs {idx err}
    → Accepted s fl
    → checkStepsWith v off s fs ≡ Left (passFailed idx err)
    → Σ[ k ∈ Nat ] (idx ≡ addNat off k × PassFailureWitnessWith v s fs k err)
  checkStepsWith-passFailed _ _ _ [] _ ()
  checkStepsWith-passFailed {fl = fl} v off s (f ∷ fs) {idx = idx} {err = err} acc₀ eq
    with v (transform f s) in eqV
  ... | Left err' =
    let eqPf  = left-inj eq
        eqIdx = sym (passFailed-idx-inj eqPf)
        eqErr = passFailed-err-inj eqPf
        earl : ∀ j → j ≤ᴺ zero → Accepted (stage j (f ∷ fs) s) fl
        earl = λ where zero z≤n → acc₀
        failEq : v (transform f s) ≡ Left err
        failEq = trans eqV (cong Left eqErr)
    in zero , (trans eqIdx (sym (addNat-zeroR off)) , passFailureWitnessWith (s≤s z≤n) earl failEq)
  ... | Right acc₁ with checkStepsWith v (suc off) (transform f s) fs in eqRest
  ...   | Right _ = ⊥-elim (case eq of λ ())
  ...   | Left (sourceFailed _) = ⊥-elim (case eq of λ ())
  ...   | Left (passFailed idx' err') =
    let eqPf  = left-inj eq
        eqRec : checkStepsWith v (suc off) (transform f s) fs ≡ Left (passFailed idx err)
        eqRec = trans eqRest (cong Left eqPf)
        (k , eqAdd , w) = checkStepsWith-passFailed v (suc off) (transform f s) fs acc₁ eqRec
        earl : ∀ j → j ≤ᴺ suc k → Accepted (stage j (f ∷ fs) s) fl
        earl = λ where
          zero z≤n → acc₀
          (suc j) (s≤s j≤k) → wEarlier w j j≤k
    in suc k , (trans eqAdd (sym (addNat-sucR off k)) , passFailureWitnessWith (s≤s (wInBounds w)) earl (wFailing w))

  checkPipelineWith-passFailed : ∀ {fl} (v : Verifier fl) {s fs idx err}
    → checkPipelineWith v s fs ≡ Left (passFailed idx err)
    → PassFailureWitnessWith v s fs idx err
  checkPipelineWith-passFailed v {s = s} {fs = fs} {idx = idx} {err = err} eq
    with v s
  ... | Left _ = ⊥-elim (case eq of λ ())
  ... | Right acc₀ with checkStepsWith v 0 s fs in eqSteps
  ...   | Right _ = ⊥-elim (case eq of λ ())
  ...   | Left (sourceFailed _) = ⊥-elim (case eq of λ ())
  ...   | Left (passFailed _ _) =
      let eqRec : checkStepsWith v 0 s fs ≡ Left (passFailed idx err)
          eqRec = trans eqSteps (cong Left (left-inj eq))
          (k , eqK , w) = checkStepsWith-passFailed v 0 s fs acc₀ eqRec
      in transport (λ n → PassFailureWitnessWith v s fs n err) (sym eqK) w

checkPipeline-passFailed : ∀ {s fl fs idx err}
  → checkPipeline s fl fs ≡ Left (passFailed idx err)
  → PassFailureWitness s fl fs idx err
checkPipeline-passFailed {fl = fl} eq =
  let w = checkPipelineWith-passFailed (λ rs → verify rs fl) eq
  in passFailureWitness (wInBounds w) (wEarlier w) (wFailing w)

-- 3. Success completeness for computed `verify` calls: if the source and every
--    intermediate prefix verify, `checkPipeline` succeeds with a certificate.
private
  checkStepsWith-succeeds : ∀ {fl} (v : Verifier fl) off s fs
    → (∀ k → k <ᴺ listLen fs → Verified (v (stage (suc k) fs s)))
    → Σ[ st ∈ Steps fl s fs ] (checkStepsWith v off s fs ≡ Right st)
  checkStepsWith-succeeds _ _ _ [] _ = done , refl
  checkStepsWith-succeeds v off s (f ∷ fs) allOk with v (transform f s) in eqV
  ... | Left _ = ⊥-elim (transport Verified eqV (allOk zero (s≤s z≤n)))
  ... | Right acc₁ with checkStepsWith-succeeds v (suc off) (transform f s) fs (λ k k< → allOk (suc k) (s≤s k<))
  ...   | (rest , eqRest) with checkStepsWith v (suc off) (transform f s) fs
  ...     | Left _ = ⊥-elim (case eqRest of λ ())
  ...     | Right r = step acc₁ r , refl

  checkPipelineWith-succeeds : ∀ {fl} (v : Verifier fl) s fs
    → (∀ k → k ≤ᴺ listLen fs → Verified (v (stage k fs s)))
    → Σ[ cp ∈ CheckedPipeline s fl fs ] (checkPipelineWith v s fs ≡ Right cp)
  checkPipelineWith-succeeds v s fs allOk with v s in eqV
  ... | Left _ = ⊥-elim (transport Verified eqV (allOk zero z≤n))
  ... | Right acc₀ with checkStepsWith-succeeds v 0 s fs (λ k k< → allOk (suc k) k<)
  ...   | (st , eqSt) with checkStepsWith v 0 s fs
  ...     | Left _ = ⊥-elim (case eqSt of λ ())
  ...     | Right r = checkedPipeline acc₀ r , refl

checkPipeline-succeeds : ∀ s fl fs
  → (∀ k → k ≤ᴺ listLen fs → Verified (verify (stage k fs s) fl))
  → Σ[ cp ∈ CheckedPipeline s fl fs ] (checkPipeline s fl fs ≡ Right cp)
checkPipeline-succeeds s fl fs = checkPipelineWith-succeeds (λ rs → verify rs fl) s fs
