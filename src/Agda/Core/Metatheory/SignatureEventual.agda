{-# OPTIONS --erasure #-}

-- Reusable eventual-success, fuel-threshold composition, value-constancy,
-- and failure-persistence infrastructure for whole-program checker
-- completeness (C01 Section 3).
--
-- Explicitly distinguishes:
--   1. `SucceedsAt m fl`       — success at one specific fuel budget.
--   2. `EventuallyEither m`    — success at every fuel budget ≥ fl₀ (output may vary with fuel).
--   3. `EventuallyValue m v`   — success returning the EXACT same value `v` at every fuel ≥ fl₀
--                                (required for dependent sequencing, e.g., `pr ← computePosRanks sig fl`).
--   4. `MonotoneEither m`      — preservation of success at larger budgets (without implying a witness).
--   5. `PermanentFailure m`    — failure at every fuel budget (ruled out by `EventuallyEither`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
import Agda.Core.Metatheory.CheckerCompleteness as CC

module Agda.Core.Metatheory.SignatureEventual where

------------------------------------------------------------------------
-- 1. Signature-independent fuel ordering (`_≤Fuel_`) and `Nat` bridge

data _≤Fuel_ : Fuel → Fuel → Set where
  flNone : {fl : Fuel} → None ≤Fuel fl
  flMore : {f₁ f₂ : Fuel} → f₁ ≤Fuel f₂ → More {{f₁}} ≤Fuel More {{f₂}}

@0 fl-refl : (fl : Fuel) → fl ≤Fuel fl
fl-refl None          = flNone
fl-refl (More {{fl}}) = flMore (fl-refl fl)

@0 fl-trans : {f₁ f₂ f₃ : Fuel} → f₁ ≤Fuel f₂ → f₂ ≤Fuel f₃ → f₁ ≤Fuel f₃
fl-trans flNone     _          = flNone
fl-trans (flMore p) (flMore q) = flMore (fl-trans p q)

@0 fl-step : (fl : Fuel) → fl ≤Fuel More {{fl}}
fl-step None          = flNone
fl-step (More {{fl}}) = flMore (fl-step fl)

maxF : Fuel → Fuel → Fuel
maxF None          f₂            = f₂
maxF f₁            None          = f₁
maxF (More {{f₁}}) (More {{f₂}}) = More {{maxF f₁ f₂}}

@0 fl-maxL : (f₁ f₂ : Fuel) → f₁ ≤Fuel maxF f₁ f₂
fl-maxL None          _             = flNone
fl-maxL (More {{f₁}}) None          = fl-refl (More {{f₁}})
fl-maxL (More {{f₁}}) (More {{f₂}}) = flMore (fl-maxL f₁ f₂)

@0 fl-maxR : (f₁ f₂ : Fuel) → f₂ ≤Fuel maxF f₁ f₂
fl-maxR None          f₂            = fl-refl f₂
fl-maxR (More {{_}})  None          = flNone
fl-maxR (More {{f₁}}) (More {{f₂}}) = flMore (fl-maxR f₁ f₂)

fuelOfNat : Nat → Fuel
fuelOfNat zero    = None
fuelOfNat (suc n) = More {{fuelOfNat n}}

fuelToNat : Fuel → Nat
fuelToNat None          = zero
fuelToNat (More {{fl}}) = suc (fuelToNat fl)

@0 fuelOfNat-toNat : (fl : Fuel) → fuelOfNat (fuelToNat fl) ≡ fl
fuelOfNat-toNat None          = refl
fuelOfNat-toNat (More {{fl}}) = cong (λ f → More {{f}}) (fuelOfNat-toNat fl)

data _≤ℕ_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ℕ n
  s≤s : ∀ {m n} → m ≤ℕ n → suc m ≤ℕ suc n

@0 fuelOfNat-mono : ∀ {m n} → m ≤ℕ n → fuelOfNat m ≤Fuel fuelOfNat n
fuelOfNat-mono z≤n     = flNone
fuelOfNat-mono (s≤s p) = flMore (fuelOfNat-mono p)

@0 fuelToNat-mono : ∀ {f₁ f₂} → f₁ ≤Fuel f₂ → fuelToNat f₁ ≤ℕ fuelToNat f₂
fuelToNat-mono flNone     = z≤n
fuelToNat-mono (flMore p) = s≤s (fuelToNat-mono p)

------------------------------------------------------------------------
-- 2. Success, eventual success, value constancy, monotonicity, failure

@0 IsRightE : ∀ {E A : Set} → Either E A → Set
IsRightE (Right _) = ⊤
IsRightE (Left _)  = ⊥

@0 IsLeftE : ∀ {E A : Set} → Either E A → Set
IsLeftE (Left _)  = ⊤
IsLeftE (Right _) = ⊥

-- (1) Success at a single specific fuel budget.
@0 SucceedsAt : ∀ {A : Set} → (Fuel → Either String A) → Fuel → Set
SucceedsAt {A = A} m fl = Σ[ v ∈ A ] (m fl ≡ Right v)

-- (2) Eventual success at every fuel budget ≥ fl₀ (returned value/proof may depend on fuel).
@0 EventuallyEither : ∀ {A : Set} → (Fuel → Either String A) → Set
EventuallyEither m = Σ[ fl₀ ∈ Fuel ] (∀ fl → fl₀ ≤Fuel fl → SucceedsAt m fl)

-- Nat-indexed form (matching the research specification's `Σ[ n ∈ Nat ] (∀ m → n ≤ m → IsRight ...)`).
@0 EventuallyNat : ∀ {A : Set} → (Fuel → Either String A) → Set
EventuallyNat m = Σ[ n ∈ Nat ] (∀ k → n ≤ℕ k → IsRightE (m (fuelOfNat k)))

@0 eventuallyEither-to-nat : ∀ {A : Set} {m : Fuel → Either String A} →
  EventuallyEither m → EventuallyNat m
eventuallyEither-to-nat {m = m} (fl₀ , ok) =
  fuelToNat fl₀ , λ k le →
    let leF : fl₀ ≤Fuel fuelOfNat k
        leF = subst0 (λ x → x ≤Fuel fuelOfNat k) (fuelOfNat-toNat fl₀) (fuelOfNat-mono le)
        (_ , eq) = ok (fuelOfNat k) leF
    in subst0 (λ r → IsRightE r) (sym eq) tt

-- (3) Eventual success returning the EXACT same computational value `v` at all `fl ≥ fl₀`.
@0 EventuallyValue : ∀ {A : Set} → (Fuel → Either String A) → A → Set
EventuallyValue m v = Σ[ fl₀ ∈ Fuel ] (∀ fl → fl₀ ≤Fuel fl → m fl ≡ Right v)

-- (4) Monotonicity of success (independent of whether any witness budget exists).
@0 MonotoneEither : ∀ {A : Set} → (Fuel → Either String A) → Set
MonotoneEither m = ∀ {f₁ f₂} → f₁ ≤Fuel f₂ → SucceedsAt m f₁ → SucceedsAt m f₂

-- (5) Permanent failure across all fuel budgets.
@0 PermanentFailure : ∀ {A : Set} → (Fuel → Either String A) → Set
PermanentFailure m = ∀ fl → Σ[ err ∈ String ] (m fl ≡ Left err)

@0 eventually-not-permanent : ∀ {A : Set} {m : Fuel → Either String A} →
  EventuallyEither m → PermanentFailure m → ⊥
eventually-not-permanent (fl₀ , ok) fail =
  let (_ , eqR) = ok fl₀ (fl-refl fl₀)
      (_ , eqL) = fail fl₀
  in case trans (sym eqR) eqL of λ ()

@0 monotone-and-witness : ∀ {A : Set} {m : Fuel → Either String A} {fl₀} →
  MonotoneEither m → SucceedsAt m fl₀ → EventuallyEither m
monotone-and-witness mono hit = _ , λ _ le → mono le hit

-- Explicit demonstration that `EventuallyEither` does NOT imply `EventuallyValue`:
-- `fuelStamp fl = Right (fuelToNat fl)` succeeds at every fuel budget (`None`),
-- yet returns a different `Nat` at `None` vs `More {{None}}`, so no single `v`
-- can satisfy `EventuallyValue fuelStamp v`.
@0 fuelStamp : Fuel → Either String Nat
fuelStamp fl = Right (fuelToNat fl)

@0 fuelStamp-eventually : EventuallyEither fuelStamp
fuelStamp-eventually = None , λ fl _ → fuelToNat fl , refl

@0 fuelStamp-not-constant : ∀ v → EventuallyValue fuelStamp v → ⊥
fuelStamp-not-constant v (fl₀ , eq) =
  let e1 : Right (fuelToNat fl₀) ≡ Right v
      e1 = eq fl₀ (fl-refl fl₀)
      e2 : Right (suc (fuelToNat fl₀)) ≡ Right v
      e2 = eq (More {{fl₀}}) (fl-step fl₀)
      e3 : fuelToNat fl₀ ≡ suc (fuelToNat fl₀)
      e3 = cong (λ { (Right n) → n ; (Left _) → zero }) (trans e1 (sym e2))
  in ¬n≡suc (fuelToNat fl₀) e3
  where
    @0 ¬n≡suc : ∀ n → n ≡ suc n → ⊥
    ¬n≡suc (suc n) eq' = ¬n≡suc n (cong (λ { zero → zero ; (suc k) → k }) eq')

------------------------------------------------------------------------
-- 3. `Either` composition combinators

@0 ev-const : ∀ {A : Set} (v : A) → EventuallyEither (λ _ → Right v)
ev-const v = None , λ _ _ → v , refl

@0 ev-val-const : ∀ {A : Set} (v : A) → EventuallyValue (λ _ → Right v) v
ev-val-const v = None , λ _ _ → refl

@0 ev-val-forget : ∀ {A : Set} {m : Fuel → Either String A} {v : A} →
  EventuallyValue m v → EventuallyEither m
ev-val-forget {v = v} (fl₀ , eq) = fl₀ , λ fl le → v , eq fl le

@0 ev-lift-above : ∀ {A : Set} {m : Fuel → Either String A} {fl₀ fl₁} →
  fl₀ ≤Fuel fl₁ →
  (∀ fl → fl₀ ≤Fuel fl → SucceedsAt m fl) →
  (∀ fl → fl₁ ≤Fuel fl → SucceedsAt m fl)
ev-lift-above le h fl le' = h fl (fl-trans le le')

@0 ev-map : ∀ {A B : Set} (f : A → B) {m : Fuel → Either String A} →
  EventuallyEither m → EventuallyEither (λ fl → f <$> m fl)
ev-map f (fl₀ , ok) = fl₀ , λ fl le →
  let (v , eq) = ok fl le
  in f v , trans (cong (f <$>_) eq) refl

@0 ev-ap : ∀ {A B : Set} {mf : Fuel → Either String (A → B)} {ma : Fuel → Either String A} →
  EventuallyEither mf → EventuallyEither ma →
  EventuallyEither (λ fl → mf fl <*> ma fl)
ev-ap {A = A} {B = B} (fl₁ , ok₁) (fl₂ , ok₂) = maxF fl₁ fl₂ , λ fl le →
  let (f , eq₁) = ok₁ fl (fl-trans (fl-maxL fl₁ fl₂) le)
      (a , eq₂) = ok₂ fl (fl-trans (fl-maxR fl₁ fl₂) le)
  in f a , go eq₁ eq₂
  where
    @0 go : ∀ {e₁ : Either String (A → B)} {e₂ : Either String A} {f a} →
      e₁ ≡ Right f → e₂ ≡ Right a → (e₁ <*> e₂) ≡ Right (f a)
    go refl refl = refl

-- Independent monadic sequencing (`m >>= λ _ → n`).
@0 ev-seq : ∀ {A B : Set} {m : Fuel → Either String A} {n : Fuel → Either String B} →
  EventuallyEither m → EventuallyEither n →
  EventuallyEither (λ fl → m fl >>= λ _ → n fl)
ev-seq {A = A} {B = B} (fl₁ , ok₁) (fl₂ , ok₂) = maxF fl₁ fl₂ , λ fl le →
  let (_ , eq₁) = ok₁ fl (fl-trans (fl-maxL fl₁ fl₂) le)
      (b , eq₂) = ok₂ fl (fl-trans (fl-maxR fl₁ fl₂) le)
  in b , go eq₁ eq₂
  where
    @0 go : ∀ {e₁ : Either String A} {e₂ : Either String B} {a b} →
      e₁ ≡ Right a → e₂ ≡ Right b → (e₁ >>= λ _ → e₂) ≡ Right b
    go refl eq₂ = eq₂

-- Dependent monadic sequencing (`m >>= λ a → f fl a`), requiring `EventuallyValue m a`
-- so that the fuel threshold of `f _ a` is fixed across all `fl ≥ maxF fl₁ fl₂`!
@0 ev-bind-val : ∀ {A B : Set} {m : Fuel → Either String A} {f : Fuel → A → Either String B} {a : A} →
  EventuallyValue m a →
  EventuallyEither (λ fl → f fl a) →
  EventuallyEither (λ fl → m fl >>= f fl)
ev-bind-val {A = A} {B = B} {f = f} (fl₁ , eq₁) (fl₂ , ok₂) = maxF fl₁ fl₂ , λ fl le →
  let e1 = eq₁ fl (fl-trans (fl-maxL fl₁ fl₂) le)
      (b , e2) = ok₂ fl (fl-trans (fl-maxR fl₁ fl₂) le)
  in b , go (f fl) e1 e2
  where
    @0 go : ∀ {e : Either String A} (g : A → Either String B) {a b} →
      e ≡ Right a → g a ≡ Right b → (e >>= g) ≡ Right b
    go _ refl eqB = eqB

-- Fuel-independent prefix sequencing (`e >>= f fl`, e.g., `sig ← scopeCheckSignature`).
@0 ev-bind-static : ∀ {A B : Set} {e : Either String A} {f : Fuel → A → Either String B} {a : A} →
  e ≡ Right a →
  EventuallyEither (λ fl → f fl a) →
  EventuallyEither (λ fl → e >>= f fl)
ev-bind-static refl ok = ok

-- Pointwise-dependent sequencing when `f fl a` succeeds uniformly for EVERY `a` returned by `m fl`.
@0 ev-bind-uniform : ∀ {A B : Set} {m : Fuel → Either String A} {f : Fuel → A → Either String B} →
  EventuallyEither m →
  Σ[ fl₂ ∈ Fuel ] (∀ fl a → fl₂ ≤Fuel fl → m fl ≡ Right a → SucceedsAt (λ fl' → f fl' a) fl) →
  EventuallyEither (λ fl → m fl >>= f fl)
ev-bind-uniform {A = A} {B = B} {f = f} (fl₁ , ok₁) (fl₂ , ok₂) = maxF fl₁ fl₂ , λ fl le →
  let (a , eq₁) = ok₁ fl (fl-trans (fl-maxL fl₁ fl₂) le)
      (b , eq₂) = ok₂ fl a (fl-trans (fl-maxR fl₁ fl₂) le) eq₁
  in b , go (f fl) eq₁ eq₂
  where
    @0 go : ∀ {e : Either String A} (g : A → Either String B) {a b} →
      e ≡ Right a → g a ≡ Right b → (e >>= g) ≡ Right b
    go _ refl eqB = eqB

------------------------------------------------------------------------
-- 4. Bridge to `CheckerCompleteness` and `TCM` eventual-success combinators

module InSig {{@0 globals : Globals}} {{@0 sig : Signature}} where
  open CC {{globals}} {{sig}}

  @0 to≤F : ∀ {f₁ f₂} → f₁ ≤Fuel f₂ → f₁ ≤F f₂
  to≤F flNone     = FLeNone
  to≤F (flMore p) = FLeMore (to≤F p)

  @0 from≤F : ∀ {f₁ f₂} → f₁ ≤F f₂ → f₁ ≤Fuel f₂
  from≤F FLeNone     = flNone
  from≤F (FLeMore p) = flMore (from≤F p)

  -- Convert `CheckerCompleteness.EventuallyOk` to `EventuallyEither`.
  @0 evOk-to-either : ∀ {A : Set} {rs : Singleton sig} {m : Fuel → TCM A} →
    EventuallyOk rs m →
    EventuallyEither (λ fl → runTCM (m fl) (MkTCEnv rs fl))
  evOk-to-either (fl₀ , ok) = fl₀ , λ fl le → ok fl (to≤F le)

  -- Convert `EventuallyEither` back to `CheckerCompleteness.EventuallyOk`.
  @0 either-to-evOk : ∀ {A : Set} {rs : Singleton sig} {m : Fuel → TCM A} →
    EventuallyEither (λ fl → runTCM (m fl) (MkTCEnv rs fl)) →
    EventuallyOk rs m
  either-to-evOk (fl₀ , ok) = fl₀ , λ fl le → ok fl (from≤F le)

  -- Convert `EventuallyOkGen` (independent env & rec fuel) to diagonal `EventuallyOk`.
  @0 evGen-to-evOk : ∀ {A : Set} {rs : Singleton sig} {m : Fuel → TCM A} →
    EventuallyOkGen rs m → EventuallyOk rs m
  evGen-to-evOk (fl₀ , ok) = fl₀ , λ fl le → ok fl fl le le

  -- `TCM` eventual-success combinators (for fuel-independent `TCM` actions reading `tcFuel` from `TCEnv`).
  @0 EvTCM : ∀ {A : Set} → Singleton sig → TCM A → Set
  EvTCM rs m = EventuallyOk rs (λ _ → m)

  @0 evTCM-return : ∀ {A : Set} {rs : Singleton sig} (v : A) → EvTCM rs (return v)
  evTCM-return v = None , λ _ _ → v , refl

  @0 evTCM-map : ∀ {A B : Set} {rs : Singleton sig} (f : A → B) {m : TCM A} →
    EvTCM rs m → EvTCM rs (f <$> m)
  evTCM-map f {m = m} (fl₀ , ok) = fl₀ , λ fl le → tcmOk-fmap f {m = m} (ok fl le)

  @0 evTCM-ap : ∀ {A B : Set} {rs : Singleton sig} {mf : TCM (A → B)} {ma : TCM A} →
    EvTCM rs mf → EvTCM rs ma → EvTCM rs (mf <*> ma)
  evTCM-ap {rs = rs} {mf = MkTCM gf} {ma = MkTCM ga} (fl₁ , ok₁) (fl₂ , ok₂) =
    maxFuel fl₁ fl₂ , λ fl le →
      go (ok₁ fl (fLe-trans (fLe-maxL fl₁ fl₂) le)) (ok₂ fl (fLe-trans (fLe-maxR fl₁ fl₂) le))
    where
      @0 go : ∀ {env} → TCMOk env (MkTCM gf) → TCMOk env (MkTCM ga) → TCMOk env (MkTCM gf <*> MkTCM ga)
      go {env = env} (f , eq₁) (a , eq₂) with gf env | eq₁ | ga env | eq₂
      ... | Right _ | refl | Right _ | refl = f a , refl

  @0 evTCM-bind-const : ∀ {A B : Set} {rs : Singleton sig} {m : TCM A} {f : A → TCM B} →
    EvTCM rs m →
    (Σ[ fl₂ ∈ Fuel ] (∀ fl (a : A) → fl₂ ≤F fl → runTCM m (MkTCEnv rs fl) ≡ Right a → TCMOk (MkTCEnv rs fl) (f a))) →
    EvTCM rs (m >>= f)
  evTCM-bind-const {rs = rs} {m = m} {f = f} (fl₁ , ok₁) (fl₂ , ok₂) =
    maxFuel fl₁ fl₂ , λ fl le →
      let (a , eq₁) = ok₁ fl (fLe-trans (fLe-maxL fl₁ fl₂) le)
          (b , eq₂) = ok₂ fl a (fLe-trans (fLe-maxR fl₁ fl₂) le) eq₁
      in b , either-right eq₁ eq₂

  -- Dependent `TCM` sequencing when `m` returns the exact same value `a` at all `fl`.
  @0 evTCM-bind-exact : ∀ {A B : Set} {rs : Singleton sig} {m : TCM A} {f : A → TCM B} {a : A} →
    (∀ fl → runTCM m (MkTCEnv rs fl) ≡ Right a) →
    EvTCM rs (f a) →
    EvTCM rs (m >>= f)
  evTCM-bind-exact eqM (fl₀ , okF) =
    fl₀ , λ fl le →
      let (b , eqF) = okF fl le
      in b , either-right (eqM fl) eqF

  -- `ifDec` true-branch combinator for `TCM`.
  @0 evTCM-ifDec-true :
    ∀ {A : Set} {rs : Singleton sig} {b : Bool} (dec : Reflects (b ≡ True) (b == True))
    {t : {{@0 _ : b ≡ True}} → TCM A} {f : TCM A} →
    (p : b ≡ True) →
    EvTCM rs (t {{p}}) →
    EvTCM rs (ifDec (((b == True) ⟨ dec ⟩)) t f)
  evTCM-ifDec-true {b = True} refl refl ok = ok

  -- `ifDec` false-branch permanent rejection for `TCM`.
  @0 tcm-ifDec-false :
    ∀ {A : Set} {b : Bool} (dec : Reflects (b ≡ True) (b == True))
    {t : {{@0 _ : b ≡ True}} → TCM A} {err : String} →
    b ≡ False →
    ∀ env → runTCM (ifDec (((b == True) ⟨ dec ⟩)) t (tcError err)) env ≡ Left err
  tcm-ifDec-false {b = False} _ refl _ = refl
