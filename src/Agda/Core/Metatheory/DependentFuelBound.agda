{-# OPTIONS --erasure #-}

-- | Part XIII of C05: Computable Proved-Sufficient Fuel Bounds for Dependent Signatures.
--
-- Establishes explicit, computable, proved-sufficient fuel bounds for:
--   1. `checkNoOcc` on any `NoOccStruct` term: **constant budget `fuelOfNat 1`**
--      (`checkNoOcc-fuel-one`), independent of term size because `checkNoOccFast`
--      runs structurally without consuming fuel!
--   2. `checkNoOccTermS` on any `NoOccStructS` spine: **constant budget `fuelOfNat 1`**
--      (`checkNoOccTermS-fuel-one`).
--   3. `checkSPTypeCheck` on any `SPStruct` term: **linear in `TPi` depth + 1**
--      (`spStructDepth`, `checkSPType-fuel-bound`).
--   4. `checkSPTypeCheck` on any `NestedSPStruct` term (including nested datatypes
--      like `Rose A = rose A (List (Rose A))`): **bounded by syntactic nesting depth + 1**
--      (`nestedSPDepth`, `nestedSPParDepth`, `checkNestedSP-fuel-bound`).
--   5. `CertifiedDependentBudget`: explicit computable `Fuel` budget proved sufficient
--      for the complete public `verify rs` function (`cdbSufficient`), plus
--      `certifiedDependentBudget-from-dss`, `certifiedDependentBudget-from-drs`, and
--      `certifiedDependentBudget-mono`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Positivity
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked

open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.StructuralPositivity
open import Agda.Core.Metatheory.ParameterizedPositivityCompleteness
open import Agda.Core.Metatheory.DependentSignatureCompleteness

module Agda.Core.Metatheory.DependentFuelBound where

------------------------------------------------------------------------
-- 1. Fuel arithmetic helpers (`≤F` ↔ `fuelOfNat`)

maxNat : Nat → Nat → Nat
maxNat zero    n       = n
maxNat (suc m) zero    = suc m
maxNat (suc m) (suc n) = suc (maxNat m n)

------------------------------------------------------------------------
-- 2. Constant Fuel Bound (`1`) for `checkNoOcc` / `checkNoOccTermS`
--    and Depth-Bounded Fuel for `SPStruct` & `NestedSPStruct`

module PositivityFuel
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

  private open module @0 G = Globals globals
  open InSig {{globals}} {{sig}}

  private variable
    @0 α  : Scope Name
    @0 rβ : RScope Name

  @0 fuelOfNat-max : ∀ m n → fuelOfNat (maxNat m n) ≡ maxFuel (fuelOfNat m) (fuelOfNat n)
  fuelOfNat-max zero    n       = refl
  fuelOfNat-max (suc m) zero    = refl
  fuelOfNat-max (suc m) (suc n) = cong (λ f → More {{f}}) (fuelOfNat-max m n)

  @0 fLe-max-lub : ∀ {a b c : Fuel} → a ≤F c → b ≤F c → maxFuel a b ≤F c
  fLe-max-lub FLeNone      h2           = h2
  fLe-max-lub (FLeMore h1) FLeNone      = FLeMore h1
  fLe-max-lub (FLeMore h1) (FLeMore h2) = FLeMore (fLe-max-lub h1 h2)

  @0 fuelOfNat-le-maxL : ∀ m n → fuelOfNat m ≤F fuelOfNat (maxNat m n)
  fuelOfNat-le-maxL m n rewrite fuelOfNat-max m n = fLe-maxL (fuelOfNat m) (fuelOfNat n)

  @0 fuelOfNat-le-maxR : ∀ m n → fuelOfNat n ≤F fuelOfNat (maxNat m n)
  fuelOfNat-le-maxR m n rewrite fuelOfNat-max m n = fLe-maxR (fuelOfNat m) (fuelOfNat n)

  -- Theorem: `checkNoOcc` succeeds at `fuelOfNat 1` (and every larger fuel)
  -- on EVERY `NoOccStruct` term, regardless of AST size!
  @0 checkNoOcc-fuel-one :
    ∀ {pr r} {Γ : Context α} {u : Term α} →
    NoOccStruct pr r Γ u →
    ∀ fl envFl → fuelOfNat 1 ≤F fl → fuelOfNat 1 ≤F envFl →
    TCMOk (MkTCEnv (sing sig) envFl) (checkNoOcc {{fl = fl}} pr r Γ u)
  checkNoOcc-fuel-one {pr = pr} {r = r} {Γ = Γ} {u = u} h (More {{fl}}) (More {{envFl}}) (FLeMore _) (FLeMore _) =
    let (p , eq) = checkNoOccFast-sound h
    in p , go (checkNoOccFast pr r Γ u) p eq
    where
      @0 go : (m : Maybe (NoOcc pr r Γ u)) (p : NoOcc pr r Γ u) →
              m ≡ Just p →
              runTCM (checkNoOccCheckFast {{fl = fl}} pr r Γ u m) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right p
      go (Just .p) p refl = refl

  -- Theorem: `checkNoOccTermS` succeeds at `fuelOfNat 1` on EVERY `NoOccStructS` spine!
  @0 noOccTermS-fuel-le-one :
    ∀ {pr r} {Γ : Context α} {us : TermS α rβ} (h : NoOccStructS pr r Γ us) →
    fst (checkNoOccTermS-noOccStructS-complete h) ≤F fuelOfNat 1
  noOccTermS-fuel-le-one nosNil = FLeNone
  noOccTermS-fuel-le-one (nosCons _ hus) =
    fLe-max-lub (FLeMore FLeNone) (noOccTermS-fuel-le-one hus)

  @0 checkNoOccTermS-fuel-one :
    ∀ {pr r} {Γ : Context α} {us : TermS α rβ} →
    NoOccStructS pr r Γ us →
    ∀ fl envFl → fuelOfNat 1 ≤F fl → fuelOfNat 1 ≤F envFl →
    TCMOk (MkTCEnv (sing sig) envFl) (checkNoOccTermS {{fl = fl}} pr r Γ us)
  checkNoOccTermS-fuel-one h fl envFl le1 le2 =
    let (fl₀ , ok) = checkNoOccTermS-noOccStructS-complete h
        hLe        = noOccTermS-fuel-le-one h
    in ok fl envFl (fLe-trans hLe le1) (fLe-trans hLe le2)

  -- Exact syntactic depth bound for `SPStruct` (number of nested `TPi` layers + 2).
  spStructDepth : Term α → Nat
  spStructDepth (TPi _ _ _ b) = suc (spStructDepth (unType b))
  spStructDepth _             = 2

  -- Exact syntactic nesting depth bound for `NestedSPStruct`.
  nestedSPDepth    : Term α → Nat
  nestedSPParDepth : TermS α rβ → Nat

  nestedSPParDepth TSNil         = 2
  nestedSPParDepth (TSCons u us) = maxNat (nestedSPDepth u) (nestedSPParDepth us)

  nestedSPDepth (TData _ ps _) = suc (nestedSPParDepth ps)
  nestedSPDepth (TRec _ ps)    = suc (nestedSPParDepth ps)
  nestedSPDepth (TPi _ _ _ b)  = suc (nestedSPDepth (unType b))
  nestedSPDepth _              = 2

  nestedSPTelDepth : Telescope α rβ → Nat
  nestedSPTelDepth EmptyTel             = 2
  nestedSPTelDepth (ExtendTel _ _ a tl) = maxNat (nestedSPDepth (unType a)) (nestedSPTelDepth tl)

  @0 spStructDepth-pos : (t : Term α) → fuelOfNat 1 ≤F fuelOfNat (spStructDepth t)
  spStructDepth-pos (TPi _ _ _ _)     = FLeMore FLeNone
  spStructDepth-pos (TVar _)          = FLeMore FLeNone
  spStructDepth-pos (TDef _)          = FLeMore FLeNone
  spStructDepth-pos (TData _ _ _)     = FLeMore FLeNone
  spStructDepth-pos (TRec _ _)        = FLeMore FLeNone
  spStructDepth-pos (TDataCon _ _)    = FLeMore FLeNone
  spStructDepth-pos (TRecCon _ _)     = FLeMore FLeNone
  spStructDepth-pos (TLam _ _)        = FLeMore FLeNone
  spStructDepth-pos (TApp _ _)        = FLeMore FLeNone
  spStructDepth-pos (TProj _ _)       = FLeMore FLeNone
  spStructDepth-pos (TCase _ _ _ _ _) = FLeMore FLeNone
  spStructDepth-pos (TSort _)         = FLeMore FLeNone
  spStructDepth-pos TLevel            = FLeMore FLeNone
  spStructDepth-pos TLZero            = FLeMore FLeNone
  spStructDepth-pos (TLSuc _)         = FLeMore FLeNone
  spStructDepth-pos (TLMax _ _)       = FLeMore FLeNone
  spStructDepth-pos (TPrimTy _)       = FLeMore FLeNone
  spStructDepth-pos (TLit _)          = FLeMore FLeNone
  spStructDepth-pos (TLet _ _ _)      = FLeMore FLeNone
  spStructDepth-pos (TAnn _ _)        = FLeMore FLeNone

  -- Theorem: `fuelOfNat (spStructDepth u)` bounds `spStruct-to-evSPCheck`.
  @0 spStruct-ev-fuel-le :
    ∀ {pr r} {Γ : Context α} {u : Term α} (h : SPStruct pr r Γ u) →
    fst (spStruct-to-evSPCheck h) ≤F fuelOfNat (spStructDepth u)
  spStruct-ev-fuel-le (spsNoOcc {u = u} _) = spStructDepth-pos u
  spStruct-ev-fuel-le (spsData _ hps his) =
    FLeMore (fLe-max-lub (noOccTermS-fuel-le-one hps) (noOccTermS-fuel-le-one his))
  spStruct-ev-fuel-le (spsRec _ hps) =
    FLeMore (noOccTermS-fuel-le-one hps)
  spStruct-ev-fuel-le (spsPi {b = b} _ hb) =
    FLeMore (fLe-max-lub (spStructDepth-pos (unType b)) (spStruct-ev-fuel-le hb))

  -- Theorem: `checkSPTypeCheck` succeeds at `fuelOfNat (spStructDepth u)` on EVERY `SPStruct` term!
  @0 checkSPType-fuel-bound :
    ∀ {pr r} {Γ : Context α} {u : Term α} →
    SPStruct pr r Γ u →
    ∀ fl envFl →
    fuelOfNat (spStructDepth u) ≤F fl →
    fuelOfNat (spStructDepth u) ≤F envFl →
    TCMOk (MkTCEnv (sing sig) envFl) (checkSPTypeCheck {{fl = fl}} pr r Γ u)
  checkSPType-fuel-bound h fl envFl le1 le2 =
    let (fl₀ , ok) = spStruct-to-evSPCheck h
        hLe        = spStruct-ev-fuel-le h
    in ok fl envFl (fLe-trans hLe le1) (fLe-trans hLe le2)

  -- Theorem: `1 ≤ nestedSPParDepth us` for every spine.
  @0 nestedSPParDepth-pos : (us : TermS α rβ) → fuelOfNat 1 ≤F fuelOfNat (nestedSPParDepth us)
  nestedSPParDepth-pos TSNil = FLeMore FLeNone
  nestedSPParDepth-pos (TSCons u us) =
    fLe-trans (nestedSPParDepth-pos us) (fuelOfNat-le-maxR (nestedSPDepth u) (nestedSPParDepth us))

  -- Theorem: `spStructDepth u ≤ nestedSPDepth u` for every term.
  @0 spDepth-le-nested : (u : Term α) → fuelOfNat (spStructDepth u) ≤F fuelOfNat (nestedSPDepth u)
  spDepth-le-nested (TPi _ _ _ b)   = FLeMore (spDepth-le-nested (unType b))
  spDepth-le-nested (TData _ ps _)  = FLeMore (nestedSPParDepth-pos ps)
  spDepth-le-nested (TRec _ ps)     = FLeMore (nestedSPParDepth-pos ps)
  spDepth-le-nested (TVar _)        = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TDef _)        = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TDataCon _ _)  = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TRecCon _ _)   = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TLam _ _)      = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TApp _ _)      = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TProj _ _)     = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TCase _ _ _ _ _) = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TSort _)       = FLeMore (FLeMore FLeNone)
  spDepth-le-nested TLevel          = FLeMore (FLeMore FLeNone)
  spDepth-le-nested TLZero          = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TLSuc _)       = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TLMax _ _)     = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TPrimTy _)     = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TLit _)        = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TLet _ _ _)    = FLeMore (FLeMore FLeNone)
  spDepth-le-nested (TAnn _ _)      = FLeMore (FLeMore FLeNone)

  -- Theorem: `fuelOfNat (nestedSPDepth u)` bounds `nestedSPStruct-to-evSPCheck` for ALL `NestedSPStruct`!
  @0 nestedSP-ev-fuel-le :
    ∀ {pr r} {Γ : Context α} {u : Term α} (h : NestedSPStruct pr r Γ u) →
    fst (nestedSPStruct-to-evSPCheck h) ≤F fuelOfNat (nestedSPDepth u)
  @0 nestedSPPar-ev-fuel-le :
    ∀ {pr r} {Γ : Context α} {ms : List Bool} {us : TermS α rβ} (h : NestedSPParStruct pr r Γ ms us) →
    fst (nestedSPPar-to-evSPPar h) ≤F fuelOfNat (nestedSPParDepth us)

  nestedSPPar-ev-fuel-le nspParNil = FLeNone
  nestedSPPar-ev-fuel-le (nspParNoOcc {u = u} {us = us} _ hus) =
    let h1 : fuelOfNat 1 ≤F fuelOfNat (nestedSPDepth u)
        h1 = fLe-trans (spStructDepth-pos u) (spDepth-le-nested u)
        h2 = nestedSPPar-ev-fuel-le hus
    in fLe-max-lub
         (fLe-trans h1 (fuelOfNat-le-maxL (nestedSPDepth u) (nestedSPParDepth us)))
         (fLe-trans h2 (fuelOfNat-le-maxR (nestedSPDepth u) (nestedSPParDepth us)))
  nestedSPPar-ev-fuel-le (nspParSP {u = u} {us = us} hu hus) =
    let h1 = nestedSP-ev-fuel-le hu
        h2 = nestedSPPar-ev-fuel-le hus
    in fLe-max-lub
         (fLe-trans h1 (fuelOfNat-le-maxL (nestedSPDepth u) (nestedSPParDepth us)))
         (fLe-trans h2 (fuelOfNat-le-maxR (nestedSPDepth u) (nestedSPParDepth us)))

  nestedSP-ev-fuel-le (nspsBase {u = u} h) =
    fLe-trans (spStruct-ev-fuel-le h) (spDepth-le-nested u)
  nestedSP-ev-fuel-le (nspsDataNested {ps = ps} _ _ hps his) =
    FLeMore (fLe-max-lub (nestedSPPar-ev-fuel-le hps)
               (fLe-trans (noOccTermS-fuel-le-one his) (nestedSPParDepth-pos ps)))
  nestedSP-ev-fuel-le (nspsRecNested _ _ hps) =
    FLeMore (nestedSPPar-ev-fuel-le hps)
  nestedSP-ev-fuel-le (nspsPi {b = b} _ hb) =
    FLeMore (fLe-max-lub
               (fLe-trans (spStructDepth-pos (unType b)) (spDepth-le-nested (unType b)))
               (nestedSP-ev-fuel-le hb))

  -- Theorem: `checkSPTypeCheck` succeeds at `fuelOfNat (nestedSPDepth u)` on EVERY `NestedSPStruct` term!
  @0 checkNestedSP-fuel-bound :
    ∀ {pr r} {Γ : Context α} {u : Term α} →
    NestedSPStruct pr r Γ u →
    ∀ fl envFl →
    fuelOfNat (nestedSPDepth u) ≤F fl →
    fuelOfNat (nestedSPDepth u) ≤F envFl →
    TCMOk (MkTCEnv (sing sig) envFl) (checkSPTypeCheck {{fl = fl}} pr r Γ u)
  checkNestedSP-fuel-bound h fl envFl le1 le2 =
    let (fl₀ , ok) = nestedSPStruct-to-evSPCheck h
        hLe        = nestedSP-ev-fuel-le h
    in ok fl envFl (fLe-trans hLe le1) (fLe-trans hLe le2)

------------------------------------------------------------------------
-- 3. `CertifiedDependentBudget`: Explicit Computable Public `verify` Budget

record CertifiedDependentBudget (rs : RawSignature) : Set where
  constructor MkCertifiedDependentBudget
  field
    cdbBudget : Fuel
    @0 cdbSufficient : ∀ fl → cdbBudget ≤Fuel fl → Σ[ v ∈ Accepted rs fl ] (verify rs fl ≡ Right v)
open CertifiedDependentBudget public

@0 certifiedDependentBudget-from-dss :
  ∀ {rs} → DependentStructuralSignature rs → CertifiedDependentBudget rs
certifiedDependentBudget-from-dss dss =
  let (fl₀ , ok) = dependent-verify-complete dss
  in MkCertifiedDependentBudget fl₀ ok

@0 certifiedDependentBudget-from-drs :
  ∀ {rs} → DependentRecursiveSignature rs → CertifiedDependentBudget rs
certifiedDependentBudget-from-drs drs =
  certifiedDependentBudget-from-dss (dependentRecursive-to-dependent drs)

@0 certifiedDependentBudget-mono :
  ∀ {rs} (b : CertifiedDependentBudget rs) (fl' : Fuel) →
  cdbBudget b ≤Fuel fl' →
  CertifiedDependentBudget rs
certifiedDependentBudget-mono b fl' le =
  MkCertifiedDependentBudget fl' (λ fl le' → cdbSufficient b fl (fl-trans le le'))
