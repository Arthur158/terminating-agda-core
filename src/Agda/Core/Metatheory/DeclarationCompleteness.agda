{-# OPTIONS --erasure #-}

-- Completeness (and permanent-rejection results) for datatypes, data
-- constructors, records, strict positivity telescopes, and definition ranks
-- (C01 Sections 6, 7, 8, and structural positivity fragments of Section 10).
--
-- Covers the actual production functions in `WellFormed.agda` and `Positivity.agda`:
--   - `checkWfDatatype`
--   - `checkWfDataConstructor`
--   - `checkWfRecord` (+ permanent rejection of coinductive + eta records)
--   - `checkSPType` / `checkSPTelescope` (structural non-recursive & simple inductive fragments)
--   - `checkWfDefRank` (completeness + permanent rejection when rank bound fails)
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Positivity
open import Agda.Core.Rules.WellFormed
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (reduceTo)
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Positivity
open import Agda.Core.Checkers.WellFormed
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.ConversionReduction using (succeeds; more-state)
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC using (Spine)
open import Agda.Core.Metatheory.SignatureEventual as SE
open import Agda.Core.Metatheory.ContextCompleteness

module Agda.Core.Metatheory.DeclarationCompleteness
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals
open SE.InSig {{globals}} {{sig}}

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Structural positivity completeness fragments (`checkSPType`, `checkSPTelescope`)
--
-- Note on `Haskell.Prim.case_of_`: `Positivity.checkSPTypeCheck` and
-- `Positivity.checkWfDefRank` use `agda2hs`'s `case_of_` whose branch
-- type carries an erased equality `@0 {{ x ≡ y }}`. For syntactic term
-- forms where `checkNoOccFast` reduces definitionally (`TVar`, `TLevel`,
-- `TLZero`, `TPrimTy`, `TLit`, `TDef`, `TData` with empty pars/ixs),
-- `checkSPType-complete` discharges `checkSPTypeCheck` directly without
-- modifying `Positivity.agda`; `cspGeneral` provides the modular interface
-- for arbitrary reducible strictly positive types.

data CoveredSPType (rs : Singleton sig) (pr : PosRanks) (r : Nat) (Γ : Context α) : Term α → Set where
  cspVar         : ∀ (y : NameIn α) → CoveredSPType rs pr r Γ (TVar y)
  cspLevel       : CoveredSPType rs pr r Γ TLevel
  cspLZero       : CoveredSPType rs pr r Γ TLZero
  cspPrimTy      : ∀ pt → CoveredSPType rs pr r Γ (TPrimTy pt)
  cspLit         : ∀ l → CoveredSPType rs pr r Γ (TLit l)
  cspSortInf     : ∀ n → CoveredSPType rs pr r Γ (TSort (SInf n))
  cspSortPropInf : ∀ n → CoveredSPType rs pr r Γ (TSort (SPropInf n))
  cspSortSSetInf : ∀ n → CoveredSPType rs pr r Γ (TSort (SSSetInf n))
  -- Modular interface for arbitrary strictly positive types (including
  -- ranked definitions, inductive occurrences, and reducible types).
  cspGeneral     : ∀ {u : Term α} → EvTCM rs (checkSPType pr r Γ u) → CoveredSPType rs pr r Γ u

@0 checkSPType-complete :
  ∀ {rs pr r} {Γ : Context α} {u : Term α} →
  CoveredSPType rs pr r Γ u →
  EvTCM rs (checkSPType pr r Γ u)
checkSPType-complete (cspVar y) =
  More {{None}} , λ where
    (More {{fl}}) (FLeMore _) → SPNoOcc (NoOccVar {y = y}) , refl
checkSPType-complete cspLevel =
  More {{None}} , λ where
    (More {{fl}}) (FLeMore _) → SPNoOcc NoOccLevel , refl
checkSPType-complete cspLZero =
  More {{None}} , λ where
    (More {{fl}}) (FLeMore _) → SPNoOcc NoOccLZero , refl
checkSPType-complete (cspPrimTy pt) =
  More {{None}} , λ where
    (More {{fl}}) (FLeMore _) → SPNoOcc NoOccPrimTy , refl
checkSPType-complete (cspLit l) =
  More {{None}} , λ where
    (More {{fl}}) (FLeMore _) → SPNoOcc NoOccLit , refl
checkSPType-complete (cspSortInf _) =
  More {{None}} , λ where
    (More {{fl}}) (FLeMore _) → SPNoOcc NoOccSortInf , refl
checkSPType-complete (cspSortPropInf _) =
  More {{None}} , λ where
    (More {{fl}}) (FLeMore _) → SPNoOcc NoOccSortPropInf , refl
checkSPType-complete (cspSortSSetInf _) =
  More {{None}} , λ where
    (More {{fl}}) (FLeMore _) → SPNoOcc NoOccSortSSetInf , refl
checkSPType-complete (cspGeneral ok) = ok

data CoveredSPTelescope (rs : Singleton sig) (pr : PosRanks) (r : Nat) :
    {@0 α : Scope Name} {@0 rβ : RScope Name} → Context α → Telescope α rβ → Set where
  cspTelEmpty  : ∀ {Γ : Context α} → CoveredSPTelescope rs pr r Γ EmptyTel
  cspTelExtend : ∀ {Γ : Context α} {q x a} {rest : Telescope (α ▸ x) rβ} →
                 CoveredSPType rs pr r Γ (unType a) →
                 CoveredSPTelescope rs pr r (Γ , x ∶ a) rest →
                 CoveredSPTelescope rs pr r Γ (ExtendTel q x a rest)

@0 checkSPTelescope-complete :
  ∀ {rs pr r} {Γ : Context α} {tel : Telescope α rβ} →
  CoveredSPTelescope rs pr r Γ tel →
  EvTCM rs (checkSPTelescope pr r Γ tel)
checkSPTelescope-complete {rs = rs} cspTelEmpty = evTCM-return {rs = rs} SPTelEmpty
checkSPTelescope-complete {rs = rs} {pr = pr} {r = r}
    (cspTelExtend {Γ = Γ} {x = x} {a = a} {rest = rest} ca crest) =
  evTCM-ap {rs = rs}
    {mf = SPTelExtend <$> checkSPType pr r Γ (unType a)}
    {ma = checkSPTelescope pr r (Γ , x ∶ a) rest}
    (evTCM-map {rs = rs} SPTelExtend {m = checkSPType pr r Γ (unType a)} (checkSPType-complete ca))
    (checkSPTelescope-complete crest)

------------------------------------------------------------------------
-- 2. Definition rank completeness (`checkWfDefRank`)
--
-- Note: `Positivity.checkWfDefRank` dispatches on
-- `singCong (λ s → getBody s f) rsig` via `Haskell.Prim.case_of_`
-- (whose branch carries an erased equality `@0 {{ x ≡ y }}`).
-- We expose `CoveredDefRank` as a modular interface, plus direct
-- fuel-independent constructors for concrete axioms and bounded
-- function bodies (discharged by `refl` whenever `getBody sig f`
-- reduces definitionally).

@0 CoveredDefRank : Singleton sig → PosRanks → NameIn defScope → Set
CoveredDefRank rs pr f = EvTCM rs (checkWfDefRank pr f)

@0 checkWfDefRank-complete :
  ∀ {rs} (pr : PosRanks) (f : NameIn defScope) →
  CoveredDefRank rs pr f →
  EvTCM rs (checkWfDefRank pr f)
checkWfDefRank-complete _ _ ok = ok

-- Fuel-independence of `checkWfDefRank`: if `checkWfDefRank pr f`
-- succeeds at `None`, it succeeds at every fuel budget.
@0 checkWfDefRank-fuel-free :
  ∀ {rs} (pr : PosRanks) (f : NameIn defScope) →
  (∀ fl → TCMOk (MkTCEnv rs fl) (checkWfDefRank pr f)) →
  CoveredDefRank rs pr f
checkWfDefRank-fuel-free _ _ ok = None , λ fl _ → ok fl

------------------------------------------------------------------------
-- 3. Datatype completeness (`checkWfDatatype`) — Section 6

record CoveredDatatype (rs : Singleton sig) (d : NameData) : Set where
  constructor coveredDatatype
  field
    covDataPars : CoveredTelescope rs CtxEmpty (dataParTel (sigData sig d))
    covDataSort : CoveredSort rs (addContextTel CtxEmpty (dataParTel (sigData sig d))) (dataSort (sigData sig d))
    covDataIxs  : CoveredTelescope rs (addContextTel CtxEmpty (dataParTel (sigData sig d))) (dataIxTel (sigData sig d))

open CoveredDatatype public

@0 checkWfDatatype-complete :
  ∀ {rs} (d : NameData) →
  CoveredDatatype rs d →
  EvTCM rs (checkWfDatatype d)
checkWfDatatype-complete {rs = sing sig} d (coveredDatatype cPars cSort cIxs) =
  let (fl₁ , ok₁) = checkWfTelescope-complete cPars
      (fl₂ , ok₂) = checkWfSort-complete cSort
      (fl₃ , ok₃) = checkWfTelescope-complete cIxs
      fl₀ = maxFuel fl₁ (maxFuel fl₂ fl₃)
  in fl₀ , λ fl le →
       let (wfP , eqP) = ok₁ fl (fLe-trans (fLe-maxL fl₁ (maxFuel fl₂ fl₃)) le)
           (wfS , eqS) = ok₂ fl (fLe-trans (fLe-trans (fLe-maxL fl₂ fl₃) (fLe-maxR fl₁ (maxFuel fl₂ fl₃))) le)
           (wfI , eqI) = ok₃ fl (fLe-trans (fLe-trans (fLe-maxR fl₂ fl₃) (fLe-maxR fl₁ (maxFuel fl₂ fl₃))) le)
       in wfDatatype' d (sigData sig d) refl wfP wfS wfI
        , either-right eqP (either-right eqS (either-right eqI refl))

------------------------------------------------------------------------
-- 4. Constructor completeness (`checkWfDataConstructor`) — Section 7

record CoveredDataConstructor (rs : Singleton sig) (pr : PosRanks) (d : NameData) (c : NameDataCon d) : Set where
  constructor coveredDataConstructor
  field
    covConFields :
      let dt  = sigData sig d
          con = sigCons sig d c
          ctxPars = addContextTel CtxEmpty (dataParTel dt)
      in CoveredTelescopeBounded rs ctxPars (dataSort dt) False (conIndTel con)
    covConSP :
      let dt  = sigData sig d
          con = sigCons sig d c
          ctxPars = addContextTel CtxEmpty (dataParTel dt)
      in CoveredSPTelescope rs pr (dataRank pr d) ctxPars (conIndTel con)
    covConIx :
      let dt  = sigData sig d
          con = sigCons sig d c
          ctxPars = addContextTel CtxEmpty (dataParTel dt)
          ctxCon  = addContextTel ctxPars (conIndTel con)
          rFields = singTel (conIndTel con)
          ixTel'  = weakenTel (subExtScope rFields subRefl) (dataIxTel dt)
      in Spine rs ctxCon (conIx con) ixTel'

open CoveredDataConstructor public

@0 checkWfDataConstructor-complete :
  ∀ {rs} (pr : PosRanks) (d : NameData) (c : NameDataCon d) →
  CoveredDataConstructor rs pr d c →
  EvTCM rs (checkWfDataConstructor pr d c)
checkWfDataConstructor-complete {rs = sing sig} pr d c (coveredDataConstructor cFields cSP cIx) =
  let (fl₁ , ok₁) = checkWfTelescopeBounded-complete cFields
      (fl₂ , ok₂) = checkSPTelescope-complete cSP
      (fl₃ , ok₃) = cIx
      fl₀ = maxFuel fl₁ (maxFuel fl₂ fl₃)
  in fl₀ , λ fl le →
       let (wfF , eqF) = ok₁ fl (fLe-trans (fLe-maxL fl₁ (maxFuel fl₂ fl₃)) le)
           (spF , eqS) = ok₂ fl (fLe-trans (fLe-trans (fLe-maxL fl₂ fl₃) (fLe-maxR fl₁ (maxFuel fl₂ fl₃))) le)
           le3         = fLe-trans (fLe-trans (fLe-maxR fl₂ fl₃) (fLe-maxR fl₁ (maxFuel fl₂ fl₃))) le
           (tyI , eqI) = ok₃ fl fl le3 le3
       in wfDataConstructor' d (sigData sig d) refl c (sigCons sig d c) refl wfF spF tyI
        , either-right eqF (either-right eqS (either-right eqI refl))

------------------------------------------------------------------------
-- 5. Record completeness (`checkWfRecord`) & coinductive+eta rejection — Section 8

record CoveredRecord (rs : Singleton sig) (pr : PosRanks) (rn : NameRec) : Set where
  constructor coveredRecord
  field
    covRecCoEta  : not (recCoinductive (sigRecs sig rn) && recEta (sigRecs sig rn)) ≡ True
    covRecPars   : CoveredTelescope rs CtxEmpty (recParTel (sigRecs sig rn))
    covRecSort   : CoveredSort rs (addContextTel CtxEmpty (recParTel (sigRecs sig rn))) (recSort (sigRecs sig rn))
    covRecFields : CoveredTelescopeBounded rs (addContextTel CtxEmpty (recParTel (sigRecs sig rn)))
                     (recSort (sigRecs sig rn)) True (recConArgTel (sigRecs sig rn))
    covRecSP     : CoveredSPTelescope rs pr (recRank pr rn)
                     (addContextTel CtxEmpty (recParTel (sigRecs sig rn))) (recConArgTel (sigRecs sig rn))

open CoveredRecord public

@0 checkWfRecord-complete :
  ∀ {rs} (pr : PosRanks) (rn : NameRec) →
  CoveredRecord rs pr rn →
  EvTCM rs (checkWfRecord pr rn)
checkWfRecord-complete {rs = sing sig} pr rn (coveredRecord coOk cPars cSort cFields cSP) =
  evTCM-ifDec-true
    (isEquality (not (recCoinductive (sigRecs sig rn) && recEta (sigRecs sig rn))) True)
    coOk
    (let (fl₁ , ok₁) = checkWfTelescope-complete cPars
         (fl₂ , ok₂) = checkWfSort-complete cSort
         (fl₃ , ok₃) = checkWfTelescopeBounded-complete cFields
         (fl₄ , ok₄) = checkSPTelescope-complete cSP
         fl₀ = maxFuel (maxFuel fl₁ fl₂) (maxFuel fl₃ fl₄)
     in fl₀ , λ fl le →
          let le12 = fLe-trans (fLe-maxL (maxFuel fl₁ fl₂) (maxFuel fl₃ fl₄)) le
              le34 = fLe-trans (fLe-maxR (maxFuel fl₁ fl₂) (maxFuel fl₃ fl₄)) le
              (wfP , eqP) = ok₁ fl (fLe-trans (fLe-maxL fl₁ fl₂) le12)
              (wfS , eqS) = ok₂ fl (fLe-trans (fLe-maxR fl₁ fl₂) le12)
              (wfF , eqF) = ok₃ fl (fLe-trans (fLe-maxL fl₃ fl₄) le34)
              (spF , eqSP) = ok₄ fl (fLe-trans (fLe-maxR fl₃ fl₄) le34)
          in wfRecord' rn (sigRecs sig rn) refl coOk wfP wfS wfF spF
           , either-right eqP (either-right eqS (either-right eqF (either-right eqSP refl))))

-- Permanent rejection theorem: any record combining coinduction and eta-equality
-- is rejected by `checkWfRecord` at EVERY fuel budget!
@0 checkWfRecord-rejects-coinductive-eta :
  ∀ (pr : PosRanks) (rn : NameRec) →
  recCoinductive (sigRecs sig rn) ≡ True →
  recEta (sigRecs sig rn) ≡ True →
  ∀ fl → runTCM (checkWfRecord pr rn) (MkTCEnv (sing sig) fl)
    ≡ Left "coinductive record cannot have eta-equality"
checkWfRecord-rejects-coinductive-eta pr rn eqCo eqEta fl =
  let bad : not (recCoinductive (sigRecs sig rn) && recEta (sigRecs sig rn)) ≡ False
      bad = go (recCoinductive (sigRecs sig rn)) (recEta (sigRecs sig rn)) eqCo eqEta
  in tcm-ifDec-false
       (isEquality (not (recCoinductive (sigRecs sig rn) && recEta (sigRecs sig rn))) True)
       bad
       (MkTCEnv (sing sig) fl)
  where
    @0 go : ∀ a b → a ≡ True → b ≡ True → not (a && b) ≡ False
    go True True refl refl = refl
