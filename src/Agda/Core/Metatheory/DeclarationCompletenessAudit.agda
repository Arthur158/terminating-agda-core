{-# OPTIONS --erasure #-}

-- | Mechanized positive & negative audit suite for declaration-level
-- completeness, automatic syntax-directed coverage, and permanent
-- declaration rejections (C01 Sections 4–8, 14–15).
--
-- Contains:
--   * 15 positive mechanized examples (P01–P15) exercising
--     `SignatureEventual`, `ContextCompleteness`, `DeclarationCompleteness`,
--     and `SignatureCoverage` (plus concrete non-vacuity witnesses).
--   * 10 negative mechanized examples (N01–N10) establishing permanent
--     rejections (`checkSortLeq`, `checkWfTelescopeBounded`, `checkWfRecord`)
--     and clean `Nothing` rejections of unsupported inputs in `SignatureCoverage`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
module Agda.Core.Metatheory.DeclarationCompletenessAudit where

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.WellFormed
open import Agda.Core.Checkers.Positivity
open import Agda.Core.TCM.TCM
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.LevelComparison
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.DeclarationTableCompleteness
open import Agda.Core.Metatheory.SignatureCoverage

------------------------------------------------------------------------
-- Concrete empty-signature fixture (non-vacuous Globals & Signature)

private
  instance
    ig : Globals
    ig = SC.buildGlobals EmptyRaw.emptyRS

  opaque
    unfolding ScopeThings SC.listToScope

    emptySig : Signature
    emptySig = record
      { sigData   = λ where (⟨ _ ⟩ (_ ⟨ () ⟩))
      ; sigDefs   = λ where (⟨ _ ⟩ (_ ⟨ () ⟩))
      ; sigDefQty = λ where (⟨ _ ⟩ (_ ⟨ () ⟩))
      ; sigCons   = λ where (⟨ _ ⟩ (_ ⟨ () ⟩))
      ; sigRecs   = λ where (⟨ _ ⟩ (_ ⟨ () ⟩))
      }

  instance
    sigInst : Signature
    sigInst = emptySig

open InSig {{ig}} {{emptySig}}
open InSigCov {{ig}} {{emptySig}}

private
  rs0 : Singleton emptySig
  rs0 = sing emptySig

  pr0 : PosRanks
  pr0 = MkPosRanks [] [] []

  set0Ty : ∀ {@0 α} → Type α
  set0Ty = El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))

  prop0Ty : ∀ {@0 α} → Type α
  prop0Ty = El (STyp (TLSuc TLZero)) (TSort (SProp TLZero))

  sset0Ty : ∀ {@0 α} → Type α
  sset0Ty = El (SSSet (TLSuc TLZero)) (TSort (SSSet TLZero))

  levelTy : ∀ {@0 α} → Type α
  levelTy = El (STyp TLZero) TLevel

  intTy : ∀ {@0 α} → Type α
  intTy = El (STyp TLZero) (TPrimTy PTString)

------------------------------------------------------------------------
-- POSITIVE EXAMPLES (P01–P15)

-- P01: `STyp TLZero` recognized & proved complete for `checkWfSort`.
@0 p01-sort-typ0 : EvTCM rs0 (checkWfSort CtxEmpty (STyp TLZero))
p01-sort-typ0 =
  let (c , eq) = recognizeSimpleSort-complete {rs = rs0} CtxEmpty ssTypZero
  in recognized-sort-complete {c = c} eq

-- P02: `SProp TLZero` recognized & proved complete for `checkWfSort`.
@0 p02-sort-prop0 : EvTCM rs0 (checkWfSort CtxEmpty (SProp TLZero))
p02-sort-prop0 =
  let (c , eq) = recognizeSimpleSort-complete {rs = rs0} CtxEmpty ssPropZero
  in recognized-sort-complete {c = c} eq

-- P03: `SSSet TLZero` recognized & proved complete for `checkWfSort`.
@0 p03-sort-sset0 : EvTCM rs0 (checkWfSort CtxEmpty (SSSet TLZero))
p03-sort-sset0 =
  let (c , eq) = recognizeSimpleSort-complete {rs = rs0} CtxEmpty ssSSetZero
  in recognized-sort-complete {c = c} eq

-- P04: `SInf 0` (`Setω`) recognized & proved complete for `checkWfSort`.
@0 p04-sort-inf0 : EvTCM rs0 (checkWfSort CtxEmpty (SInf 0))
p04-sort-inf0 =
  let (c , eq) = recognizeSimpleSort-complete {rs = rs0} CtxEmpty (ssInf 0)
  in recognized-sort-complete {rs = rs0} {Γ = CtxEmpty} {s = SInf 0} {c = c} eq

-- P05: `SPropInf 0` & `SSSetInf 0` recognized & proved complete for `checkWfSort`.
@0 p05-sort-propinf-ssetinf :
  EvTCM rs0 (checkWfSort CtxEmpty (SPropInf 0))
  × EvTCM rs0 (checkWfSort CtxEmpty (SSSetInf 0))
p05-sort-propinf-ssetinf =
  let (c1 , eq1) = recognizeSimpleSort-complete {rs = rs0} CtxEmpty (ssPropInf 0)
      (c2 , eq2) = recognizeSimpleSort-complete {rs = rs0} CtxEmpty (ssSSetInf 0)
  in recognized-sort-complete {rs = rs0} {Γ = CtxEmpty} {s = SPropInf 0} {c = c1} eq1 ,
     recognized-sort-complete {rs = rs0} {Γ = CtxEmpty} {s = SSSetInf 0} {c = c2} eq2

-- P06: `Set₀` type recognized & proved complete for `checkWfType`.
@0 p06-type-set0 : EvTCM rs0 (checkWfType CtxEmpty set0Ty)
p06-type-set0 with recognizeSimpleWfType {rs = rs0} CtxEmpty set0Ty in eq
... | Just c = recognized-type-complete {a = set0Ty} {c = c} eq

-- P07: `Prop₀` & `SSet₀` types recognized & proved complete for `checkWfType`.
@0 p07-type-prop0-sset0 :
  EvTCM rs0 (checkWfType CtxEmpty prop0Ty)
  × EvTCM rs0 (checkWfType CtxEmpty sset0Ty)
p07-type-prop0-sset0 with recognizeSimpleWfType {rs = rs0} CtxEmpty prop0Ty in eq1
                        | recognizeSimpleWfType {rs = rs0} CtxEmpty sset0Ty in eq2
... | Just c1 | Just c2 =
  recognized-type-complete {a = prop0Ty} {c = c1} eq1 ,
  recognized-type-complete {a = sset0Ty} {c = c2} eq2

-- P08: `Level` type recognized & proved complete for `checkWfType`.
@0 p08-type-level : EvTCM rs0 (checkWfType CtxEmpty levelTy)
p08-type-level with recognizeSimpleWfType {rs = rs0} CtxEmpty levelTy in eq
... | Just c = recognized-type-complete {a = levelTy} {c = c} eq

-- P09: `PTString` type recognized & proved complete for `checkWfType`.
@0 p09-type-primInt : EvTCM rs0 (checkWfType CtxEmpty intTy)
p09-type-primInt with recognizeSimpleWfType {rs = rs0} CtxEmpty intTy in eq
... | Just c = recognized-type-complete {a = intTy} {c = c} eq

-- P10: Empty context recognized & proved complete for `checkWfContext`.
@0 p10-ctx-empty : EvTCM rs0 (checkWfContext CtxEmpty)
p10-ctx-empty with recognizeSimpleContext {rs = rs0} CtxEmpty in eq
... | Just c = recognized-context-complete {c = c} eq

-- P11: Extended multi-binding context `(A : Set₀) (ℓ : Level)` recognized & complete.
private
  ctx2 : Context ((mempty ▸ "A") ▸ "l")
  ctx2 = CtxExtend (CtxExtend CtxEmpty "A" set0Ty) "l" levelTy

@0 p11-ctx-extended : EvTCM rs0 (checkWfContext ctx2)
p11-ctx-extended with recognizeSimpleContext {rs = rs0} ctx2 in eq
... | Just c = recognized-context-complete {c = c} eq

-- P12: Empty telescope recognized & proved complete for `checkWfTelescope`.
@0 p12-tel-empty : EvTCM rs0 (checkWfTelescope CtxEmpty EmptyTel)
p12-tel-empty with recognizeSimpleTelescope {rs = rs0} CtxEmpty EmptyTel in eq
... | Just c = recognized-telescope-complete {c = c} eq

-- P13: 2-field telescope `(A : Set₀) (x : Int)` recognized & proved complete.
private
  tel2 : Telescope mempty ("A" ◂ ("x" ◂ mempty))
  tel2 = ExtendTel QOmega "A" set0Ty (ExtendTel QOmega "x" intTy EmptyTel)

@0 p13-tel-two-fields : EvTCM rs0 (checkWfTelescope CtxEmpty tel2)
p13-tel-two-fields with recognizeSimpleTelescope {rs = rs0} CtxEmpty tel2 in eq
... | Just c = recognized-telescope-complete {c = c} eq

-- P14: Strict-positivity telescope `(x : Int) (ℓ : Level)` recognized & complete.
private
  spTel2 : Telescope mempty ("x" ◂ ("l" ◂ mempty))
  spTel2 = ExtendTel QOmega "x" intTy (ExtendTel QOmega "l" levelTy EmptyTel)

@0 p14-sp-telescope : EvTCM rs0 (checkSPTelescope pr0 0 CtxEmpty spTel2)
p14-sp-telescope with recognizeSimpleSPTelescope {rs = rs0} pr0 0 CtxEmpty spTel2 in eq
... | Just c = recognized-spTelescope-complete {c = c} eq

-- P15: Sort subtyping (`Set₀ ≤ Set₀`, `Setω₀ ≤ Setω₁`) & fuel-order round-trip.
@0 p15-sort-leq-and-fuel :
  EvTCM rs0 (checkSortLeq CtxEmpty (STyp TLZero) (STyp TLZero))
  × (EvTCM rs0 (checkSortLeq CtxEmpty (SInf 0) (SInf 1))
  × (fuelToNat (fuelOfNat 7) ≡ 7))
p15-sort-leq-and-fuel =
  checkSortLeq-complete {rs = rs0} {Γ = CtxEmpty} {k = STyp TLZero} {l = STyp TLZero}
    (bottom (⟨ rs0 ⟩ (More {{None}} ⟨ refl ⟩)) (at-zero (⟨ rs0 ⟩ (More {{None}} ⟨ refl ⟩)))) ,
  checkSortLeq-complete {rs = rs0} {Γ = CtxEmpty} {k = SInf 0} {l = SInf 1} refl ,
  refl

-- Non-vacuity witness: `EventuallyEither` does NOT imply `EventuallyValue`!
@0 p15b-eventual-vs-value-separation :
  EventuallyEither fuelStamp × (∀ v → EventuallyValue fuelStamp v → ⊥)
p15b-eventual-vs-value-separation = fuelStamp-eventually , fuelStamp-not-constant

------------------------------------------------------------------------
-- NEGATIVE EXAMPLES (N01–N10)

-- N01: Permanent rejection of `SSet₀ ≤ Set₀`.
@0 n01-reject-sset-in-typ :
  ∀ fl → runTCM (checkSortLeq CtxEmpty (SSSet TLZero) (STyp TLZero)) (MkTCEnv rs0 fl)
         ≡ Left "strict (SSet) field cannot fit inside a fibrant (Set/Prop) datatype/record"
n01-reject-sset-in-typ fl = checkSortLeq-rejects-sset-in-typ CtxEmpty TLZero TLZero (MkTCEnv rs0 fl)

-- N02: Permanent rejection of `Setω₀ ≤ Set₀`.
@0 n02-reject-inf-in-typ :
  ∀ fl → runTCM (checkSortLeq CtxEmpty (SInf 0) (STyp TLZero)) (MkTCEnv rs0 fl)
         ≡ Left "Setω field cannot fit inside a finite-level datatype/record"
n02-reject-inf-in-typ fl = checkSortLeq-rejects-inf-in-typ CtxEmpty 0 TLZero (MkTCEnv rs0 fl)

-- N03: Permanent rejection of `Setω₂ ≤ Setω₁`.
@0 n03-reject-inf-gt :
  ∀ fl → runTCM (checkSortLeq CtxEmpty (SInf 2) (SInf 1)) (MkTCEnv rs0 fl)
         ≡ Left "Setω universe level too large for datatype/record sort"
n03-reject-inf-gt fl = checkSortLeq-rejects-inf-gt CtxEmpty 2 1 (MkTCEnv rs0 fl) refl

-- N04: Permanent rejection of `Set₀` field inside a `Prop` record.
@0 n04-reject-set-in-prop-rec :
  ∀ fl → runTCM (checkWfTelescopeBounded CtxEmpty (SProp TLZero) True
                   (ExtendTel QOmega "x" intTy EmptyTel)) (MkTCEnv rs0 fl)
         ≡ Left "relevant (Set) field cannot live inside a Prop record"
n04-reject-set-in-prop-rec fl =
  checkWfTelescopeBounded-rejects-set-in-prop-rec CtxEmpty TLZero TLZero QOmega "x" (TPrimTy PTString) EmptyTel (MkTCEnv rs0 fl)

-- N05: Permanent rejection of a coinductive record with η-equality!
private
  coindEtaRaw : RawSignature
  coindEtaRaw = MkRawSignature [] []
    (MkRawRecEntry "BadStream" (RSTyp RLZero) True True [] [] ∷ [])

  instance
    igCoind : Globals
    igCoind = SC.buildGlobals coindEtaRaw

  opaque
    unfolding ScopeThings RScope
              SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
              SC.Scoped.buildDefTab SC.Scoped.buildDataTab
              SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
              SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
              SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab
              SC.Scoped.scopeCheckSort SC.Scoped.scopeCheckTel

    coindRecName : Globals.NameRec igCoind
    coindRecName = ⟨ "BadStream" ⟩ inHere

    extractRight : ∀ {A B : Set} (e : Either A B) → @0 IsRightE e → B
    extractRight (Right x) _ = x

    coindSig : Signature {{igCoind}}
    coindSig = extractRight (SC.Scoped.scopeCheckSignature coindEtaRaw) tt

    @0 n05-reject-coinductive-eta :
      ∀ fl → runTCM {{igCoind}} {{coindSig}}
               (checkWfRecord {{igCoind}} {{coindSig}} (MkPosRanks [] (0 ∷ []) []) coindRecName)
               (MkTCEnv {{igCoind}} {{coindSig}} (sing coindSig) fl)
             ≡ Left "coinductive record cannot have eta-equality"
    n05-reject-coinductive-eta =
      checkWfRecord-rejects-coinductive-eta {{igCoind}} {{coindSig}}
        (MkPosRanks [] (0 ∷ []) []) coindRecName refl refl

-- N06: `recognizeSimpleSort` rejects non-zero finite sort `STyp (TLSuc TLZero)`.
@0 n06-recog-rejects-typ1 :
  recognizeSimpleSort {rs = rs0} CtxEmpty (STyp (TLSuc TLZero)) ≡ Nothing
n06-recog-rejects-typ1 = refl

-- N07: `recognizeSimpleWfType` rejects impredicative `Set₀ : Set₀` annotation.
@0 n07-recog-rejects-type-in-type :
  recognizeSimpleWfType {rs = rs0} CtxEmpty (El (STyp TLZero) (TSort (STyp TLZero))) ≡ Nothing
n07-recog-rejects-type-in-type = refl

-- N08: `recognizeSimpleWfType` rejects mismatched `Setω` annotation (`Setω₀ : Setω₂`).
@0 n08-recog-rejects-bad-inf :
  recognizeSimpleWfType {rs = rs0} CtxEmpty (El (SInf 2) (TSort (SInf 0))) ≡ Nothing
n08-recog-rejects-bad-inf = refl

-- N09: `recognizeSimpleContext` rejects `CtxLet` bindings (`Nothing`).
@0 n09-recog-rejects-let-ctx :
  recognizeSimpleContext {rs = rs0} (CtxLet CtxEmpty "l" TLZero levelTy) ≡ Nothing
n09-recog-rejects-let-ctx = refl

-- N10: `recognizeSimpleSPType` rejects non-atomic application `TApp`.
@0 n10-recog-rejects-sp-app :
  recognizeSimpleSPType {rs = rs0} pr0 0 CtxEmpty (TApp TLZero TLZero) ≡ Nothing
n10-recog-rejects-sp-app = refl
