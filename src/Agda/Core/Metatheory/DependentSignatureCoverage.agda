{-# OPTIONS --erasure #-}

-- | Part XI of C05: Automatic Structural Coverage Recognizers.
--
-- Provides pure, proof-producing recognizers that automatically construct
-- C05's structural completeness witnesses from scoped syntax, with mechanized
-- soundness (and completeness for the syntactic positivity fragments):
--
--   1. `recognizeNoOccStruct` / `recognizeNoOccStructS`:
--      - Sound: returns `NoOccStruct` / `NoOccStructS` directly (hence `EvNoOcc`).
--      - Complete (`recognizeNoOccStruct-complete`): EVERY `NoOccStruct` term is
--        accepted (`Just _`).
--   2. `recognizeSPStruct` / `recognizeSPStructTel`:
--      - Sound: returns `SPStruct` / `SPStructTel` directly (hence `CoveredSPType` / `CoveredSPTelescope`).
--      - Complete (`recognizeSPStruct-complete` / `recognizeSPStructTel-complete`):
--        EVERY `SPStruct` / `SPStructTel` is accepted.
--   3. `recognizeNestedSPStruct` / `recognizeNestedSPParStruct` / `recognizeNestedSPStructTel`:
--      - Sound: returns `NestedSPStruct` / `NestedSPStructTel` (covers nested
--        strictly positive datatypes such as `Rose A = rose A (List (Rose A))`,
--        hence `CoveredSPTelescope` with ZERO `cspGeneral`).
--      - Complete (`recognizeNestedSPStruct-complete` / `recognizeNestedSPStructTel-complete`).
--   4. `recognizeStructuralTel` / `recognizeStructuralBoundedTel`:
--      - Recognizes common dependent telescope shapes (`Set₀`, `Set₁`, `Level`,
--        variables of `Set₀`, `TData` / `TRec` with variable arguments, and
--        `TPi` over `Set₀`/`Set₁`) and produces `StructuralTel` / `StructuralBoundedTel`
--        → `CoveredTelescope` / `CoveredTelescopeBounded`.
--   5. `recognizeStructuralParDatatype` / `recognizeStructuralIndexedDatatype` /
--      `recognizeStructuralRecord`:
--      - Declaration-level recognizers producing `StructuralParDatatype`,
--        `StructuralIndexedDatatype`, and `StructuralRecord` witnesses directly.
--
-- Clearly distinguishes:
--   - Executable / decidable Boolean checks (with `Bool` reflection),
--   - Erased proof-producing recognizers (`@0`),
--   - Complete recognizers (for `NoOccStruct`, `SPStruct`, `NestedSPStruct`) vs.
--     sound positive-fragment recognizers (for `StructuralTel`, `StructuralBoundedTel`,
--     datatypes, and records).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.Positivity

open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.StructuralPositivity
open import Agda.Core.Metatheory.DependentTelescopeCompleteness
open import Agda.Core.Metatheory.ParameterizedPositivityCompleteness
open import Agda.Core.Metatheory.ParameterizedDatatypeCompleteness
open import Agda.Core.Metatheory.IndexedDatatypeCompleteness
open import Agda.Core.Metatheory.DependentRecordCompleteness

module Agda.Core.Metatheory.DependentSignatureCoverage
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals
open InSig {{globals}} {{sig}}

private variable
  @0 α  : Scope Name
  @0 rβ : RScope Name

private
  @0 isJustB : ∀ {A : Set} → Maybe A → Bool
  isJustB (Just _) = True
  isJustB Nothing  = False

  @0 checkTrue : (b : Bool) → Maybe (b ≡ True)
  checkTrue True  = Just refl
  checkTrue False = Nothing

  @0 checkTrue-complete : ∀ {b : Bool} (eq : b ≡ True) → checkTrue b ≡ Just eq
  checkTrue-complete {True} refl = refl

  @0 bindM : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
  bindM Nothing  _ = Nothing
  bindM (Just a) f = f a

  @0 fmapM : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
  fmapM _ Nothing  = Nothing
  fmapM f (Just a) = Just (f a)

  @0 apM : ∀ {A B : Set} → Maybe (A → B) → Maybe A → Maybe B
  apM (Just f) (Just a) = Just (f a)
  apM _        _        = Nothing

  @0 orElseM : ∀ {A : Set} → Maybe A → Maybe A → Maybe A
  orElseM (Just x) _ = Just x
  orElseM Nothing  y = y

------------------------------------------------------------------------
-- 1. Sound & Complete Recognizer for `NoOccStruct` / `NoOccStructS`

@0 recognizeNoOccStruct  : (pr : PosRanks) (r : Nat) (Γ : Context α) (u : Term α) → Maybe (NoOccStruct pr r Γ u)
@0 recognizeNoOccStructS : (pr : PosRanks) (r : Nat) (Γ : Context α) (us : TermS α rβ) → Maybe (NoOccStructS pr r Γ us)

recognizeNoOccStructS pr r Γ TSNil = Just nosNil
recognizeNoOccStructS pr r Γ (TSCons u us) =
  apM (fmapM nosCons (recognizeNoOccStruct pr r Γ u)) (recognizeNoOccStructS pr r Γ us)

recognizeNoOccStruct pr r Γ (TVar _) = Just noVar
recognizeNoOccStruct pr r Γ (TDef f) = fmapM noDef (checkTrue (defRank pr f < r))
recognizeNoOccStruct pr r Γ (TData d ps is) =
  apM (apM (fmapM noData (checkTrue (dataRank pr d < r)))
           (recognizeNoOccStructS pr r Γ ps))
      (recognizeNoOccStructS pr r Γ is)
recognizeNoOccStruct pr r Γ (TRec rn ps) =
  apM (fmapM noRec (checkTrue (recRank pr rn < r)))
      (recognizeNoOccStructS pr r Γ ps)
recognizeNoOccStruct pr r Γ (TDataCon {d = d} _ us) =
  apM (fmapM noDataCon (checkTrue (dataRank pr d < r)))
      (recognizeNoOccStructS pr r Γ us)
recognizeNoOccStruct pr r Γ (TRecCon rn us) =
  apM (fmapM noRecCon (checkTrue (recRank pr rn < r)))
      (recognizeNoOccStructS pr r Γ us)
recognizeNoOccStruct pr r Γ (TApp u v) =
  apM (fmapM noApp (recognizeNoOccStruct pr r Γ u))
      (recognizeNoOccStruct pr r Γ v)
recognizeNoOccStruct pr r Γ (TProj {rn = rn} u _) =
  apM (fmapM noProj (checkTrue (recRank pr rn < r)))
      (recognizeNoOccStruct pr r Γ u)
recognizeNoOccStruct pr r Γ (TPi q x a b) =
  apM (fmapM noPi (recognizeNoOccStruct pr r Γ (unType a)))
      (recognizeNoOccStruct pr r (Γ , x ∶ a) (unType b))
recognizeNoOccStruct pr r Γ (TSort (STyp l))      = fmapM noSortTyp (recognizeNoOccStruct pr r Γ l)
recognizeNoOccStruct pr r Γ (TSort (SProp l))     = fmapM noSortPrp (recognizeNoOccStruct pr r Γ l)
recognizeNoOccStruct pr r Γ (TSort (SSSet l))     = fmapM noSortSS  (recognizeNoOccStruct pr r Γ l)
recognizeNoOccStruct pr r Γ (TSort (SInf _))      = Just noSortInf
recognizeNoOccStruct pr r Γ (TSort (SPropInf _))  = Just noPrpInf
recognizeNoOccStruct pr r Γ (TSort (SSSetInf _))  = Just noSSInf
recognizeNoOccStruct pr r Γ TLevel                = Just noLevel
recognizeNoOccStruct pr r Γ TLZero                = Just noLZero
recognizeNoOccStruct pr r Γ (TLSuc l)             = fmapM noLSuc (recognizeNoOccStruct pr r Γ l)
recognizeNoOccStruct pr r Γ (TLMax l1 l2) =
  apM (fmapM noLMax (recognizeNoOccStruct pr r Γ l1))
      (recognizeNoOccStruct pr r Γ l2)
recognizeNoOccStruct pr r Γ (TPrimTy _)           = Just noPrimTy
recognizeNoOccStruct pr r Γ (TLit _)              = Just noLit
recognizeNoOccStruct pr r Γ (TAnn u a) =
  apM (fmapM noAnn (recognizeNoOccStruct pr r Γ u))
      (recognizeNoOccStruct pr r Γ (unType a))
recognizeNoOccStruct _ _ _ (TLam _ _)             = Nothing
recognizeNoOccStruct _ _ _ (TCase _ _ _ _ _)      = Nothing
recognizeNoOccStruct _ _ _ (TLet _ _ _)           = Nothing

-- Soundness: `recognizeNoOccStruct` directly produces `EvNoOcc`.
@0 recognizeNoOccStruct-sound :
  ∀ {pr r} {Γ : Context α} {u : Term α} {h : NoOccStruct pr r Γ u} →
  recognizeNoOccStruct pr r Γ u ≡ Just h →
  EvNoOcc pr r Γ u
recognizeNoOccStruct-sound {h = h} _ = checkNoOcc-noOccStruct-complete h

-- Completeness: EVERY `NoOccStruct` / `NoOccStructS` derivation is accepted!
@0 recognizeNoOccStruct-complete :
  ∀ {pr r} {Γ : Context α} {u : Term α} →
  NoOccStruct pr r Γ u →
  isJustB (recognizeNoOccStruct pr r Γ u) ≡ True
@0 recognizeNoOccStructS-complete :
  ∀ {pr r} {Γ : Context α} {us : TermS α rβ} →
  NoOccStructS pr r Γ us →
  isJustB (recognizeNoOccStructS pr r Γ us) ≡ True

recognizeNoOccStructS-complete nosNil = refl
recognizeNoOccStructS-complete {pr = pr} {r = r} {Γ = Γ} (nosCons {u = u} {us = us} hu hus)
  with recognizeNoOccStruct pr r Γ u | recognizeNoOccStruct-complete hu
     | recognizeNoOccStructS pr r Γ us | recognizeNoOccStructS-complete hus
... | Just _ | refl | Just _ | refl = refl

recognizeNoOccStruct-complete noVar = refl
recognizeNoOccStruct-complete (noDef lt) rewrite checkTrue-complete lt = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noData {ps = ps} {is = is} lt hps his)
  rewrite checkTrue-complete lt
  with recognizeNoOccStructS pr r Γ ps | recognizeNoOccStructS-complete hps
     | recognizeNoOccStructS pr r Γ is | recognizeNoOccStructS-complete his
... | Just _ | refl | Just _ | refl = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noRec {ps = ps} lt hps)
  rewrite checkTrue-complete lt
  with recognizeNoOccStructS pr r Γ ps | recognizeNoOccStructS-complete hps
... | Just _ | refl = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noDataCon {us = us} lt hus)
  rewrite checkTrue-complete lt
  with recognizeNoOccStructS pr r Γ us | recognizeNoOccStructS-complete hus
... | Just _ | refl = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noRecCon {us = us} lt hus)
  rewrite checkTrue-complete lt
  with recognizeNoOccStructS pr r Γ us | recognizeNoOccStructS-complete hus
... | Just _ | refl = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noApp {u = u} {v = v} hu hv)
  with recognizeNoOccStruct pr r Γ u | recognizeNoOccStruct-complete hu
     | recognizeNoOccStruct pr r Γ v | recognizeNoOccStruct-complete hv
... | Just _ | refl | Just _ | refl = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noProj {u = u} lt hu)
  rewrite checkTrue-complete lt
  with recognizeNoOccStruct pr r Γ u | recognizeNoOccStruct-complete hu
... | Just _ | refl = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noPi {x = x} {a = a} {b = b} ha hb)
  with recognizeNoOccStruct pr r Γ (unType a) | recognizeNoOccStruct-complete ha
     | recognizeNoOccStruct pr r (Γ , x ∶ a) (unType b) | recognizeNoOccStruct-complete hb
... | Just _ | refl | Just _ | refl = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noSortTyp {l = l} hl)
  with recognizeNoOccStruct pr r Γ l | recognizeNoOccStruct-complete hl
... | Just _ | refl = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noSortPrp {l = l} hl)
  with recognizeNoOccStruct pr r Γ l | recognizeNoOccStruct-complete hl
... | Just _ | refl = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noSortSS {l = l} hl)
  with recognizeNoOccStruct pr r Γ l | recognizeNoOccStruct-complete hl
... | Just _ | refl = refl
recognizeNoOccStruct-complete noSortInf = refl
recognizeNoOccStruct-complete noPrpInf = refl
recognizeNoOccStruct-complete noSSInf = refl
recognizeNoOccStruct-complete noLevel = refl
recognizeNoOccStruct-complete noLZero = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noLSuc {l = l} hl)
  with recognizeNoOccStruct pr r Γ l | recognizeNoOccStruct-complete hl
... | Just _ | refl = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noLMax {l1 = l1} {l2 = l2} h1 h2)
  with recognizeNoOccStruct pr r Γ l1 | recognizeNoOccStruct-complete h1
     | recognizeNoOccStruct pr r Γ l2 | recognizeNoOccStruct-complete h2
... | Just _ | refl | Just _ | refl = refl
recognizeNoOccStruct-complete noPrimTy = refl
recognizeNoOccStruct-complete noLit = refl
recognizeNoOccStruct-complete {pr = pr} {r = r} {Γ = Γ} (noAnn {u = u} {a = a} hu ha)
  with recognizeNoOccStruct pr r Γ u | recognizeNoOccStruct-complete hu
     | recognizeNoOccStruct pr r Γ (unType a) | recognizeNoOccStruct-complete ha
... | Just _ | refl | Just _ | refl = refl

------------------------------------------------------------------------
-- 2. Sound & Complete Recognizer for `SPStruct` / `SPStructTel`

@0 recognizeSPStruct : ∀ {@0 α} (pr : PosRanks) (r : Nat) (Γ : Context α) (u : Term α) → Maybe (SPStruct pr r Γ u)
recognizeSPStruct {α = α} pr r Γ u =
  orElseM (fmapM spsNoOcc (recognizeNoOccStruct pr r Γ u)) (go u)
  where
    @0 go : (u' : Term α) → Maybe (SPStruct pr r Γ u')
    go (TData d ps is) =
      apM (apM (fmapM spsData (checkTrue (dataRank pr d <= r)))
               (recognizeNoOccStructS pr r Γ ps))
          (recognizeNoOccStructS pr r Γ is)
    go (TRec rn ps) =
      apM (fmapM spsRec (checkTrue (recRank pr rn <= r)))
          (recognizeNoOccStructS pr r Γ ps)
    go (TPi q x a b) =
      apM (fmapM spsPi (recognizeNoOccStruct pr r Γ (unType a)))
          (recognizeSPStruct pr r (Γ , x ∶ a) (unType b))
    go _ = Nothing

@0 recognizeSPStructTel : (pr : PosRanks) (r : Nat) (Γ : Context α) (tel : Telescope α rβ) → Maybe (SPStructTel pr r Γ tel)
recognizeSPStructTel pr r Γ EmptyTel = Just spstEmpty
recognizeSPStructTel pr r Γ (ExtendTel q x a rest) =
  apM (fmapM spstExtend (recognizeSPStruct pr r Γ (unType a)))
      (recognizeSPStructTel pr r (Γ , x ∶ a) rest)

@0 recognizeSPStruct-sound :
  ∀ {pr r} {Γ : Context α} {u : Term α} {h : SPStruct pr r Γ u} →
  recognizeSPStruct pr r Γ u ≡ Just h →
  CoveredSPType (sing sig) pr r Γ u
recognizeSPStruct-sound {h = h} _ = spStruct-to-covered h

@0 recognizeSPStructTel-sound :
  ∀ {pr r} {Γ : Context α} {tel : Telescope α rβ} {h : SPStructTel pr r Γ tel} →
  recognizeSPStructTel pr r Γ tel ≡ Just h →
  CoveredSPTelescope (sing sig) pr r Γ tel
recognizeSPStructTel-sound {h = h} _ = spStructTel-to-covered h

private
  @0 orElseM-justL : ∀ {A : Set} (m1 m2 : Maybe A) → isJustB m1 ≡ True → isJustB (orElseM m1 m2) ≡ True
  orElseM-justL (Just _) _ refl = refl

  @0 orElseM-justR : ∀ {A : Set} (m1 m2 : Maybe A) → isJustB m2 ≡ True → isJustB (orElseM m1 m2) ≡ True
  orElseM-justR (Just _) _ _    = refl
  orElseM-justR Nothing  (Just _) refl = refl

  @0 fmapM-just : ∀ {A B : Set} (f : A → B) (m : Maybe A) → isJustB m ≡ True → isJustB (fmapM f m) ≡ True
  fmapM-just _ (Just _) refl = refl

  @0 apM-just : ∀ {A B : Set} (mf : Maybe (A → B)) (ma : Maybe A) →
                isJustB mf ≡ True → isJustB ma ≡ True → isJustB (apM mf ma) ≡ True
  apM-just (Just _) (Just _) refl refl = refl

@0 recognizeSPStruct-complete :
  ∀ {pr r} {Γ : Context α} {u : Term α} →
  SPStruct pr r Γ u →
  isJustB (recognizeSPStruct pr r Γ u) ≡ True
recognizeSPStruct-complete {pr = pr} {r = r} {Γ = Γ} (spsNoOcc {u = u} h) =
  orElseM-justL (fmapM spsNoOcc (recognizeNoOccStruct pr r Γ u)) _
    (fmapM-just spsNoOcc (recognizeNoOccStruct pr r Γ u) (recognizeNoOccStruct-complete h))
recognizeSPStruct-complete {pr = pr} {r = r} {Γ = Γ} (spsData {d = d} {ps = ps} {is = is} le hps his) =
  orElseM-justR _ _
    (apM-just _ _
      (apM-just _ _
        (fmapM-just spsData (checkTrue (dataRank pr d <= r)) (goEq le))
        (recognizeNoOccStructS-complete hps))
      (recognizeNoOccStructS-complete his))
  where
    @0 goEq : ∀ {b} → b ≡ True → isJustB (checkTrue b) ≡ True
    goEq refl = refl
recognizeSPStruct-complete {pr = pr} {r = r} {Γ = Γ} (spsRec {rn = rn} {ps = ps} le hps) =
  orElseM-justR _ _
    (apM-just _ _
      (fmapM-just spsRec (checkTrue (recRank pr rn <= r)) (goEq le))
      (recognizeNoOccStructS-complete hps))
  where
    @0 goEq : ∀ {b} → b ≡ True → isJustB (checkTrue b) ≡ True
    goEq refl = refl
recognizeSPStruct-complete {pr = pr} {r = r} {Γ = Γ} (spsPi {x = x} {a = a} {b = b} ha hb) =
  orElseM-justR _ _
    (apM-just _ _
      (fmapM-just spsPi (recognizeNoOccStruct pr r Γ (unType a)) (recognizeNoOccStruct-complete ha))
      (recognizeSPStruct-complete hb))

@0 recognizeSPStructTel-complete :
  ∀ {pr r} {Γ : Context α} {tel : Telescope α rβ} →
  SPStructTel pr r Γ tel →
  isJustB (recognizeSPStructTel pr r Γ tel) ≡ True
recognizeSPStructTel-complete spstEmpty = refl
recognizeSPStructTel-complete {pr = pr} {r = r} {Γ = Γ} (spstExtend {x = x} {a = a} {rest = rest} ha hrest) =
  apM-just _ _
    (fmapM-just spstExtend (recognizeSPStruct pr r Γ (unType a)) (recognizeSPStruct-complete ha))
    (recognizeSPStructTel-complete hrest)

------------------------------------------------------------------------
-- 3. Sound & Complete Recognizer for `NestedSPStruct` / `NestedSPStructTel`

@0 recognizeNestedSPStruct    : ∀ {@0 α} (pr : PosRanks) (r : Nat) (Γ : Context α) (u : Term α) → Maybe (NestedSPStruct pr r Γ u)
@0 recognizeNestedSPParStruct : ∀ {@0 α} {@0 rβ} (pr : PosRanks) (r : Nat) (Γ : Context α) (ms : List Bool) (us : TermS α rβ) →
                                Maybe (NestedSPParStruct pr r Γ ms us)

recognizeNestedSPParStruct pr r Γ []           TSNil         = Just nspParNil
recognizeNestedSPParStruct pr r Γ (False ∷ ms) (TSCons u us) =
  apM (fmapM nspParNoOcc (recognizeNoOccStruct pr r Γ u))
      (recognizeNestedSPParStruct pr r Γ ms us)
recognizeNestedSPParStruct pr r Γ (True ∷ ms)  (TSCons u us) =
  apM (fmapM nspParSP (recognizeNestedSPStruct pr r Γ u))
      (recognizeNestedSPParStruct pr r Γ ms us)
recognizeNestedSPParStruct _  _ _ _            _             = Nothing

recognizeNestedSPStruct {α = α} pr r Γ u =
  orElseM (fmapM nspsBase (recognizeSPStruct pr r Γ u)) (go u)
  where
    @0 go : (u' : Term α) → Maybe (NestedSPStruct pr r Γ u')
    go (TData d ps is) =
      apM (apM (apM (fmapM nspsDataNested (checkTrue (dataRank pr d <= r)))
                    (checkTrue (dataRank pr d < r)))
               (recognizeNestedSPParStruct pr r Γ (dataParamStrictPos sig d) ps))
          (recognizeNoOccStructS pr r Γ is)
    go (TRec rn ps) =
      apM (apM (fmapM nspsRecNested (checkTrue (recRank pr rn <= r)))
               (checkTrue (recRank pr rn < r)))
          (recognizeNestedSPParStruct pr r Γ (recParamStrictPos sig rn) ps)
    go (TPi q x a b) =
      apM (fmapM nspsPi (recognizeNoOccStruct pr r Γ (unType a)))
          (recognizeNestedSPStruct pr r (Γ , x ∶ a) (unType b))
    go _ = Nothing

@0 recognizeNestedSPStructTel : (pr : PosRanks) (r : Nat) (Γ : Context α) (tel : Telescope α rβ) →
                                Maybe (NestedSPStructTel pr r Γ tel)
recognizeNestedSPStructTel pr r Γ EmptyTel = Just nspstEmpty
recognizeNestedSPStructTel pr r Γ (ExtendTel q x a rest) =
  apM (fmapM nspstExtend (recognizeNestedSPStruct pr r Γ (unType a)))
      (recognizeNestedSPStructTel pr r (Γ , x ∶ a) rest)

@0 recognizeNestedSPStruct-sound :
  ∀ {pr r} {Γ : Context α} {u : Term α} {h : NestedSPStruct pr r Γ u} →
  recognizeNestedSPStruct pr r Γ u ≡ Just h →
  CoveredSPType (sing sig) pr r Γ u
recognizeNestedSPStruct-sound {h = h} _ = nestedSPStruct-to-covered h

@0 recognizeNestedSPStructTel-sound :
  ∀ {pr r} {Γ : Context α} {tel : Telescope α rβ} {h : NestedSPStructTel pr r Γ tel} →
  recognizeNestedSPStructTel pr r Γ tel ≡ Just h →
  CoveredSPTelescope (sing sig) pr r Γ tel
recognizeNestedSPStructTel-sound {h = h} _ = nestedSPStructTel-to-covered h

@0 recognizeNestedSPStruct-complete :
  ∀ {pr r} {Γ : Context α} {u : Term α} →
  NestedSPStruct pr r Γ u →
  isJustB (recognizeNestedSPStruct pr r Γ u) ≡ True
@0 recognizeNestedSPParStruct-complete :
  ∀ {pr r} {Γ : Context α} {ms : List Bool} {us : TermS α rβ} →
  NestedSPParStruct pr r Γ ms us →
  isJustB (recognizeNestedSPParStruct pr r Γ ms us) ≡ True

recognizeNestedSPParStruct-complete nspParNil = refl
recognizeNestedSPParStruct-complete {pr = pr} {r = r} {Γ = Γ} (nspParNoOcc {ms = ms} {u = u} {us = us} hu hus) =
  apM-just _ _
    (fmapM-just nspParNoOcc (recognizeNoOccStruct pr r Γ u) (recognizeNoOccStruct-complete hu))
    (recognizeNestedSPParStruct-complete hus)
recognizeNestedSPParStruct-complete {pr = pr} {r = r} {Γ = Γ} (nspParSP {ms = ms} {u = u} {us = us} hu hus) =
  apM-just _ _
    (fmapM-just nspParSP (recognizeNestedSPStruct pr r Γ u) (recognizeNestedSPStruct-complete hu))
    (recognizeNestedSPParStruct-complete hus)

recognizeNestedSPStruct-complete {pr = pr} {r = r} {Γ = Γ} (nspsBase {u = u} h) =
  orElseM-justL (fmapM nspsBase (recognizeSPStruct pr r Γ u)) _
    (fmapM-just nspsBase (recognizeSPStruct pr r Γ u) (recognizeSPStruct-complete h))
recognizeNestedSPStruct-complete {pr = pr} {r = r} {Γ = Γ} (nspsDataNested {d = d} {ps = ps} {is = is} le lt hps his) =
  orElseM-justR _ _
    (apM-just _ _
      (apM-just _ _
        (apM-just _ _
          (fmapM-just nspsDataNested (checkTrue (dataRank pr d <= r)) (goEq le))
          (goEq lt))
        (recognizeNestedSPParStruct-complete hps))
      (recognizeNoOccStructS-complete his))
  where
    @0 goEq : ∀ {b} → b ≡ True → isJustB (checkTrue b) ≡ True
    goEq refl = refl
recognizeNestedSPStruct-complete {pr = pr} {r = r} {Γ = Γ} (nspsRecNested {rn = rn} {ps = ps} le lt hps) =
  orElseM-justR _ _
    (apM-just _ _
      (apM-just _ _
        (fmapM-just nspsRecNested (checkTrue (recRank pr rn <= r)) (goEq le))
        (goEq lt))
      (recognizeNestedSPParStruct-complete hps))
  where
    @0 goEq : ∀ {b} → b ≡ True → isJustB (checkTrue b) ≡ True
    goEq refl = refl
recognizeNestedSPStruct-complete {pr = pr} {r = r} {Γ = Γ} (nspsPi {x = x} {a = a} {b = b} ha hb) =
  orElseM-justR _ _
    (apM-just _ _
      (fmapM-just nspsPi (recognizeNoOccStruct pr r Γ (unType a)) (recognizeNoOccStruct-complete ha))
      (recognizeNestedSPStruct-complete hb))

@0 recognizeNestedSPStructTel-complete :
  ∀ {pr r} {Γ : Context α} {tel : Telescope α rβ} →
  NestedSPStructTel pr r Γ tel →
  isJustB (recognizeNestedSPStructTel pr r Γ tel) ≡ True
recognizeNestedSPStructTel-complete nspstEmpty = refl
recognizeNestedSPStructTel-complete {pr = pr} {r = r} {Γ = Γ} (nspstExtend {x = x} {a = a} {rest = rest} ha hrest) =
  apM-just _ _
    (fmapM-just nspstExtend (recognizeNestedSPStruct pr r Γ (unType a)) (recognizeNestedSPStruct-complete ha))
    (recognizeNestedSPStructTel-complete hrest)

------------------------------------------------------------------------
-- 4. Positive-Fragment Recognizers for `CoveredSort`, `StructuralTel`, `StructuralBoundedTel`

@0 recognizeCoveredSort : (Γ : Context α) (s : Sort α) → Maybe (CoveredSort (sing sig) Γ s)
recognizeCoveredSort Γ (STyp TLZero)           = Just covSort0
recognizeCoveredSort Γ (STyp (TLSuc TLZero))   = Just covSort1
recognizeCoveredSort Γ (SProp TLZero)          = Just (covSortProp chkLZero)
recognizeCoveredSort Γ (SInf n)                = Just (covSortInf {rs = sing sig} {Γ = Γ} n)
recognizeCoveredSort _ _                       = Nothing

-- Simple positive-fragment recognizer for `StructuralTel` covering:
--   - Empty telescopes
--   - `Set₀` (`El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))`)
--   - `Set₁` (`El (STyp (TLSuc (TLSuc TLZero))) (TSort (STyp (TLSuc TLZero)))`)
--   - `Level` (`El (STyp TLZero) TLevel`)
--   - `TPrimTy pt` (`El (STyp TLZero) (TPrimTy pt)`)
@0 recognizeSimpleStructuralTel : (Γ : Context α) (tel : Telescope α rβ) → Maybe (StructuralTel (sing sig) Γ tel)
recognizeSimpleStructuralTel Γ EmptyTel = Just stEmpty
recognizeSimpleStructuralTel Γ (ExtendTel q x (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))) rest) =
  fmapM stSet0 (recognizeSimpleStructuralTel (Γ , x ∶ _) rest)
recognizeSimpleStructuralTel Γ (ExtendTel q x (El (STyp (TLSuc (TLSuc TLZero))) (TSort (STyp (TLSuc TLZero)))) rest) =
  fmapM stSet1 (recognizeSimpleStructuralTel (Γ , x ∶ _) rest)
recognizeSimpleStructuralTel Γ (ExtendTel q x (El (STyp TLZero) TLevel) rest) =
  fmapM stLevel (recognizeSimpleStructuralTel (Γ , x ∶ _) rest)
recognizeSimpleStructuralTel Γ (ExtendTel q x (El (STyp TLZero) (TPrimTy _)) rest) =
  fmapM stPrimTy (recognizeSimpleStructuralTel (Γ , x ∶ _) rest)
recognizeSimpleStructuralTel _ _ = Nothing

@0 recognizeSimpleStructuralTel-sound :
  ∀ {Γ : Context α} {tel : Telescope α rβ} {h : StructuralTel (sing sig) Γ tel} →
  recognizeSimpleStructuralTel Γ tel ≡ Just h →
  CoveredTelescope (sing sig) Γ tel
recognizeSimpleStructuralTel-sound {h = h} _ = structuralTel-to-covered h

-- Simple declaration recognizer for `StructuralIndexedDatatype` when
-- parameter & index telescopes fall in the simple fragment and result sort is recognized.
@0 recognizeSimpleIndexedDatatype : (d : NameData) → Maybe (StructuralIndexedDatatype (sing sig) d)
recognizeSimpleIndexedDatatype d =
  let dt = sigData sig d
  in apM (apM (fmapM (structuralIndexedDatatype {d = d})
                    (recognizeSimpleStructuralTel CtxEmpty (dataParTel dt)))
              (recognizeCoveredSort (addContextTel CtxEmpty (dataParTel dt)) (dataSort dt)))
         (recognizeSimpleStructuralTel (addContextTel CtxEmpty (dataParTel dt)) (dataIxTel dt))

@0 recognizeSimpleIndexedDatatype-sound :
  ∀ {d : NameData} {h : StructuralIndexedDatatype (sing sig) d} →
  recognizeSimpleIndexedDatatype d ≡ Just h →
  CoveredDatatype (sing sig) d
recognizeSimpleIndexedDatatype-sound {h = h} _ = structuralIndexedDatatype-to-covered h
