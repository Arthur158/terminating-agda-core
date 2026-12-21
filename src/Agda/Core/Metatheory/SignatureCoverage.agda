{-# OPTIONS --erasure #-}

-- | Automatic syntax-directed coverage generation (C01 Section 14).
--
-- Provides pure, decidable, syntax-directed recognizers that produce
-- `CoveredSort`, `CoveredWfType`, `CoveredContext`, `CoveredTelescope`,
-- `CoveredSPType`, and `CoveredSPTelescope` evidence directly from
-- syntactic structure — WITHOUT ever invoking `checkType`, `checkWfType`,
-- `checkRawSignature`, or any production checker.
--
-- Soundness holds by construction (each recognizer returns `Maybe (Covered...)`),
-- and completeness is proved explicitly for the corresponding syntactic
-- fragment predicates (`IsSimpleSort`, `IsSimpleSPType`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
module Agda.Core.Metatheory.SignatureCoverage where

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Positivity
open import Agda.Core.TCM.TCM
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.WellFormed
open import Agda.Core.Checkers.Positivity
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.DependentCompleteness as DC

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness

module InSigCov {{@0 globals : Globals}} {{@0 sig : Signature}} where
  open InSig {{globals}} {{sig}}

  private variable
    @0 α  : Scope Name
    @0 rβ : RScope Name

  ------------------------------------------------------------------------
  -- 0. Atomic `DC.Checks` / `CoveredCheck` building blocks (syntax-only!)

  private
    @0 chkLZero : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ TLZero levelType
    chkLZero = More {{None}} , λ where
      _ (More {{_}}) _ (FLeMore _) →
        TyConv TyLZero CTypeRefl , refl

    @0 chkLevel : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ TLevel (sortType (STyp TLZero))
    chkLevel = More {{None}} , λ where
      _ (More {{_}}) _ (FLeMore _) →
        TyConv TyLevel CTypeRefl , refl

    @0 chkSortInf0 : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TSort (SInf zero)) (sortType (SInf (suc zero)))
    chkSortInf0 = More {{None}} , λ where
      _ (More {{_}}) _ (FLeMore _) → TyConv TyInf CTypeRefl , refl

    @0 chkSortInf1 : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TSort (SInf (suc zero))) (sortType (SInf (suc (suc zero))))
    chkSortInf1 = More {{None}} , λ where
      _ (More {{_}}) _ (FLeMore _) → TyConv TyInf CTypeRefl , refl

    @0 chkSortPropInf0 : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TSort (SPropInf zero)) (sortType (SInf (suc zero)))
    chkSortPropInf0 = More {{None}} , λ where
      _ (More {{_}}) _ (FLeMore _) → TyConv TyPropInf CTypeRefl , refl

    @0 chkSortSSetInf0 : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TSort (SSSetInf zero)) (sortType (SSSetInf (suc zero)))
    chkSortSSetInf0 = More {{None}} , λ where
      _ (More {{_}}) _ (FLeMore _) → TyConv TySSetInf CTypeRefl , refl

    @0 chkSortSSetInf1 : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TSort (SSSetInf (suc zero))) (sortType (SSSetInf (suc (suc zero))))
    chkSortSSetInf1 = More {{None}} , λ where
      _ (More {{_}}) _ (FLeMore _) → TyConv TySSetInf CTypeRefl , refl

    @0 chkPrimTy : ∀ {rs : Singleton sig} {Γ : Context α} (pt : PrimType) →
      DC.Checks rs Γ (TPrimTy pt) (sortType (STyp TLZero))
    chkPrimTy pt = More {{None}} , λ where
      _ (More {{_}}) _ (FLeMore _) →
        TyConv (TyPrimTy pt) CTypeRefl , refl

    @0 chkSortTypZero : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TSort (STyp TLZero)) (sortType (STyp (TLSuc TLZero)))
    chkSortTypZero = More {{More {{None}}}} , λ where
      _ (More {{More {{_}}}}) _ (FLeMore (FLeMore _)) →
        TyConv (TyType (TyConv TyLZero CTypeRefl)) CTypeRefl , refl

    @0 chkSortPropZero : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TSort (SProp TLZero)) (sortType (STyp (TLSuc TLZero)))
    chkSortPropZero = More {{More {{None}}}} , λ where
      _ (More {{More {{_}}}}) _ (FLeMore (FLeMore _)) →
        TyConv (TyProp (TyConv TyLZero CTypeRefl)) CTypeRefl , refl

    @0 chkSortSSetZero : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TSort (SSSet TLZero)) (sortType (SSSet (TLSuc TLZero)))
    chkSortSSetZero = More {{More {{None}}}} , λ where
      _ (More {{More {{_}}}}) _ (FLeMore (FLeMore _)) →
        TyConv (TySSet (TyConv TyLZero CTypeRefl)) CTypeRefl , refl

    @0 chkLSucZero : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TLSuc TLZero) levelType
    chkLSucZero = More {{More {{None}}}} , λ where
      _ (More {{More {{_}}}}) _ (FLeMore (FLeMore _)) →
        TyConv (TyLSuc (TyConv TyLZero CTypeRefl)) CTypeRefl , refl

    @0 chkSortTypSucZero : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TSort (STyp (TLSuc TLZero))) (sortType (STyp (TLSuc (TLSuc TLZero))))
    chkSortTypSucZero = More {{More {{More {{None}}}}}} , λ where
      _ (More {{More {{More {{_}}}}}}) _ (FLeMore (FLeMore (FLeMore _))) →
        TyConv (TyType (TyConv (TyLSuc (TyConv TyLZero CTypeRefl)) CTypeRefl))
               CTypeRefl , refl

    @0 chkSortSSetSucZero : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TSort (SSSet (TLSuc TLZero))) (sortType (SSSet (TLSuc (TLSuc TLZero))))
    chkSortSSetSucZero = More {{More {{More {{None}}}}}} , λ where
      _ (More {{More {{More {{_}}}}}}) _ (FLeMore (FLeMore (FLeMore _))) →
        TyConv (TySSet (TyConv (TyLSuc (TyConv TyLZero CTypeRefl)) CTypeRefl))
               CTypeRefl , refl

    @0 chkLSucSucZero : ∀ {rs : Singleton sig} {Γ : Context α} →
      DC.Checks rs Γ (TLSuc (TLSuc TLZero)) levelType
    chkLSucSucZero = More {{More {{More {{None}}}}}} , λ where
      _ (More {{More {{More {{_}}}}}}) _ (FLeMore (FLeMore (FLeMore _))) →
        TyConv (TyLSuc (TyConv (TyLSuc (TyConv TyLZero CTypeRefl)) CTypeRefl))
               CTypeRefl , refl

    @0 covLZero : ∀ {rs : Singleton sig} {Γ : Context α} →
      CoveredCheck rs Γ TLZero levelType
    covLZero = chkLZero , chkLevel , chkLZero

  ------------------------------------------------------------------------
  -- 1. Automatic sort coverage (`recognizeSimpleSort`)

  -- Pure syntax-directed predicate for closed simple sorts (no checker calls!).
  data IsSimpleSort {@0 α : Scope Name} : Sort α → Set where
    ssTypZero  : IsSimpleSort (STyp TLZero)
    ssPropZero : IsSimpleSort (SProp TLZero)
    ssSSetZero : IsSimpleSort (SSSet TLZero)
    ssInf      : ∀ n → IsSimpleSort (SInf n)
    ssPropInf  : ∀ n → IsSimpleSort (SPropInf n)
    ssSSetInf  : ∀ n → IsSimpleSort (SSSetInf n)

  @0 recognizeSimpleSort :
    ∀ {rs : Singleton sig} (Γ : Context α) (s : Sort α) →
    Maybe (CoveredSort rs Γ s)
  recognizeSimpleSort _ (STyp TLZero)   = Just covLZero
  recognizeSimpleSort _ (SProp TLZero)  = Just covLZero
  recognizeSimpleSort _ (SSSet TLZero)  = Just covLZero
  recognizeSimpleSort _ (SInf _)        = Just tt
  recognizeSimpleSort _ (SPropInf _)    = Just tt
  recognizeSimpleSort _ (SSSetInf _)    = Just tt
  recognizeSimpleSort _ _               = Nothing

  -- Completeness of `recognizeSimpleSort` on `IsSimpleSort`.
  @0 recognizeSimpleSort-complete :
    ∀ {rs : Singleton sig} (Γ : Context α) {s : Sort α} →
    IsSimpleSort s →
    Σ[ c ∈ CoveredSort rs Γ s ] (recognizeSimpleSort {rs = rs} Γ s ≡ Just c)
  recognizeSimpleSort-complete {rs = rs} Γ ssTypZero     = covLZero {rs = rs} {Γ = Γ} , refl
  recognizeSimpleSort-complete {rs = rs} Γ ssPropZero    = covLZero {rs = rs} {Γ = Γ} , refl
  recognizeSimpleSort-complete {rs = rs} Γ ssSSetZero    = covLZero {rs = rs} {Γ = Γ} , refl
  recognizeSimpleSort-complete {rs = rs} _ (ssInf _)     = tt , refl
  recognizeSimpleSort-complete {rs = rs} _ (ssPropInf _) = tt , refl
  recognizeSimpleSort-complete {rs = rs} _ (ssSSetInf _) = tt , refl

  -- Soundness + checker completeness corollary: any recognized sort is
  -- eventually accepted by the production `checkWfSort`.
  @0 recognized-sort-complete :
    ∀ {rs : Singleton sig} {Γ : Context α} {s : Sort α} {c : CoveredSort rs Γ s} →
    recognizeSimpleSort {rs = rs} Γ s ≡ Just c →
    EvTCM rs (checkWfSort Γ s)
  recognized-sort-complete {c = c} _ = checkWfSort-complete c

  ------------------------------------------------------------------------
  -- 2. Automatic simple type coverage (`recognizeSimpleWfType`)

  @0 recognizeSimpleWfType :
    ∀ {rs : Singleton sig} (Γ : Context α) (a : Type α) →
    Maybe (CoveredWfType rs Γ a)
  recognizeSimpleWfType _ (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))) =
    Just (chkSortTypZero , chkSortTypSucZero , chkLSucSucZero)
  recognizeSimpleWfType _ (El (STyp (TLSuc TLZero)) (TSort (SProp TLZero))) =
    Just (chkSortPropZero , chkSortTypSucZero , chkLSucSucZero)
  recognizeSimpleWfType _ (El (SSSet (TLSuc TLZero)) (TSort (SSSet TLZero))) =
    Just (chkSortSSetZero , chkSortSSetSucZero , chkLSucSucZero)
  recognizeSimpleWfType _ (El (SInf (suc zero)) (TSort (SInf zero))) =
    Just (chkSortInf0 , chkSortInf1 , chkLZero)
  recognizeSimpleWfType _ (El (SInf (suc zero)) (TSort (SPropInf zero))) =
    Just (chkSortPropInf0 , chkSortInf1 , chkLZero)
  recognizeSimpleWfType _ (El (SSSetInf (suc zero)) (TSort (SSSetInf zero))) =
    Just (chkSortSSetInf0 , chkSortSSetInf1 , chkLZero)
  recognizeSimpleWfType _ (El (STyp TLZero) (TPrimTy pt)) =
    Just (chkPrimTy pt , chkSortTypZero , chkLSucZero)
  recognizeSimpleWfType _ (El (STyp TLZero) TLevel) =
    Just (chkLevel , chkSortTypZero , chkLSucZero)
  recognizeSimpleWfType _ _ = Nothing

  @0 recognized-type-complete :
    ∀ {rs : Singleton sig} {Γ : Context α} {a : Type α} {c : CoveredWfType rs Γ a} →
    recognizeSimpleWfType {rs = rs} Γ a ≡ Just c →
    EvTCM rs (checkWfType Γ a)
  recognized-type-complete {a = a} {c = c} _ = checkWfType-complete {a = a} c

  ------------------------------------------------------------------------
  -- 3. Automatic context & telescope coverage

  @0 recognizeSimpleContext :
    ∀ {rs : Singleton sig} (Γ : Context α) →
    Maybe (CoveredContext rs Γ)
  recognizeSimpleContext CtxEmpty = Just covCtxEmpty
  recognizeSimpleContext (CtxExtend Γ x a) =
    covCtxExtend <$> recognizeSimpleContext Γ <*> recognizeSimpleWfType Γ a
  recognizeSimpleContext (CtxLet _ _ _ _) = Nothing

  @0 recognized-context-complete :
    ∀ {rs : Singleton sig} {Γ : Context α} {c : CoveredContext rs Γ} →
    recognizeSimpleContext {rs = rs} Γ ≡ Just c →
    EvTCM rs (checkWfContext Γ)
  recognized-context-complete {c = c} _ = checkWfContext-complete c

  @0 recognizeSimpleTelescope :
    ∀ {rs : Singleton sig} (Γ : Context α) (tel : Telescope α rβ) →
    Maybe (CoveredTelescope rs Γ tel)
  recognizeSimpleTelescope _ EmptyTel = Just covTelEmpty
  recognizeSimpleTelescope Γ (ExtendTel q x a rest) =
    covTelExtend <$> recognizeSimpleWfType Γ a <*> recognizeSimpleTelescope (Γ , x ∶ a) rest

  @0 recognized-telescope-complete :
    ∀ {rs : Singleton sig} {Γ : Context α} {tel : Telescope α rβ} {c : CoveredTelescope rs Γ tel} →
    recognizeSimpleTelescope {rs = rs} Γ tel ≡ Just c →
    EvTCM rs (checkWfTelescope Γ tel)
  recognized-telescope-complete {c = c} _ = checkWfTelescope-complete c

  ------------------------------------------------------------------------
  -- 4. Automatic strict-positivity coverage (`recognizeSimpleSPType` / `Telescope`)

  data IsSimpleSPType {@0 α : Scope Name} : Term α → Set where
    sspVar     : ∀ y → IsSimpleSPType (TVar y)
    sspLevel   : IsSimpleSPType TLevel
    sspLZero   : IsSimpleSPType TLZero
    sspPrimTy  : ∀ pt → IsSimpleSPType (TPrimTy pt)
    sspLit     : ∀ l → IsSimpleSPType (TLit l)
    sspSInf    : ∀ n → IsSimpleSPType (TSort (SInf n))
    sspSPInf   : ∀ n → IsSimpleSPType (TSort (SPropInf n))
    sspSSInf   : ∀ n → IsSimpleSPType (TSort (SSSetInf n))

  @0 recognizeSimpleSPType :
    ∀ {rs : Singleton sig} (pr : PosRanks) (r : Nat) (Γ : Context α) (u : Term α) →
    Maybe (CoveredSPType rs pr r Γ u)
  recognizeSimpleSPType _ _ _ (TVar y)              = Just (cspVar y)
  recognizeSimpleSPType _ _ _ TLevel                = Just cspLevel
  recognizeSimpleSPType _ _ _ TLZero                = Just cspLZero
  recognizeSimpleSPType _ _ _ (TPrimTy pt)          = Just (cspPrimTy pt)
  recognizeSimpleSPType _ _ _ (TLit l)              = Just (cspLit l)
  recognizeSimpleSPType _ _ _ (TSort (SInf n))      = Just (cspSortInf n)
  recognizeSimpleSPType _ _ _ (TSort (SPropInf n))  = Just (cspSortPropInf n)
  recognizeSimpleSPType _ _ _ (TSort (SSSetInf n))  = Just (cspSortSSetInf n)
  recognizeSimpleSPType _ _ _ _                     = Nothing

  @0 recognizeSimpleSPType-complete :
    ∀ {rs : Singleton sig} (pr : PosRanks) (r : Nat) (Γ : Context α) {u : Term α} →
    IsSimpleSPType u →
    Σ[ c ∈ CoveredSPType rs pr r Γ u ] (recognizeSimpleSPType {rs = rs} pr r Γ u ≡ Just c)
  recognizeSimpleSPType-complete {rs = rs} pr r Γ (sspVar y)     = cspVar y , refl
  recognizeSimpleSPType-complete {rs = rs} pr r Γ sspLevel       = cspLevel , refl
  recognizeSimpleSPType-complete {rs = rs} pr r Γ sspLZero       = cspLZero , refl
  recognizeSimpleSPType-complete {rs = rs} pr r Γ (sspPrimTy pt) = cspPrimTy pt , refl
  recognizeSimpleSPType-complete {rs = rs} pr r Γ (sspLit l)     = cspLit l , refl
  recognizeSimpleSPType-complete {rs = rs} pr r Γ (sspSInf n)    = cspSortInf n , refl
  recognizeSimpleSPType-complete {rs = rs} pr r Γ (sspSPInf n)   = cspSortPropInf n , refl
  recognizeSimpleSPType-complete {rs = rs} pr r Γ (sspSSInf n)   = cspSortSSetInf n , refl

  @0 recognizeSimpleSPTelescope :
    ∀ {rs : Singleton sig} (pr : PosRanks) (r : Nat) (Γ : Context α) (tel : Telescope α rβ) →
    Maybe (CoveredSPTelescope rs pr r Γ tel)
  recognizeSimpleSPTelescope _ _ _ EmptyTel = Just cspTelEmpty
  recognizeSimpleSPTelescope pr r Γ (ExtendTel q x a rest) =
    cspTelExtend <$> recognizeSimpleSPType pr r Γ (unType a)
                 <*> recognizeSimpleSPTelescope pr r (Γ , x ∶ a) rest

  @0 recognized-spTelescope-complete :
    ∀ {rs : Singleton sig} {pr r} {Γ : Context α} {tel : Telescope α rβ}
      {c : CoveredSPTelescope rs pr r Γ tel} →
    recognizeSimpleSPTelescope {rs = rs} pr r Γ tel ≡ Just c →
    EvTCM rs (checkSPTelescope pr r Γ tel)
  recognized-spTelescope-complete {c = c} _ = checkSPTelescope-complete c
