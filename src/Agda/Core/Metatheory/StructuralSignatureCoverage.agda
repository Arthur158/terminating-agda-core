{-# OPTIONS --erasure #-}

-- | Automatic structural coverage recognition (C02 Section 14).
--
-- Pure, evidence-producing recognizers that are sound by construction and
-- NEVER invoke `scopeCheckSignature`, `checkRawSignature`, or `verify`:
--   1. `recognizeRawSignatureScoped` (re-exported from `RawScopeCompleteness`),
--   2. `recognizeRankBounded` (re-exported from `DefinitionRankCompleteness`),
--   3. `recognizeNoFunCallsTerm` / `Sort` / `Type` / `TermS` (edge-free calls),
--   4. `recognizeAtomicNoOccTerm` / `SynSPTerm` / `SynSPTel` (syntactic SP fields),
--   5. `recognizeNoOccStruct` / `NoOccStructS` (fast-path non-occurrence).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
module Agda.Core.Metatheory.StructuralSignatureCoverage where

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.RawScopeCompleteness
  public using (recognizeRawSignatureScoped; recognized-raw-scope-complete)
open import Agda.Core.Metatheory.DefinitionRankCompleteness
  public using (recognizeRankBounded)
import Agda.Core.Metatheory.PositivityGraph as PG
import Agda.Core.Metatheory.StructuralPositivity as SP
import Agda.Core.Metatheory.AcyclicTerminationCompleteness as ATC

------------------------------------------------------------------------
-- 1. Pure recognizers for `NoFunCalls*` (sound by construction!)

module ForSig (rs : RawSignature) (sig : Signature {{SC.buildGlobals rs}}) where
  private
    instance
      @0 ig : Globals
      ig = SC.buildGlobals rs
      iSig : Signature
      iSig = sig

  open ATC rs sig
  open PG  rs sig

  private variable
    @0 α  : Scope Name
    @0 rβ : RScope Name

  @0 recognizeNoFunCallsTerm  : (t : Term α) → Maybe (NoFunCallsTerm t)
  @0 recognizeNoFunCallsSort  : (s : Sort α) → Maybe (NoFunCallsSort s)
  @0 recognizeNoFunCallsType  : (a : Type α) → Maybe (NoFunCallsType a)
  @0 recognizeNoFunCallsTermS : (us : TermS α rβ) → Maybe (NoFunCallsTermS us)

  recognizeNoFunCallsSort (STyp l)     = nfcsTyp <$> recognizeNoFunCallsTerm l
  recognizeNoFunCallsSort (SProp l)    = nfcsProp <$> recognizeNoFunCallsTerm l
  recognizeNoFunCallsSort (SSSet l)    = nfcsSSet <$> recognizeNoFunCallsTerm l
  recognizeNoFunCallsSort (SInf _)     = Just nfcsInf
  recognizeNoFunCallsSort (SPropInf _) = Just nfcsPropInf
  recognizeNoFunCallsSort (SSSetInf _) = Just nfcsSSetInf

  recognizeNoFunCallsType (El s u) =
    nfcyEl <$> recognizeNoFunCallsSort s <*> recognizeNoFunCallsTerm u

  recognizeNoFunCallsTermS TSNil = Just nfctsNil
  recognizeNoFunCallsTermS (TSCons u us) =
    nfctsCons <$> recognizeNoFunCallsTerm u <*> recognizeNoFunCallsTermS us

  recognizeNoFunCallsTerm (TVar _)          = Just nfcVar
  recognizeNoFunCallsTerm (TDef _)          = Nothing
  recognizeNoFunCallsTerm (TData _ ps is)   = nfcData <$> recognizeNoFunCallsTermS ps <*> recognizeNoFunCallsTermS is
  recognizeNoFunCallsTerm (TRec _ ps)       = nfcRec <$> recognizeNoFunCallsTermS ps
  recognizeNoFunCallsTerm (TDataCon _ us)   = nfcDataCon <$> recognizeNoFunCallsTermS us
  recognizeNoFunCallsTerm (TRecCon _ us)    = nfcRecCon <$> recognizeNoFunCallsTermS us
  recognizeNoFunCallsTerm (TLam _ b)        = nfcLam <$> recognizeNoFunCallsTerm b
  recognizeNoFunCallsTerm (TApp _ _)        = Nothing
  recognizeNoFunCallsTerm (TProj u _)       = nfcProj <$> recognizeNoFunCallsTerm u
  recognizeNoFunCallsTerm (TCase _ _ _ _ _) = Nothing
  recognizeNoFunCallsTerm (TPi _ _ a b)     = nfcPi <$> recognizeNoFunCallsType a <*> recognizeNoFunCallsType b
  recognizeNoFunCallsTerm (TSort s)         = nfcSort <$> recognizeNoFunCallsSort s
  recognizeNoFunCallsTerm TLevel            = Just nfcLevel
  recognizeNoFunCallsTerm TLZero            = Just nfcLZero
  recognizeNoFunCallsTerm (TLSuc u)         = nfcLSuc <$> recognizeNoFunCallsTerm u
  recognizeNoFunCallsTerm (TLMax u v)       = nfcLMax <$> recognizeNoFunCallsTerm u <*> recognizeNoFunCallsTerm v
  recognizeNoFunCallsTerm (TPrimTy _)       = Just nfcPrimTy
  recognizeNoFunCallsTerm (TLit _)          = Just nfcLit
  recognizeNoFunCallsTerm (TLet _ u v)      = nfcLet <$> recognizeNoFunCallsTerm u <*> recognizeNoFunCallsTerm v
  recognizeNoFunCallsTerm (TAnn u a)        = nfcAnn <$> recognizeNoFunCallsTerm u <*> recognizeNoFunCallsType a

  ----------------------------------------------------------------------
  -- 2. Pure recognizers for `AtomicNoOccTerm`, `SynSPTerm`, `SynSPTel`

  @0 recognizeAtomicNoOccTerm : (t : Term α) → Maybe (AtomicNoOccTerm t)
  recognizeAtomicNoOccTerm (TVar _)                 = Just anoVar
  recognizeAtomicNoOccTerm TLevel                   = Just anoLevel
  recognizeAtomicNoOccTerm TLZero                   = Just anoLZero
  recognizeAtomicNoOccTerm (TPrimTy _)              = Just anoPrimTy
  recognizeAtomicNoOccTerm (TLit _)                 = Just anoLit
  recognizeAtomicNoOccTerm (TSort (STyp TLZero))    = Just anoSort0
  recognizeAtomicNoOccTerm (TSort (STyp (TVar _)))  = Just anoSortVar
  recognizeAtomicNoOccTerm (TSort (SProp TLZero))   = Just anoProp0
  recognizeAtomicNoOccTerm (TSort (SProp (TVar _))) = Just anoPropVar
  recognizeAtomicNoOccTerm (TSort (SSSet TLZero))   = Just anoSSet0
  recognizeAtomicNoOccTerm (TSort (SInf _))         = Just anoSInf
  recognizeAtomicNoOccTerm (TSort (SPropInf _))     = Just anoPropInf
  recognizeAtomicNoOccTerm (TSort (SSSetInf _))     = Just anoSSetInf
  recognizeAtomicNoOccTerm (TLSuc TLZero)           = Just anoLSuc0
  recognizeAtomicNoOccTerm (TLSuc (TVar _))         = Just anoLSucVar
  recognizeAtomicNoOccTerm _                        = Nothing

  @0 recognizeAtomicNoOccTermS : (us : TermS α rβ) → Maybe (AtomicNoOccTermS us)
  recognizeAtomicNoOccTermS TSNil         = Just anosNil
  recognizeAtomicNoOccTermS (TSCons u us) =
    anosCons <$> recognizeAtomicNoOccTerm u <*> recognizeAtomicNoOccTermS us

  @0 recognizeSynSPTerm : (t : Term α) → Maybe (SynSPTerm t)
  recognizeSynSPTerm (TData _ ps is) =
    sspData <$> recognizeAtomicNoOccTermS ps <*> recognizeAtomicNoOccTermS is
  recognizeSynSPTerm (TRec _ ps) =
    sspRec <$> recognizeAtomicNoOccTermS ps
  recognizeSynSPTerm (TPi _ _ a b) =
    sspPi <$> recognizeAtomicNoOccTerm (unType a) <*> recognizeSynSPTerm (unType b)
  recognizeSynSPTerm u =
    sspAtom <$> recognizeAtomicNoOccTerm u

  @0 recognizeSynSPTel : (tel : Telescope α rβ) → Maybe (SynSPTel tel)
  recognizeSynSPTel EmptyTel              = Just ssptEmpty
  recognizeSynSPTel (ExtendTel _ _ a tel) =
    ssptExtend <$> recognizeSynSPTerm (unType a) <*> recognizeSynSPTel tel

  ----------------------------------------------------------------------
  -- 3. Pure recognizer for `NoOccStruct` (fast-path non-occurrence)

  private
    @0 bool-dec : ∀ (b : Bool) → Either (b ≡ False) (b ≡ True)
    bool-dec False = Left refl
    bool-dec True  = Right refl

  @0 recognizeNoOccStruct  : (pr : PosRanks) (r : Nat) (Γ : Context α) (t : Term α) → Maybe (SP.NoOccStruct pr r Γ t)
  @0 recognizeNoOccStructS : (pr : PosRanks) (r : Nat) (Γ : Context α) (us : TermS α rβ) → Maybe (SP.NoOccStructS pr r Γ us)

  recognizeNoOccStructS _  _ _ TSNil         = Just SP.nosNil
  recognizeNoOccStructS pr r Γ (TSCons u us) =
    SP.nosCons <$> recognizeNoOccStruct pr r Γ u <*> recognizeNoOccStructS pr r Γ us

  recognizeNoOccStruct _ _ _ (TVar _) = Just SP.noVar
  recognizeNoOccStruct pr r _ (TDef f) with bool-dec (defRank pr f < r)
  ... | Right lt = Just (SP.noDef lt)
  ... | Left  _  = Nothing
  recognizeNoOccStruct pr r Γ (TData d ps is) with bool-dec (dataRank pr d < r)
  ... | Right lt = SP.noData lt <$> recognizeNoOccStructS pr r Γ ps <*> recognizeNoOccStructS pr r Γ is
  ... | Left  _  = Nothing
  recognizeNoOccStruct pr r Γ (TRec rn ps) with bool-dec (recRank pr rn < r)
  ... | Right lt = SP.noRec lt <$> recognizeNoOccStructS pr r Γ ps
  ... | Left  _  = Nothing
  recognizeNoOccStruct pr r Γ (TDataCon {d = d} _ us) with bool-dec (dataRank pr d < r)
  ... | Right lt = SP.noDataCon lt <$> recognizeNoOccStructS pr r Γ us
  ... | Left  _  = Nothing
  recognizeNoOccStruct pr r Γ (TRecCon rn us) with bool-dec (recRank pr rn < r)
  ... | Right lt = SP.noRecCon lt <$> recognizeNoOccStructS pr r Γ us
  ... | Left  _  = Nothing
  recognizeNoOccStruct pr r Γ (TApp u v) =
    SP.noApp <$> recognizeNoOccStruct pr r Γ u <*> recognizeNoOccStruct pr r Γ v
  recognizeNoOccStruct pr r Γ (TProj {rn = rn} u _) with bool-dec (recRank pr rn < r)
  ... | Right lt = SP.noProj lt <$> recognizeNoOccStruct pr r Γ u
  ... | Left  _  = Nothing
  recognizeNoOccStruct pr r Γ (TPi _ x a b) =
    SP.noPi <$> recognizeNoOccStruct pr r Γ (unType a) <*> recognizeNoOccStruct pr r (Γ , x ∶ a) (unType b)
  recognizeNoOccStruct pr r Γ (TSort (STyp l))     = SP.noSortTyp <$> recognizeNoOccStruct pr r Γ l
  recognizeNoOccStruct pr r Γ (TSort (SProp l))    = SP.noSortPrp <$> recognizeNoOccStruct pr r Γ l
  recognizeNoOccStruct pr r Γ (TSort (SSSet l))    = SP.noSortSS <$> recognizeNoOccStruct pr r Γ l
  recognizeNoOccStruct _  _ _ (TSort (SInf _))     = Just SP.noSortInf
  recognizeNoOccStruct _  _ _ (TSort (SPropInf _)) = Just SP.noPrpInf
  recognizeNoOccStruct _  _ _ (TSort (SSSetInf _)) = Just SP.noSSInf
  recognizeNoOccStruct _  _ _ TLevel               = Just SP.noLevel
  recognizeNoOccStruct _  _ _ TLZero               = Just SP.noLZero
  recognizeNoOccStruct pr r Γ (TLSuc l)            = SP.noLSuc <$> recognizeNoOccStruct pr r Γ l
  recognizeNoOccStruct pr r Γ (TLMax l1 l2)        =
    SP.noLMax <$> recognizeNoOccStruct pr r Γ l1 <*> recognizeNoOccStruct pr r Γ l2
  recognizeNoOccStruct _  _ _ (TPrimTy _)          = Just SP.noPrimTy
  recognizeNoOccStruct _  _ _ (TLit _)             = Just SP.noLit
  recognizeNoOccStruct pr r Γ (TAnn u a)           =
    SP.noAnn <$> recognizeNoOccStruct pr r Γ u <*> recognizeNoOccStruct pr r Γ (unType a)
  recognizeNoOccStruct _  _ _ (TLam _ _)           = Nothing
  recognizeNoOccStruct _  _ _ (TCase _ _ _ _ _)    = Nothing
  recognizeNoOccStruct _  _ _ (TLet _ _ _)         = Nothing
