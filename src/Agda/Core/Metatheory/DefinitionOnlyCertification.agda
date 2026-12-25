{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.Positivity
  using (PosNode; PNData; PNRec; PNDef; PosEdge; MkPosEdge; peStrict;
         getNodeRank; getListNat; posIdxToNat)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.PositivityRelaxation
  using (AllList; allNil; allCons; ValidEdge; ValidRanks; RanksLe; ranksLe-refl)
import Agda.Core.Metatheory.PositivityGraph as PG
import Agda.Core.Metatheory.PositivityRankCompleteness as PRC
import Agda.Core.Metatheory.GeneralPositivityRank as GPR
open import Agda.Core.Metatheory.DefinitionRankCompleteness
open import Agda.Core.Metatheory.IndexedDatatypeCompleteness
  using (StructuralIndexedDatatype; StructuralIndexedCon)
open import Agda.Core.Metatheory.DependentRecordCompleteness using (StructuralRecord)
open import Agda.Core.Metatheory.DependentSignatureCompleteness
  using (PosRankEvidence; preGeneral; posRankOf)
open import Agda.Core.Metatheory.ConstructiveSignatureElaboration
  using (emptyData-elim; emptyRec-elim)

-- | Part V (Foundation): Unconditional Automatic Certification of Positivity
-- and Definition Rank Bounds for Arbitrary Definition-Only Signatures.
--
-- For ANY definition-only raw signature `rs = MkRawSignature defs [] []` and
-- ANY scoped signature `sig : Signature {{SC.buildGlobals rs}}` (of arbitrary
-- size, with arbitrary axioms, lambdas, applications, lets, annotations, and
-- inter-definition calls), this module constructs UNCONDITIONALLY:
--   1. `defOnly-posRankEvidence : PosRankEvidence rs sig` (via `preGeneral`)
--   2. `defOnly-defRank-zero    : ∀ f → defRank (posRankOf defOnly-posRankEvidence) f ≡ 0`
--   3. `defOnly-defRanks        : ∀ f → StructurallyBoundedDef (posRankOf defOnly-posRankEvidence) f`
--   4. Empty-table witnesses for `gdsDatas`, `gdsCons`, `gdsRecs`.
--
-- Zero postulates, zero holes, zero unsafe pragmas, zero target-side
-- positivity or rank-bound assumptions!
module Agda.Core.Metatheory.DefinitionOnlyCertification where

private
  @0 zero-le : ∀ (r : Nat) → (0 <= r) ≡ True
  zero-le zero    = refl
  zero-le (suc _) = refl

  @0 leZero-is-zero : ∀ {n : Nat} → (n <= 0) ≡ True → n ≡ 0
  leZero-is-zero {zero}  refl = refl
  leZero-is-zero {suc _} ()

  @0 plusZeroR : ∀ (k : Nat) → (k + 0) ≡ k
  plusZeroR zero    = refl
  plusZeroR (suc k) = cong suc (plusZeroR k)

  @0 plusSucR : ∀ (k i : Nat) → (k + suc i) ≡ (suc k + i)
  plusSucR zero    _ = refl
  plusSucR (suc k) i = cong suc (plusSucR k i)

  @0 plusOneR : ∀ (k : Nat) → (k + 1) ≡ suc k
  plusOneR zero    = refl
  plusOneR (suc k) = cong suc (plusOneR k)

  @0 eqNat-refl : ∀ (k : Nat) → (k == k) ≡ True
  eqNat-refl zero    = refl
  eqNat-refl (suc k) = eqNat-refl k

  @0 eqNat-lt : ∀ (k i : Nat) → (k == (k + suc i)) ≡ False
  eqNat-lt zero    _ = refl
  eqNat-lt (suc k) i = eqNat-lt k i

-- =========================================================================
-- Unconditional Positivity & Rank Certification for `MkRawSignature defs [] []`
-- =========================================================================

module DefOnlyCert (defs : List RawDefEntry)
                   (sig  : Signature {{SC.buildGlobals (MkRawSignature defs [] [])}}) where

  rs : RawSignature
  rs = MkRawSignature defs [] []

  private
    instance
      @0 iGlob : Globals
      iGlob = SC.buildGlobals rs
      iSig : Signature
      iSig = sig

  open SC.Scoped rs
  open PG rs sig
  open PRC rs sig
  open GPR rs sig

  private
    opaque
      unfolding ScopeThings scopeZeros

      @0 getListNat-zeros : ∀ {@0 β : Scope Name} (s : Singleton β) (k i : Nat) →
        getListNat k (k + i) (scopeZeros s) ≡ 0
      getListNat-zeros ([] ⟨ refl ⟩)             _ _       = refl
      getListNat-zeros ((Erased _ ∷ _) ⟨ refl ⟩) k zero
        rewrite plusZeroR k | eqNat-refl k   = refl
      getListNat-zeros ((Erased _ ∷ s) ⟨ refl ⟩) k (suc i)
        rewrite eqNat-lt k i | plusOneR k | plusSucR k i = getListNat-zeros (s ⟨ refl ⟩) (suc k) i

    @0 lookupIdxNat-eq-getListNat : ∀ (xs : List Nat) (k : Nat) (idx : Index) →
      lookupIdxNat xs idx ≡ getListNat k (k + posIdxToNat idx) xs
    lookupIdxNat-eq-getListNat []       _ Zero      = refl
    lookupIdxNat-eq-getListNat []       _ (Suc _)   = refl
    lookupIdxNat-eq-getListNat (_ ∷ _)  k Zero
      rewrite plusZeroR k | eqNat-refl k = refl
    lookupIdxNat-eq-getListNat (_ ∷ xs) k (Suc idx)
      rewrite eqNat-lt k (posIdxToNat idx) | plusOneR k | plusSucR k (posIdxToNat idx) =
      lookupIdxNat-eq-getListNat xs (suc k) idx

  @0 initPosRanks-zero : ∀ (n : PosNode) → getNodeRank initPosRanks n ≡ 0
  initPosRanks-zero (PNData i) = getListNat-zeros singDataScope 0 i
  initPosRanks-zero (PNRec  i) = getListNat-zeros singRecScope  0 i
  initPosRanks-zero (PNDef  i) = getListNat-zeros singDefScope  0 i

  @0 defOnly-hData : ∀ (d : Globals.NameData iGlob) (c : Globals.NameDataCon iGlob d) →
    SynSPTel (conIndTel (sigCons sig d c))
  defOnly-hData d _ = emptyData-elim {defs = defs} d

  @0 defOnly-hRec : ∀ (rn : Globals.NameRec iGlob) →
    SynSPTel (recConArgTel (sigRecs sig rn))
  defOnly-hRec rn = emptyRec-elim {defs = defs} rn

  @0 defOnly-edges-nonStrict : AllNonStrict (extractedEdges defOnly-hData defOnly-hRec)
  defOnly-edges-nonStrict = go
    where
      opaque
        unfolding ScopeThings SC.singListScope SC.listToScope SC.Scoped.ScopeCheckThings
                  collectAllDataPosEdges-syn collectAllRecPosEdges-syn

        @0 go : AllNonStrict (extractedEdges defOnly-hData defOnly-hRec)
        go = snd (snd (snd (collectAllDefPosEdges-val singDefScope id [] allNil allNil)))

  @0 defOnly-valid-init : ValidRanks (extractedEdges defOnly-hData defOnly-hRec) initPosRanks
  defOnly-valid-init = allNonStrict-valid-init _ defOnly-edges-nonStrict

  -- 1. Unconditional GeneralStructuralPositivity & PosRankEvidence!
  @0 defOnly-gsp : GeneralStructuralPositivity
  defOnly-gsp = generalStructuralPositivity-from-bound defOnly-hData defOnly-hRec initPosRanks defOnly-valid-init

  @0 defOnly-posRankEvidence : PosRankEvidence rs sig
  defOnly-posRankEvidence = preGeneral defOnly-gsp

  @0 defOnly-ranks : PosRanks
  defOnly-ranks = posRankOf defOnly-posRankEvidence

  -- 2. Every definition has positivity rank 0!
  @0 defOnly-ranks-le-init : RanksLe defOnly-ranks initPosRanks
  defOnly-ranks-le-init =
    let (_ , _ , (_ , _ , least)) = computePosRanks-general-val defOnly-gsp
    in least initPosRanks defOnly-valid-init (ranksLe-refl initPosRanks)

  @0 defOnly-defRank-zero : ∀ (f : NameIn (Globals.defScope iGlob)) →
    defRank defOnly-ranks f ≡ 0
  defOnly-defRank-zero f =
    let le : (getNodeRank defOnly-ranks (PNDef (posIdxToNat (value (proj₂ f)))) <= 0) ≡ True
        le = subst0 (λ b → (getNodeRank defOnly-ranks (PNDef (posIdxToNat (value (proj₂ f)))) <= b) ≡ True)
               (initPosRanks-zero (PNDef (posIdxToNat (value (proj₂ f)))))
               (defOnly-ranks-le-init (PNDef (posIdxToNat (value (proj₂ f)))))
    in trans (lookupIdxNat-eq-getListNat (defRanks defOnly-ranks) 0 (value (proj₂ f)))
             (leZero-is-zero le)

  -- 3. Every term in a definition-only signature is unconditionally rank-bounded!
  @0 defOnly-rankBoundedTerm : ∀ {@0 α : Scope Name} (r : Nat) (t : Term α) →
    RankBoundedTerm defOnly-ranks r t
  @0 defOnly-rankBoundedSort : ∀ {@0 α : Scope Name} (r : Nat) (s : Sort α) →
    RankBoundedSort defOnly-ranks r s
  @0 defOnly-rankBoundedType : ∀ {@0 α : Scope Name} (r : Nat) (a : Type α) →
    RankBoundedType defOnly-ranks r a

  defOnly-rankBoundedSort r (STyp l)     = rbsTyp (defOnly-rankBoundedTerm r l)
  defOnly-rankBoundedSort r (SProp l)    = rbsProp (defOnly-rankBoundedTerm r l)
  defOnly-rankBoundedSort r (SSSet l)    = rbsSSet (defOnly-rankBoundedTerm r l)
  defOnly-rankBoundedSort _ (SInf _)     = rbsInf
  defOnly-rankBoundedSort _ (SPropInf _) = rbsPropInf
  defOnly-rankBoundedSort _ (SSSetInf _) = rbsSSetInf

  defOnly-rankBoundedType r (El s u) =
    rbyEl (defOnly-rankBoundedSort r s) (defOnly-rankBoundedTerm r u)

  defOnly-rankBoundedTerm _ (TVar _)          = rbtVar
  defOnly-rankBoundedTerm r (TDef g)          =
    rbtDef (subst0 (λ k → (k <= r) ≡ True) (sym (defOnly-defRank-zero g)) (zero-le r))
  defOnly-rankBoundedTerm _ (TData d _ _)     = emptyData-elim {defs = defs} d
  defOnly-rankBoundedTerm _ (TRec rn _)       = emptyRec-elim {defs = defs} rn
  defOnly-rankBoundedTerm _ (TDataCon {d = d} _ _) = emptyData-elim {defs = defs} d
  defOnly-rankBoundedTerm _ (TRecCon rn _)    = emptyRec-elim {defs = defs} rn
  defOnly-rankBoundedTerm r (TLam _ b)        = rbtLam (defOnly-rankBoundedTerm r b)
  defOnly-rankBoundedTerm r (TApp u v)        = rbtApp (defOnly-rankBoundedTerm r u) (defOnly-rankBoundedTerm r v)
  defOnly-rankBoundedTerm _ (TProj {rn = rn} _ _) = emptyRec-elim {defs = defs} rn
  defOnly-rankBoundedTerm _ (TCase d _ _ _ _) = emptyData-elim {defs = defs} d
  defOnly-rankBoundedTerm r (TPi _ _ a b)     = rbtPi (defOnly-rankBoundedType r a) (defOnly-rankBoundedType r b)
  defOnly-rankBoundedTerm r (TSort s)         = rbtSort (defOnly-rankBoundedSort r s)
  defOnly-rankBoundedTerm _ TLevel            = rbtLevel
  defOnly-rankBoundedTerm _ TLZero            = rbtLZero
  defOnly-rankBoundedTerm r (TLSuc u)         = rbtLSuc (defOnly-rankBoundedTerm r u)
  defOnly-rankBoundedTerm r (TLMax u v)       = rbtLMax (defOnly-rankBoundedTerm r u) (defOnly-rankBoundedTerm r v)
  defOnly-rankBoundedTerm _ (TPrimTy _)       = rbtPrimTy
  defOnly-rankBoundedTerm _ (TLit _)          = rbtLit
  defOnly-rankBoundedTerm r (TLet _ u v)      = rbtLet (defOnly-rankBoundedTerm r u) (defOnly-rankBoundedTerm r v)
  defOnly-rankBoundedTerm r (TAnn u a)        = rbtAnn (defOnly-rankBoundedTerm r u) (defOnly-rankBoundedType r a)

  @0 defOnly-defRanks : ∀ (f : NameIn (Globals.defScope iGlob)) →
    StructurallyBoundedDef defOnly-ranks f
  defOnly-defRanks f body _ = defOnly-rankBoundedTerm (defRank defOnly-ranks f) body

  -- 4. Empty data/con/rec table witnesses!
  @0 defOnly-datas : ∀ (d : Globals.NameData iGlob) →
    StructuralIndexedDatatype (sing sig) d
  defOnly-datas d = emptyData-elim {defs = defs} d

  @0 defOnly-cons : ∀ (d : Globals.NameData iGlob) (c : Globals.NameDataCon iGlob d) →
    StructuralIndexedCon defOnly-ranks d c
  defOnly-cons d _ = emptyData-elim {defs = defs} d

  @0 defOnly-recs : ∀ (rn : Globals.NameRec iGlob) →
    StructuralRecord defOnly-ranks rn
  defOnly-recs rn = emptyRec-elim {defs = defs} rn
