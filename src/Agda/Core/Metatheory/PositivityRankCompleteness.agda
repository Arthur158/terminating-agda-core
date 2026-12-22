{-# OPTIONS --erasure #-}

-- | Structural positivity-rank completeness (C02 Section 8).
--
-- Combines `PositivityGraph` (fuel-stable graph extraction) with
-- `PositivityRelaxation` (soundness, convergence, minimality) to eliminate
-- C01's operational `srsPosRanksOk : EventuallyValue (computePosRanks sig) pr`
-- assumption on an independent structural fragment:
--
--   1. `computePosRanks-structural-val`: any signature whose constructor and
--      record field telescopes satisfy `SynSPTel` and whose extracted graph
--      admits a valid rank upper bound with `sumRanks bound ≤ N` has
--      `EventuallyValue (computePosRanks sig) pr` for a valid minimal `pr`.
--   2. `computePosRanks-nonStrict-val`: special case where all collected edges
--      are non-strict (`AllNonStrict`), automatically bounded by `initPosRanks`
--      with `sumRanks initPosRanks = 0 ≤ N`.
--   3. `computePosRanks-defOnly-val`: completely unconditional for ANY
--      definition-only signature (`rawDatas rs ≡ []`, `rawRecs rs ≡ []`),
--      succeeding at `None` fuel with `initPosRanks`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.Positivity
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.PositivityRelaxation
import Agda.Core.Metatheory.PositivityGraph

module Agda.Core.Metatheory.PositivityRankCompleteness
    (rs  : RawSignature)
    (sig : Signature {{SC.buildGlobals rs}})
  where

open SC.Scoped rs
private open module @0 G = Globals (SC.buildGlobals rs)
private
  instance
    @0 iGlob : Globals
    iGlob = SC.buildGlobals rs
    iSig : Signature
    iSig = sig

open Agda.Core.Metatheory.PositivityGraph rs sig

------------------------------------------------------------------------
-- 1. Zero-rank properties of `initPosRanks`

opaque
  unfolding ScopeThings RScope scopeZeros

  @0 sumList-scopeZeros : ∀ {@0 β : Scope Name} (s : Singleton β) → sumList (scopeZeros s) ≡ 0
  sumList-scopeZeros ([] ⟨ refl ⟩)             = refl
  sumList-scopeZeros ((Erased _ ∷ s) ⟨ refl ⟩) = sumList-scopeZeros (s ⟨ refl ⟩)

  @0 getListNat-scopeZeros : ∀ {@0 β : Scope Name} (s : Singleton β) cur i → getListNat cur i (scopeZeros s) ≡ 0
  getListNat-scopeZeros ([] ⟨ refl ⟩) _ _ = refl
  getListNat-scopeZeros ((Erased _ ∷ s) ⟨ refl ⟩) cur i with bool-dec (cur == i)
    where
      @0 bool-dec : ∀ (b : Bool) → Either (b ≡ False) (b ≡ True)
      bool-dec False = Left refl
      bool-dec True  = Right refl
  ... | Right eq rewrite eq = refl
  ... | Left  ne rewrite ne = getListNat-scopeZeros (s ⟨ refl ⟩) (cur + 1) i

@0 sumRanks-init : sumRanks initPosRanks ≡ 0
sumRanks-init =
  trans (cong (λ a → a + (sumList (scopeZeros singRecScope) + sumList (scopeZeros singDefScope)))
              (sumList-scopeZeros singDataScope))
        (trans (cong (λ b → b + sumList (scopeZeros singDefScope))
                     (sumList-scopeZeros singRecScope))
               (sumList-scopeZeros singDefScope))

@0 getNodeRank-init : ∀ (n : PosNode) → getNodeRank initPosRanks n ≡ 0
getNodeRank-init (PNData i) = getListNat-scopeZeros singDataScope 0 i
getNodeRank-init (PNRec  i) = getListNat-scopeZeros singRecScope  0 i
getNodeRank-init (PNDef  i) = getListNat-scopeZeros singDefScope  0 i

@0 ranksLe-init : ∀ (bound : PosRanks) → RanksLe initPosRanks bound
ranksLe-init bound n =
  transport (λ k → (k <= getNodeRank bound n) ≡ True) (sym (getNodeRank-init n))
            (nat-zero-≤ (getNodeRank bound n))

@0 sameLengths-refl : ∀ (pr : PosRanks) → SameLengths pr pr
sameLengths-refl (MkPosRanks _ _ _) = refl , (refl , refl)

@0 allNonStrict-valid-init : ∀ edges → AllNonStrict edges → ValidRanks edges initPosRanks
allNonStrict-valid-init []       allNil         = allNil
allNonStrict-valid-init (MkPosEdge src dst False ∷ es) (allCons refl hns) =
  let hEq : ((getNodeRank initPosRanks dst <= getNodeRank initPosRanks src) ≡ True)
      hEq = transport (λ a → (a <= getNodeRank initPosRanks src) ≡ True) (sym (getNodeRank-init dst))
                      (nat-zero-≤ (getNodeRank initPosRanks src))
  in allCons hEq (allNonStrict-valid-init es hns)

------------------------------------------------------------------------
-- 2. Extracted edges from syntactic SP telescopes & `computePosRanks` bridge

@0 allZerosList : List Nat
allZerosList = scopeZeros singDataScope ++ scopeZeros singRecScope ++ scopeZeros singDefScope

-- Exact deterministic edge list extracted by `computePosRanks` on `SynSPTel` data/rec tables.
@0 extractedEdges :
  (∀ d c → SynSPTel (conIndTel (sigCons sig d c))) →
  (∀ rn → SynSPTel (recConArgTel (sigRecs sig rn))) →
  List PosEdge
extractedEdges hData hRec =
  let (defDeps , _ , hb0 , _) = collectAllDefPosEdges-val singDefScope id [] allNil allNil
      (syn1 , _)              = collectAllDataSynPosEdges-val singDataScope id defDeps
      (syn2 , _)              = collectAllRecSynPosEdges-val  singRecScope  id syn1
      penv                    = MkPosDepEnv allZerosList syn2
      (e1 , _ , hb1)          = collectAllDataPosEdges-syn penv singDataScope id defDeps hb0 hData
      (e2 , _ , _)            = collectAllRecPosEdges-syn  penv singRecScope  id e1      hb1 hRec
  in e2

-- Structural positivity witness: syntactic SP fields + a valid rank upper bound
-- whose rank sum fits within the `allZerosList` relaxation budget.
record StructuralPositivity : Set where
  field
    @0 spDataCons   : ∀ (d : NameData) (c : NameDataCon d) → SynSPTel (conIndTel (sigCons sig d c))
    @0 spRecs       : ∀ (rn : NameRec) → SynSPTel (recConArgTel (sigRecs sig rn))
    spBound         : PosRanks
    @0 spBoundLen   : SameLengths initPosRanks spBound
    @0 spBoundSum   : (sumRanks spBound <= listLen allZerosList) ≡ True
    @0 spBoundValid : ValidRanks (extractedEdges spDataCons spRecs) spBound

open StructuralPositivity public

-- MAIN THEOREM 1: Structural positivity implies `EventuallyValue (computePosRanks sig) pr`!
@0 computePosRanks-structural-val :
  (sp : StructuralPositivity) →
  Σ[ pr ∈ PosRanks ]
    (EventuallyValue (computePosRanks sig) pr
     × (ValidRanks (extractedEdges (spDataCons sp) (spRecs sp)) pr
        × RanksLe pr (spBound sp)))
computePosRanks-structural-val sp =
  let (defDeps , evDef , hb0 , _) = collectAllDefPosEdges-val singDefScope id [] allNil allNil
      (syn1 , evSyn1)             = collectAllDataSynPosEdges-val singDataScope id defDeps
      (syn2 , evSyn2)             = collectAllRecSynPosEdges-val  singRecScope  id syn1
      penv                        = MkPosDepEnv allZerosList syn2
      (e1 , evE1 , hb1)           = collectAllDataPosEdges-syn penv singDataScope id defDeps hb0 (spDataCons sp)
      (e2 , evE2 , hb2)           = collectAllRecPosEdges-syn  penv singRecScope  id e1      hb1 (spRecs sp)
      hSum : (sumRanks (spBound sp) <= (sumRanks initPosRanks + listLen allZerosList)) ≡ True
      hSum = transport (λ k → (sumRanks (spBound sp) <= (k + listLen allZerosList)) ≡ True)
                       (sym sumRanks-init) (spBoundSum sp)
      (pr' , eqRel , hVal , hLe) =
        relaxPosRanks-converges-sum allZerosList e2 initPosRanks (spBound sp)
          hb2 (spBoundValid sp) (spBoundLen sp) (ranksLe-init (spBound sp)) hSum
      evFull : EventuallyValue (computePosRanks sig) pr'
      evFull =
        evVal-bind evDef
          (evVal-bind evSyn1
            (evVal-bind evSyn2
              (evVal-bind evE1
                (evVal-static-bind evE2 eqRel))))
  in pr' , (evFull , (hVal , hLe))

-- MAIN THEOREM 2: Non-strict positivity graph automatically converges to `initPosRanks`!
@0 structuralPositivity-nonStrict :
  (hData : ∀ (d : NameData) (c : NameDataCon d) → SynSPTel (conIndTel (sigCons sig d c))) →
  (hRec  : ∀ (rn : NameRec) → SynSPTel (recConArgTel (sigRecs sig rn))) →
  AllNonStrict (extractedEdges hData hRec) →
  StructuralPositivity
structuralPositivity-nonStrict hData hRec hns = record
  { spDataCons   = hData
  ; spRecs       = hRec
  ; spBound      = initPosRanks
  ; spBoundLen   = sameLengths-refl initPosRanks
  ; spBoundSum   = transport (λ k → (k <= listLen allZerosList) ≡ True)
                             (sym sumRanks-init) (nat-zero-≤ (listLen allZerosList))
  ; spBoundValid = allNonStrict-valid-init (extractedEdges hData hRec) hns
  }

@0 computePosRanks-nonStrict-val :
  (hData : ∀ (d : NameData) (c : NameDataCon d) → SynSPTel (conIndTel (sigCons sig d c))) →
  (hRec  : ∀ (rn : NameRec) → SynSPTel (recConArgTel (sigRecs sig rn))) →
  AllNonStrict (extractedEdges hData hRec) →
  Σ[ pr ∈ PosRanks ]
    (EventuallyValue (computePosRanks sig) pr
     × ValidRanks (extractedEdges hData hRec) pr)
computePosRanks-nonStrict-val hData hRec hns =
  let (pr , ev , hv , _) = computePosRanks-structural-val (structuralPositivity-nonStrict hData hRec hns)
  in pr , (ev , hv)

-- MAIN THEOREM 3: Completely unconditional for ANY definition-only signature
-- (no datatypes and no records)!
opaque
  unfolding ScopeThings RScope
            collectAllDataSynPosEdges collectAllRecSynPosEdges
            collectAllDataPosEdges collectAllRecPosEdges

  @0 computePosRanks-defOnly-val :
    (∀ (d : NameData) → ⊥) →
    (∀ (rn : NameRec) → ⊥) →
    Σ[ pr ∈ PosRanks ] EventuallyValue (computePosRanks sig) pr
  computePosRanks-defOnly-val noData noRec =
    let (defDeps , evDef , hb0 , hns0) = collectAllDefPosEdges-val singDefScope id [] allNil allNil
        hSum : (sumRanks initPosRanks <= (sumRanks initPosRanks + listLen allZerosList)) ≡ True
        hSum = transport (λ k → (k <= (k + listLen allZerosList)) ≡ True)
                         (sym sumRanks-init) (nat-zero-≤ (listLen allZerosList))
        (pr' , eqRel , _ , _) =
          relaxPosRanks-converges-sum allZerosList defDeps initPosRanks initPosRanks
            hb0 (allNonStrict-valid-init defDeps hns0) (sameLengths-refl initPosRanks)
            (ranksLe-init initPosRanks) hSum
    in pr' ,
       evVal-bind evDef
         (evVal-bind (goD singDataScope id noData defDeps)
           (evVal-bind (goR singRecScope id noRec defDeps)
             (evVal-bind (goDP singDataScope id noData defDeps)
               (evVal-static-bind (goRP singRecScope id noRec defDeps) eqRel))))
    where
      @0 goD : ∀ {@0 β} (s : Singleton β) (f : NameIn β → NameData) → (∀ (d : NameData) → ⊥) → ∀ acc →
               EventuallyValue (λ fl → collectAllDataSynPosEdges sig fl s f acc) acc
      goD ([] ⟨ refl ⟩) _ _ acc = ev-val-const acc
      goD ((Erased x ∷ _) ⟨ refl ⟩) f nd _ = ⊥-elim (nd (f (⟨ x ⟩ inHere)))

      @0 goR : ∀ {@0 β} (s : Singleton β) (f : NameIn β → NameRec) → (∀ (rn : NameRec) → ⊥) → ∀ acc →
               EventuallyValue (λ fl → collectAllRecSynPosEdges sig fl s f acc) acc
      goR ([] ⟨ refl ⟩) _ _ acc = ev-val-const acc
      goR ((Erased x ∷ _) ⟨ refl ⟩) f nr _ = ⊥-elim (nr (f (⟨ x ⟩ inHere)))

      @0 goDP : ∀ {@0 β} (s : Singleton β) (f : NameIn β → NameData) → (∀ (d : NameData) → ⊥) → ∀ acc →
                EventuallyValue (λ fl → collectAllDataPosEdges sig fl (MkPosDepEnv allZerosList acc) s f acc) acc
      goDP ([] ⟨ refl ⟩) _ _ acc = ev-val-const acc
      goDP ((Erased x ∷ _) ⟨ refl ⟩) f nd _ = ⊥-elim (nd (f (⟨ x ⟩ inHere)))

      @0 goRP : ∀ {@0 β} (s : Singleton β) (f : NameIn β → NameRec) → (∀ (rn : NameRec) → ⊥) → ∀ acc →
                EventuallyValue (λ fl → collectAllRecPosEdges sig fl (MkPosDepEnv allZerosList acc) s f acc) acc
      goRP ([] ⟨ refl ⟩) _ _ acc = ev-val-const acc
      goRP ((Erased x ∷ _) ⟨ refl ⟩) f nr _ = ⊥-elim (nr (f (⟨ x ⟩ inHere)))
