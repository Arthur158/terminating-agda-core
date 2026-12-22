{-# OPTIONS --erasure #-}

-- | Unrestricted structural positivity-rank completeness (C03 Section 9).
--
-- Eliminates C02's artificial rank-sum restriction (`spBoundSum`) from
-- `computePosRanks` completeness by combining `PositivityGraph` with the
-- general Bellman-Ford convergence theorem (`PositivityConvergence`) and
-- proving `AllEndpointsInBounds initPosRanks (extractedEdges hData hRec)`.
--
-- Key deliverables:
--   1. `allZerosList-len`: `listLen allZerosList ≡ totalNodes initPosRanks`.
--   2. `extractedEdges-endpoints`: every edge extracted by `computePosRanks`
--      on `SynSPTel` data/rec tables has BOTH endpoints in bounds of `initPosRanks`.
--   3. `GeneralStructuralPositivity`: requires only `SynSPTel` fields and
--      `NoStrictCycle (extractedEdges ...)` — NO `spBoundSum`, NO supplied bound!
--   4. `computePosRanks-general-val`: unconditional `EventuallyValue (computePosRanks sig) pr`
--      with `ValidRanks` and `IsLeastValidAbove`.
--   5. `structuralPositivity-to-general`: backward-compatibility bridge from C02.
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
open import Agda.Core.Metatheory.PositivityPaths
open import Agda.Core.Metatheory.PositivityPathBound
open import Agda.Core.Metatheory.PositivityConvergence
open import Agda.Core.Metatheory.PositivityCharacterization
import Agda.Core.Metatheory.PositivityGraph
import Agda.Core.Metatheory.PositivityRankCompleteness

module Agda.Core.Metatheory.GeneralPositivityRank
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
open Agda.Core.Metatheory.PositivityRankCompleteness rs sig

------------------------------------------------------------------------
-- 1. Fuel list length matches `totalNodes initPosRanks`

@0 allZerosList-len : listLen allZerosList ≡ totalNodes initPosRanks
allZerosList-len =
  trans (listLen-append (scopeZeros singDataScope)
                        (scopeZeros singRecScope ++ scopeZeros singDefScope))
        (cong (λ k → listLen (scopeZeros singDataScope) + k)
              (listLen-append (scopeZeros singRecScope) (scopeZeros singDefScope)))

@0 allZerosList-budget-ok : (predNat (totalNodes initPosRanks) <= listLen allZerosList) ≡ True
allZerosList-budget-ok =
  transport (λ k → (predNat (totalNodes initPosRanks) <= k) ≡ True)
            (sym allZerosList-len)
            (predNat-≤-self (totalNodes initPosRanks))

------------------------------------------------------------------------
-- 2. All endpoints of `collectDefSyn*` and `extractedEdges` lie in bounds

@0 collectDefSynTerm-endpoints :
  ∀ {@0 α} (src : PosNode) (u : Term α) acc →
  InBoundsNode initPosRanks src →
  AllEndpointsInBounds initPosRanks acc →
  AllEndpointsInBounds initPosRanks (collectDefSynTerm src u acc)
@0 collectDefSynSort-endpoints :
  ∀ {@0 α} (src : PosNode) (s : Sort α) acc →
  InBoundsNode initPosRanks src →
  AllEndpointsInBounds initPosRanks acc →
  AllEndpointsInBounds initPosRanks (collectDefSynSort src s acc)
@0 collectDefSynType-endpoints :
  ∀ {@0 α} (src : PosNode) (a : Type α) acc →
  InBoundsNode initPosRanks src →
  AllEndpointsInBounds initPosRanks acc →
  AllEndpointsInBounds initPosRanks (collectDefSynType src a acc)
@0 collectDefSynTermS-endpoints :
  ∀ {@0 α rβ} (src : PosNode) (us : TermS α rβ) acc →
  InBoundsNode initPosRanks src →
  AllEndpointsInBounds initPosRanks acc →
  AllEndpointsInBounds initPosRanks (collectDefSynTermS src us acc)
@0 collectDefSynBranch-endpoints :
  ∀ {@0 α} {@0 d' : NameData} {@0 c : NameDataCon d'} (src : PosNode) (b : Branch α c) acc →
  InBoundsNode initPosRanks src →
  AllEndpointsInBounds initPosRanks acc →
  AllEndpointsInBounds initPosRanks (collectDefSynBranch src b acc)
@0 collectDefSynBranches-endpoints :
  ∀ {@0 α} {@0 d' : NameData} {@0 cs : RScope (NameDataCon d')} (src : PosNode) (bs : Branches α d' cs) acc →
  InBoundsNode initPosRanks src →
  AllEndpointsInBounds initPosRanks acc →
  AllEndpointsInBounds initPosRanks (collectDefSynBranches src bs acc)

collectDefSynSort-endpoints src (STyp l)     acc hs he = collectDefSynTerm-endpoints src l acc hs he
collectDefSynSort-endpoints src (SProp l)    acc hs he = collectDefSynTerm-endpoints src l acc hs he
collectDefSynSort-endpoints src (SSSet l)    acc hs he = collectDefSynTerm-endpoints src l acc hs he
collectDefSynSort-endpoints _   (SInf _)     _   _  he = he
collectDefSynSort-endpoints _   (SPropInf _) _   _  he = he
collectDefSynSort-endpoints _   (SSSetInf _) _   _  he = he

collectDefSynType-endpoints src (El s u) acc hs he =
  collectDefSynTerm-endpoints src u _ hs (collectDefSynSort-endpoints src s acc hs he)

collectDefSynTermS-endpoints _ TSNil acc _ he = he
collectDefSynTermS-endpoints src (TSCons u us) acc hs he =
  collectDefSynTermS-endpoints src us _ hs (collectDefSynTerm-endpoints src u acc hs he)

collectDefSynBranch-endpoints src (BBranch _ _ rhs) acc hs he = collectDefSynTerm-endpoints src rhs acc hs he
collectDefSynBranch-endpoints _   (BAbsurd _ _)     _   _  he = he

collectDefSynBranches-endpoints _ BsNil acc _ he = he
collectDefSynBranches-endpoints src (BsCons b bs) acc hs he =
  collectDefSynBranches-endpoints src bs _ hs (collectDefSynBranch-endpoints src b acc hs he)

collectDefSynTerm-endpoints _ (TVar _) _ _ he = he
collectDefSynTerm-endpoints src (TDef g) acc hs he =
  allCons (hs , defNode-inBounds g) he
collectDefSynTerm-endpoints src (TData d' ps is) acc hs he =
  collectDefSynTermS-endpoints src is _ hs
    (collectDefSynTermS-endpoints src ps _ hs (allCons (hs , dataNode-inBounds d') he))
collectDefSynTerm-endpoints src (TRec rn ps) acc hs he =
  collectDefSynTermS-endpoints src ps _ hs (allCons (hs , recNode-inBounds rn) he)
collectDefSynTerm-endpoints src (TDataCon {d = d'} _ us) acc hs he =
  collectDefSynTermS-endpoints src us _ hs (allCons (hs , dataNode-inBounds d') he)
collectDefSynTerm-endpoints src (TRecCon rn us) acc hs he =
  collectDefSynTermS-endpoints src us _ hs (allCons (hs , recNode-inBounds rn) he)
collectDefSynTerm-endpoints src (TLam _ b) acc hs he = collectDefSynTerm-endpoints src b acc hs he
collectDefSynTerm-endpoints src (TApp u v) acc hs he =
  collectDefSynTerm-endpoints src v _ hs (collectDefSynTerm-endpoints src u acc hs he)
collectDefSynTerm-endpoints src (TProj {rn = rn} u _) acc hs he =
  collectDefSynTerm-endpoints src u _ hs (allCons (hs , recNode-inBounds rn) he)
collectDefSynTerm-endpoints src (TCase d' _ u bs m) acc hs he =
  collectDefSynBranches-endpoints src bs _ hs
    (collectDefSynType-endpoints src m _ hs
      (collectDefSynTerm-endpoints src u _ hs (allCons (hs , dataNode-inBounds d') he)))
collectDefSynTerm-endpoints src (TPi _ _ a b) acc hs he =
  collectDefSynType-endpoints src b _ hs (collectDefSynType-endpoints src a acc hs he)
collectDefSynTerm-endpoints src (TSort s) acc hs he = collectDefSynSort-endpoints src s acc hs he
collectDefSynTerm-endpoints _ TLevel _ _ he = he
collectDefSynTerm-endpoints _ TLZero _ _ he = he
collectDefSynTerm-endpoints src (TLSuc u) acc hs he = collectDefSynTerm-endpoints src u acc hs he
collectDefSynTerm-endpoints src (TLMax u v) acc hs he =
  collectDefSynTerm-endpoints src v _ hs (collectDefSynTerm-endpoints src u acc hs he)
collectDefSynTerm-endpoints _ (TPrimTy _) _ _ he = he
collectDefSynTerm-endpoints _ (TLit _) _ _ he = he
collectDefSynTerm-endpoints src (TLet _ u v) acc hs he =
  collectDefSynTerm-endpoints src v _ hs (collectDefSynTerm-endpoints src u acc hs he)
collectDefSynTerm-endpoints src (TAnn u a) acc hs he =
  collectDefSynType-endpoints src a _ hs (collectDefSynTerm-endpoints src u acc hs he)

@0 collectSPEdges-syn-endpoints :
  ∀ env src {@0 α} {ctx : Context α} {u : Term α} acc
  (hs : InBoundsNode initPosRanks src)
  (hb : AllSrcInBounds initPosRanks acc)
  (hnl : NoLetCtx ctx)
  (hsp : SynSPTerm u) →
  AllEndpointsInBounds initPosRanks acc →
  AllEndpointsInBounds initPosRanks (fst (collectSPEdges-syn env src {ctx = ctx} acc hs hb hnl hsp))
collectSPEdges-syn-endpoints _ _ _ _ _ _ (sspAtom _) he = he
collectSPEdges-syn-endpoints _ _ _ hs _ _ (sspData {d = d} _ _) he =
  allCons (hs , dataNode-inBounds d) he
collectSPEdges-syn-endpoints _ _ _ hs _ _ (sspRec {rn = rn} _) he =
  allCons (hs , recNode-inBounds rn) he
collectSPEdges-syn-endpoints env src {ctx = ctx} acc hs hb hnl (sspPi {a = a} _ hb') he =
  collectSPEdges-syn-endpoints env src {ctx = ctx , _ ∶ a} acc hs hb (nlcArg hnl) hb' he

@0 collectSPTelEdges-syn-endpoints :
  ∀ env src {@0 α rβ} {ctx : Context α} {tel : Telescope α rβ} acc
  (hs : InBoundsNode initPosRanks src)
  (hb : AllSrcInBounds initPosRanks acc)
  (hnl : NoLetCtx ctx)
  (hsp : SynSPTel tel) →
  AllEndpointsInBounds initPosRanks acc →
  AllEndpointsInBounds initPosRanks (fst (collectSPTelEdges-syn env src {ctx = ctx} acc hs hb hnl hsp))
collectSPTelEdges-syn-endpoints _ _ _ _ _ _ ssptEmpty he = he
collectSPTelEdges-syn-endpoints env src {ctx = ctx} acc hs hb hnl (ssptExtend {x = x} {a = a} ha hrest) he =
  let (_ , _ , hb1) = collectSPEdges-syn env src {ctx = ctx} acc hs hb hnl ha
      he1 = collectSPEdges-syn-endpoints env src {ctx = ctx} acc hs hb hnl ha he
  in collectSPTelEdges-syn-endpoints env src {ctx = ctx , x ∶ a} _ hs hb1 (nlcArg hnl) hrest he1

opaque
  unfolding ScopeThings RScope inSplitCase
            collectAllDefPosEdges-val
            collectDataPosEdges-syn
            collectAllDataPosEdges-syn
            collectAllRecPosEdges-syn

  @0 collectAllDefPosEdges-endpoints :
    ∀ {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameIn defScope) acc
    (hb : AllSrcInBounds initPosRanks acc) (hns : AllNonStrict acc) →
    AllEndpointsInBounds initPosRanks acc →
    AllEndpointsInBounds initPosRanks (fst (collectAllDefPosEdges-val s f acc hb hns))
  collectAllDefPosEdges-endpoints ([] ⟨ refl ⟩) _ _ _ _ he = he
  collectAllDefPosEdges-endpoints ((Erased x ∷ s) ⟨ refl ⟩) f acc hb hns he
    with getBody sig (f (⟨ x ⟩ inHere))
  ... | Nothing =
        collectAllDefPosEdges-endpoints (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) acc hb hns he
  ... | Just body =
        let d0  = f (⟨ x ⟩ inHere)
            src = PNDef (posIdxToNat (value (proj₂ d0)))
            he1 = collectDefSynTerm-endpoints src body acc (defNode-inBounds d0) he
        in collectAllDefPosEdges-endpoints (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
             (collectDefSynTerm src body acc)
             (collectDefSynTerm-bounds body (defNode-inBounds d0) hb)
             (collectDefSynTerm-nonStrict body hns) he1

  @0 collectDataPosEdges-syn-endpoints :
    ∀ penv (d : NameData) {@0 rα : RScope Name} (s : Singleton rα)
      (f : NameInR rα → NameDataCon d) acc
      (hb : AllSrcInBounds initPosRanks acc)
      (hsyn : ∀ c → SynSPTel (conIndTel (sigCons sig d (f c)))) →
    AllEndpointsInBounds initPosRanks acc →
    AllEndpointsInBounds initPosRanks (fst (collectDataPosEdges-syn penv d s f acc hb hsyn))
  collectDataPosEdges-syn-endpoints _ _ ([] ⟨ refl ⟩) _ _ _ _ he = he
  collectDataPosEdges-syn-endpoints penv d ((Erased x ∷ s) ⟨ refl ⟩) f acc hb hsyn he =
    let (es1 , _ , hb1) =
          collectSPTelEdges-syn penv (PNData (posIdxToNat (value (proj₂ d))))
            {ctx = addContextTel CtxEmpty (dataParTel (sigData sig d))}
            acc (dataNode-inBounds d) hb
            (noLetCtx-addTel (dataParTel (sigData sig d)) nlcEmpty)
            (hsyn (⟨ x ⟩ inRHere))
        he1 =
          collectSPTelEdges-syn-endpoints penv (PNData (posIdxToNat (value (proj₂ d))))
            {ctx = addContextTel CtxEmpty (dataParTel (sigData sig d))}
            acc (dataNode-inBounds d) hb
            (noLetCtx-addTel (dataParTel (sigData sig d)) nlcEmpty)
            (hsyn (⟨ x ⟩ inRHere)) he
    in collectDataPosEdges-syn-endpoints penv d (s ⟨ refl ⟩)
         (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y))) es1 hb1
         (λ y → hsyn (⟨ proj₁ y ⟩ inRThere (proj₂ y))) he1

  @0 collectAllDataPosEdges-syn-endpoints :
    ∀ penv {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameData) acc
      (hb : AllSrcInBounds initPosRanks acc)
      (hsyn : ∀ d c → SynSPTel (conIndTel (sigCons sig (f d) c))) →
    AllEndpointsInBounds initPosRanks acc →
    AllEndpointsInBounds initPosRanks (fst (collectAllDataPosEdges-syn penv s f acc hb hsyn))
  collectAllDataPosEdges-syn-endpoints _ ([] ⟨ refl ⟩) _ _ _ _ he = he
  collectAllDataPosEdges-syn-endpoints penv ((Erased x ∷ s) ⟨ refl ⟩) f acc hb hsyn he =
    let d = f (⟨ x ⟩ inHere)
        (es1 , _ , hb1) = collectDataPosEdges-syn penv d (singDataCons d) id acc hb (hsyn (⟨ x ⟩ inHere))
        he1 = collectDataPosEdges-syn-endpoints penv d (singDataCons d) id acc hb (hsyn (⟨ x ⟩ inHere)) he
    in collectAllDataPosEdges-syn-endpoints penv (s ⟨ refl ⟩)
         (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) es1 hb1
         (λ y c → hsyn (⟨ proj₁ y ⟩ inThere (proj₂ y)) c) he1

  @0 collectAllRecPosEdges-syn-endpoints :
    ∀ penv {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameRec) acc
      (hb : AllSrcInBounds initPosRanks acc)
      (hsyn : ∀ rn → SynSPTel (recConArgTel (sigRecs sig (f rn)))) →
    AllEndpointsInBounds initPosRanks acc →
    AllEndpointsInBounds initPosRanks (fst (collectAllRecPosEdges-syn penv s f acc hb hsyn))
  collectAllRecPosEdges-syn-endpoints _ ([] ⟨ refl ⟩) _ _ _ _ he = he
  collectAllRecPosEdges-syn-endpoints penv ((Erased x ∷ s) ⟨ refl ⟩) f acc hb hsyn he =
    let rn = f (⟨ x ⟩ inHere)
        (es1 , _ , hb1) =
          collectSPTelEdges-syn penv (PNRec (posIdxToNat (value (proj₂ rn))))
            {ctx = addContextTel CtxEmpty (recParTel (sigRecs sig rn))}
            acc (recNode-inBounds rn) hb
            (noLetCtx-addTel (recParTel (sigRecs sig rn)) nlcEmpty)
            (hsyn (⟨ x ⟩ inHere))
        he1 =
          collectSPTelEdges-syn-endpoints penv (PNRec (posIdxToNat (value (proj₂ rn))))
            {ctx = addContextTel CtxEmpty (recParTel (sigRecs sig rn))}
            acc (recNode-inBounds rn) hb
            (noLetCtx-addTel (recParTel (sigRecs sig rn)) nlcEmpty)
            (hsyn (⟨ x ⟩ inHere)) he
    in collectAllRecPosEdges-syn-endpoints penv (s ⟨ refl ⟩)
         (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) es1 hb1
         (λ y → hsyn (⟨ proj₁ y ⟩ inThere (proj₂ y))) he1

  @0 extractedEdges-endpoints :
    (hData : ∀ d c → SynSPTel (conIndTel (sigCons sig d c))) →
    (hRec  : ∀ rn → SynSPTel (recConArgTel (sigRecs sig rn))) →
    AllEndpointsInBounds initPosRanks (extractedEdges hData hRec)
  extractedEdges-endpoints hData hRec =
    let (defDeps , _ , hb0 , _) = collectAllDefPosEdges-val singDefScope id [] allNil allNil
        he0                     = collectAllDefPosEdges-endpoints singDefScope id [] allNil allNil allNil
        (syn1 , _)              = collectAllDataSynPosEdges-val singDataScope id defDeps
        (syn2 , _)              = collectAllRecSynPosEdges-val  singRecScope  id syn1
        penv                    = MkPosDepEnv allZerosList syn2
        (e1 , _ , hb1)          = collectAllDataPosEdges-syn penv singDataScope id defDeps hb0 hData
        he1                     = collectAllDataPosEdges-syn-endpoints penv singDataScope id defDeps hb0 hData he0
    in collectAllRecPosEdges-syn-endpoints penv singRecScope id e1 hb1 hRec he1

------------------------------------------------------------------------
-- 3. Unrestricted `GeneralStructuralPositivity` (NO `spBoundSum`, NO supplied bound!)

record GeneralStructuralPositivity : Set where
  constructor generalStructuralPositivity
  field
    @0 gspDataCons : ∀ (d : NameData) (c : NameDataCon d) → SynSPTel (conIndTel (sigCons sig d c))
    @0 gspRecs     : ∀ (rn : NameRec) → SynSPTel (recConArgTel (sigRecs sig rn))
    @0 gspNoCycle  : NoStrictCycle (extractedEdges gspDataCons gspRecs)

open GeneralStructuralPositivity public

-- Helper: construct `GeneralStructuralPositivity` from ANY valid rank assignment (no sum bound!)
@0 generalStructuralPositivity-from-bound :
  (hData : ∀ d c → SynSPTel (conIndTel (sigCons sig d c))) →
  (hRec  : ∀ rn → SynSPTel (recConArgTel (sigRecs sig rn))) →
  (bound : PosRanks) →
  ValidRanks (extractedEdges hData hRec) bound →
  GeneralStructuralPositivity
generalStructuralPositivity-from-bound hData hRec _ hv =
  generalStructuralPositivity hData hRec (validRanks-no-strict-cycle hv)

-- Backward compatibility: every C02 `StructuralPositivity` implies `GeneralStructuralPositivity`!
@0 structuralPositivity-to-general : StructuralPositivity → GeneralStructuralPositivity
structuralPositivity-to-general sp =
  generalStructuralPositivity-from-bound (spDataCons sp) (spRecs sp) (spBound sp) (spBoundValid sp)

-- MAIN THEOREM: Unrestricted `computePosRanks` completeness!
@0 computePosRanks-general-val :
  (gsp : GeneralStructuralPositivity) →
  Σ[ pr ∈ PosRanks ]
    (EventuallyValue (computePosRanks sig) pr
     × IsLeastValidAbove (extractedEdges (gspDataCons gsp) (gspRecs gsp)) initPosRanks pr)
computePosRanks-general-val gsp =
  let (defDeps , evDef , hb0 , _) = collectAllDefPosEdges-val singDefScope id [] allNil allNil
      (syn1 , evSyn1)             = collectAllDataSynPosEdges-val singDataScope id defDeps
      (syn2 , evSyn2)             = collectAllRecSynPosEdges-val  singRecScope  id syn1
      penv                        = MkPosDepEnv allZerosList syn2
      (e1 , evE1 , hb1)           = collectAllDataPosEdges-syn penv singDataScope id defDeps hb0 (gspDataCons gsp)
      (e2 , evE2 , _)             = collectAllRecPosEdges-syn  penv singRecScope  id e1      hb1 (gspRecs gsp)
      hEnd : AllEndpointsInBounds initPosRanks e2
      hEnd = extractedEdges-endpoints (gspDataCons gsp) (gspRecs gsp)
      (pr' , eqRel , _ , _) =
        relaxPosRanks-converges-noCycle allZerosList e2 initPosRanks
          hEnd (gspNoCycle gsp) allZerosList-budget-ok
      evFull : EventuallyValue (computePosRanks sig) pr'
      evFull =
        evVal-bind evDef
          (evVal-bind evSyn1
            (evVal-bind evSyn2
              (evVal-bind evE1
                (evVal-static-bind evE2 eqRel))))
  in pr' , evFull , relaxPosRanks-is-least allZerosList e2 initPosRanks pr' eqRel

-- Convenience corollary with explicit valid upper bound (no sum bound!)
@0 computePosRanks-general-from-bound :
  (hData : ∀ d c → SynSPTel (conIndTel (sigCons sig d c))) →
  (hRec  : ∀ rn → SynSPTel (recConArgTel (sigRecs sig rn))) →
  (bound : PosRanks) →
  ValidRanks (extractedEdges hData hRec) bound →
  Σ[ pr ∈ PosRanks ]
    (EventuallyValue (computePosRanks sig) pr
     × (ValidRanks (extractedEdges hData hRec) pr × RanksLe pr bound))
computePosRanks-general-from-bound hData hRec bound hv =
  let (pr , ev , hv' , _ , hmin) =
        computePosRanks-general-val (generalStructuralPositivity-from-bound hData hRec bound hv)
  in pr , ev , hv' , hmin bound hv (ranksLe-init bound)
