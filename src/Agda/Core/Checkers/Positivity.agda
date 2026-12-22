open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Positivity
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck

module Agda.Core.Checkers.Positivity
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

{-# FOREIGN AGDA2HS import Agda.Core.TCM.Instances #-}

private open module @0 G = Globals globals

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rβ : RScope Name

---------------------------------------------------------------------------------------------------
                     {- Rank-Indexed Strict Positivity Checking -}
---------------------------------------------------------------------------------------------------

checkNoOcc : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α) → (u : Term α) → TCM (NoOcc pr r Γ u)
checkNoOccTermS : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α) → (us : TermS α rβ) → TCM (NoOccTermS pr r Γ us)
checkNoOccBranches : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α)
                   → {d' : NameData} {@0 cs : RScope (NameDataCon d')}
                   → (rz : Singleton cs)
                   → (dt' : Datatype d')
                   → (ps : TermS α (dataParScope d'))
                   → (bs : Branches α d' cs)
                   → TCM (NoOccBranches pr r Γ dt' ps bs)

checkSPTypeCheck : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α) → (u : Term α) → TCM (SPType pr r Γ u)
checkSPBranches : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α)
                → {d' : NameData} {@0 cs : RScope (NameDataCon d')}
                → (rz : Singleton cs)
                → (dt' : Datatype d')
                → (ps : TermS α (dataParScope d'))
                → (bs : Branches α d' cs)
                → TCM (SPBranches pr r Γ dt' ps bs)

checkNoOccBranch : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α)
                 → {d' : NameData} {@0 c : NameDataCon d'}
                 → (dt' : Datatype d')
                 → (ps : TermS α (dataParScope d'))
                 → (b : Branch α c)
                 → TCM (NoOccBranch pr r Γ dt' ps b)
checkNoOccBranch pr r ctx dt' ps (BBranch (sing c) rF rhs) = do
  con ⟨ ceq ⟩ ← tcmGetConstructor c
  nrhs ← checkNoOcc pr r (branchCtx ctx con ps) rhs
  return (noOccBBranch' c con ceq rF rhs nrhs)
checkNoOccBranch pr r ctx dt' ps (BAbsurd (sing c) rF) =
  return (NoOccBAbsurd c rF)
{-# COMPILE AGDA2HS checkNoOccBranch #-}

checkNoOccBranches pr r ctx (sing cons) dt' ps bs =
  caseRScope cons
    (λ where {{refl}} → caseBsNil bs (λ where {{refl}} → return NoOccBsNil))
    (λ ch ct → λ where
      {{refl}} → caseBsCons bs (λ bh bt → λ where
        {{refl}} → NoOccBsCons <$> checkNoOccBranch pr r ctx dt' ps bh
                               <*> checkNoOccBranches pr r ctx (singBranches bt) dt' ps bt))
{-# COMPILE AGDA2HS checkNoOccBranches #-}

checkNoOccTermS pr r ctx ⌈⌉ = return NoOccNil
checkNoOccTermS pr r ctx (_ ↦ u ◂ us) =
  NoOccCons <$> checkNoOcc pr r ctx u <*> checkNoOccTermS pr r ctx us
{-# COMPILE AGDA2HS checkNoOccTermS #-}

checkNoOccWhnf : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α) → (u : Term α) → TCM (NoOcc pr r Γ u)
checkNoOccWhnf pr r ctx (TVar y) = return NoOccVar
checkNoOccWhnf pr r ctx (TDef f) = do
  rsig ← tcmSignature
  let mb = singCong (λ s → getBody s f) rsig
  case mb of λ where
    (Nothing ⟨ eq ⟩) → return (noOccDef' Nothing eq refl)
    (Just _  ⟨ _  ⟩) → tcError "unexpected non-reduced function definition in positivity check"
checkNoOccWhnf pr r ctx (TData d' ps is) =
  ifDec (((dataRank pr d' < r) == True) ⟨ isEquality (dataRank pr d' < r) True ⟩)
    (λ where {{lt}} → do
      nps ← checkNoOccTermS pr r ctx ps
      nis ← checkNoOccTermS pr r ctx is
      return (NoOccData d' lt nps nis))
    (tcError "negative or disallowed occurrence of datatype in its own constructor")
checkNoOccWhnf pr r ctx (TRec rn ps) =
  ifDec (((recRank pr rn < r) == True) ⟨ isEquality (recRank pr rn < r) True ⟩)
    (λ where {{lt}} → do
      nps ← checkNoOccTermS pr r ctx ps
      return (NoOccRec rn lt nps))
    (tcError "negative or disallowed occurrence of record in positivity check")
checkNoOccWhnf pr r ctx (TDataCon {d = d'} c us) =
  ifDec (((dataRank pr d' < r) == True) ⟨ isEquality (dataRank pr d' < r) True ⟩)
    (λ where {{lt}} → do
      nus ← checkNoOccTermS pr r ctx us
      return (NoOccDataCon c lt nus))
    (tcError "disallowed constructor occurrence of datatype in positivity check")
checkNoOccWhnf pr r ctx (TRecCon rn us) =
  ifDec (((recRank pr rn < r) == True) ⟨ isEquality (recRank pr rn < r) True ⟩)
    (λ where {{lt}} → do
      nus ← checkNoOccTermS pr r ctx us
      return (NoOccRecCon rn lt nus))
    (tcError "disallowed constructor occurrence of record in positivity check")
checkNoOccWhnf pr r ctx (TLam x body) =
  NoOccLam {dom = sortType levelSort} <$> checkNoOcc pr r (ctx , x ∶ sortType levelSort) body
checkNoOccWhnf pr r ctx (TApp u v) =
  NoOccApp <$> checkNoOcc pr r ctx u <*> checkNoOcc pr r ctx v
checkNoOccWhnf pr r ctx (TProj {rn = rn} u f) =
  ifDec (((recRank pr rn < r) == True) ⟨ isEquality (recRank pr rn < r) True ⟩)
    (λ where {{lt}} → do
      nu ← checkNoOcc pr r ctx u
      return (NoOccProj f lt nu))
    (tcError "disallowed projection occurrence of record in positivity check")
checkNoOccWhnf pr r ctx (TCase {x = x} d' rIx u bs m) =
  ifDec (((dataRank pr d' < r) == True) ⟨ isEquality (dataRank pr d' < r) True ⟩)
    (λ where {{lt}} → do
      El _ tu , _ ← inferType ctx u
      d'' , (ps , _) ⟨ _ ⟩ ← reduceToData ctx tu "positivity: case scrutinee not a datatype"
      Erased refl ← convNamesIn d' d''
      dt' ⟨ deq ⟩ ← tcmGetDatatype d'
      nu  ← checkNoOcc pr r ctx u
      nm  ← checkNoOcc pr r (caseMotiveCtx ctx d' dt' rIx ps x) (unType m)
      nbs ← checkNoOccBranches pr r ctx (singBranches bs) dt' ps bs
      return (noOccCase' d' dt' deq rIx bs m lt nu nm nbs))
    (tcError "disallowed case occurrence of datatype in positivity check")
checkNoOccWhnf pr r ctx (TPi _ x a b) =
  NoOccPi <$> checkNoOcc pr r ctx (unType a) <*> checkNoOcc pr r (ctx , x ∶ a) (unType b)
checkNoOccWhnf pr r ctx (TSort (STyp l)) = NoOccSortTyp <$> checkNoOcc pr r ctx l
checkNoOccWhnf pr r ctx (TSort (SProp l)) = NoOccSortProp <$> checkNoOcc pr r ctx l
checkNoOccWhnf pr r ctx (TSort (SSSet l)) = NoOccSortSSet <$> checkNoOcc pr r ctx l
checkNoOccWhnf pr r ctx (TSort (SInf _)) = return NoOccSortInf
checkNoOccWhnf pr r ctx (TSort (SPropInf _)) = return NoOccSortPropInf
checkNoOccWhnf pr r ctx (TSort (SSSetInf _)) = return NoOccSortSSetInf
checkNoOccWhnf pr r ctx TLevel = return NoOccLevel
checkNoOccWhnf pr r ctx TLZero = return NoOccLZero
checkNoOccWhnf pr r ctx (TLSuc l) = NoOccLSuc <$> checkNoOcc pr r ctx l
checkNoOccWhnf pr r ctx (TLMax l1 l2) = NoOccLMax <$> checkNoOcc pr r ctx l1 <*> checkNoOcc pr r ctx l2
checkNoOccWhnf pr r ctx (TPrimTy _) = return NoOccPrimTy
checkNoOccWhnf pr r ctx (TLit _) = return NoOccLit
checkNoOccWhnf pr r ctx (TLet _ _ _) =
  tcError "unexpected let in WHNF during positivity check"
checkNoOccWhnf pr r ctx (TAnn u a) =
  NoOccAnn <$> checkNoOcc pr r ctx u <*> checkNoOcc pr r ctx (unType a)
{-# COMPILE AGDA2HS checkNoOccWhnf #-}

checkNoOccFast      : (pr : PosRanks) → (r : Nat) → (Γ : Context α) → (u : Term α) → Maybe (NoOcc pr r Γ u)
checkNoOccTermSFast : (pr : PosRanks) → (r : Nat) → (Γ : Context α) → (us : TermS α rβ) → Maybe (NoOccTermS pr r Γ us)

checkNoOccTermSFast _  _ _   TSNil         = Just NoOccNil
checkNoOccTermSFast pr r ctx (TSCons u us) =
  NoOccCons <$> checkNoOccFast pr r ctx u <*> checkNoOccTermSFast pr r ctx us

checkNoOccFast _  _ _   (TVar y) = Just (NoOccVar {y = y})
checkNoOccFast pr r _   (TDef f) =
  ifDec (((defRank pr f < r) == True) ⟨ isEquality (defRank pr f < r) True ⟩)
    (λ where {{lt}} → Just (NoOccDefRank f lt))
    Nothing
checkNoOccFast pr r ctx (TData d' ps is) =
  ifDec (((dataRank pr d' < r) == True) ⟨ isEquality (dataRank pr d' < r) True ⟩)
    (λ where {{lt}} → NoOccData d' lt <$> checkNoOccTermSFast pr r ctx ps <*> checkNoOccTermSFast pr r ctx is)
    Nothing
checkNoOccFast pr r ctx (TRec rn ps) =
  ifDec (((recRank pr rn < r) == True) ⟨ isEquality (recRank pr rn < r) True ⟩)
    (λ where {{lt}} → NoOccRec rn lt <$> checkNoOccTermSFast pr r ctx ps)
    Nothing
checkNoOccFast pr r ctx (TDataCon {d = d'} c us) =
  ifDec (((dataRank pr d' < r) == True) ⟨ isEquality (dataRank pr d' < r) True ⟩)
    (λ where {{lt}} → NoOccDataCon c lt <$> checkNoOccTermSFast pr r ctx us)
    Nothing
checkNoOccFast pr r ctx (TRecCon rn us) =
  ifDec (((recRank pr rn < r) == True) ⟨ isEquality (recRank pr rn < r) True ⟩)
    (λ where {{lt}} → NoOccRecCon rn lt <$> checkNoOccTermSFast pr r ctx us)
    Nothing
checkNoOccFast pr r ctx (TApp u v) =
  NoOccApp <$> checkNoOccFast pr r ctx u <*> checkNoOccFast pr r ctx v
checkNoOccFast pr r ctx (TProj {rn = rn} u f) =
  ifDec (((recRank pr rn < r) == True) ⟨ isEquality (recRank pr rn < r) True ⟩)
    (λ where {{lt}} → NoOccProj f lt <$> checkNoOccFast pr r ctx u)
    Nothing
checkNoOccFast pr r ctx (TPi _ x a b) =
  NoOccPi <$> checkNoOccFast pr r ctx (unType a) <*> checkNoOccFast pr r (ctx , x ∶ a) (unType b)
checkNoOccFast pr r ctx (TSort (STyp l)) = NoOccSortTyp <$> checkNoOccFast pr r ctx l
checkNoOccFast pr r ctx (TSort (SProp l)) = NoOccSortProp <$> checkNoOccFast pr r ctx l
checkNoOccFast pr r ctx (TSort (SSSet l)) = NoOccSortSSet <$> checkNoOccFast pr r ctx l
checkNoOccFast _  _ _   (TSort (SInf _)) = Just NoOccSortInf
checkNoOccFast _  _ _   (TSort (SPropInf _)) = Just NoOccSortPropInf
checkNoOccFast _  _ _   (TSort (SSSetInf _)) = Just NoOccSortSSetInf
checkNoOccFast _  _ _   TLevel = Just NoOccLevel
checkNoOccFast _  _ _   TLZero = Just NoOccLZero
checkNoOccFast pr r ctx (TLSuc l) = NoOccLSuc <$> checkNoOccFast pr r ctx l
checkNoOccFast pr r ctx (TLMax l1 l2) = NoOccLMax <$> checkNoOccFast pr r ctx l1 <*> checkNoOccFast pr r ctx l2
checkNoOccFast _  _ _   (TPrimTy _) = Just NoOccPrimTy
checkNoOccFast _  _ _   (TLit _) = Just NoOccLit
checkNoOccFast pr r ctx (TAnn u a) = NoOccAnn <$> checkNoOccFast pr r ctx u <*> checkNoOccFast pr r ctx (unType a)
checkNoOccFast _  _ _   (TLam _ _) = Nothing
checkNoOccFast _  _ _   (TCase _ _ _ _ _) = Nothing
checkNoOccFast _  _ _   (TLet _ _ _) = Nothing

{-# COMPILE AGDA2HS checkNoOccFast      #-}
{-# COMPILE AGDA2HS checkNoOccTermSFast #-}

checkNoOccCheckFast : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α) → (u : Term α)
                    → Maybe (NoOcc pr r Γ u) → TCM (NoOcc pr r Γ u)
checkNoOccCheckFast _ _ _ _ (Just p) = return p
checkNoOccCheckFast pr r ctx u Nothing = do
  u' ⟨ ru ⟩ ← reduceTo ctx u
  NoOccRed ru <$> checkNoOccWhnf pr r ctx u'
{-# COMPILE AGDA2HS checkNoOccCheckFast #-}

checkNoOcc {{None}} _ _ _ _ =
  tcError "not enough fuel to check non-occurrence in positivity check"
checkNoOcc {{More {{fl}}}} pr r ctx u =
  checkNoOccCheckFast {{fl = fl}} pr r ctx u (checkNoOccFast pr r ctx u)
{-# COMPILE AGDA2HS checkNoOcc #-}

checkSPBranch : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α)
              → {d' : NameData} {@0 c : NameDataCon d'}
              → (dt' : Datatype d')
              → (ps : TermS α (dataParScope d'))
              → (b : Branch α c)
              → TCM (SPBranch pr r Γ dt' ps b)
checkSPBranch pr r ctx dt' ps (BBranch (sing c) rF rhs) = do
  con ⟨ ceq ⟩ ← tcmGetConstructor c
  srhs ← checkSPTypeCheck pr r (branchCtx ctx con ps) rhs
  return (spBBranch' c con ceq rF rhs srhs)
checkSPBranch pr r ctx dt' ps (BAbsurd (sing c) rF) =
  return (SPBAbsurd c rF)
{-# COMPILE AGDA2HS checkSPBranch #-}

checkSPBranches pr r ctx (sing cons) dt' ps bs =
  caseRScope cons
    (λ where {{refl}} → caseBsNil bs (λ where {{refl}} → return SPBsNil))
    (λ ch ct → λ where
      {{refl}} → caseBsCons bs (λ bh bt → λ where
        {{refl}} → SPBsCons <$> checkSPBranch pr r ctx dt' ps bh
                            <*> checkSPBranches pr r ctx (singBranches bt) dt' ps bt))
{-# COMPILE AGDA2HS checkSPBranches #-}

checkSPParTermS : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α)
                → (ms : List Bool) → (us : TermS α rβ)
                → TCM (SPParTermS pr r Γ ms us)
checkSPParTermS _ _ _ [] TSNil = return SPParNil
checkSPParTermS pr r ctx (False ∷ ms) (TSCons u us) =
  SPParConsNoOcc <$> checkNoOcc pr r ctx u <*> checkSPParTermS pr r ctx ms us
checkSPParTermS pr r ctx (True ∷ ms) (TSCons u us) =
  SPParConsSP <$> checkSPTypeCheck pr r ctx u <*> checkSPParTermS pr r ctx ms us
checkSPParTermS _ _ _ _ _ =
  tcError "positivity: parameter polarity mask length mismatch"
{-# COMPILE AGDA2HS checkSPParTermS #-}

checkSPTypeWhnf : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α) → (v : Term α) → TCM (SPType pr r Γ v)
checkSPTypeWhnf pr r ctx (TData d' ps is) =
  ifDec (((dataRank pr d' <= r) == True) ⟨ isEquality (dataRank pr d' <= r) True ⟩)
    (λ where
      {{le}} → tryTCM
        (do nps ← checkNoOccTermS pr r ctx ps
            nis ← checkNoOccTermS pr r ctx is
            return (SPData d' le nps nis))
        (ifDec (((dataRank pr d' < r) == True) ⟨ isEquality (dataRank pr d' < r) True ⟩)
          (λ where
            {{lt}} → do
              sig0 ⟨ refl ⟩ ← tcmSignature
              sps ← checkSPParTermS pr r ctx (dataParamStrictPos sig0 d') ps
              nis ← checkNoOccTermS pr r ctx is
              return (SPDataNested d' lt sps nis))
          (tcError "negative or disallowed occurrence of datatype in its own constructor")))
    (tcError "negative or disallowed occurrence of datatype in its own constructor")
checkSPTypeWhnf pr r ctx (TRec rn ps) =
  ifDec (((recRank pr rn <= r) == True) ⟨ isEquality (recRank pr rn <= r) True ⟩)
    (λ where
      {{le}} → tryTCM
        (do nps ← checkNoOccTermS pr r ctx ps
            return (SPRec rn le nps))
        (ifDec (((recRank pr rn < r) == True) ⟨ isEquality (recRank pr rn < r) True ⟩)
          (λ where
            {{lt}} → do
              sig0 ⟨ refl ⟩ ← tcmSignature
              sps ← checkSPParTermS pr r ctx (recParamStrictPos sig0 rn) ps
              return (SPRecNested rn lt sps))
          (tcError "negative or disallowed occurrence of record in positivity check")))
    (tcError "negative or disallowed occurrence of record in positivity check")
checkSPTypeWhnf pr r ctx (TPi _ x a b) =
  SPPi <$> checkNoOcc pr r ctx (unType a) <*> checkSPTypeCheck pr r (ctx , x ∶ a) (unType b)
checkSPTypeWhnf pr r ctx (TCase {x = x} d' rIx u0 bs m) =
  ifDec (((dataRank pr d' < r) == True) ⟨ isEquality (dataRank pr d' < r) True ⟩)
    (λ where {{lt}} → do
      El _ tu , _ ← inferType ctx u0
      d'' , (ps , _) ⟨ _ ⟩ ← reduceToData ctx tu "positivity: case scrutinee not a datatype"
      Erased refl ← convNamesIn d' d''
      dt' ⟨ deq ⟩ ← tcmGetDatatype d'
      nu  ← checkNoOcc pr r ctx u0
      nm  ← checkNoOcc pr r (caseMotiveCtx ctx d' dt' rIx ps x) (unType m)
      sbs ← checkSPBranches pr r ctx (singBranches bs) dt' ps bs
      return (spCase' d' dt' deq rIx bs m lt nu nm sbs))
    (tcError "disallowed case occurrence of datatype in positivity check")
checkSPTypeWhnf pr r ctx v =
  SPNoOcc <$> checkNoOccWhnf pr r ctx v
{-# COMPILE AGDA2HS checkSPTypeWhnf #-}

checkSPTypeCheckFast : {{fl : Fuel}} → (pr : PosRanks) → (r : Nat) → (Γ : Context α) → (u : Term α)
                     → Maybe (NoOcc pr r Γ u) → TCM (SPType pr r Γ u)
checkSPTypeCheckFast _ _ _ _ (Just p) = return (SPNoOcc p)
checkSPTypeCheckFast pr r ctx u Nothing = do
  u' ⟨ ru ⟩ ← reduceTo ctx u
  SPRed ru <$> checkSPTypeWhnf pr r ctx u'
{-# COMPILE AGDA2HS checkSPTypeCheckFast #-}

checkSPTypeCheck {{None}} _ _ _ _ =
  tcError "not enough fuel to check strict positivity"
checkSPTypeCheck {{More {{fl}}}} pr r ctx u =
  checkSPTypeCheckFast {{fl = fl}} pr r ctx u (checkNoOccFast pr r ctx u)
{-# COMPILE AGDA2HS checkSPTypeCheck #-}

checkWfDefRankBody : (pr : PosRanks) → (f : NameIn defScope)
                   → (mb : Maybe (Term mempty)) → @0 (getBody sig f ≡ mb)
                   → TCM (WfDefRank pr f)
checkWfDefRankBody _  _ Nothing     eq = return (wdrAxiom' Nothing eq refl)
checkWfDefRankBody pr f (Just body) eq =
  ifDec (((termRankBounded pr (defRank pr f) body) == True) ⟨ isEquality (termRankBounded pr (defRank pr f) body) True ⟩)
    (λ where {{ok}} → return (wdrFun' (Just body) eq body refl ok))
    (tcError "positivity rank check failed: function definition exceeds its assigned rank")
{-# COMPILE AGDA2HS checkWfDefRankBody #-}

checkWfDefRank : (pr : PosRanks) → (f : NameIn defScope) → TCM (WfDefRank pr f)
checkWfDefRank pr f = do
  rsig ← tcmSignature
  let (mb ⟨ eq ⟩) = singCong (λ s → getBody s f) rsig
  checkWfDefRankBody pr f mb eq
{-# COMPILE AGDA2HS checkWfDefRank #-}

checkSPType : (pr : PosRanks) → (r : Nat) → (Γ : Context α) → (u : Term α) → TCM (SPType pr r Γ u)
checkSPType pr r ctx u = do
  I {{fl}} ← tcmFuel
  checkSPTypeCheck pr r ctx u
{-# COMPILE AGDA2HS checkSPType #-}

checkSPTelescope : (pr : PosRanks) → (r : Nat) → (Γ : Context α) → (tel : Telescope α rβ) → TCM (SPTelescope pr r Γ tel)
checkSPTelescope pr r ctx EmptyTel = return SPTelEmpty
checkSPTelescope pr r ctx (ExtendTel _ x a rest) =
  SPTelExtend <$> checkSPType pr r ctx (unType a)
              <*> checkSPTelescope pr r (ctx , x ∶ a) rest
{-# COMPILE AGDA2HS checkSPTelescope #-}

---------------------------------------------------------------------------------------------------
                 {- Automatic Bellman-Ford Positivity Rank Inference -}
---------------------------------------------------------------------------------------------------

data PosNode : Set where
  PNData : Nat → PosNode
  PNRec  : Nat → PosNode
  PNDef  : Nat → PosNode
{-# COMPILE AGDA2HS PosNode #-}

eqPosNode : PosNode → PosNode → Bool
eqPosNode (PNData a) (PNData b) = a == b
eqPosNode (PNRec  a) (PNRec  b) = a == b
eqPosNode (PNDef  a) (PNDef  b) = a == b
eqPosNode _          _          = False
{-# COMPILE AGDA2HS eqPosNode #-}

record PosEdge : Set where
  no-eta-equality; pattern
  constructor MkPosEdge
  field
    peFrom   : PosNode
    peTo     : PosNode
    peStrict : Bool     -- True: rank(peTo) < rank(peFrom); False: rank(peTo) <= rank(peFrom)
open PosEdge public
{-# COMPILE AGDA2HS PosEdge #-}

record PosDepEnv : Set where
  no-eta-equality; pattern
  constructor MkPosDepEnv
  field
    pdeFuel : List Nat
    pdeDeps : List PosEdge
open PosDepEnv public
{-# COMPILE AGDA2HS PosDepEnv #-}

posIdxToNat : Index → Nat
posIdxToNat Zero    = 0
posIdxToNat (Suc i) = 1 + posIdxToNat i
{-# COMPILE AGDA2HS posIdxToNat #-}

-- Purely syntactic dependency collector for function bodies (`strict = False` edges)
collectDefSynTerm     : PosNode → Term α → List PosEdge → List PosEdge
collectDefSynSort     : PosNode → Sort α → List PosEdge → List PosEdge
collectDefSynType     : PosNode → Type α → List PosEdge → List PosEdge
collectDefSynTermS    : PosNode → TermS α rβ → List PosEdge → List PosEdge
collectDefSynBranch   : {@0 d' : NameData} {@0 c : NameDataCon d'} → PosNode → Branch α c → List PosEdge → List PosEdge
collectDefSynBranches : {@0 d' : NameData} {@0 cs : RScope (NameDataCon d')} → PosNode → Branches α d' cs → List PosEdge → List PosEdge

collectDefSynSort src (STyp l)     acc = collectDefSynTerm src l acc
collectDefSynSort src (SProp l)    acc = collectDefSynTerm src l acc
collectDefSynSort src (SSSet l)    acc = collectDefSynTerm src l acc
collectDefSynSort _   (SInf _)     acc = acc
collectDefSynSort _   (SPropInf _) acc = acc
collectDefSynSort _   (SSSetInf _) acc = acc

collectDefSynType src (El s u) acc = collectDefSynTerm src u (collectDefSynSort src s acc)

collectDefSynTermS _   TSNil         acc = acc
collectDefSynTermS src (TSCons u us) acc = collectDefSynTermS src us (collectDefSynTerm src u acc)

collectDefSynBranch src (BBranch _ _ rhs) acc = collectDefSynTerm src rhs acc
collectDefSynBranch _   (BAbsurd _ _)     acc = acc

collectDefSynBranches _   BsNil         acc = acc
collectDefSynBranches src (BsCons b bs) acc = collectDefSynBranches src bs (collectDefSynBranch src b acc)

collectDefSynTerm _   (TVar _) acc = acc
collectDefSynTerm src (TDef g) acc =
  MkPosEdge src (PNDef (posIdxToNat (value (proj₂ g)))) False ∷ acc
collectDefSynTerm src (TData d' ps is) acc =
  let acc0 = MkPosEdge src (PNData (posIdxToNat (value (proj₂ d')))) False ∷ acc
  in collectDefSynTermS src is (collectDefSynTermS src ps acc0)
collectDefSynTerm src (TRec rn ps) acc =
  let acc0 = MkPosEdge src (PNRec (posIdxToNat (value (proj₂ rn)))) False ∷ acc
  in collectDefSynTermS src ps acc0
collectDefSynTerm src (TDataCon {d = d'} _ us) acc =
  let acc0 = MkPosEdge src (PNData (posIdxToNat (value (proj₂ d')))) False ∷ acc
  in collectDefSynTermS src us acc0
collectDefSynTerm src (TRecCon rn us) acc =
  let acc0 = MkPosEdge src (PNRec (posIdxToNat (value (proj₂ rn)))) False ∷ acc
  in collectDefSynTermS src us acc0
collectDefSynTerm src (TLam _ b) acc = collectDefSynTerm src b acc
collectDefSynTerm src (TApp u v) acc = collectDefSynTerm src v (collectDefSynTerm src u acc)
collectDefSynTerm src (TProj {rn = rn} u _) acc =
  let acc0 = MkPosEdge src (PNRec (posIdxToNat (value (proj₂ rn)))) False ∷ acc
  in collectDefSynTerm src u acc0
collectDefSynTerm src (TCase d' _ u bs m) acc =
  let acc0 = MkPosEdge src (PNData (posIdxToNat (value (proj₂ d')))) False ∷ acc
      acc1 = collectDefSynTerm src u acc0
      acc2 = collectDefSynType src m acc1
  in collectDefSynBranches src bs acc2
collectDefSynTerm src (TPi _ _ a b) acc = collectDefSynType src b (collectDefSynType src a acc)
collectDefSynTerm src (TSort s) acc = collectDefSynSort src s acc
collectDefSynTerm _   TLevel acc = acc
collectDefSynTerm _   TLZero acc = acc
collectDefSynTerm src (TLSuc u) acc = collectDefSynTerm src u acc
collectDefSynTerm src (TLMax u v) acc = collectDefSynTerm src v (collectDefSynTerm src u acc)
collectDefSynTerm _   (TPrimTy _) acc = acc
collectDefSynTerm _   (TLit _) acc = acc
collectDefSynTerm src (TLet _ u v) acc = collectDefSynTerm src v (collectDefSynTerm src u acc)
collectDefSynTerm src (TAnn u a) acc = collectDefSynType src a (collectDefSynTerm src u acc)

{-# COMPILE AGDA2HS collectDefSynTerm     #-}
{-# COMPILE AGDA2HS collectDefSynSort     #-}
{-# COMPILE AGDA2HS collectDefSynType     #-}
{-# COMPILE AGDA2HS collectDefSynTermS    #-}
{-# COMPILE AGDA2HS collectDefSynBranch   #-}
{-# COMPILE AGDA2HS collectDefSynBranches #-}

collectDefPosEdgesBody : (f : NameIn defScope) → List PosEdge → Maybe (Term mempty) → TCM (List PosEdge)
collectDefPosEdgesBody _ acc Nothing     = return acc
collectDefPosEdgesBody f acc (Just body) =
  return (collectDefSynTerm (PNDef (posIdxToNat (value (proj₂ f)))) body acc)
{-# COMPILE AGDA2HS collectDefPosEdgesBody #-}

collectDefPosEdges : (f : NameIn defScope) → List PosEdge → TCM (List PosEdge)
collectDefPosEdges f acc = do
  rsig ← tcmSignature
  collectDefPosEdgesBody f acc (value (singCong (λ s → getBody s f) rsig))
{-# COMPILE AGDA2HS collectDefPosEdges #-}

collectDefSynTel : PosNode → Telescope α rβ → List PosEdge → List PosEdge
collectDefSynTel _   EmptyTel            acc = acc
collectDefSynTel src (ExtendTel _ _ a tel) acc =
  collectDefSynTel src tel (collectDefSynType src a acc)
{-# COMPILE AGDA2HS collectDefSynTel #-}

collectDataConSynPosEdges : (d : NameData) → (c : NameDataCon d) → List PosEdge → TCM (List PosEdge)
collectDataConSynPosEdges d c acc = do
  con ⟨ _ ⟩ ← tcmGetConstructor c
  return (collectDefSynTel (PNData (posIdxToNat (value (proj₂ d)))) (conIndTel con) acc)
{-# COMPILE AGDA2HS collectDataConSynPosEdges #-}

collectRecSynPosEdges : (rn : NameRec) → List PosEdge → TCM (List PosEdge)
collectRecSynPosEdges rn acc = do
  rt ⟨ _ ⟩ ← tcmGetRecord rn
  return (collectDefSynTel (PNRec (posIdxToNat (value (proj₂ rn)))) (recConArgTel rt) acc)
{-# COMPILE AGDA2HS collectRecSynPosEdges #-}

-- Bounded syntactic reachability in `defDeps` (tests if a `FunctionDef` transitively mentions `target`)
inPosNodeList : PosNode → List PosNode → Bool
inPosNodeList _ []       = False
inPosNodeList x (y ∷ ys) = eqPosNode x y || inPosNodeList x ys
{-# COMPILE AGDA2HS inPosNodeList #-}

stepReach : List PosEdge → List PosNode → List PosNode → Bool × List PosNode
stepReach []       _   vis = (False , vis)
stepReach (e ∷ es) cur vis =
  if inPosNodeList (peFrom e) cur && not (inPosNodeList (peTo e) vis)
    then (case stepReach es cur (peTo e ∷ vis) of λ where
            (_ , vis') → (True , vis'))
    else stepReach es cur vis
{-# COMPILE AGDA2HS stepReach #-}

reachFix : List Nat → List PosEdge → List PosNode → List PosNode
reachFix []       _    vis = vis
reachFix (_ ∷ fs) deps vis =
  case stepReach deps vis vis of λ where
    (False , vis') → vis'
    (True  , vis') → reachFix fs deps vis'
{-# COMPILE AGDA2HS reachFix #-}

nodeReaches : PosDepEnv → PosNode → PosNode → Bool
nodeReaches (MkPosDepEnv fl deps) start target =
  inPosNodeList target (reachFix fl deps (start ∷ []))
{-# COMPILE AGDA2HS nodeReaches #-}

-- Fast-path syntactic edge collection for terms independent of `src` (avoids unfolding recursive
-- type families like STLC's `⟦ A ⟧ᵀ` inside `Env`!)
collectFastNoOccEdges  : PosDepEnv → PosNode → Term α → List PosEdge → Maybe (List PosEdge)
collectFastNoOccTermS  : PosDepEnv → PosNode → TermS α rβ → List PosEdge → Maybe (List PosEdge)

collectFastNoOccTermS _   _   TSNil         acc = Just acc
collectFastNoOccTermS env src (TSCons u us) acc =
  case collectFastNoOccEdges env src u acc of λ where
    Nothing     → Nothing
    (Just acc1) → collectFastNoOccTermS env src us acc1

collectFastNoOccEdges _   _   (TVar _) acc = Just acc
collectFastNoOccEdges env src (TDef f) acc =
  let fnNode = PNDef (posIdxToNat (value (proj₂ f)))
  in if nodeReaches env fnNode src
       then Nothing
       else Just (MkPosEdge src fnNode True ∷ acc)
collectFastNoOccEdges env src (TData d' ps is) acc =
  let dNode = PNData (posIdxToNat (value (proj₂ d')))
  in if eqPosNode dNode src
       then Nothing
       else (case collectFastNoOccTermS env src ps (MkPosEdge src dNode True ∷ acc) of λ where
               Nothing     → Nothing
               (Just acc1) → collectFastNoOccTermS env src is acc1)
collectFastNoOccEdges env src (TRec rn ps) acc =
  let rNode = PNRec (posIdxToNat (value (proj₂ rn)))
  in if eqPosNode rNode src
       then Nothing
       else collectFastNoOccTermS env src ps (MkPosEdge src rNode True ∷ acc)
collectFastNoOccEdges env src (TDataCon {d = d'} _ us) acc =
  let dNode = PNData (posIdxToNat (value (proj₂ d')))
  in if eqPosNode dNode src
       then Nothing
       else collectFastNoOccTermS env src us (MkPosEdge src dNode True ∷ acc)
collectFastNoOccEdges env src (TRecCon rn us) acc =
  let rNode = PNRec (posIdxToNat (value (proj₂ rn)))
  in if eqPosNode rNode src
       then Nothing
       else collectFastNoOccTermS env src us (MkPosEdge src rNode True ∷ acc)
collectFastNoOccEdges env src (TApp u v) acc =
  case collectFastNoOccEdges env src u acc of λ where
    Nothing     → Nothing
    (Just acc1) → collectFastNoOccEdges env src v acc1
collectFastNoOccEdges env src (TProj {rn = rn} u _) acc =
  let rNode = PNRec (posIdxToNat (value (proj₂ rn)))
  in if eqPosNode rNode src
       then Nothing
       else collectFastNoOccEdges env src u (MkPosEdge src rNode True ∷ acc)
collectFastNoOccEdges env src (TPi _ _ a b) acc =
  case collectFastNoOccEdges env src (unType a) acc of λ where
    Nothing     → Nothing
    (Just acc1) → collectFastNoOccEdges env src (unType b) acc1
collectFastNoOccEdges env src (TSort (STyp l)) acc = collectFastNoOccEdges env src l acc
collectFastNoOccEdges env src (TSort (SProp l)) acc = collectFastNoOccEdges env src l acc
collectFastNoOccEdges env src (TSort (SSSet l)) acc = collectFastNoOccEdges env src l acc
collectFastNoOccEdges _   _   (TSort (SInf _)) acc = Just acc
collectFastNoOccEdges _   _   (TSort (SPropInf _)) acc = Just acc
collectFastNoOccEdges _   _   (TSort (SSSetInf _)) acc = Just acc
collectFastNoOccEdges _   _   TLevel acc = Just acc
collectFastNoOccEdges _   _   TLZero acc = Just acc
collectFastNoOccEdges env src (TLSuc l) acc = collectFastNoOccEdges env src l acc
collectFastNoOccEdges env src (TLMax l1 l2) acc =
  case collectFastNoOccEdges env src l1 acc of λ where
    Nothing     → Nothing
    (Just acc1) → collectFastNoOccEdges env src l2 acc1
collectFastNoOccEdges _   _   (TPrimTy _) acc = Just acc
collectFastNoOccEdges _   _   (TLit _) acc = Just acc
collectFastNoOccEdges env src (TAnn u a) acc =
  case collectFastNoOccEdges env src u acc of λ where
    Nothing     → Nothing
    (Just acc1) → collectFastNoOccEdges env src (unType a) acc1
collectFastNoOccEdges _   _   (TLam _ _) _ = Nothing
collectFastNoOccEdges _   _   (TCase _ _ _ _ _) _ = Nothing
collectFastNoOccEdges _   _   (TLet _ _ _) _ = Nothing

{-# COMPILE AGDA2HS collectFastNoOccEdges #-}
{-# COMPILE AGDA2HS collectFastNoOccTermS #-}

isAppOrDef : Term α → Bool
isAppOrDef (TDef _)   = True
isAppOrDef (TApp _ _) = True
isAppOrDef _          = False
{-# COMPILE AGDA2HS isAppOrDef #-}

collectNoOccEdges : {{fl : Fuel}} → PosDepEnv → PosNode → Context α → Term α → List PosEdge → TCM (List PosEdge)
collectNoOccTermSEdges : {{fl : Fuel}} → PosDepEnv → PosNode → Context α → TermS α rβ → List PosEdge → TCM (List PosEdge)
collectNoOccBranchesEdges : {{fl : Fuel}} → PosDepEnv → PosNode → Context α
                          → {d' : NameData} {@0 cs : RScope (NameDataCon d')}
                          → Singleton cs → Datatype d' → TermS α (dataParScope d')
                          → Branches α d' cs → List PosEdge → TCM (List PosEdge)

collectSPEdges : {{fl : Fuel}} → PosDepEnv → PosNode → Context α → Term α → List PosEdge → TCM (List PosEdge)
collectSPBranchesEdges : {{fl : Fuel}} → PosDepEnv → PosNode → Context α
                       → {d' : NameData} {@0 cs : RScope (NameDataCon d')}
                       → Singleton cs → Datatype d' → TermS α (dataParScope d')
                       → Branches α d' cs → List PosEdge → TCM (List PosEdge)

collectNoOccBranchEdges : {{fl : Fuel}} → PosDepEnv → PosNode → Context α
                        → {d' : NameData} {@0 c : NameDataCon d'}
                        → Datatype d' → TermS α (dataParScope d')
                        → Branch α c → List PosEdge → TCM (List PosEdge)
collectNoOccBranchEdges env src ctx dt' ps (BBranch (sing c) _ rhs) acc = do
  con ⟨ _ ⟩ ← tcmGetConstructor c
  collectNoOccEdges env src (branchCtx ctx con ps) rhs acc
collectNoOccBranchEdges _ _ _ _ _ (BAbsurd _ _) acc = return acc
{-# COMPILE AGDA2HS collectNoOccBranchEdges #-}

collectNoOccBranchesEdges env src ctx (sing cons) dt' ps bs acc =
  caseRScope cons
    (λ where {{refl}} → caseBsNil bs (λ where {{refl}} → return acc))
    (λ _ _ → λ where
      {{refl}} → caseBsCons bs (λ bh bt → λ where
        {{refl}} → do
          acc1 ← collectNoOccBranchEdges env src ctx dt' ps bh acc
          collectNoOccBranchesEdges env src ctx (singBranches bt) dt' ps bt acc1))
{-# COMPILE AGDA2HS collectNoOccBranchesEdges #-}

collectNoOccTermSEdges _ _ _ ⌈⌉ acc = return acc
collectNoOccTermSEdges env src ctx (_ ↦ u ◂ us) acc = do
  acc1 ← collectNoOccEdges env src ctx u acc
  collectNoOccTermSEdges env src ctx us acc1
{-# COMPILE AGDA2HS collectNoOccTermSEdges #-}

collectNoOccEdgesWhnf : {{fl : Fuel}} → PosDepEnv → PosNode → Context α → Term α → List PosEdge → TCM (List PosEdge)
collectNoOccEdgesWhnf _ _ _ (TVar _) acc = return acc
collectNoOccEdgesWhnf _ _ _ (TDef _) acc = return acc
collectNoOccEdgesWhnf env src ctx (TData d' ps is) acc = do
  let acc0 = MkPosEdge src (PNData (posIdxToNat (value (proj₂ d')))) True ∷ acc
  acc1 ← collectNoOccTermSEdges env src ctx ps acc0
  collectNoOccTermSEdges env src ctx is acc1
collectNoOccEdgesWhnf env src ctx (TRec rn ps) acc = do
  let acc0 = MkPosEdge src (PNRec (posIdxToNat (value (proj₂ rn)))) True ∷ acc
  collectNoOccTermSEdges env src ctx ps acc0
collectNoOccEdgesWhnf env src ctx (TDataCon {d = d'} _ us) acc = do
  let acc0 = MkPosEdge src (PNData (posIdxToNat (value (proj₂ d')))) True ∷ acc
  collectNoOccTermSEdges env src ctx us acc0
collectNoOccEdgesWhnf env src ctx (TRecCon rn us) acc = do
  let acc0 = MkPosEdge src (PNRec (posIdxToNat (value (proj₂ rn)))) True ∷ acc
  collectNoOccTermSEdges env src ctx us acc0
collectNoOccEdgesWhnf env src ctx (TLam x body) acc =
  collectNoOccEdges env src (ctx , x ∶ sortType levelSort) body acc
collectNoOccEdgesWhnf env src ctx (TApp u v) acc = do
  acc1 ← collectNoOccEdges env src ctx u acc
  collectNoOccEdges env src ctx v acc1
collectNoOccEdgesWhnf env src ctx (TProj {rn = rn} u _) acc = do
  let acc0 = MkPosEdge src (PNRec (posIdxToNat (value (proj₂ rn)))) True ∷ acc
  collectNoOccEdges env src ctx u acc0
collectNoOccEdgesWhnf env src ctx (TCase {x = x} d' rIx u bs m) acc = do
  let acc0 = MkPosEdge src (PNData (posIdxToNat (value (proj₂ d')))) True ∷ acc
  El _ tu , _ ← inferType ctx u
  d'' , (ps , _) ⟨ _ ⟩ ← reduceToData ctx tu "positivity: case scrutinee not a datatype"
  Erased refl ← convNamesIn d' d''
  dt' ⟨ _ ⟩ ← tcmGetDatatype d'
  acc1 ← collectNoOccEdges env src ctx u acc0
  acc2 ← collectNoOccEdges env src (caseMotiveCtx ctx d' dt' rIx ps x) (unType m) acc1
  collectNoOccBranchesEdges env src ctx (singBranches bs) dt' ps bs acc2
collectNoOccEdgesWhnf env src ctx (TPi _ x a b) acc = do
  acc1 ← collectNoOccEdges env src ctx (unType a) acc
  collectNoOccEdges env src (ctx , x ∶ a) (unType b) acc1
collectNoOccEdgesWhnf env src ctx (TSort (STyp l)) acc = collectNoOccEdges env src ctx l acc
collectNoOccEdgesWhnf env src ctx (TSort (SProp l)) acc = collectNoOccEdges env src ctx l acc
collectNoOccEdgesWhnf env src ctx (TSort (SSSet l)) acc = collectNoOccEdges env src ctx l acc
collectNoOccEdgesWhnf _ _ _ (TSort (SInf _)) acc = return acc
collectNoOccEdgesWhnf _ _ _ (TSort (SPropInf _)) acc = return acc
collectNoOccEdgesWhnf _ _ _ (TSort (SSSetInf _)) acc = return acc
collectNoOccEdgesWhnf _ _ _ TLevel acc = return acc
collectNoOccEdgesWhnf _ _ _ TLZero acc = return acc
collectNoOccEdgesWhnf env src ctx (TLSuc l) acc = collectNoOccEdges env src ctx l acc
collectNoOccEdgesWhnf env src ctx (TLMax l1 l2) acc = do
  acc1 ← collectNoOccEdges env src ctx l1 acc
  collectNoOccEdges env src ctx l2 acc1
collectNoOccEdgesWhnf _ _ _ (TPrimTy _) acc = return acc
collectNoOccEdgesWhnf _ _ _ (TLit _) acc = return acc
collectNoOccEdgesWhnf _ _ _ (TLet _ _ _) acc = return acc
collectNoOccEdgesWhnf env src ctx (TAnn u a) acc = do
  acc1 ← collectNoOccEdges env src ctx u acc
  collectNoOccEdges env src ctx (unType a) acc1
{-# COMPILE AGDA2HS collectNoOccEdgesWhnf #-}

collectNoOccEdges {{None}} _ _ _ _ _ =
  tcError "not enough fuel to infer positivity ranks"
collectNoOccEdges {{More {{fl}}}} env src ctx u acc =
  case collectFastNoOccEdges env src u acc of λ where
    (Just acc') → return acc'
    Nothing     → do
      u' ⟨ _ ⟩ ← reduceTo ctx u
      collectNoOccEdgesWhnf env src ctx u' acc
{-# COMPILE AGDA2HS collectNoOccEdges #-}

collectSPBranchEdges : {{fl : Fuel}} → PosDepEnv → PosNode → Context α
                     → {d' : NameData} {@0 c : NameDataCon d'}
                     → Datatype d' → TermS α (dataParScope d')
                     → Branch α c → List PosEdge → TCM (List PosEdge)
collectSPBranchEdges env src ctx dt' ps (BBranch (sing c) _ rhs) acc = do
  con ⟨ _ ⟩ ← tcmGetConstructor c
  collectSPEdges env src (branchCtx ctx con ps) rhs acc
collectSPBranchEdges _ _ _ _ _ (BAbsurd _ _) acc = return acc
{-# COMPILE AGDA2HS collectSPBranchEdges #-}

collectSPBranchesEdges env src ctx (sing cons) dt' ps bs acc =
  caseRScope cons
    (λ where {{refl}} → caseBsNil bs (λ where {{refl}} → return acc))
    (λ _ _ → λ where
      {{refl}} → caseBsCons bs (λ bh bt → λ where
        {{refl}} → do
          acc1 ← collectSPBranchEdges env src ctx dt' ps bh acc
          collectSPBranchesEdges env src ctx (singBranches bt) dt' ps bt acc1))
{-# COMPILE AGDA2HS collectSPBranchesEdges #-}

hasAnyTrue : List Bool → Bool
hasAnyTrue [] = False
hasAnyTrue (True ∷ _) = True
hasAnyTrue (False ∷ bs) = hasAnyTrue bs
{-# COMPILE AGDA2HS hasAnyTrue #-}

collectSPParEdges : {{fl : Fuel}} → PosDepEnv → PosNode → Context α → List Bool → TermS α rβ → List PosEdge → TCM (List PosEdge)
collectSPParEdges _ _ _ _ TSNil acc = return acc
collectSPParEdges env src ctx (True ∷ ms) (TSCons u us) acc = do
  acc1 ← collectSPEdges env src ctx u acc
  collectSPParEdges env src ctx ms us acc1
collectSPParEdges env src ctx (False ∷ ms) (TSCons u us) acc = do
  acc1 ← collectNoOccEdges env src ctx u acc
  collectSPParEdges env src ctx ms us acc1
collectSPParEdges env src ctx [] (TSCons u us) acc = do
  acc1 ← collectNoOccEdges env src ctx u acc
  collectSPParEdges env src ctx [] us acc1
{-# COMPILE AGDA2HS collectSPParEdges #-}

collectSPEdgesWhnf : {{fl : Fuel}} → PosDepEnv → PosNode → Context α → Term α → List PosEdge → TCM (List PosEdge)
collectSPEdgesWhnf env src ctx (TData d' ps is) acc = do
  let dst = PNData (posIdxToNat (value (proj₂ d')))
  sig0 ⟨ _ ⟩ ← tcmSignature
  let mask = dataParamStrictPos sig0 d'
  if hasAnyTrue mask && not (eqPosNode src dst)
    then (do
      let acc0 = MkPosEdge src dst True ∷ acc
      acc1 ← collectSPParEdges env src ctx mask ps acc0
      collectNoOccTermSEdges env src ctx is acc1)
    else (do
      let acc0 = MkPosEdge src dst False ∷ acc
      acc1 ← collectNoOccTermSEdges env src ctx ps acc0
      collectNoOccTermSEdges env src ctx is acc1)
collectSPEdgesWhnf env src ctx (TRec rn ps) acc = do
  let dst = PNRec (posIdxToNat (value (proj₂ rn)))
  sig0 ⟨ _ ⟩ ← tcmSignature
  let mask = recParamStrictPos sig0 rn
  if hasAnyTrue mask && not (eqPosNode src dst)
    then (do
      let acc0 = MkPosEdge src dst True ∷ acc
      collectSPParEdges env src ctx mask ps acc0)
    else (do
      let acc0 = MkPosEdge src dst False ∷ acc
      collectNoOccTermSEdges env src ctx ps acc0)
collectSPEdgesWhnf env src ctx (TPi _ x a b) acc = do
  acc1 ← collectNoOccEdges env src ctx (unType a) acc
  collectSPEdges env src (ctx , x ∶ a) (unType b) acc1
collectSPEdgesWhnf env src ctx (TCase {x = x} d' rIx u0 bs m) acc = do
  let acc0 = MkPosEdge src (PNData (posIdxToNat (value (proj₂ d')))) True ∷ acc
  El _ tu , _ ← inferType ctx u0
  d'' , (ps , _) ⟨ _ ⟩ ← reduceToData ctx tu "positivity: case scrutinee not a datatype"
  Erased refl ← convNamesIn d' d''
  dt' ⟨ _ ⟩ ← tcmGetDatatype d'
  acc1 ← collectNoOccEdges env src ctx u0 acc0
  acc2 ← collectNoOccEdges env src (caseMotiveCtx ctx d' dt' rIx ps x) (unType m) acc1
  collectSPBranchesEdges env src ctx (singBranches bs) dt' ps bs acc2
collectSPEdgesWhnf env src ctx v acc = collectNoOccEdgesWhnf env src ctx v acc
{-# COMPILE AGDA2HS collectSPEdgesWhnf #-}

collectSPEdges {{None}} _ _ _ _ _ =
  tcError "not enough fuel to infer positivity ranks"
collectSPEdges {{More {{fl}}}} env src ctx u acc =
  if isAppOrDef u
    then (case collectFastNoOccEdges env src u acc of λ where
            (Just acc') → return acc'
            Nothing     → do
              u' ⟨ _ ⟩ ← reduceTo ctx u
              collectSPEdgesWhnf env src ctx u' acc)
    else (do
      u' ⟨ _ ⟩ ← reduceTo ctx u
      collectSPEdgesWhnf env src ctx u' acc)
{-# COMPILE AGDA2HS collectSPEdges #-}

collectSPTelEdges : PosDepEnv → PosNode → Context α → Telescope α rβ → List PosEdge → TCM (List PosEdge)
collectSPTelEdges _ _ _ EmptyTel acc = return acc
collectSPTelEdges env src ctx (ExtendTel _ x a rest) acc = do
  I {{fl}} ← tcmFuel
  acc1 ← collectSPEdges env src ctx (unType a) acc
  collectSPTelEdges env src (ctx , x ∶ a) rest acc1
{-# COMPILE AGDA2HS collectSPTelEdges #-}

collectDataConPosEdges : PosDepEnv → (d : NameData) → (c : NameDataCon d) → List PosEdge → TCM (List PosEdge)
collectDataConPosEdges env d c acc = do
  dt ⟨ _ ⟩  ← tcmGetDatatype d
  con ⟨ _ ⟩ ← tcmGetConstructor c
  let ctxPars = addContextTel CtxEmpty (dataParTel dt)
  collectSPTelEdges env (PNData (posIdxToNat (value (proj₂ d)))) ctxPars (conIndTel con) acc
{-# COMPILE AGDA2HS collectDataConPosEdges #-}

collectRecPosEdges : PosDepEnv → (rn : NameRec) → List PosEdge → TCM (List PosEdge)
collectRecPosEdges env rn acc = do
  rt ⟨ _ ⟩ ← tcmGetRecord rn
  let ctxPars = addContextTel CtxEmpty (recParTel rt)
  collectSPTelEdges env (PNRec (posIdxToNat (value (proj₂ rn)))) ctxPars (recConArgTel rt) acc
{-# COMPILE AGDA2HS collectRecPosEdges #-}

getListNat : Nat → Nat → List Nat → Nat
getListNat _   _      []       = 0
getListNat cur target (x ∷ xs) =
  if cur == target then x else getListNat (cur + 1) target xs
{-# COMPILE AGDA2HS getListNat #-}

setListNat : Nat → Nat → Nat → List Nat → List Nat
setListNat _   _      _   []       = []
setListNat cur target val (x ∷ xs) =
  if cur == target then val ∷ xs else x ∷ setListNat (cur + 1) target val xs
{-# COMPILE AGDA2HS setListNat #-}

getNodeRank : PosRanks → PosNode → Nat
getNodeRank pr (PNData i) = getListNat 0 i (dataRanks pr)
getNodeRank pr (PNRec  i) = getListNat 0 i (recRanks pr)
getNodeRank pr (PNDef  i) = getListNat 0 i (defRanks pr)
{-# COMPILE AGDA2HS getNodeRank #-}

setNodeRank : PosNode → Nat → PosRanks → PosRanks
setNodeRank (PNData i) val (MkPosRanks dr rr fr) = MkPosRanks (setListNat 0 i val dr) rr fr
setNodeRank (PNRec  i) val (MkPosRanks dr rr fr) = MkPosRanks dr (setListNat 0 i val rr) fr
setNodeRank (PNDef  i) val (MkPosRanks dr rr fr) = MkPosRanks dr rr (setListNat 0 i val fr)
{-# COMPILE AGDA2HS setNodeRank #-}

relaxOnce : List PosEdge → PosRanks → Bool × PosRanks
relaxOnce [] pr = (False , pr)
relaxOnce (MkPosEdge src dst isStrict ∷ es) pr =
  let curSrc = getNodeRank pr src
      curDst = getNodeRank pr dst
      needed = if isStrict then curDst + 1 else curDst
  in if curSrc < needed
       then (case relaxOnce es (setNodeRank src needed pr) of λ where
               (_ , pr') → (True , pr'))
       else relaxOnce es pr
{-# COMPILE AGDA2HS relaxOnce #-}

relaxPosRanks : List Nat → List PosEdge → PosRanks → Either String PosRanks
relaxPosRanksStep : List Nat → List PosEdge → Bool × PosRanks → Either String PosRanks

relaxPosRanksStep []       _     (True  , _)   = Left "mutual non-strictly-positive datatype/record cycle detected"
relaxPosRanksStep []       _     (False , pr') = Right pr'
relaxPosRanksStep (_ ∷ _)  _     (False , pr') = Right pr'
relaxPosRanksStep (_ ∷ rs) edges (True  , pr') = relaxPosRanks rs edges pr'
{-# COMPILE AGDA2HS relaxPosRanksStep #-}

relaxPosRanks fuel edges pr = relaxPosRanksStep fuel edges (relaxOnce edges pr)
{-# COMPILE AGDA2HS relaxPosRanks #-}
