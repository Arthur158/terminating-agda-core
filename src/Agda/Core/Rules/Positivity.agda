open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce

module Agda.Core.Rules.Positivity
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x      : Name
  @0 α      : Scope Name
  @0 rβ rγ  : RScope Name
  @0 u u' v : Term α
  @0 a b    : Type α
  @0 s      : Sort α
  @0 us     : TermS α rβ

-- Unified topological rank assignment (`PosRanks` defined in `Agda.Core.Name`).
--
-- Soundness theorem:
--   Every datatype `d` (rank r = dataRank pr d) satisfies `SPTelescope pr r` on all
--   constructor field telescopes, and every record `rn` (rank r = recRank pr rn)
--   satisfies `SPTelescope pr r` on its field telescope.
--   - In any negative / parameter / index / case-head position (`NoOcc pr r`),
--     any referenced datatype `d'` or record `rn'` MUST satisfy `rank < r`.
--   - In any strictly positive position (`SPData` / `SPRec`), any referenced
--     datatype `d'` or record `rn'` MUST satisfy `rank <= r`.
--   Therefore, no cycle of datatypes/records can contain any negative occurrence
--   (since that would require `r1 < r2 <= ... <= r1` in Nat, impossible!).

dataRank : PosRanks → NameData → Nat
dataRank pr d = lookupIdxNat (dataRanks pr) (value (proj₂ d))
{-# COMPILE AGDA2HS dataRank #-}

recRank : PosRanks → NameRec → Nat
recRank pr rn = lookupIdxNat (recRanks pr) (value (proj₂ rn))
{-# COMPILE AGDA2HS recRank #-}

defRank : PosRanks → NameIn defScope → Nat
defRank pr f = lookupIdxNat (defRanks pr) (value (proj₂ f))
{-# COMPILE AGDA2HS defRank #-}

-- Formal rules for strict rank bound `< r` (non-occurrence of any datatype/record
-- of rank `>= r`, modulo WHNF reduction so type aliases / definitions cannot
-- smuggle negative or mutually-cyclic occurrences).
data NoOcc         (@0 pr : PosRanks) (@0 r : Nat) (@0 Γ : Context α) : @0 Term α → Set
data NoOccTermS    (@0 pr : PosRanks) (@0 r : Nat) (@0 Γ : Context α) : @0 TermS α rβ → Set
data NoOccBranch   (@0 pr : PosRanks) (@0 r : Nat) (@0 Γ : Context α) {@0 d' : NameData} (@0 dt' : Datatype d')
                   (@0 ps : TermS α (dataParScope d')) : {@0 c : NameDataCon d'} → @0 Branch α c → Set
data NoOccBranches (@0 pr : PosRanks) (@0 r : Nat) (@0 Γ : Context α) {@0 d' : NameData} (@0 dt' : Datatype d')
                   (@0 ps : TermS α (dataParScope d')) : {@0 cs : RScope (NameDataCon d')} → @0 Branches α d' cs → Set

data NoOcc {α} pr r Γ where
  NoOccRed :
      @0 ReducesTo Γ u u'
    → NoOcc pr r Γ u'
    ---------------------
    → NoOcc pr r Γ u

  NoOccVar :
      {y : NameIn α}
    --------------------
    → NoOcc pr r Γ (TVar y)

  NoOccDef :
      {f : NameIn defScope}
    → @0 getBody sig f ≡ Nothing
    ----------------------------
    → NoOcc pr r Γ (TDef f)

  -- Sound rank-closed function rule: if `defRank pr f < r` and every function body in `Σ`
  -- satisfies `termRankBounded pr (defRank pr g) (body g) ≡ True` (`WfDefRanks`), then no
  -- reduct of `TDef f` can ever produce a datatype or record of rank `>= r`!
  NoOccDefRank :
      (f : NameIn defScope)
    → @0 (defRank pr f < r) ≡ True
    ------------------------------
    → NoOcc pr r Γ (TDef f)

  NoOccData :
      (d' : NameData)
      {@0 ps : TermS α (dataParScope d')}
      {@0 is : TermS α (dataIxScope d')}
    → @0 (dataRank pr d' < r) ≡ True
    → NoOccTermS pr r Γ ps
    → NoOccTermS pr r Γ is
    ---------------------------------
    → NoOcc pr r Γ (TData d' ps is)

  NoOccRec :
      (rn : NameRec)
      {@0 ps : TermS α (recParScope rn)}
    → @0 (recRank pr rn < r) ≡ True
    → NoOccTermS pr r Γ ps
    ----------------------------
    → NoOcc pr r Γ (TRec rn ps)

  NoOccDataCon :
      {d' : NameData}
      (c : NameDataCon d')
      {@0 us : TermS α (dataFieldScope c)}
    → @0 (dataRank pr d' < r) ≡ True
    → NoOccTermS pr r Γ us
    -----------------------------------
    → NoOcc pr r Γ (TDataCon c us)

  NoOccRecCon :
      (rn : NameRec)
      {@0 us : TermS α (recFieldScope rn)}
    → @0 (recRank pr rn < r) ≡ True
    → NoOccTermS pr r Γ us
    -------------------------------
    → NoOcc pr r Γ (TRecCon rn us)

  NoOccApp :
      NoOcc pr r Γ u
    → NoOcc pr r Γ v
    -----------------------
    → NoOcc pr r Γ (TApp u v)

  NoOccProj :
      {rn : NameRec}
      (f : NameProj rn)
    → @0 (recRank pr rn < r) ≡ True
    → NoOcc pr r Γ u
    ------------------------
    → NoOcc pr r Γ (TProj u f)

  NoOccPi :
      {@0 q : Qty}
    → NoOcc pr r Γ (unType a)
    → NoOcc pr r (Γ , x ∶ a) (unType b)
    --------------------------------
    → NoOcc pr r Γ (TPi q x a b)

  NoOccSortTyp :
      {@0 l : Term α}
    → NoOcc pr r Γ l
    -----------------------
    → NoOcc pr r Γ (TSort (STyp l))

  NoOccSortProp :
      {@0 l : Term α}
    → NoOcc pr r Γ l
    -----------------------
    → NoOcc pr r Γ (TSort (SProp l))

  NoOccSortSSet :
      {@0 l : Term α}
    → NoOcc pr r Γ l
    -----------------------
    → NoOcc pr r Γ (TSort (SSSet l))

  NoOccSortInf :
      {@0 n : Nat}
    -----------------------
    → NoOcc pr r Γ (TSort (SInf n))

  NoOccSortPropInf :
      {@0 n : Nat}
    -----------------------
    → NoOcc pr r Γ (TSort (SPropInf n))

  NoOccSortSSetInf :
      {@0 n : Nat}
    -----------------------
    → NoOcc pr r Γ (TSort (SSSetInf n))

  NoOccLevel :
    -----------------------
      NoOcc pr r Γ TLevel

  NoOccLZero :
    -----------------------
      NoOcc pr r Γ TLZero

  NoOccLSuc :
      NoOcc pr r Γ u
    -----------------------
    → NoOcc pr r Γ (TLSuc u)

  NoOccLMax :
      NoOcc pr r Γ u
    → NoOcc pr r Γ v
    -----------------------
    → NoOcc pr r Γ (TLMax u v)

  NoOccPrimTy :
      {@0 pt : PrimType}
    -----------------------
    → NoOcc pr r Γ (TPrimTy pt)

  NoOccLit :
      {@0 lit : Literal}
    -----------------------
    → NoOcc pr r Γ (TLit lit)

  NoOccAnn :
      NoOcc pr r Γ u
    → NoOcc pr r Γ (unType a)
    -----------------------
    → NoOcc pr r Γ (TAnn u a)

  NoOccLam :
      {@0 dom : Type α}
      {@0 body : Term (α ▸ x)}
    → NoOcc pr r (Γ , x ∶ dom) body
    ----------------------------
    → NoOcc pr r Γ (TLam x body)

  NoOccCase :
      ∀ {@0 x}
      (d' : NameData)
      (let dt' = sigData sig d')
      (rIx : Singleton (dataIxScope d'))
      {@0 ps : TermS α (dataParScope d')}
      (bs : Branches α d' (AllNameCon d'))
      (m : Type (α ◂▸ dataIxScope d' ▸ x))
    → @0 (dataRank pr d' < r) ≡ True
    → NoOcc pr r Γ u
    → NoOcc pr r (caseMotiveCtx Γ d' dt' rIx ps x) (unType m)
    → NoOccBranches pr r Γ dt' ps bs
    ----------------------------------------------------
    → NoOcc pr r Γ (TCase {x = x} d' rIx u bs m)

data NoOccTermS {α} pr r Γ where
  NoOccNil  : NoOccTermS pr r Γ ⌈⌉
  NoOccCons :
      {@0 us : TermS α rβ}
    → NoOcc pr r Γ u
    → NoOccTermS pr r Γ us
    -------------------------------
    → NoOccTermS pr r Γ (x ↦ u ◂ us)

data NoOccBranch {α} pr r Γ {d'} dt' ps where
  NoOccBBranch :
      (c : NameDataCon d')
      (let con = sigCons sig d' c)
      (rF : Singleton (dataFieldScope c))
      (rhs : Term (α ◂▸ dataFieldScope c))
    → NoOcc pr r (branchCtx Γ con ps) rhs
    ------------------------------------------------------
    → NoOccBranch pr r Γ dt' ps (BBranch (sing c) rF rhs)

  NoOccBAbsurd :
      (c : NameDataCon d')
      (rF : Singleton (dataFieldScope c))
    → NoOccBranch pr r Γ dt' ps (BAbsurd (sing c) rF)

data NoOccBranches {α} pr r Γ {d'} dt' ps where
  NoOccBsNil  : NoOccBranches pr r Γ dt' ps BsNil
  NoOccBsCons :
      {@0 c : NameDataCon d'} {@0 cs : RScope (NameDataCon d')}
      {@0 b : Branch α c} {@0 bs : Branches α d' cs}
    → NoOccBranch pr r Γ dt' ps b
    → NoOccBranches pr r Γ dt' ps bs
    ------------------------------------------------
    → NoOccBranches pr r Γ dt' ps (BsCons b bs)

-- Strict positivity of a constructor/record field type at rank `r`
-- (allowing mutual datatypes/records of rank `<= r` in strictly positive positions,
--  nested strictly-positive containers of rank `< r` like `List RawTerm`,
--  and large-elimination `TCase` on strictly earlier datatypes of rank `< r`).

idxToNatP : Index → Nat
idxToNatP Zero    = 0
idxToNatP (Suc n) = 1 + idxToNatP n
{-# COMPILE AGDA2HS idxToNatP #-}

opaque
  unfolding RScope

  rScopeLenNat : {@0 a : Set} {@0 r : RScope a} → Singleton r → Nat
  rScopeLenNat ([] ⟨ refl ⟩)            = 0
  rScopeLenNat ((Erased _ ∷ s) ⟨ refl ⟩) = 1 + rScopeLenNat (s ⟨ refl ⟩)
  {-# COMPILE AGDA2HS rScopeLenNat #-}

telLenNat : Telescope α rβ → Nat
telLenNat EmptyTel            = 0
telLenNat (ExtendTel _ _ _ t) = 1 + telLenNat t
{-# COMPILE AGDA2HS telLenNat #-}

varNoOcc         : Nat → Term α → Bool
varNoOccSort     : Nat → Sort α → Bool
varNoOccType     : Nat → Type α → Bool
varNoOccTermS    : Nat → TermS α rβ → Bool
varNoOccBranch   : {@0 d' : NameData} {@0 c : NameDataCon d'} → Nat → Branch α c → Bool
varNoOccBranches : {@0 d' : NameData} {@0 cs : RScope (NameDataCon d')} → Nat → Branches α d' cs → Bool
varNoOccTel      : Nat → Telescope α rβ → Bool

varNoOccSort k (STyp l)     = varNoOcc k l
varNoOccSort k (SProp l)    = varNoOcc k l
varNoOccSort k (SSSet l)    = varNoOcc k l
varNoOccSort _ (SInf _)     = True
varNoOccSort _ (SPropInf _) = True
varNoOccSort _ (SSSetInf _) = True

varNoOccType k (El s u) = varNoOccSort k s && varNoOcc k u

varNoOccTermS _ TSNil         = True
varNoOccTermS k (TSCons u us) = varNoOcc k u && varNoOccTermS k us

varNoOccBranch k (BBranch _ rF rhs) = varNoOcc (rScopeLenNat rF + k) rhs
varNoOccBranch _ (BAbsurd _ _)      = True

varNoOccBranches _ BsNil         = True
varNoOccBranches k (BsCons b bs) = varNoOccBranch k b && varNoOccBranches k bs

varNoOccTel _ EmptyTel              = True
varNoOccTel k (ExtendTel _ _ a tel) = varNoOccType k a && varNoOccTel (1 + k) tel

varNoOcc k (TVar x)            = not (idxToNatP (value (proj₂ x)) == k)
varNoOcc _ (TDef _)            = True
varNoOcc k (TData _ ps is)     = varNoOccTermS k ps && varNoOccTermS k is
varNoOcc k (TRec _ ps)         = varNoOccTermS k ps
varNoOcc k (TDataCon _ us)     = varNoOccTermS k us
varNoOcc k (TRecCon _ us)      = varNoOccTermS k us
varNoOcc k (TLam _ b)          = varNoOcc (1 + k) b
varNoOcc k (TApp u v)          = varNoOcc k u && varNoOcc k v
varNoOcc k (TProj u _)         = varNoOcc k u
varNoOcc k (TCase _ rIx u bs m) =
  varNoOcc k u && varNoOccBranches k bs && varNoOccType (1 + (rScopeLenNat rIx + k)) m
varNoOcc k (TPi _ _ a b)       = varNoOccType k a && varNoOccType (1 + k) b
varNoOcc k (TSort s)           = varNoOccSort k s
varNoOcc _ TLevel              = True
varNoOcc _ TLZero              = True
varNoOcc k (TLSuc l)           = varNoOcc k l
varNoOcc k (TLMax l1 l2)       = varNoOcc k l1 && varNoOcc k l2
varNoOcc _ (TPrimTy _)         = True
varNoOcc _ (TLit _)            = True
varNoOcc k (TLet _ u v)        = varNoOcc k u && varNoOcc (1 + k) v
varNoOcc k (TAnn u a)          = varNoOcc k u && varNoOccType k a

{-# COMPILE AGDA2HS varNoOcc         #-}
{-# COMPILE AGDA2HS varNoOccSort     #-}
{-# COMPILE AGDA2HS varNoOccType     #-}
{-# COMPILE AGDA2HS varNoOccTermS    #-}
{-# COMPILE AGDA2HS varNoOccBranch   #-}
{-# COMPILE AGDA2HS varNoOccBranches #-}
{-# COMPILE AGDA2HS varNoOccTel      #-}

-- Check that parameter `k` (at `depth` binders inside `d'`'s constructor telescope, where
-- `k == depth + parOff` for the target parameter) occurs ONLY uniformly as itself in `d' ps`.
checkSelfParTermS : Nat → Nat → Nat → TermS α rβ → Bool
checkSelfParTermS _ _ _ TSNil = True
checkSelfParTermS k targetPos curPos (TSCons u us) =
  let okHead = case u of λ where
        (TVar x) → if idxToNatP (value (proj₂ x)) == k
                     then curPos == targetPos
                     else True
        _        → varNoOcc k u
  in okHead && checkSelfParTermS k targetPos (1 + curPos) us
{-# COMPILE AGDA2HS checkSelfParTermS #-}

varStrictPosData : NameData → Nat → Nat → Term α → Bool
varStrictPosData d' targetPos k (TVar _) = True
varStrictPosData d' targetPos k (TPi _ _ a b) =
  varNoOccType k a && varStrictPosData d' targetPos (1 + k) (unType b)
varStrictPosData d' targetPos k (TData d'' ps is) =
  if idxToNatP (value (proj₂ d'')) == idxToNatP (value (proj₂ d'))
    then checkSelfParTermS k targetPos 0 ps && varNoOccTermS k is
    else varNoOccTermS k ps && varNoOccTermS k is
varStrictPosData _ _ k (TRec _ ps) = varNoOccTermS k ps
varStrictPosData d' targetPos k (TAnn u a) =
  varStrictPosData d' targetPos k u && varNoOccType k a
varStrictPosData _ _ k u = varNoOcc k u
{-# COMPILE AGDA2HS varStrictPosData #-}

varStrictPosDataTel : NameData → Nat → Nat → Telescope α rβ → Bool
varStrictPosDataTel _ _ _ EmptyTel = True
varStrictPosDataTel d' targetPos k (ExtendTel _ _ a tel) =
  varStrictPosData d' targetPos k (unType a) && varStrictPosDataTel d' targetPos (1 + k) tel
{-# COMPILE AGDA2HS varStrictPosDataTel #-}

varStrictPosDataCons : Signature → (d' : NameData) → Nat → Nat → List (NameDataCon d') → Bool
varStrictPosDataCons _ _ _ _ [] = True
varStrictPosDataCons sig0 d' targetPos k (c ∷ cs) =
  let con = sigCons sig0 d' c
  in varStrictPosDataTel d' targetPos k (conIndTel con)
     && varNoOccTermS (telLenNat (conIndTel con) + k) (conIx con)
     && varStrictPosDataCons sig0 d' targetPos k cs
{-# COMPILE AGDA2HS varStrictPosDataCons #-}

dataParamStrictPosGo : Signature → (d' : NameData) → Telescope α rβ → Nat → List Bool
dataParamStrictPosGo _ _ EmptyTel _ = []
dataParamStrictPosGo sig0 d' (ExtendTel _ _ _ rest) curPos =
  let dt  = sigData sig0 d'
      rem = telLenNat rest
      ok  = varNoOccTel rem (dataIxTel dt)
            && varStrictPosDataCons sig0 d' curPos rem (dataConstructors dt)
  in ok ∷ dataParamStrictPosGo sig0 d' rest (1 + curPos)
{-# COMPILE AGDA2HS dataParamStrictPosGo #-}

dataParamStrictPos : Signature → NameData → List Bool
dataParamStrictPos sig0 d' =
  dataParamStrictPosGo sig0 d' (dataParTel (sigData sig0 d')) 0
{-# COMPILE AGDA2HS dataParamStrictPos #-}

varStrictPosRec : Nat → Term α → Bool
varStrictPosRec _ (TVar _)       = True
varStrictPosRec k (TPi _ _ a b)  = varNoOccType k a && varStrictPosRec (1 + k) (unType b)
varStrictPosRec k (TAnn u a)     = varStrictPosRec k u && varNoOccType k a
varStrictPosRec k u              = varNoOcc k u
{-# COMPILE AGDA2HS varStrictPosRec #-}

varStrictPosRecTel : Nat → Telescope α rβ → Bool
varStrictPosRecTel _ EmptyTel              = True
varStrictPosRecTel k (ExtendTel _ _ a tel) =
  varStrictPosRec k (unType a) && varStrictPosRecTel (1 + k) tel
{-# COMPILE AGDA2HS varStrictPosRecTel #-}

recParamStrictPosGo : Signature → NameRec → Telescope α rβ → List Bool
recParamStrictPosGo _ _ EmptyTel = []
recParamStrictPosGo sig0 rn (ExtendTel _ _ _ rest) =
  varStrictPosRecTel (telLenNat rest) (recConArgTel (sigRecs sig0 rn))
  ∷ recParamStrictPosGo sig0 rn rest
{-# COMPILE AGDA2HS recParamStrictPosGo #-}

recParamStrictPos : Signature → NameRec → List Bool
recParamStrictPos sig0 rn =
  recParamStrictPosGo sig0 rn (recParTel (sigRecs sig0 rn))
{-# COMPILE AGDA2HS recParamStrictPos #-}

data SPType     (@0 pr : PosRanks) (@0 r : Nat) (@0 Γ : Context α) : @0 Term α → Set
data SPParTermS (@0 pr : PosRanks) (@0 r : Nat) (@0 Γ : Context α) : @0 List Bool → @0 TermS α rβ → Set
data SPBranch   (@0 pr : PosRanks) (@0 r : Nat) (@0 Γ : Context α) {@0 d' : NameData} (@0 dt' : Datatype d')
                (@0 ps : TermS α (dataParScope d')) : {@0 c : NameDataCon d'} → @0 Branch α c → Set
data SPBranches (@0 pr : PosRanks) (@0 r : Nat) (@0 Γ : Context α) {@0 d' : NameData} (@0 dt' : Datatype d')
                (@0 ps : TermS α (dataParScope d')) : {@0 cs : RScope (NameDataCon d')} → @0 Branches α d' cs → Set

data SPType {α} pr r Γ where
  SPNoOcc :
      NoOcc pr r Γ u
    -------------------
    → SPType pr r Γ u

  SPRed :
      @0 ReducesTo Γ u u'
    → SPType pr r Γ u'
    -------------------
    → SPType pr r Γ u

  SPData :
      (d' : NameData)
      {@0 ps : TermS α (dataParScope d')}
      {@0 is : TermS α (dataIxScope d')}
    → @0 (dataRank pr d' <= r) ≡ True
    → NoOccTermS pr r Γ ps
    → NoOccTermS pr r Γ is
    ----------------------------------
    → SPType pr r Γ (TData d' ps is)

  -- Nested strictly-positive datatype (e.g. `List RawTerm` inside `data RawTerm`):
  -- container `d'` has strictly lower rank (`< r`), and parameters marked `True` in
  -- `dataParamStrictPos sig d'` may contain strictly-positive occurrences at rank `<= r`!
  SPDataNested :
      (d' : NameData)
      {@0 ps : TermS α (dataParScope d')}
      {@0 is : TermS α (dataIxScope d')}
    → @0 (dataRank pr d' < r) ≡ True
    → SPParTermS pr r Γ (dataParamStrictPos sig d') ps
    → NoOccTermS pr r Γ is
    --------------------------------------------------
    → SPType pr r Γ (TData d' ps is)

  SPRec :
      (rn : NameRec)
      {@0 ps : TermS α (recParScope rn)}
    → @0 (recRank pr rn <= r) ≡ True
    → NoOccTermS pr r Γ ps
    -------------------------------
    → SPType pr r Γ (TRec rn ps)

  SPRecNested :
      (rn : NameRec)
      {@0 ps : TermS α (recParScope rn)}
    → @0 (recRank pr rn < r) ≡ True
    → SPParTermS pr r Γ (recParamStrictPos sig rn) ps
    -------------------------------------------------
    → SPType pr r Γ (TRec rn ps)

  SPPi :
      {@0 q : Qty}
    → NoOcc pr r Γ (unType a)
    → SPType pr r (Γ , x ∶ a) (unType b)
    ------------------------------------
    → SPType pr r Γ (TPi q x a b)

  SPCase :
      ∀ {@0 x}
      (d' : NameData)
      (let dt' = sigData sig d')
      (rIx : Singleton (dataIxScope d'))
      {@0 ps : TermS α (dataParScope d')}
      (bs : Branches α d' (AllNameCon d'))
      (m : Type (α ◂▸ dataIxScope d' ▸ x))
    → @0 (dataRank pr d' < r) ≡ True
    → NoOcc pr r Γ u
    → NoOcc pr r (caseMotiveCtx Γ d' dt' rIx ps x) (unType m)
    → SPBranches pr r Γ dt' ps bs
    ----------------------------------------------------
    → SPType pr r Γ (TCase {x = x} d' rIx u bs m)

data SPParTermS {α} pr r Γ where
  SPParNil       : SPParTermS pr r Γ [] ⌈⌉
  SPParConsNoOcc : {@0 us : TermS α rβ} {@0 ms : List Bool}
                 → NoOcc pr r Γ u
                 → SPParTermS pr r Γ ms us
                 → SPParTermS pr r Γ (False ∷ ms) (x ↦ u ◂ us)
  SPParConsSP    : {@0 us : TermS α rβ} {@0 ms : List Bool}
                 → SPType pr r Γ u
                 → SPParTermS pr r Γ ms us
                 → SPParTermS pr r Γ (True ∷ ms) (x ↦ u ◂ us)

data SPBranch {α} pr r Γ {d'} dt' ps where
  SPBBranch :
      (c : NameDataCon d')
      (let con = sigCons sig d' c)
      (rF : Singleton (dataFieldScope c))
      (rhs : Term (α ◂▸ dataFieldScope c))
    → SPType pr r (branchCtx Γ con ps) rhs
    ------------------------------------------------------
    → SPBranch pr r Γ dt' ps (BBranch (sing c) rF rhs)

  SPBAbsurd :
      (c : NameDataCon d')
      (rF : Singleton (dataFieldScope c))
    → SPBranch pr r Γ dt' ps (BAbsurd (sing c) rF)

data SPBranches {α} pr r Γ {d'} dt' ps where
  SPBsNil  : SPBranches pr r Γ dt' ps BsNil
  SPBsCons :
      {@0 c : NameDataCon d'} {@0 cs : RScope (NameDataCon d')}
      {@0 b : Branch α c} {@0 bs : Branches α d' cs}
    → SPBranch pr r Γ dt' ps b
    → SPBranches pr r Γ dt' ps bs
    ------------------------------------------------
    → SPBranches pr r Γ dt' ps (BsCons b bs)

data SPTelescope (@0 pr : PosRanks) (@0 r : Nat) : {@0 α : Scope Name} {@0 rβ : RScope Name} → (@0 Γ : Context α) → @0 Telescope α rβ → Set where
  SPTelEmpty  :
      {@0 Γ : Context α}
    ---------------------------------
    → SPTelescope pr r Γ EmptyTel

  SPTelExtend :
      {@0 Γ : Context α}
      {@0 q : Qty}
      {@0 Δ : Telescope (α ▸ x) rβ}
    → SPType pr r Γ (unType a)
    → SPTelescope pr r (Γ , x ∶ a) Δ
    ------------------------------------------
    → SPTelescope pr r Γ (ExtendTel q x a Δ)

{-# COMPILE AGDA2HS NoOcc         #-}
{-# COMPILE AGDA2HS NoOccTermS    #-}
{-# COMPILE AGDA2HS NoOccBranch   #-}
{-# COMPILE AGDA2HS NoOccBranches #-}
{-# COMPILE AGDA2HS SPType        #-}
{-# COMPILE AGDA2HS SPParTermS    #-}
{-# COMPILE AGDA2HS SPBranch      #-}
{-# COMPILE AGDA2HS SPBranches    #-}
{-# COMPILE AGDA2HS SPTelescope   #-}

-- Helpers for erased signature lookups in Positivity checker
noOccDef' : {@0 pr : PosRanks} {@0 r : Nat} {@0 Γ : Context α} {f : NameIn defScope}
          → (@0 mb : Maybe (Term mempty)) → @0 getBody sig f ≡ mb
          → @0 mb ≡ Nothing
          → NoOcc pr r Γ (TDef f)
noOccDef' _ eq p = NoOccDef (trans eq p)
{-# COMPILE AGDA2HS noOccDef' #-}

noOccBBranch' : {@0 pr : PosRanks} {@0 r : Nat} {@0 Γ : Context α} {@0 d' : NameData} {@0 dt' : Datatype d'}
              → {@0 ps : TermS α (dataParScope d')}
              → (c : NameDataCon d')
              → (@0 con : DataConstructor c) → @0 sigCons sig d' c ≡ con
              → (rF : Singleton (dataFieldScope c))
              → (rhs : Term (α ◂▸ dataFieldScope c))
              → NoOcc pr r (branchCtx Γ con ps) rhs
              → NoOccBranch pr r Γ dt' ps (BBranch (sing c) rF rhs)
noOccBBranch' c con refl rF rhs nrhs = NoOccBBranch c rF rhs nrhs
{-# COMPILE AGDA2HS noOccBBranch' #-}

noOccCase' : {@0 pr : PosRanks} {@0 r : Nat} {@0 Γ : Context α} {@0 x : Name}
           → (d' : NameData)
           → (@0 dt' : Datatype d') → @0 sigData sig d' ≡ dt'
           → (rIx : Singleton (dataIxScope d'))
           → {@0 ps : TermS α (dataParScope d')}
           → (bs : Branches α d' (AllNameCon d'))
           → (m : Type (α ◂▸ dataIxScope d' ▸ x))
           → @0 (dataRank pr d' < r) ≡ True
           → NoOcc pr r Γ u
           → NoOcc pr r (caseMotiveCtx Γ d' dt' rIx ps x) (unType m)
           → NoOccBranches pr r Γ dt' ps bs
           → NoOcc pr r Γ (TCase {x = x} d' rIx u bs m)
noOccCase' d' dt' refl rIx bs m lt nu nm nbs = NoOccCase d' rIx bs m lt nu nm nbs
{-# COMPILE AGDA2HS noOccCase' #-}

spBBranch' : {@0 pr : PosRanks} {@0 r : Nat} {@0 Γ : Context α} {@0 d' : NameData} {@0 dt' : Datatype d'}
           → {@0 ps : TermS α (dataParScope d')}
           → (c : NameDataCon d')
           → (@0 con : DataConstructor c) → @0 sigCons sig d' c ≡ con
           → (rF : Singleton (dataFieldScope c))
           → (rhs : Term (α ◂▸ dataFieldScope c))
           → SPType pr r (branchCtx Γ con ps) rhs
           → SPBranch pr r Γ dt' ps (BBranch (sing c) rF rhs)
spBBranch' c con refl rF rhs srhs = SPBBranch c rF rhs srhs
{-# COMPILE AGDA2HS spBBranch' #-}

spCase' : {@0 pr : PosRanks} {@0 r : Nat} {@0 Γ : Context α} {@0 x : Name}
        → (d' : NameData)
        → (@0 dt' : Datatype d') → @0 sigData sig d' ≡ dt'
        → (rIx : Singleton (dataIxScope d'))
        → {@0 ps : TermS α (dataParScope d')}
        → (bs : Branches α d' (AllNameCon d'))
        → (m : Type (α ◂▸ dataIxScope d' ▸ x))
        → @0 (dataRank pr d' < r) ≡ True
        → NoOcc pr r Γ u
        → NoOcc pr r (caseMotiveCtx Γ d' dt' rIx ps x) (unType m)
        → SPBranches pr r Γ dt' ps bs
        → SPType pr r Γ (TCase {x = x} d' rIx u bs m)
spCase' d' dt' refl rIx bs m lt nu nm sbs = SPCase d' rIx bs m lt nu nm sbs
{-# COMPILE AGDA2HS spCase' #-}

---------------------------------------------------------------------------------------------------
              {- Syntactic Rank-Closure Certification for Function Definitions -}
---------------------------------------------------------------------------------------------------

-- Purely syntactic check (zero unfolding!) that every datatype, record, and function
-- reference occurring anywhere in `u` has rank `<= r`.
-- Soundness: if `termRankBounded pr (defRank pr f) (body f) ≡ True` holds for every
-- `FunctionDef` in `Σ`, then any `TDef f` with `defRank pr f < r` can NEVER reduce to
-- a term containing any datatype or record of rank `>= r`!
termRankBounded     : PosRanks → Nat → Term α → Bool
sortRankBounded     : PosRanks → Nat → Sort α → Bool
typeRankBounded     : PosRanks → Nat → Type α → Bool
termSRankBounded    : PosRanks → Nat → TermS α rβ → Bool
branchRankBounded   : {@0 d' : NameData} {@0 c : NameDataCon d'} → PosRanks → Nat → Branch α c → Bool
branchesRankBounded : {@0 d' : NameData} {@0 cs : RScope (NameDataCon d')} → PosRanks → Nat → Branches α d' cs → Bool

sortRankBounded pr r (STyp l)     = termRankBounded pr r l
sortRankBounded pr r (SProp l)    = termRankBounded pr r l
sortRankBounded pr r (SSSet l)    = termRankBounded pr r l
sortRankBounded _  _ (SInf _)     = True
sortRankBounded _  _ (SPropInf _) = True
sortRankBounded _  _ (SSSetInf _) = True

typeRankBounded pr r (El s u) = sortRankBounded pr r s && termRankBounded pr r u

termSRankBounded _  _ TSNil         = True
termSRankBounded pr r (TSCons u us) = termRankBounded pr r u && termSRankBounded pr r us

branchRankBounded pr r (BBranch _ _ rhs) = termRankBounded pr r rhs
branchRankBounded _  _ (BAbsurd _ _)     = True

branchesRankBounded _  _ BsNil         = True
branchesRankBounded pr r (BsCons b bs) = branchRankBounded pr r b && branchesRankBounded pr r bs

termRankBounded _  _ (TVar _)          = True
termRankBounded pr r (TDef g)          = defRank pr g <= r
termRankBounded pr r (TData d' ps is)  = (dataRank pr d' <= r) && termSRankBounded pr r ps && termSRankBounded pr r is
termRankBounded pr r (TRec rn ps)      = (recRank pr rn <= r) && termSRankBounded pr r ps
termRankBounded pr r (TDataCon {d = d'} _ us) = (dataRank pr d' <= r) && termSRankBounded pr r us
termRankBounded pr r (TRecCon rn us)   = (recRank pr rn <= r) && termSRankBounded pr r us
termRankBounded pr r (TLam _ b)        = termRankBounded pr r b
termRankBounded pr r (TApp u v)        = termRankBounded pr r u && termRankBounded pr r v
termRankBounded pr r (TProj {rn = rn} u _) = (recRank pr rn <= r) && termRankBounded pr r u
termRankBounded pr r (TCase d' _ u bs m) =
  (dataRank pr d' <= r) && termRankBounded pr r u && branchesRankBounded pr r bs && typeRankBounded pr r m
termRankBounded pr r (TPi _ _ a b)     = typeRankBounded pr r a && typeRankBounded pr r b
termRankBounded pr r (TSort s)         = sortRankBounded pr r s
termRankBounded _  _ TLevel            = True
termRankBounded _  _ TLZero            = True
termRankBounded pr r (TLSuc u)         = termRankBounded pr r u
termRankBounded pr r (TLMax u v)       = termRankBounded pr r u && termRankBounded pr r v
termRankBounded _  _ (TPrimTy _)       = True
termRankBounded _  _ (TLit _)          = True
termRankBounded pr r (TLet _ u v)      = termRankBounded pr r u && termRankBounded pr r v
termRankBounded pr r (TAnn u a)        = termRankBounded pr r u && typeRankBounded pr r a

{-# COMPILE AGDA2HS termRankBounded     #-}
{-# COMPILE AGDA2HS sortRankBounded     #-}
{-# COMPILE AGDA2HS typeRankBounded     #-}
{-# COMPILE AGDA2HS termSRankBounded    #-}
{-# COMPILE AGDA2HS branchRankBounded   #-}
{-# COMPILE AGDA2HS branchesRankBounded #-}

-- Certificate that a single definition `f` respects its assigned rank `defRank pr f`.
data WfDefRank (@0 pr : PosRanks) (@0 f : NameIn defScope) : Set where
  WDRFun   : (@0 body : Term mempty)
           → @0 getBody sig f ≡ Just body
           → @0 termRankBounded pr (defRank pr f) body ≡ True
           → WfDefRank pr f
  WDRAxiom : @0 getBody sig f ≡ Nothing
           → WfDefRank pr f
{-# COMPILE AGDA2HS WfDefRank #-}

wdrFun' : {@0 pr : PosRanks} {@0 f : NameIn defScope}
        → (@0 mb : Maybe (Term mempty)) → @0 getBody sig f ≡ mb
        → (@0 body : Term mempty) → @0 mb ≡ Just body
        → @0 termRankBounded pr (defRank pr f) body ≡ True
        → WfDefRank pr f
wdrFun' _ eq body eq2 p = WDRFun body (trans eq eq2) p
{-# COMPILE AGDA2HS wdrFun' #-}

wdrAxiom' : {@0 pr : PosRanks} {@0 f : NameIn defScope}
          → (@0 mb : Maybe (Term mempty)) → @0 getBody sig f ≡ mb
          → @0 mb ≡ Nothing
          → WfDefRank pr f
wdrAxiom' _ eq p = WDRAxiom (trans eq p)
{-# COMPILE AGDA2HS wdrAxiom' #-}
