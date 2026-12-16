open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce

module Agda.Core.Rules.Conversion
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z          : Name
  @0 α β γ          : Scope Name
  @0 rβ             : RScope Name
  @0 s s' t t' u u' v v' w w' : Term α
  @0 k l n sa sb    : Sort α
  @0 a a' b b' c c' : Type α
  @0 us vs          : TermS α rβ
  @0 Δ              : Telescope α rβ

data LevelLeq     (@0 Γ : Context α) : @0 Term α → @0 Index → @0 Term α → Set
data ConvSort     (@0 Γ : Context α) : @0 Sort α → @0 Sort α → Set
data ConvType     (@0 Γ : Context α) : @0 Type α → @0 Type α → Set
data ConvTypeTerm (@0 Γ : Context α) : @0 Term α → @0 Term α → Set
data ConvTerm     (@0 Γ : Context α) : @0 Term α → @0 Term α → @0 Type α → Set
data ConvNeutral  (@0 Γ : Context α) : @0 Term α → @0 Term α → @0 Type α → Set
data ConvTermS    (@0 Γ : Context α) : @0 TermS α rβ → @0 TermS α rβ → @0 Telescope α rβ → Set

data ConvBranch   (@0 Γ : Context α) {@0 d : NameData} (@0 dt : Datatype d)
                  (@0 ps : TermS α (dataParScope d))
                  (@0 rt : Type (α ◂▸ dataIxScope d ▸ x))
                  : {@0 c : NameDataCon d} → @0 Branch α c → @0 Branch α c → Set

data ConvBranches (@0 Γ : Context α) {@0 d : NameData} (@0 dt : Datatype d)
                  (@0 ps : TermS α (dataParScope d))
                  (@0 rt : Type (α ◂▸ dataIxScope d ▸ x))
                  : {@0 cs : RScope (NameDataCon d)} → @0 Branches α d cs → @0 Branches α d cs → Set

infix 3 LevelLeq ConvSort ConvType ConvTypeTerm ConvTerm ConvNeutral ConvTermS
syntax LevelLeq     Γ u k v    = Γ ⊢ u +[ k ]≤ˡ v
syntax ConvSort     Γ k l      = Γ ⊢ k ≅ˢ l
syntax ConvType     Γ a b      = Γ ⊢ a ≅ᵀ b
syntax ConvTypeTerm Γ u v      = Γ ⊢ u ≅ᵀᵐ v
syntax ConvTerm     Γ u v a    = Γ ⊢ u ≅ v ∶ a
syntax ConvNeutral  Γ u v a    = Γ ⊢ u ~ v ∶ a
syntax ConvTermS    Γ us vs Δ  = Γ ⊢ˢ us ⇔ vs ∶ Δ

-- | Sound & complete Max-Plus level inequality `Γ ⊢ u + k ≤ˡ v` (k : Index).
--   Distributes arbitrary `TLSuc^k` over `TLMax` and WHNF reduction without any cut rule!
data LevelLeq {α} Γ where
  LLRefl    : Γ ⊢ u +[ Zero ]≤ˡ u
  LLZero    : Γ ⊢ TLZero +[ Zero ]≤ˡ v
  LLSucL    : {@0 ik : Index} → Γ ⊢ u +[ Suc ik ]≤ˡ v → Γ ⊢ TLSuc u +[ ik ]≤ˡ v
  LLSucR    : {@0 ik : Index} → Γ ⊢ u +[ ik ]≤ˡ v → Γ ⊢ u +[ ik ]≤ˡ TLSuc v
  LLSucBoth : {@0 ik : Index} → Γ ⊢ u +[ ik ]≤ˡ v → Γ ⊢ u +[ Suc ik ]≤ˡ TLSuc v
  LLMaxL    : {@0 ik : Index} → Γ ⊢ u +[ ik ]≤ˡ w → Γ ⊢ v +[ ik ]≤ˡ w → Γ ⊢ TLMax u v +[ ik ]≤ˡ w
  LLMaxR1   : {@0 ik : Index} → Γ ⊢ u +[ ik ]≤ˡ v → Γ ⊢ u +[ ik ]≤ˡ TLMax v w
  LLMaxR2   : {@0 ik : Index} → Γ ⊢ u +[ ik ]≤ˡ w → Γ ⊢ u +[ ik ]≤ˡ TLMax v w
  LLRedL    : {@0 ik : Index} → @0 ReducesTo Γ u u' → Γ ⊢ u' +[ ik ]≤ˡ v → Γ ⊢ u +[ ik ]≤ˡ v
  LLRedR    : {@0 ik : Index} → @0 ReducesTo Γ v v' → Γ ⊢ u +[ ik ]≤ˡ v' → Γ ⊢ u +[ ik ]≤ˡ v
  LLNeu     : Γ ⊢ u ~ v ∶ a → Γ ⊢ u +[ Zero ]≤ˡ v

-- | Sort conversion modulo Max-Plus level algebra (Set, Prop, and SSet are disjoint).
data ConvSort {α} Γ where
  CSortRefl    : Γ ⊢ k ≅ˢ k
  CSortTyp     : Γ ⊢ u +[ Zero ]≤ˡ v → Γ ⊢ v +[ Zero ]≤ˡ u → Γ ⊢ STyp u ≅ˢ STyp v
  CSortProp    : Γ ⊢ u +[ Zero ]≤ˡ v → Γ ⊢ v +[ Zero ]≤ˡ u → Γ ⊢ SProp u ≅ˢ SProp v
  CSortSSet    : Γ ⊢ u +[ Zero ]≤ˡ v → Γ ⊢ v +[ Zero ]≤ˡ u → Γ ⊢ SSSet u ≅ˢ SSSet v
  CSortInf     : (m n' : Nat) → @0 m ≡ n' → Γ ⊢ SInf m ≅ˢ SInf n'
  CSortPropInf : (m n' : Nat) → @0 m ≡ n' → Γ ⊢ SPropInf m ≅ˢ SPropInf n'
  CSortSSetInf : (m n' : Nat) → @0 m ≡ n' → Γ ⊢ SSSetInf m ≅ˢ SSSetInf n'

data ConvType {α} Γ where
  CTypeRefl :
    --------------
      Γ ⊢ a ≅ᵀ a

  CType :
      Γ ⊢ sa ≅ˢ sb
    → Γ ⊢ u ≅ᵀᵐ v
    -------------------------------
    → Γ ⊢ El sa u ≅ᵀ El sb v

data ConvTypeTerm {α} Γ where
  CTRefl :
    ---------------
      Γ ⊢ u ≅ᵀᵐ u

  CTRedL :
      @0 ReducesTo Γ u u'
    → Γ ⊢ u' ≅ᵀᵐ v
    ---------------
    → Γ ⊢ u ≅ᵀᵐ v

  CTRedR :
      @0 ReducesTo Γ v v'
    → Γ ⊢ u ≅ᵀᵐ v'
    ---------------
    → Γ ⊢ u ≅ᵀᵐ v

  CTSort :
      Γ ⊢ k ≅ˢ l
    -----------------------
    → Γ ⊢ TSort k ≅ᵀᵐ TSort l

  CTLevel :
    -----------------------
      Γ ⊢ TLevel ≅ᵀᵐ TLevel

  CTPrimTy :
      (pt1 pt2 : PrimType)
    → @0 eqPrimType pt1 pt2 ≡ True
    ------------------------------------
    → Γ ⊢ TPrimTy pt1 ≅ᵀᵐ TPrimTy pt2

  CTPi :
      {@0 q : Qty}
    → Γ ⊢ a ≅ᵀ a'
    → Γ , x ∶ a ⊢ b ≅ᵀ renameTopType (singScope Γ) b'
    --------------------------------------------------
    → Γ ⊢ TPi q x a b ≅ᵀᵐ TPi q y a' b'

  CTData :
      (d : NameData)
      {@0 ps qs : TermS α (dataParScope d)}
      {@0 is ks : TermS α (dataIxScope d)}
      (let dt = sigData sig d)
    → Γ ⊢ˢ ps ⇔ qs ∶ instDataParTel dt
    → Γ ⊢ˢ is ⇔ ks ∶ instDataIxTel dt ps
    --------------------------------------
    → Γ ⊢ TData d ps is ≅ᵀᵐ TData d qs ks

  CTRec :
      (rn : NameRec)
      {@0 ps qs : TermS α (recParScope rn)}
      (let rt = sigRecs sig rn)
    → Γ ⊢ˢ ps ⇔ qs ∶ instRecParTel rt
    -----------------------------------
    → Γ ⊢ TRec rn ps ≅ᵀᵐ TRec rn qs

  CTNeu :
      Γ ⊢ u ~ v ∶ a
    -----------------
    → Γ ⊢ u ≅ᵀᵐ v

data ConvTerm {α} Γ where
  CRefl :
    -----------------
      Γ ⊢ u ≅ u ∶ a

  -- Type-directed definitional proof irrelevance (Gilbert-Cockx-Sozeau-Tabareau, POPL 2019):
  -- Any two inhabitants of a proposition `El s ty` (where `s` is `Prop ℓ` or `Propωₙ`)
  -- are definitionally equal without unfolding or comparing them!
  CPropIrrel :
      {@0 s : Sort α} {@0 ty : Term α}
    → @0 isPropSort s ≡ True
    ---------------------------------
    → Γ ⊢ u ≅ v ∶ El s ty

  CTyRed :
      {@0 ta' : Term α}
    → @0 ReducesTo Γ (unType a) ta'
    → Γ ⊢ u ≅ v ∶ El (typeSort a) ta'
    ----------------------------------
    → Γ ⊢ u ≅ v ∶ a

  -- Unified type-directed η-equality for functions
  CFunEta :
      {@0 q : Qty}
      (let w = subBindDrop subRefl)
    → Γ , x ∶ a ⊢ TApp (weakenTerm w u) (TVar (⟨ x ⟩ inHere))
                ≅ TApp (weakenTerm w v) (TVar (⟨ x ⟩ inHere)) ∶ b
    -------------------------------------------------------------
    → Γ ⊢ u ≅ v ∶ El k (TPi q x a b)

  -- Unified type-directed η-equality for η-records (including 0-field unit records!)
  CRecEta :
      (rn : NameRec)
      (rfields : Singleton (recFieldScope rn))
      {@0 pars : TermS α (recParScope rn)}
      (let rt = sigRecs sig rn)
    → @0 recEta rt ≡ True
    → Γ ⊢ˢ etaProjTermS rfields (TProj {rn = rn} u)
         ⇔ etaProjTermS rfields (TProj {rn = rn} v)
         ∶ instRecConArgTel rt pars
    -----------------------------------------------
    → Γ ⊢ u ≅ v ∶ El k (TRec rn pars)

  CRedL :
      @0 ReducesTo Γ u u'
    → Γ ⊢ u' ≅ v ∶ a
    -----------------
    → Γ ⊢ u ≅ v ∶ a

  CRedR :
      @0 ReducesTo Γ v v'
    → Γ ⊢ u ≅ v' ∶ a
    -----------------
    → Γ ⊢ u ≅ v ∶ a

  CDataCon :
      {d : NameData}
      (c : NameDataCon d)
      {@0 pars : TermS α (dataParScope d)}
      {@0 ixs  : TermS α (dataIxScope d)}
      {@0 us vs : TermS α (dataFieldScope c)}
      (let con = sigCons sig d c)
    → Γ ⊢ˢ us ⇔ vs ∶ instConIndTel con pars
    -----------------------------------------------------------
    → Γ ⊢ TDataCon c us ≅ TDataCon c vs ∶ El k (TData d pars ixs)

  CRecCon :
      (rn : NameRec)
      {@0 pars : TermS α (recParScope rn)}
      {@0 us vs : TermS α (recFieldScope rn)}
      (let rt = sigRecs sig rn)
    → Γ ⊢ˢ us ⇔ vs ∶ instRecConArgTel rt pars
    ----------------------------------------------------
    → Γ ⊢ TRecCon rn us ≅ TRecCon rn vs ∶ El k (TRec rn pars)

  CTypeTerm :
      Γ ⊢ u ≅ᵀᵐ v
    -----------------------------
    → Γ ⊢ u ≅ v ∶ El k (TSort l)

  CLevel :
      Γ ⊢ u +[ Zero ]≤ˡ v
    → Γ ⊢ v +[ Zero ]≤ˡ u
    -----------------------------
    → Γ ⊢ u ≅ v ∶ El k TLevel

  CLit :
      (l1 l2 : Literal) (pt : PrimType)
    → @0 eqPrimType (litType l1) pt ≡ True
    → @0 eqLit l1 l2 ≡ True
    --------------------------------------------
    → Γ ⊢ TLit l1 ≅ TLit l2 ∶ El k (TPrimTy pt)

  CNeu :
      Γ ⊢ u ~ v ∶ b
    -----------------
    → Γ ⊢ u ≅ v ∶ a

data ConvNeutral {α} Γ where
  -- Only stuck heads admit neutral spine comparison. A definition or
  -- let with a body must reduce before comparing its arguments.
  CNVar :
      {x : NameIn α}
    → @0 lookupLet Γ (proj₂ x) ≡ Nothing
    ------------------------------------
    → Γ ⊢ TVar x ~ TVar x ∶ lookupVar Γ x

  CNDef :
      {f : NameIn defScope}
    → @0 getBody sig f ≡ Nothing
    --------------------------------------
    → Γ ⊢ TDef f ~ TDef f ∶ getType sig f

  CNApp :
      {@0 q : Qty}
    → Γ ⊢ u ~ u' ∶ a
    → @0 ReducesTo Γ (unType a) (TPi q x b c)
    → Γ ⊢ w ≅ w' ∶ b
    ------------------------------------------------------
    → Γ ⊢ TApp u w ~ TApp u' w' ∶ substTop (singScope Γ) w c

  CNProj :
      {rn : NameRec}
      {f : NameProj rn}
      {@0 pars : TermS α (recParScope rn)}
      (rfields : Singleton (recFieldScope rn))
      (let rt    = sigRecs sig rn
           cargs = etaProjTermS rfields (TProj {rn = rn} u))
    → Γ ⊢ u ~ u' ∶ a
    → @0 ReducesTo Γ (unType a) (TRec rn pars)
    ----------------------------------------------------------------
    → Γ ⊢ TProj u f ~ TProj u' f ∶ projectionType Γ cargs rt pars f

  CNCase :
      ∀ {@0 x y}
      (d : NameData)
      (let dt = sigData sig d)
      (r1 r2 : Singleton (dataIxScope d))
      {@0 pars : TermS α (dataParScope d)}
      {@0 ixs  : TermS α (dataIxScope d)}
      (bs bp : Branches α d (AllNameCon d))
      (ms : Type (α ◂▸ dataIxScope d ▸ x))
      (mp : Type (α ◂▸ dataIxScope d ▸ y))
    → Γ ⊢ u ~ u' ∶ a
    → @0 ReducesTo Γ (unType a) (TData d pars ixs)
    → caseMotiveCtx Γ d dt r1 pars x ⊢ ms ≅ᵀ renameTopType (singExtScope (singScope Γ) r2) mp
    → ConvBranches Γ dt pars ms bs bp
    -----------------------------------------------------------------------------------------
    → Γ ⊢ TCase {x = x} d r1 u bs ms ~ TCase {x = y} d r2 u' bp mp ∶ caseReturnType Γ u ixs ms

data ConvTermS {α} Γ where
  CSNil :
    -------------------
      Γ ⊢ˢ ⌈⌉ ⇔ ⌈⌉ ∶ ⌈⌉

  CSCons :
      {@0 q : Qty}
      {@0 us vs : TermS α rβ}
      {@0 Δ : Telescope (α ▸ x) rβ}
    → Γ ⊢ u ≅ v ∶ a
    → Γ ⊢ˢ us ⇔ vs ∶ substTelescope (idSubst (singScope Γ) ▹ x ↦ u) Δ
    -------------------------------------------------------------------
    → Γ ⊢ˢ (x ↦ u ◂ us) ⇔ (x ↦ v ◂ vs) ∶ ExtendTel q x a Δ

data ConvBranch {α} Γ {d} dt ps rt where
  CBBranch :
      (c : NameDataCon d)
      (rc2 : Singleton c)
      (let con = sigCons sig d c)
      (r1 r2 : Singleton (dataFieldScope c))
      (t1 t2 : Term (α ◂▸ dataFieldScope c))
    → branchCtx Γ con ps ⊢ t1 ≅ t2 ∶ branchReturnType Γ c con r1 ps rt
    -------------------------------------------------------------------
    → ConvBranch Γ dt ps rt (BBranch (sing c) r1 t1) (BBranch rc2 r2 t2)

  CBAbsurd :
      (c : NameDataCon d)
      (rc2 : Singleton c)
      (r1 r2 : Singleton (dataFieldScope c))
    → ConvBranch Γ dt ps rt (BAbsurd (sing c) r1) (BAbsurd rc2 r2)

data ConvBranches {α} Γ {d} dt ps rt where
  CBranchesNil :
      ConvBranches Γ dt ps rt BsNil BsNil

  CBranchesCons :
      {@0 cn : NameDataCon d}
      {@0 b1 b2 : Branch α cn}
      {@0 cs : RScope (NameDataCon d)}
      {@0 bs1 bs2 : Branches α d cs}
    → ConvBranch Γ dt ps rt b1 b2
    → ConvBranches Γ dt ps rt bs1 bs2
    -------------------------------------------------------
    → ConvBranches Γ dt ps rt (BsCons b1 bs1) (BsCons b2 bs2)

-- These have to be here, see https://github.com/agda/agda2hs/issues/346
{-# COMPILE AGDA2HS LevelLeq     #-}
{-# COMPILE AGDA2HS ConvSort     #-}
{-# COMPILE AGDA2HS ConvType     #-}
{-# COMPILE AGDA2HS ConvTypeTerm #-}
{-# COMPILE AGDA2HS ConvTerm     #-}
{-# COMPILE AGDA2HS ConvNeutral  #-}
{-# COMPILE AGDA2HS ConvTermS    #-}
{-# COMPILE AGDA2HS ConvBranch   #-}
{-# COMPILE AGDA2HS ConvBranches #-}

---------------------------------------------------------------------------------------------------
                     {- Helper constructors for erased signature lookups -}
---------------------------------------------------------------------------------------------------

cTData' : {@0 Γ : Context α}
  (d : NameData)
  (@0 dt : Datatype d) → @0 sigData sig d ≡ dt
  → {@0 ps qs : TermS α (dataParScope d)}
  → {@0 is ks : TermS α (dataIxScope d)}
  → Γ ⊢ˢ ps ⇔ qs ∶ instDataParTel dt
  → Γ ⊢ˢ is ⇔ ks ∶ instDataIxTel dt ps
  → Γ ⊢ TData d ps is ≅ᵀᵐ TData d qs ks
cTData' d dt refl cps cis = CTData d cps cis
{-# COMPILE AGDA2HS cTData' #-}

cTRec' : {@0 Γ : Context α}
  (rn : NameRec)
  (@0 rt : Record rn) → @0 sigRecs sig rn ≡ rt
  → {@0 ps qs : TermS α (recParScope rn)}
  → Γ ⊢ˢ ps ⇔ qs ∶ instRecParTel rt
  → Γ ⊢ TRec rn ps ≅ᵀᵐ TRec rn qs
cTRec' rn rt refl cps = CTRec rn cps
{-# COMPILE AGDA2HS cTRec' #-}

cRecEta' : {@0 Γ : Context α}
  (rn : NameRec)
  (rfields : Singleton (recFieldScope rn))
  {@0 pars : TermS α (recParScope rn)}
  (@0 rt : Record rn) → @0 sigRecs sig rn ≡ rt
  → @0 recEta rt ≡ True
  → Γ ⊢ˢ etaProjTermS rfields (TProj {rn = rn} u)
       ⇔ etaProjTermS rfields (TProj {rn = rn} v)
       ∶ instRecConArgTel rt pars
  → Γ ⊢ u ≅ v ∶ El k (TRec rn pars)
cRecEta' rn rfields rt refl peta cfields = CRecEta rn rfields peta cfields
{-# COMPILE AGDA2HS cRecEta' #-}

cDataCon' : {@0 Γ : Context α}
  {d : NameData}
  (c : NameDataCon d)
  (@0 con : DataConstructor c) → @0 sigCons sig d c ≡ con
  → {@0 pars : TermS α (dataParScope d)}
  → {@0 ixs  : TermS α (dataIxScope d)}
  → {@0 us vs : TermS α (dataFieldScope c)}
  → Γ ⊢ˢ us ⇔ vs ∶ instConIndTel con pars
  → Γ ⊢ TDataCon c us ≅ TDataCon c vs ∶ El k (TData d pars ixs)
cDataCon' c con refl cus = CDataCon c cus
{-# COMPILE AGDA2HS cDataCon' #-}

cRecCon' : {@0 Γ : Context α}
  (rn : NameRec)
  (@0 rt : Record rn) → @0 sigRecs sig rn ≡ rt
  → {@0 pars : TermS α (recParScope rn)}
  → {@0 us vs : TermS α (recFieldScope rn)}
  → Γ ⊢ˢ us ⇔ vs ∶ instRecConArgTel rt pars
  → Γ ⊢ TRecCon rn us ≅ TRecCon rn vs ∶ El k (TRec rn pars)
cRecCon' rn rt refl cus = CRecCon rn cus
{-# COMPILE AGDA2HS cRecCon' #-}

cNDef' : {@0 Γ : Context α}
  {f : NameIn defScope}
  (@0 ty : Type α) → @0 getType sig f ≡ ty
  → @0 getBody sig f ≡ Nothing
  → Γ ⊢ TDef f ~ TDef f ∶ ty
cNDef' ty refl stuck = CNDef stuck
{-# COMPILE AGDA2HS cNDef' #-}

cNProj' : {@0 Γ : Context α}
  {rn : NameRec}
  {f : NameProj rn}
  {@0 pars : TermS α (recParScope rn)}
  (rfields : Singleton (recFieldScope rn))
  (@0 rt : Record rn) → @0 sigRecs sig rn ≡ rt
  → Γ ⊢ u ~ u' ∶ a
  → @0 ReducesTo Γ (unType a) (TRec rn pars)
  → Γ ⊢ TProj u f ~ TProj u' f ∶ projectionType Γ (etaProjTermS rfields (TProj {rn = rn} u)) rt pars f
cNProj' rfields rt refl cu ra = CNProj rfields cu ra
{-# COMPILE AGDA2HS cNProj' #-}

cNCase' : {@0 Γ : Context α} {@0 x y : Name}
  (d : NameData)
  (@0 dt : Datatype d) → @0 sigData sig d ≡ dt
  → (r1 r2 : Singleton (dataIxScope d))
  → {@0 pars : TermS α (dataParScope d)}
  → {@0 ixs  : TermS α (dataIxScope d)}
  → (bs bp : Branches α d (AllNameCon d))
  → (ms : Type (α ◂▸ dataIxScope d ▸ x))
  → (mp : Type (α ◂▸ dataIxScope d ▸ y))
  → Γ ⊢ u ~ u' ∶ a
  → @0 ReducesTo Γ (unType a) (TData d pars ixs)
  → caseMotiveCtx Γ d dt r1 pars x ⊢ ms ≅ᵀ renameTopType (singExtScope (singScope Γ) r2) mp
  → ConvBranches Γ dt pars ms bs bp
  → Γ ⊢ TCase {x = x} d r1 u bs ms ~ TCase {x = y} d r2 u' bp mp ∶ caseReturnType Γ u ixs ms
cNCase' d dt refl r1 r2 bs bp ms mp cu ra cm cbs = CNCase d r1 r2 bs bp ms mp cu ra cm cbs
{-# COMPILE AGDA2HS cNCase' #-}

cBBranch' : {@0 Γ : Context α} {@0 d : NameData} {@0 dt : Datatype d}
  {@0 ps : TermS α (dataParScope d)}
  {@0 rt : Type (α ◂▸ dataIxScope d ▸ x)}
  (c : NameDataCon d)
  (rc2 : Singleton c)
  (@0 con : DataConstructor c) → @0 sigCons sig d c ≡ con
  → (r1 r2 : Singleton (dataFieldScope c))
  → (t1 t2 : Term (α ◂▸ dataFieldScope c))
  → branchCtx Γ con ps ⊢ t1 ≅ t2 ∶ branchReturnType Γ c con r1 ps rt
  → ConvBranch Γ dt ps rt (BBranch (sing c) r1 t1) (BBranch rc2 r2 t2)
cBBranch' c rc2 con refl r1 r2 t1 t2 ct = CBBranch c rc2 r1 r2 t1 t2 ct
{-# COMPILE AGDA2HS cBBranch' #-}
