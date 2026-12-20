open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification

module Agda.Core.Rules.Typing
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x      : Name
  @0 α      : Scope Name
  @0 rβ     : RScope Name
  @0 u v    : Term α
  @0 a b c  : Type α
  @0 k l    : Sort α

-- | Soundness guard for Prop-to-Set large elimination (Gilbert-Cockx-Sozeau-Tabareau, POPL 2019):
--   A Prop datatype can eliminate into Set ONLY if all branches are absurd (e.g. `⊥ : Prop`,
--   or an indexed Prop equality with impossible indices)!
allBranchesAbsurd : {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Bool
allBranchesAbsurd BsNil                    = True
allBranchesAbsurd (BsCons (BAbsurd _ _) bs) = allBranchesAbsurd bs
allBranchesAbsurd (BsCons (BBranch _ _ _) _) = False
{-# COMPILE AGDA2HS allBranchesAbsurd #-}

propElimOk : {@0 β : Scope Name} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)}
           → Sort α → Sort β → Branches α d cs → Bool
propElimOk ds ms bs = not (isPropSort ds) || isPropSort ms || allBranchesAbsurd bs
{-# COMPILE AGDA2HS propElimOk #-}

propProjOk : Sort α → Sort α → Bool
propProjOk rs fs = not (isPropSort rs) || isPropSort fs
{-# COMPILE AGDA2HS propProjOk #-}

-- A finite universe carries a level to check. Infinite universes have
-- only a natural number tag and use the canonical trivial witness.
annotationLevel : Sort α → Term α
annotationLevel (STyp l) = l
annotationLevel (SProp l) = l
annotationLevel (SSSet l) = l
annotationLevel (SInf _) = TLZero
annotationLevel (SPropInf _) = TLZero
annotationLevel (SSSetInf _) = TLZero
{-# COMPILE AGDA2HS annotationLevel #-}

data TyTerm  (@0 Γ : Context α) : @0 Term α     → @0 Type α         → Set

data TyTermS (@0 Γ : Context α) : @0 TermS α rβ → @0 Telescope α rβ → Set

data TyBranches (@0 Γ : Context α) {@0 d : NameData} (@0 dt : Datatype d)
                (@0 ps : TermS α (dataParScope d))
                (@0 ixs : TermS α (dataIxScope d))
                (@0 u : Term α)
                (@0 rt : Type (α ◂▸ dataIxScope d ▸ x)) : {@0 cs : RScope (NameDataCon d)} → @0 Branches α d cs → Set

data TyBranch   (@0 Γ : Context α) {@0 d : NameData} (@0 dt : Datatype d)
                (@0 ps : TermS α (dataParScope d))
                (@0 ixs : TermS α (dataIxScope d))
                (@0 u : Term α)
                (@0 rt : Type (α ◂▸ dataIxScope d ▸ x)) : {@0 c : NameDataCon d} → @0 Branch α c → Set

infix 3 TyTerm
syntax TyTerm Γ u t = Γ ⊢ u ∶ t
infix 3 TyTermS
syntax TyTermS Γ δ Δ = Γ ⊢ˢ δ ∶ Δ

data TyTerm {α} Γ where

  TyTVar : {x : NameIn α}

    ----------------------------------
    → Γ ⊢ TVar x ∶ lookupVar Γ x

  TyDef : {f : NameIn defScope}

    ----------------------------------------------
    → Γ ⊢ TDef f ∶ getType sig f

  TyData :
      {d : NameData}
      {@0 pars : TermS α (dataParScope d)}
      {@0 ixs  : TermS α (dataIxScope  d)}
      (let dt  : Datatype d
           dt  = sigData sig d)

    → Γ ⊢ˢ pars ∶ instDataParTel dt
    → Γ ⊢ˢ ixs  ∶ instDataIxTel dt pars
    ----------------------------------------------
    → Γ ⊢ TData d pars ixs ∶ sortType (instDataSort dt pars)

  TyRec :
    {rn : NameRec}
    {@0 pars : TermS α (recParScope rn)}
    (let rt : Record rn
         rt = sigRecs sig rn)
    → Γ ⊢ˢ pars ∶ instRecParTel rt
    ----------------------------------------------
    → Γ ⊢ TRec rn pars ∶ sortType (instRecSort rt pars)

  TyDataCon :
      {d : NameData}
      {c : NameDataCon d}
      {@0 pars : TermS α (dataParScope d)}
      {@0 us  : TermS α (dataFieldScope c)}
      (let dt  : Datatype d
           dt  = sigData sig d
           con : DataConstructor c
           con = sigCons sig d c)

    → Γ ⊢ˢ us ∶ instConIndTel con pars
    -----------------------------------------------------------
    → Γ ⊢ TDataCon c us ∶ dataConstructorType dt con pars us

  TyRecCon :
    {rn : NameRec}
    {@0 pars : TermS α (recParScope rn)}
    {@0 args : TermS α (recFieldScope rn)}
    (let sigRecord : Record rn
         sigRecord = sigRecs sig rn)
    → Γ ⊢ˢ args ∶ instRecConArgTel sigRecord pars
    -----------------------------------------------------------
    → Γ ⊢ TRecCon rn args ∶ recordConstructorType sigRecord pars

  TyLam :
      {@0 q : Qty}
    → Γ , x ∶ a ⊢ u ∶ b
    ---------------------------------------------------------------
    → Γ ⊢ TLam x u ∶ El (piSort (typeSort a) (typeSort b)) (TPi q x a b)

  TyApp : {@0 q : Qty} {b : Type α}

    → Γ ⊢ u ∶ El k (TPi q x b c)
    → Γ ⊢ v ∶ b
    ------------------------------------
    → Γ ⊢ TApp u v ∶ substTop (singScope Γ) v c

  TyCase :
    {d : NameData}
    (let dt   = sigData sig d
         iRun = sing (dataIxScope d))
    {@0 pars : TermS α (dataParScope d)}
    {@0 ixs  : TermS α (dataIxScope d)}
    {cases : Branches α d (AllNameCon d)}
    {return : Type (α ◂▸ dataIxScope d ▸ x)}

    → @0 propElimOk (instDataSort dt pars) (typeSort return) cases ≡ True
    → caseMotiveCtx Γ d dt iRun pars x ⊢ unType return ∶ sortType (typeSort return)
    → TyBranches Γ dt pars ixs u return cases
    → Γ ⊢ u ∶ dataType d (instDataSort dt pars) pars ixs
    --------------------------------------------------------------------------------
    → Γ ⊢ TCase d iRun u cases return ∶ caseReturnType Γ u ixs return

  TyProj : {rn : NameRec}
    {recordTerm : Term α}
    {rsort : Sort α}
    {projFunc : NameProj rn}
    {instPars : TermS α (recParScope rn)}
    (rfields : Singleton (recFieldScope rn))
    (let sigRecord : Record rn
         sigRecord = sigRecs sig rn
         cargs : TermS α (recFieldScope rn)
         cargs = etaProjTermS rfields (TProj {rn = rn} recordTerm)
         pty : Type α
         pty = projectionType Γ cargs sigRecord instPars projFunc)
    → @0 propProjOk rsort (typeSort pty) ≡ True
    → Γ ⊢ recordTerm ∶ El rsort (TRec rn instPars)
    --------------------------------------------------------------------------
    → Γ ⊢ TProj recordTerm projFunc ∶ pty

  TyPi :
      {@0 q : Qty}
    → Γ ⊢ annotationLevel k ∶ levelType
    → Γ , x ∶ (El k u) ⊢ annotationLevel l ∶ levelType
    → Γ ⊢ u ∶ sortType k
    → Γ , x ∶ (El k u) ⊢ v ∶ sortType l
    ------------------------------------------------------------
    → Γ ⊢ TPi q x (El k u) (El l v) ∶ sortType (piSort k l)

  TyType :
      {@0 l : Term α}
    → Γ ⊢ l ∶ levelType
    --------------------------------------------------
    → Γ ⊢ TSort (STyp l) ∶ sortType (STyp (TLSuc l))

  TyProp :
      {@0 l : Term α}
    → Γ ⊢ l ∶ levelType
    --------------------------------------------------
    → Γ ⊢ TSort (SProp l) ∶ sortType (STyp (TLSuc l))

  TySSet :
      {@0 l : Term α}
    → Γ ⊢ l ∶ levelType
    ----------------------------------------------------
    → Γ ⊢ TSort (SSSet l) ∶ sortType (SSSet (TLSuc l))

  TyInf :
      {n : Nat}
    --------------------------------------------
    → Γ ⊢ TSort (SInf n) ∶ sortType (SInf (1 + n))

  TyPropInf :
      {n : Nat}
    --------------------------------------------
    → Γ ⊢ TSort (SPropInf n) ∶ sortType (SInf (1 + n))

  TySSetInf :
      {n : Nat}
    ---------------------------------------------------
    → Γ ⊢ TSort (SSSetInf n) ∶ sortType (SSSetInf (1 + n))

  TyLevel :
    -------------------------------------------
    Γ ⊢ TLevel ∶ sortType levelSort

  TyLZero :
    -------------------------------------------
    Γ ⊢ TLZero ∶ levelType

  TyLSuc :
      Γ ⊢ u ∶ levelType
    -------------------------------------------
    → Γ ⊢ TLSuc u ∶ levelType

  TyLMax :
      Γ ⊢ u ∶ levelType
    → Γ ⊢ v ∶ levelType
    -------------------------------------------
    → Γ ⊢ TLMax u v ∶ levelType

  TyPrimTy :
      (pt : PrimType)
    -------------------------------------------
    → Γ ⊢ TPrimTy pt ∶ sortType levelSort

  TyLit :
      (lit : Literal)
    -------------------------------------------------------
    → Γ ⊢ TLit lit ∶ El levelSort (TPrimTy (litType lit))

  TyLet :
      Γ ⊢ u ∶ a
    → CtxLet Γ x u a ⊢ v ∶ b
    ----------------------------------------------
    → Γ ⊢ TLet x u v ∶ substTop (singScope Γ) u b

  -- An annotation introduces a type from syntax. Validate it independently.
  TyAnn :
      Γ ⊢ annotationLevel (typeSort a) ∶ levelType
    → Γ ⊢ unType a ∶ sortType (typeSort a)
    → Γ ⊢ u ∶ a
    ------------------
    → Γ ⊢ TAnn u a ∶ a

  TyConv :
      Γ ⊢ u ∶ a
    → Γ ⊢ a ≅ᵀ b
    ----------------
    → Γ ⊢ u ∶ b

{-# COMPILE AGDA2HS TyTerm #-}

data TyBranches {α} Γ {d} dt ps ixs u rt where
  TyBsNil : TyBranches Γ dt ps ixs u rt BsNil
  TyBsCons : ∀ {@0 c : NameDataCon d} {@0 cs : RScope (NameDataCon d)} {@0 b : Branch α c} {@0 bs : Branches α d cs}
           → TyBranch Γ dt ps ixs u rt b
           → TyBranches Γ dt ps ixs u rt bs
           → TyBranches Γ dt ps ixs u rt (BsCons b bs)

{-# COMPILE AGDA2HS TyBranches #-}

data TyBranch {α = α} {x} Γ {d = d} dt pars ixs u return where
  -- | Standard branch (no unification needed: non-indexed datatypes or dependent motives).
  TyBBranch : (c : NameDataCon d)
              (let con = sigCons sig d c
                   r   = sing (dataFieldScope c))
              (rhs : Term (α ◂▸ dataFieldScope c))
            → branchCtx Γ con pars ⊢ rhs ∶ branchReturnType Γ c con r pars return
            → TyBranch Γ dt pars ixs u return (BBranch (sing c) r rhs)

  -- | Unified branch: proof-relevant unification of `conIx ≟ weaken ixs` refines `Γ₀` to `Γ'`
  --   and substitutes `τ = unifStepsSubst (singScope Γ₀) steps` into `rhs` and the expected type.
  TyBBranchUnify :
      (c : NameDataCon d)
      (let con = sigCons sig d c
           r   = sing (dataFieldScope c)
           Γ₀  = branchCtx Γ con pars
           eqs = branchIndexEq Γ dt con r pars ixs)
      (rhs : Term (α ◂▸ dataFieldScope c))
      {@0 α' : Scope Name}
      {@0 Γ' : Context α'}
      (steps : UnificationSteps Γ₀ eqs Γ' (TelEq ⌈⌉ ⌈⌉ EmptyTel))
      (let τ = unifStepsSubst (singScope Γ₀) steps)
    → Γ' ⊢ subst τ rhs ∶ subst τ (branchReturnType Γ c con r pars return)
    → TyBranch Γ dt pars ixs u return (BBranch (sing c) r rhs)

  -- | Scrutinee-reduced branch (ι-subject reduction): when `u ⟶* TDataCon c args₀`,
  --   handles forced/lazy constructor splits (`~ Nat.suc`, `~ List._∷_`) on arbitrary
  --   (including 0-index) datatypes directly by substituting `args₀` into `rhs`!
  TyBBranchRed :
      (c : NameDataCon d)
      (let r = sing (dataFieldScope c))
      (rhs : Term (α ◂▸ dataFieldScope c))
      {@0 args₀ : TermS α (dataFieldScope c)}
    → @0 ReducesTo Γ u (TDataCon {d = d} c args₀)
    → Γ ⊢ subst (extSubst (idSubst (singScope Γ)) args₀) rhs ∶ caseReturnType Γ u ixs return
    → TyBranch Γ dt pars ixs u return (BBranch (sing c) r rhs)

  -- | Absurd branch: constructor `c` is impossible because `conIx ≟ weaken ixs` stops (`Conflict` / `Cycle`).
  TyBAbsurd :
      (c : NameDataCon d)
      (let con = sigCons sig d c
           r   = sing (dataFieldScope c)
           Γ₀  = branchCtx Γ con pars
           eqs = branchIndexEq Γ dt con r pars ixs)
    → UnificationStops Γ₀ eqs
    → TyBranch Γ dt pars ixs u return (BAbsurd (sing c) r)

  -- | Scrutinee-reduced absurd branch: when `u ⟶* TDataCon c₀ args₀` with `c₀ ≠ c`,
  --   branch `c` is unconditionally unreachable (handles 0-index forced/lazy splits!).
  TyBAbsurdRed :
      (c : NameDataCon d)
      (let r = sing (dataFieldScope c))
      (c₀ : NameDataCon d)
      {@0 args₀ : TermS α (dataFieldScope c₀)}
    → @0 ReducesTo Γ u (TDataCon {d = d} c₀ args₀)
    → @0 (c₀ ≡ c → ⊥)
    → TyBranch Γ dt pars ixs u return (BAbsurd (sing c) r)

{-# COMPILE AGDA2HS TyBranch #-}

data TyTermS {α} Γ where
  TyNil  :
    -----------------------------------------------------------
    Γ ⊢ˢ ⌈⌉ ∶ ⌈⌉
  TyCons : {@0 q : Qty} {@0 us : TermS α rβ} {@0 Δ : Telescope (α ▸ x) rβ}
    → Γ ⊢ u ∶ a
    → Γ ⊢ˢ us ∶ substTelescope (idSubst (singScope Γ) ▹ x ↦ u) Δ
    -----------------------------------------------------------
    → Γ ⊢ˢ (x ↦ u ◂ us) ∶ ExtendTel q x a Δ

{-# COMPILE AGDA2HS TyTermS #-}

{- Helper functions to deal with erased signature in TypeChecker -}

tyDef' : {@0 Γ : Context α}
  {f : NameIn defScope}
  (@0 ty : Type α) → @0 getType sig f ≡ ty
  → Γ ⊢ TDef f ∶ ty
tyDef' ty refl = TyDef
{-# COMPILE AGDA2HS tyDef' #-}

tyData' : {@0 Γ : Context α}
  {d : NameData}
  (@0 dt : Datatype d) → @0 sigData sig d ≡ dt
  → {@0 pars : TermS α (dataParScope d)}
  → {@0 ixs  : TermS α (dataIxScope d)}
  → Γ ⊢ˢ pars ∶ instDataParTel dt
  → Γ ⊢ˢ ixs ∶ instDataIxTel dt pars
  → Γ ⊢ TData d pars ixs ∶ sortType (instDataSort dt pars)
tyData' dt refl typars tyixs = TyData typars tyixs
{-# COMPILE AGDA2HS tyData' #-}

tyRec' : {@0 Γ : Context α}
  {rn : NameRec}
  (@0 rt : Record rn) → @0 sigRecs sig rn ≡ rt
  → {@0 pars : TermS α (recParScope rn)}
  → Γ ⊢ˢ pars ∶ instRecParTel rt
  → Γ ⊢ TRec rn pars ∶ sortType (instRecSort rt pars)
tyRec' rt refl typars = TyRec typars
{-# COMPILE AGDA2HS tyRec' #-}

tyDataCon' : {@0 Γ : Context α}
  {d : NameData} → (@0 dt : Datatype d) → @0 sigData sig d ≡ dt
  → {c : NameDataCon d} (@0 con : DataConstructor c) → @0 sigCons sig d c ≡ con
  → {@0 pars : TermS α (dataParScope d)}
  → {@0 us : TermS α (dataFieldScope c)}
  → Γ ⊢ˢ us ∶ instConIndTel con pars
  → Γ ⊢ TDataCon c us ∶ dataConstructorType dt con pars us
tyDataCon' dt refl con refl tySubst = TyDataCon tySubst
{-# COMPILE AGDA2HS tyDataCon' #-}

tyRecCon' : {@0 Γ : Context α}
  {rn : NameRec} → (@0 sigRecord : Record rn) → @0 sigRecs sig rn ≡ sigRecord
  → {@0 pars : TermS α (recParScope rn)}
  → {@0 args : TermS α (recFieldScope rn)}
  → Γ ⊢ˢ args ∶ instRecConArgTel sigRecord pars
  → Γ ⊢ TRecCon rn args ∶ recordConstructorType sigRecord pars
tyRecCon' sigRecord refl tysubst = TyRecCon tysubst
{-# COMPILE AGDA2HS tyRecCon' #-}

tyCase' : {@0 Γ : Context α}
  {d : NameData}
  (@0 dt : Datatype d) → @0 sigData sig d ≡ dt
  → {@0 iRun : Singleton (dataIxScope d)}
  → {@0 pSubst : TermS α (dataParScope d)}
  → {@0 iSubst : TermS α (dataIxScope d)}
  → {cases : Branches α d (AllNameCon d)}
  → {return : Type (α ◂▸ dataIxScope d ▸ x)}
  → @0 propElimOk (instDataSort dt pSubst) (typeSort return) cases ≡ True
  → caseMotiveCtx Γ d dt iRun pSubst x ⊢ unType return ∶ sortType (typeSort return)
  → TyBranches Γ dt pSubst iSubst u return cases
  → Γ ⊢ u ∶ dataType d (instDataSort dt pSubst) pSubst iSubst
  → Γ ⊢ TCase d iRun u cases return ∶ caseReturnType Γ u iSubst return
tyCase' dt refl {iRun = iScope ⟨ refl ⟩} pok wfReturn tyCases tyu =
  TyCase pok wfReturn tyCases tyu
{-# COMPILE AGDA2HS tyCase' #-}

tyProj' : {@0 Γ : Context α}
  {rn : NameRec}
  {recordTerm : Term α}
  {rsort : Sort α}
  {projFunc : NameProj rn}
  (instPars : TermS α (recParScope rn))
  (rfields : Singleton (recFieldScope rn))
  (@0 sigRecord : Record rn) → @0 sigRecs sig rn ≡ sigRecord
  → @0 propProjOk rsort (typeSort (projectionType Γ (etaProjTermS rfields (TProj {rn = rn} recordTerm)) sigRecord instPars projFunc)) ≡ True
  → Γ ⊢ recordTerm ∶ El rsort (TRec rn instPars)
  → Γ ⊢ TProj recordTerm projFunc ∶
      projectionType Γ (etaProjTermS rfields (TProj {rn = rn} recordTerm)) sigRecord instPars projFunc
tyProj' instPars rfields sigRecord refl pok proof1 = TyProj rfields pok proof1
{-# COMPILE AGDA2HS tyProj' #-}

tyBBranch' : {@0 Γ : Context α} {@0 d : NameData} {@0 dt : Datatype d}
  {@0 ps : TermS α (dataParScope d)}
  {@0 ixs : TermS α (dataIxScope d)}
  {@0 u : Term α}
  {@0 return : Type (α ◂▸ dataIxScope d ▸ x)}
  (c : NameDataCon d)
  (@0 con : DataConstructor c)
  → @0 sigCons sig d c ≡ con
  → {@0 r : Singleton (dataFieldScope c)}
  (rhs : Term (α ◂▸ dataFieldScope c))
  → branchCtx Γ con ps ⊢ rhs ∶ branchReturnType Γ c con r ps return
  → TyBranch Γ dt ps ixs u return (BBranch (sing c) r rhs)
tyBBranch' c0 con refl {r = sing fields} rhs crhs = TyBBranch c0 rhs crhs
{-# COMPILE AGDA2HS tyBBranch' #-}

tyBBranchUnify' : {@0 Γ : Context α} {@0 d : NameData} {@0 dt : Datatype d}
  {@0 ps : TermS α (dataParScope d)}
  {@0 ixs : TermS α (dataIxScope d)}
  {@0 u : Term α}
  {@0 return : Type (α ◂▸ dataIxScope d ▸ x)}
  (c : NameDataCon d)
  (@0 con : DataConstructor c)
  → @0 sigCons sig d c ≡ con
  → {@0 r : Singleton (dataFieldScope c)}
  (rhs : Term (α ◂▸ dataFieldScope c))
  {@0 α' : Scope Name}
  {@0 Γ' : Context α'}
  (steps : UnificationSteps (branchCtx Γ con ps) (branchIndexEq Γ dt con r ps ixs) Γ' (TelEq ⌈⌉ ⌈⌉ EmptyTel))
  → Γ' ⊢ subst (unifStepsSubst (singScope (branchCtx Γ con ps)) steps) rhs
       ∶ subst (unifStepsSubst (singScope (branchCtx Γ con ps)) steps) (branchReturnType Γ c con r ps return)
  → TyBranch Γ dt ps ixs u return (BBranch (sing c) r rhs)
tyBBranchUnify' c0 con refl {r = sing fields} rhs steps crhs = TyBBranchUnify c0 rhs steps crhs
{-# COMPILE AGDA2HS tyBBranchUnify' #-}

tyBBranchRed' : {@0 Γ : Context α} {@0 d : NameData} {@0 dt : Datatype d}
  {@0 ps : TermS α (dataParScope d)}
  {@0 ixs : TermS α (dataIxScope d)}
  {@0 u : Term α}
  {@0 return : Type (α ◂▸ dataIxScope d ▸ x)}
  (c : NameDataCon d)
  → {@0 r : Singleton (dataFieldScope c)}
  (rhs : Term (α ◂▸ dataFieldScope c))
  {@0 args₀ : TermS α (dataFieldScope c)}
  → @0 ReducesTo Γ u (TDataCon {d = d} c args₀)
  → Γ ⊢ subst (extSubst (idSubst (singScope Γ)) args₀) rhs ∶ caseReturnType Γ u ixs return
  → TyBranch Γ dt ps ixs u return (BBranch (sing c) r rhs)
tyBBranchRed' c0 {r = sing fields} rhs ru crhs = TyBBranchRed c0 rhs ru crhs
{-# COMPILE AGDA2HS tyBBranchRed' #-}

tyBAbsurd' : {@0 Γ : Context α} {@0 d : NameData} {@0 dt : Datatype d}
  {@0 ps : TermS α (dataParScope d)}
  {@0 ixs : TermS α (dataIxScope d)}
  {@0 u : Term α}
  {@0 return : Type (α ◂▸ dataIxScope d ▸ x)}
  (c : NameDataCon d)
  (@0 con : DataConstructor c)
  → @0 sigCons sig d c ≡ con
  → {@0 r : Singleton (dataFieldScope c)}
  → UnificationStops (branchCtx Γ con ps) (branchIndexEq Γ dt con r ps ixs)
  → TyBranch Γ dt ps ixs u return (BAbsurd (sing c) r)
tyBAbsurd' c0 con refl {r = sing fields} stops = TyBAbsurd c0 stops
{-# COMPILE AGDA2HS tyBAbsurd' #-}

tyBAbsurdRed' : {@0 Γ : Context α} {@0 d : NameData} {@0 dt : Datatype d}
  {@0 ps : TermS α (dataParScope d)}
  {@0 ixs : TermS α (dataIxScope d)}
  {@0 u : Term α}
  {@0 return : Type (α ◂▸ dataIxScope d ▸ x)}
  (c : NameDataCon d)
  → {@0 r : Singleton (dataFieldScope c)}
  (c₀ : NameDataCon d)
  {@0 args₀ : TermS α (dataFieldScope c₀)}
  → @0 ReducesTo Γ u (TDataCon {d = d} c₀ args₀)
  → @0 (c₀ ≡ c → ⊥)
  → TyBranch Γ dt ps ixs u return (BAbsurd (sing c) r)
tyBAbsurdRed' c0 {r = sing fields} c1 ru neq = TyBAbsurdRed c0 c1 ru neq
{-# COMPILE AGDA2HS tyBAbsurdRed' #-}
