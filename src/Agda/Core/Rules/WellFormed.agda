open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Positivity

module Agda.Core.Rules.WellFormed
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x      : Name
  @0 α      : Scope Name
  @0 rβ     : RScope Name
  @0 u      : Term α
  @0 a      : Type α
  @0 k l    : Sort α

-- Well-formedness of a Sort (`STyp`/`SProp`/`SSSet l` require `l : Level`; omega sorts always wf)
data WfSort {@0 α} (@0 Γ : Context α) : @0 Sort α → Set where
  WfSortTyp     : {@0 l : Term α} → Γ ⊢ l ∶ levelType → WfSort Γ (STyp l)
  WfSortProp    : {@0 l : Term α} → Γ ⊢ l ∶ levelType → WfSort Γ (SProp l)
  WfSortSSet    : {@0 l : Term α} → Γ ⊢ l ∶ levelType → WfSort Γ (SSSet l)
  WfSortInf     : {@0 n : Nat} → WfSort Γ (SInf n)
  WfSortPropInf : {@0 n : Nat} → WfSort Γ (SPropInf n)
  WfSortSSetInf : {@0 n : Nat} → WfSort Γ (SSSetInf n)

-- Sort ordering for universe soundness of datatype constructors and record fields:
-- Fibrant (`Set`, `Prop`) may embed into strict (`SSet`), NEVER vice versa!
data SortLeq {@0 α} (@0 Γ : Context α) : @0 Sort α → @0 Sort α → Set where
  SLeqTyp        : {@0 u v : Term α} → Γ ⊢ u +[ Zero ]≤ˡ v → SortLeq Γ (STyp u)     (STyp v)
  SLeqPropTyp    : {@0 u v : Term α} → Γ ⊢ u +[ Zero ]≤ˡ v → SortLeq Γ (SProp u)    (STyp v)
  SLeqTypProp    : {@0 u v : Term α} → Γ ⊢ u +[ Zero ]≤ˡ v → SortLeq Γ (STyp u)     (SProp v)
  SLeqProp       : {@0 u v : Term α} → Γ ⊢ u +[ Zero ]≤ˡ v → SortLeq Γ (SProp u)    (SProp v)
  SLeqTypSSet    : {@0 u v : Term α} → Γ ⊢ u +[ Zero ]≤ˡ v → SortLeq Γ (STyp u)     (SSSet v)
  SLeqPropSSet   : {@0 u v : Term α} → Γ ⊢ u +[ Zero ]≤ˡ v → SortLeq Γ (SProp u)    (SSSet v)
  SLeqSSet       : {@0 u v : Term α} → Γ ⊢ u +[ Zero ]≤ˡ v → SortLeq Γ (SSSet u)    (SSSet v)
  SLeqTypInf     : {@0 u : Term α} {@0 n : Nat}            → SortLeq Γ (STyp u)     (SInf n)
  SLeqPropInf1   : {@0 u : Term α} {@0 n : Nat}            → SortLeq Γ (SProp u)    (SInf n)
  SLeqTypPInf    : {@0 u : Term α} {@0 n : Nat}            → SortLeq Γ (STyp u)     (SPropInf n)
  SLeqPropPInf   : {@0 u : Term α} {@0 n : Nat}            → SortLeq Γ (SProp u)    (SPropInf n)
  SLeqTypSInf    : {@0 u : Term α} {@0 n : Nat}            → SortLeq Γ (STyp u)     (SSSetInf n)
  SLeqPropSInf   : {@0 u : Term α} {@0 n : Nat}            → SortLeq Γ (SProp u)    (SSSetInf n)
  SLeqSSetSInf   : {@0 u : Term α} {@0 n : Nat}            → SortLeq Γ (SSSet u)    (SSSetInf n)
  SLeqInf        : (m n : Nat) → @0 (m <= n) ≡ True        → SortLeq Γ (SInf m)     (SInf n)
  SLeqPInfInf    : (m n : Nat) → @0 (m <= n) ≡ True        → SortLeq Γ (SPropInf m) (SInf n)
  SLeqInfPInf    : (m n : Nat) → @0 (m <= n) ≡ True        → SortLeq Γ (SInf m)     (SPropInf n)
  SLeqPInf       : (m n : Nat) → @0 (m <= n) ≡ True        → SortLeq Γ (SPropInf m) (SPropInf n)
  SLeqInfSInf    : (m n : Nat) → @0 (m <= n) ≡ True        → SortLeq Γ (SInf m)     (SSSetInf n)
  SLeqPInfSInf   : (m n : Nat) → @0 (m <= n) ≡ True        → SortLeq Γ (SPropInf m) (SSSetInf n)
  SLeqSSetInf    : (m n : Nat) → @0 (m <= n) ≡ True        → SortLeq Γ (SSSetInf m) (SSSetInf n)

infix 3 SortLeq
syntax SortLeq Γ k l = Γ ⊢ k ≤ˢ l

-- Well-formedness of a Type: `El s A` is well-formed in Γ iff `Γ ⊢ A : Set_s`
WfType : (@0 Γ : Context α) → @0 Type α → Set
WfType Γ a = Γ ⊢ unType a ∶ sortType (typeSort a)
{-# COMPILE AGDA2HS WfType inline #-}

-- Well-formedness of a Context
data WfContext : {@0 α : Scope Name} → @0 Context α → Set where
  WfCtxEmpty :
      WfContext CtxEmpty

  WfCtxExtend :
      {@0 Γ : Context α}
    → WfContext Γ
    → WfType Γ a
    --------------------------
    → WfContext (Γ , x ∶ a)

  WfCtxLet :
      {@0 Γ : Context α}
    → WfContext Γ
    → WfType Γ a
    → Γ ⊢ u ∶ a
    -------------------------------
    → WfContext (CtxLet Γ x u a)

-- Well-formedness of a Telescope
data WfTelescope : {@0 α : Scope Name} {@0 rβ : RScope Name} → (@0 Γ : Context α) → @0 Telescope α rβ → Set where
  WfTelEmpty :
      {@0 Γ : Context α}
    -----------------------------
    → WfTelescope Γ EmptyTel

  WfTelExtend :
      {@0 Γ : Context α}
      {@0 q : Qty}
      {@0 Δ : Telescope (α ▸ x) rβ}
    → WfType Γ a
    → WfTelescope (Γ , x ∶ a) Δ
    --------------------------------------
    → WfTelescope Γ (ExtendTel q x a Δ)

-- Well-formedness of a Telescope with all field sorts bounded by `k`
-- (enforces predicative universe soundness for datatype constructors and record fields;
--  when `isRec ≡ True`, additionally enforces that Prop records only hold Prop fields!)
data WfTelescopeBounded : {@0 α : Scope Name} {@0 rβ : RScope Name}
                        → (@0 Γ : Context α) → @0 Sort α → @0 Bool → @0 Telescope α rβ → Set where
  WfTelBEmpty :
      {@0 Γ : Context α} {@0 isRec : Bool}
    ------------------------------------
    → WfTelescopeBounded Γ k isRec EmptyTel

  WfTelBExtend :
      {@0 Γ : Context α} {@0 isRec : Bool}
      {@0 q : Qty}
      {@0 Δ : Telescope (α ▸ x) rβ}
    → WfType Γ a
    → Γ ⊢ typeSort a ≤ˢ k
    → @0 (not isRec || propProjOk k (typeSort a)) ≡ True
    → WfTelescopeBounded (Γ , x ∶ a) (weakenSort (subBindDrop subRefl) k) isRec Δ
    -----------------------------------------------------------------------
    → WfTelescopeBounded Γ k isRec (ExtendTel q x a Δ)

-- Well-formedness of a Datatype header (parameters, sort, & indices)
data WfDatatype : @0 NameData → Set where
  MkWfDatatype :
      (d : NameData)
      (let dt    = sigData sig d
           Γpars = addContextTel CtxEmpty (dataParTel dt))
    → WfTelescope CtxEmpty (dataParTel dt)
    → WfSort Γpars (dataSort dt)
    → WfTelescope Γpars (dataIxTel dt)
    --------------------------------------------------
    → WfDatatype d

-- Well-formedness of a DataConstructor (field telescope, universe bound,
-- rank-indexed mutual strict positivity, return indices)
data WfDataConstructor (@0 pr : PosRanks) : {@0 d : NameData} → @0 NameDataCon d → Set where
  MkWfDataConstructor :
      (d : NameData)
      (c : NameDataCon d)
      (let dt      = sigData sig d
           con     = sigCons sig d c
           Γpars   = addContextTel CtxEmpty (dataParTel dt)
           Γcon    = addContextTel Γpars (conIndTel con)
           rFields = singTel (conIndTel con)
           ixTel'  = weakenTel (subExtScope rFields subRefl) (dataIxTel dt))
    → WfTelescopeBounded Γpars (dataSort dt) False (conIndTel con)
    → SPTelescope pr (dataRank pr d) Γpars (conIndTel con)
    → Γcon ⊢ˢ conIx con ∶ ixTel'
    -------------------------------------------------------------------
    → WfDataConstructor pr {d = d} c

-- Well-formedness of a Record declaration (parameters, sort, fields, universe/Prop bound,
-- no-eta on coinductive records, and rank-indexed mutual strict positivity!)
data WfRecord (@0 pr : PosRanks) : @0 NameRec → Set where
  MkWfRecord :
      (rn : NameRec)
      (let rt    = sigRecs sig rn
           Γpars = addContextTel CtxEmpty (recParTel rt))
    → @0 (not (recCoinductive rt && recEta rt)) ≡ True
    → WfTelescope CtxEmpty (recParTel rt)
    → WfSort Γpars (recSort rt)
    → WfTelescopeBounded Γpars (recSort rt) True (recConArgTel rt)
    → SPTelescope pr (recRank pr rn) Γpars (recConArgTel rt)
    --------------------------------------------------------
    → WfRecord pr rn

-- Well-formedness of a Top-Level Definition (Function or Axiom)
data WfDef : @0 NameIn defScope → Set where
  MkWfFunDef :
      (f : NameIn defScope)
      (let ty = getType {α = mempty} sig f)
      (@0 body : Term mempty)
    → @0 getDefinition sig f ≡ FunctionDef body
    → WfType CtxEmpty ty
    → CtxEmpty ⊢ body ∶ ty
    -------------------------------------------
    → WfDef f

  MkWfAxiomDef :
      (f : NameIn defScope)
      (let ty = getType {α = mempty} sig f)
    → @0 getDefinition sig f ≡ AxiomDef
    → WfType CtxEmpty ty
    ---------------------------------------
    → WfDef f

{-# COMPILE AGDA2HS WfSort             #-}
{-# COMPILE AGDA2HS SortLeq            #-}
{-# COMPILE AGDA2HS WfContext          #-}
{-# COMPILE AGDA2HS WfTelescope        #-}
{-# COMPILE AGDA2HS WfTelescopeBounded #-}
{-# COMPILE AGDA2HS WfDatatype         #-}
{-# COMPILE AGDA2HS WfDataConstructor  #-}
{-# COMPILE AGDA2HS WfRecord           #-}
{-# COMPILE AGDA2HS WfDef              #-}

---------------------------------------------------------------------------------------------------
                      {- Erased-signature helper constructors -}
---------------------------------------------------------------------------------------------------

wfDatatype' :
    (d : NameData)
    (@0 dt : Datatype d) → @0 sigData sig d ≡ dt
  → WfTelescope CtxEmpty (dataParTel dt)
  → WfSort (addContextTel CtxEmpty (dataParTel dt)) (dataSort dt)
  → WfTelescope (addContextTel CtxEmpty (dataParTel dt)) (dataIxTel dt)
  → WfDatatype d
wfDatatype' d dt refl wfPars wfSort wfIxs = MkWfDatatype d wfPars wfSort wfIxs
{-# COMPILE AGDA2HS wfDatatype' #-}

wfDataConstructor' :
    {@0 pr : PosRanks}
    (d : NameData)
    (@0 dt : Datatype d) → @0 sigData sig d ≡ dt
  → (c : NameDataCon d)
    (@0 con : DataConstructor c) → @0 sigCons sig d c ≡ con
  → (let Γpars   = addContextTel CtxEmpty (dataParTel dt)
         Γcon    = addContextTel Γpars (conIndTel con)
         rFields = singTel (conIndTel con)
         ixTel'  = weakenTel (subExtScope rFields subRefl) (dataIxTel dt))
  → WfTelescopeBounded Γpars (dataSort dt) False (conIndTel con)
  → SPTelescope pr (dataRank pr d) Γpars (conIndTel con)
  → Γcon ⊢ˢ conIx con ∶ ixTel'
  → WfDataConstructor pr {d = d} c
wfDataConstructor' d dt refl c con refl wfFields spFields tyIx =
  MkWfDataConstructor d c wfFields spFields tyIx
{-# COMPILE AGDA2HS wfDataConstructor' #-}

wfRecord' :
    {@0 pr : PosRanks}
    (rn : NameRec)
    (@0 rt : Record rn) → @0 sigRecs sig rn ≡ rt
  → @0 (not (recCoinductive rt && recEta rt)) ≡ True
  → WfTelescope CtxEmpty (recParTel rt)
  → WfSort (addContextTel CtxEmpty (recParTel rt)) (recSort rt)
  → WfTelescopeBounded (addContextTel CtxEmpty (recParTel rt)) (recSort rt) True (recConArgTel rt)
  → SPTelescope pr (recRank pr rn) (addContextTel CtxEmpty (recParTel rt)) (recConArgTel rt)
  → WfRecord pr rn
wfRecord' rn rt refl coOk wfPars wfSort wfFields spFields = MkWfRecord rn coOk wfPars wfSort wfFields spFields
{-# COMPILE AGDA2HS wfRecord' #-}

wfFunDef' :
    (f : NameIn defScope)
    (@0 ty : Type mempty) → @0 getType {α = mempty} sig f ≡ ty
  → (@0 body : Term mempty) → @0 getDefinition sig f ≡ FunctionDef body
  → WfType CtxEmpty ty
  → CtxEmpty ⊢ body ∶ ty
  → WfDef f
wfFunDef' f ty refl body eq wfTy tyBody = MkWfFunDef f body eq wfTy tyBody
{-# COMPILE AGDA2HS wfFunDef' #-}

wfAxiomDef' :
    (f : NameIn defScope)
    (@0 ty : Type mempty) → @0 getType {α = mempty} sig f ≡ ty
  → @0 getDefinition sig f ≡ AxiomDef
  → WfType CtxEmpty ty
  → WfDef f
wfAxiomDef' f ty refl eq wfTy = MkWfAxiomDef f eq wfTy
{-# COMPILE AGDA2HS wfAxiomDef' #-}
