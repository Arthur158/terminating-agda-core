open import Agda.Core.Prelude
import Agda.Core.GlobalScope
open import Agda.Core.Name

module Agda.Core.Syntax.Term
  {{@0 globals : Agda.Core.GlobalScope.Globals}}
  where

open Agda.Core.GlobalScope using (Globals) public
private open module @0 G = Globals globals

private variable
  a b e : Set

data Term     (@0 α : Scope Name) : Set
data TermS    (@0 α : Scope Name) : (@0 rβ : RScope Name) → Set
record Type   (@0 α : Scope Name) : Set
data Sort     (@0 α : Scope Name) : Set
data Branch   (@0 α : Scope Name) {@0 d : NameData} (@0 c : NameDataCon d) : Set
data Branches (@0 α : Scope Name) (@0 d : NameData) : @0 RScope (NameDataCon d) → Set


data Term α where
  TVar  : (x : NameIn α) → Term α
  TDef  : (d : NameIn defScope) → Term α
  TData : (d : NameData)
        → (TermS α (dataParScope d))
        → (TermS α (dataIxScope d))
        → Term α
  TRec : (rn : NameRec) → TermS α (recParScope rn) → Term α
  TDataCon  : {d : NameData} (c : NameDataCon d)
        → (TermS α (dataFieldScope c)) → Term α
  TRecCon : (r : NameRec) → (TermS α (recFieldScope r)) → Term α
  TLam  : (@0 x : Name) (v : Term (α ▸ x)) → Term α
  TApp  : (u : Term α) (v : Term α) → Term α
  TProj : {rn : NameRec} (u : Term α) (x : NameProj rn) → Term α
  TCase : {@0 x : Name}
        → (d : NameData)                                  -- Datatype of the variable we are splitting on
        → Singleton (dataIxScope d)                            -- Run-time representation of index scope
        → (u : Term α)                                    -- Term we are casing on
        → (bs : Branches α d (AllNameCon d))              -- Branches (one for each constructor of d)
        → (m : Type (α ◂▸ dataIxScope d ▸ x))   -- Return type
        → Term α
  TPi    : Qty → (@0 x : Name) (u : Type α) (v : Type (α ▸ x)) → Term α
  TSort  : Sort α → Term α
  TLevel  : Term α
  TLZero  : Term α
  TLSuc   : Term α → Term α
  TLMax   : Term α → Term α → Term α
  TPrimTy : PrimType → Term α
  TLit    : Literal → Term α
  TLet    : (@0 x : Name) (u : Term α) (v : Term (α ▸ x)) → Term α
  TAnn    : (u : Term α) (t : Type α) → Term α

data TermS α where
  TSNil  : TermS α mempty
  TSCons : {@0 rβ : RScope Name} {@0 x : Name}
    → Term α → TermS α rβ → TermS α (x ◂ rβ)

pattern ⌈⌉ = TSNil
pattern _↦_◂_ x t s = TSCons {x = x} t s

record Type α where
  inductive; no-eta-equality; pattern
  constructor El
  field
    typeSort : Sort α
    unType   : Term α
open Type public

data Sort α where
  STyp     : Term α → Sort α   -- Set ℓ    (where ℓ : Level, fibrant relevant)
  SProp    : Term α → Sort α   -- Prop ℓ   (where ℓ : Level, fibrant irrelevant)
  SSSet    : Term α → Sort α   -- SSet ℓ   (where ℓ : Level, strict / non-fibrant relevant)
  SInf     : Nat    → Sort α   -- Setωₙ    (Setω = SInf 0, Setω₁ = SInf 1, ...)
  SPropInf : Nat    → Sort α   -- Propωₙ   (Propω = SPropInf 0, Propω₁ = SPropInf 1, ...)
  SSSetInf : Nat    → Sort α   -- SSetωₙ   (SSetω = SSSetInf 0, SSetω₁ = SSSetInf 1, ...)

data Branch α c where
  BBranch : Singleton c → Singleton (dataFieldScope c)
          → Term (α ◂▸ dataFieldScope c) → Branch α c
  BAbsurd : Singleton c → Singleton (dataFieldScope c)
          → Branch α c

data Branches α d where
  BsNil  : Branches α d mempty
  BsCons : {@0 c : NameDataCon d} {@0 cs : RScope (NameDataCon d)}
    → Branch α c → Branches α d cs → Branches α d (c ◂ cs)

{-# COMPILE AGDA2HS Term deriving Show #-}
{-# COMPILE AGDA2HS TermS deriving Show #-}
{-# COMPILE AGDA2HS Type deriving Show #-}
{-# COMPILE AGDA2HS Sort deriving Show #-}
{-# COMPILE AGDA2HS Branch deriving Show #-}
{-# COMPILE AGDA2HS Branches deriving Show #-}


---------------------------------------------------------------------------------------------------
                                      {- Useful functions -}
---------------------------------------------------------------------------------------------------
private variable
  @0 x      : Name
  @0 α      : Scope Name
  @0 rβ rγ  : RScope Name
  @0 d      : NameData
  @0 c      : NameDataCon d
  @0 cs     : RScope (NameDataCon d)

-- shortcut for sort, level, and datatype

levelSort : Sort α
levelSort = STyp TLZero
{-# COMPILE AGDA2HS levelSort #-}

levelType : Type α
levelType = El levelSort TLevel
{-# COMPILE AGDA2HS levelType #-}

isPropSort : Sort α → Bool
isPropSort (SProp _)    = True
isPropSort (SPropInf _) = True
isPropSort _            = False
{-# COMPILE AGDA2HS isPropSort #-}

isStrictSort : Sort α → Bool
isStrictSort (SSSet _)    = True
isStrictSort (SSSetInf _) = True
isStrictSort _            = False
{-# COMPILE AGDA2HS isStrictSort #-}

-- Factored 2LTT + Prop function-space sort rule matching Agda 2.8.0 (`--two-level --prop`):
-- 1. If EITHER domain or codomain is strict (`SSet` / `SSetω`), the Pi type is strict (`SSet` / `SSetω`).
-- 2. Otherwise (both fibrant), if codomain is `Prop` / `Propω`, the Pi type is `Prop` / `Propω`.
-- 3. Otherwise, the Pi type is `Set` / `Setω`.
funSort : Sort α → Sort α → Sort α
funSort (STyp l1)     (STyp l2)     = STyp (TLMax l1 l2)
funSort (SProp l1)    (STyp l2)     = STyp (TLMax l1 l2)
funSort (STyp l1)     (SProp l2)    = SProp (TLMax l1 l2)
funSort (SProp l1)    (SProp l2)    = SProp (TLMax l1 l2)
funSort (SSSet l1)    (STyp l2)     = SSSet (TLMax l1 l2)
funSort (SSSet l1)    (SProp l2)    = SSSet (TLMax l1 l2)
funSort (SSSet l1)    (SSSet l2)    = SSSet (TLMax l1 l2)
funSort (STyp l1)     (SSSet l2)    = SSSet (TLMax l1 l2)
funSort (SProp l1)    (SSSet l2)    = SSSet (TLMax l1 l2)
funSort (SInf m)      (SInf n)      = SInf (max m n)
funSort (SPropInf m)  (SInf n)      = SInf (max m n)
funSort (SInf m)      (SPropInf n)  = SPropInf (max m n)
funSort (SPropInf m)  (SPropInf n)  = SPropInf (max m n)
funSort (SSSetInf m)  (SInf n)      = SSSetInf (max m n)
funSort (SSSetInf m)  (SPropInf n)  = SSSetInf (max m n)
funSort (SSSetInf m)  (SSSetInf n)  = SSSetInf (max m n)
funSort (SInf m)      (SSSetInf n)  = SSSetInf (max m n)
funSort (SPropInf m)  (SSSetInf n)  = SSSetInf (max m n)
funSort (SInf m)      (STyp _)      = SInf m
funSort (SInf m)      (SProp _)     = SPropInf m
funSort (SInf m)      (SSSet _)     = SSSetInf m
funSort (SPropInf m)  (STyp _)      = SInf m
funSort (SPropInf m)  (SProp _)     = SPropInf m
funSort (SPropInf m)  (SSSet _)     = SSSetInf m
funSort (SSSetInf m)  (STyp _)      = SSSetInf m
funSort (SSSetInf m)  (SProp _)     = SSSetInf m
funSort (SSSetInf m)  (SSSet _)     = SSSetInf m
funSort (STyp _)      (SInf n)      = SInf n
funSort (SProp _)     (SInf n)      = SInf n
funSort (SSSet _)     (SInf n)      = SSSetInf n
funSort (STyp _)      (SPropInf n)  = SPropInf n
funSort (SProp _)     (SPropInf n)  = SPropInf n
funSort (SSSet _)     (SPropInf n)  = SSSetInf n
funSort (STyp _)      (SSSetInf n)  = SSSetInf n
funSort (SProp _)     (SSSetInf n)  = SSSetInf n
funSort (SSSet _)     (SSSetInf n)  = SSSetInf n
{-# COMPILE AGDA2HS funSort #-}

-- Universe typing:
--   Set ℓ : Set (lsuc ℓ), Prop ℓ : Set (lsuc ℓ), SSet ℓ : SSet (lsuc ℓ)
--   Setωₙ : Setωₙ₊₁,      Propωₙ : Setωₙ₊₁,      SSetωₙ : SSetωₙ₊₁
sucSort : Sort α → Sort α
sucSort (STyp l)     = STyp (TLSuc l)
sucSort (SProp l)    = STyp (TLSuc l)
sucSort (SSSet l)    = SSSet (TLSuc l)
sucSort (SInf n)     = SInf (1 + n)
sucSort (SPropInf n) = SInf (1 + n)
sucSort (SSSetInf n) = SSSetInf (1 + n)
{-# COMPILE AGDA2HS sucSort #-}

sortType : Sort α → Type α
sortType s = El (sucSort s) (TSort s)
{-# COMPILE AGDA2HS sortType #-}

-- Agda-side helper for constructing constant levels in tests (not compiled to Haskell)
lConst : Nat → Term α
lConst zero    = TLZero
lConst (suc n) = TLSuc (lConst n)

dataType : (d : NameData)
         → Sort α
         → (pars : TermS α (dataParScope d))
         → (ixs : TermS α (dataIxScope d))
         → Type α
dataType d ds pars ixs = El ds (TData d pars ixs)
{-# COMPILE AGDA2HS dataType #-}


-- case on Terms
opaque
  unfolding RScope
  caseBsNil : (bs : Branches α d mempty)
            → (@0 ⦃ bs ≡ BsNil ⦄ → e)
            → e
  caseBsNil BsNil f = f
  {-# COMPILE AGDA2HS caseBsNil #-}

  caseBsCons : (bs : Branches α d (c ◂ cs))
             → ((bh : Branch α c) (bt : Branches α d cs) → @0 ⦃ bs ≡ BsCons bh bt ⦄ → e)
             → e
  caseBsCons (BsCons bh bt) f = f bh bt
  {-# COMPILE AGDA2HS caseBsCons #-}

opaque
  unfolding RScope
  caseTermSNil : (ts : TermS α mempty)
               → (@0 ⦃ ts ≡ ⌈⌉ ⦄ → e)
               → e
  caseTermSNil ⌈⌉ f = f
  {-# COMPILE AGDA2HS caseTermSNil #-}

  caseTermSCons : (ts : TermS α (x ◂ rβ))
            → ((t : Term α) (ts0 : TermS α rβ) → @0 ⦃ ts ≡ x ↦ t ◂ ts0 ⦄ → e)
            → e
  caseTermSCons (x ↦ t ◂ ts0) f = f t ts0
  {-# COMPILE AGDA2HS caseTermSCons #-}

-- Resurection of Scope/RScope

singBranches : Branches α d cs → Singleton cs
singBranches BsNil = sing mempty
singBranches (BsCons {c = c} bh bt) = singCong (λ cs → c ◂ cs) (singBranches bt)
{-# COMPILE AGDA2HS singBranches #-}

singTermS : TermS α rβ → Singleton rβ
singTermS ⌈⌉ = sing _
singTermS (x ↦ u ◂ t) = singCong (λ t → x ◂ t) (singTermS t)
{-# COMPILE AGDA2HS singTermS #-}

-- others

applys : Term α → List (Term α) → Term α
applys v [] = v
applys v (u ∷ us) = applys (TApp v u) us
{-# COMPILE AGDA2HS applys #-}

unApps : Term α → Term α × List (Term α)
unApps (TApp u es2) =
  case unApps u of λ where
    (u' , es1) → (u' , (es1 ++ es2 ∷ []))
unApps u = (u , [])
{-# COMPILE AGDA2HS unApps #-}

applysComp : (t : Term α) → (el1 el2 : List (Term α)) → applys t (el1 ++ el2) ≡ applys (applys t el1) el2
applysComp t [] el2 = refl
applysComp t (x ∷ el1) el2 = applysComp (TApp t x) el1 el2

unAppsView : (t : Term α) → (uncurry applys) (unApps t) ≡ t
unAppsView (TApp t es)
  rewrite applysComp (fst (unApps t)) (snd (unApps t)) (es ∷ [])
  rewrite unAppsView t
  = refl
unAppsView (TVar _)          = refl
unAppsView (TDef _)          = refl
unAppsView (TData _ _ _)     = refl
unAppsView (TRec _ _)        = refl
unAppsView (TDataCon _ _)    = refl
unAppsView (TRecCon _ _)     = refl
unAppsView (TProj _ _)       = refl
unAppsView (TCase _ _ _ _ _) = refl
unAppsView (TLam _ _)        = refl
unAppsView (TPi _ _ _ _)     = refl
unAppsView (TSort _)         = refl
unAppsView TLevel            = refl
unAppsView TLZero            = refl
unAppsView (TLSuc _)         = refl
unAppsView (TLMax _ _)       = refl
unAppsView (TPrimTy _)       = refl
unAppsView (TLit _)          = refl
unAppsView (TLet _ _ _)      = refl
unAppsView (TAnn _ _)        = refl

concatTermS : TermS α rβ → TermS α rγ → TermS α (rβ <> rγ)
concatTermS {α = α} {rγ = rγ} ⌈⌉ t =
  subst0 (TermS α) (sym (leftIdentity rγ)) t
concatTermS {α = α} {rγ = rγ} (x ↦ u ◂ t1) t =
  subst0 (TermS α) (associativity (x ◂) _ rγ) (x ↦ u ◂ concatTermS t1 t)
{-# COMPILE AGDA2HS concatTermS #-}

opaque
  unfolding extScope
  termSrepeat : Singleton rβ → TermS (α ◂▸ rβ) rβ
  termSrepeat (sing []) = ⌈⌉
  termSrepeat (sing (Erased x ∷ rβ)) = x ↦ TVar (⟨ x ⟩ inScopeInExtScope (sing rβ) inHere) ◂ termSrepeat (sing rβ)
  {-# COMPILE AGDA2HS termSrepeat #-}
