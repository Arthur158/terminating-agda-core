{-# OPTIONS --erasure #-}

-- Well-scoped inductive representation of the universe-polymorphic
-- reflection fragment, mirroring Agda Core's level and sort operations.
open import Agda.Core.Prelude
open import Agda.Core.Name using (Qty; Q0; QOmega)

module Agda.Core.Reflection.Universe.Syntax where

------------------------------------------------------------------------
-- 1. Intrinsically scoped de Bruijn indices

data Ix : Nat → Set where
  iz : ∀ {n} → Ix (suc n)
  is : ∀ {n} → Ix n → Ix (suc n)

ixToNat : ∀ {n} → Ix n → Nat
ixToNat iz     = zero
ixToNat (is i) = suc (ixToNat i)

natToIx : (n : Nat) → Nat → Maybe (Ix n)
natToIx zero    _       = Nothing
natToIx (suc _) zero    = Just iz
natToIx (suc n) (suc k) = fmap {{iFunctorMaybe}} is (natToIx n k)

natToIx-ixToNat : ∀ {n} (i : Ix n) → natToIx n (ixToNat i) ≡ Just i
natToIx-ixToNat iz     = refl
natToIx-ixToNat (is i) rewrite natToIx-ixToNat i = refl

------------------------------------------------------------------------
-- 2. Binder visibility (clean adapter for R04 integration)

data Vis : Set where
  uVis : Vis
  uHid : Vis

------------------------------------------------------------------------
-- 3. Universe levels, sorts, and types at scope depth `n`

data ULevel (n : Nat) : Set where
  uVar  : Ix n → ULevel n
  uZero : ULevel n
  uSuc  : ULevel n → ULevel n
  uMax  : ULevel n → ULevel n → ULevel n

uLit : ∀ {n} → Nat → ULevel n
uLit zero    = uZero
uLit (suc k) = uSuc (uLit k)

data USort (n : Nat) : Set where
  uSet     : ULevel n → USort n
  uProp    : ULevel n → USort n
  uInf     : Nat → USort n
  uPropInf : Nat → USort n

mutual
  data UArg (n : Nat) : Set where
    uArgLevel : Vis → Qty → ULevel n → UArg n
    uArgType  : Vis → Qty → UType n  → UArg n

  data UType (n : Nat) : Set where
    uLevelTy : UType n
    uSortTy  : USort n → UType n
    uTVar    : Ix n → UType n
    uDataTy  : Nat → List (UArg n) → UType n
    uPi      : Vis → Qty → UType n → UType (suc n) → UType n

------------------------------------------------------------------------
-- 4. Renamings and weakening on `ULevel`, `USort`, `UType`

URen : Nat → Nat → Set
URen m n = Ix m → Ix n

idRen : ∀ {n} → URen n n
idRen i = i

wk1Ren : ∀ {n} → URen n (suc n)
wk1Ren = is

liftRen : ∀ {m n} → URen m n → URen (suc m) (suc n)
liftRen ρ iz     = iz
liftRen ρ (is i) = is (ρ i)

renLevel : ∀ {m n} → URen m n → ULevel m → ULevel n
renLevel ρ (uVar i)   = uVar (ρ i)
renLevel ρ uZero      = uZero
renLevel ρ (uSuc l)   = uSuc (renLevel ρ l)
renLevel ρ (uMax a b) = uMax (renLevel ρ a) (renLevel ρ b)

renSort : ∀ {m n} → URen m n → USort m → USort n
renSort ρ (uSet l)     = uSet (renLevel ρ l)
renSort ρ (uProp l)    = uProp (renLevel ρ l)
renSort _ (uInf k)     = uInf k
renSort _ (uPropInf k) = uPropInf k

mutual
  renArg : ∀ {m n} → URen m n → UArg m → UArg n
  renArg ρ (uArgLevel v q l) = uArgLevel v q (renLevel ρ l)
  renArg ρ (uArgType v q A)  = uArgType v q (renType ρ A)

  renArgs : ∀ {m n} → URen m n → List (UArg m) → List (UArg n)
  renArgs _ []       = []
  renArgs ρ (a ∷ as) = renArg ρ a ∷ renArgs ρ as

  renType : ∀ {m n} → URen m n → UType m → UType n
  renType _ uLevelTy       = uLevelTy
  renType ρ (uSortTy s)    = uSortTy (renSort ρ s)
  renType ρ (uTVar i)      = uTVar (ρ i)
  renType ρ (uDataTy d as) = uDataTy d (renArgs ρ as)
  renType ρ (uPi v q A B)  = uPi v q (renType ρ A) (renType (liftRen ρ) B)

wkLevel : ∀ {n} → ULevel n → ULevel (suc n)
wkLevel = renLevel wk1Ren

wkSort : ∀ {n} → USort n → USort (suc n)
wkSort = renSort wk1Ren

wkType : ∀ {n} → UType n → UType (suc n)
wkType = renType wk1Ren

------------------------------------------------------------------------
-- 5. Formation sort algebra (mirroring Core's `sucSort`, `funSort`, `piSort`)

uSucSort : ∀ {n} → USort n → USort n
uSucSort (uSet l)     = uSet (uSuc l)
uSucSort (uProp l)    = uSet (uSuc l)
uSucSort (uInf k)     = uInf (suc k)
uSucSort (uPropInf k) = uInf (suc k)

uIsPropSort : ∀ {n} → USort n → Bool
uIsPropSort (uProp _)    = True
uIsPropSort (uPropInf _) = True
uIsPropSort _            = False

uFunSort : ∀ {n} → USort n → USort n → USort n
uFunSort (uSet l1)     (uSet l2)     = uSet (uMax l1 l2)
uFunSort (uProp l1)    (uSet l2)     = uSet (uMax l1 l2)
uFunSort (uSet l1)     (uProp l2)    = uProp (uMax l1 l2)
uFunSort (uProp l1)    (uProp l2)    = uProp (uMax l1 l2)
uFunSort (uInf m)      (uInf n)      = uInf (max m n)
uFunSort (uPropInf m)  (uInf n)      = uInf (max m n)
uFunSort (uInf m)      (uPropInf n)  = uPropInf (max m n)
uFunSort (uPropInf m)  (uPropInf n)  = uPropInf (max m n)
uFunSort (uInf m)      (uSet _)      = uInf m
uFunSort (uInf m)      (uProp _)     = uPropInf m
uFunSort (uPropInf m)  (uSet _)      = uInf m
uFunSort (uPropInf m)  (uProp _)     = uPropInf m
uFunSort (uSet _)      (uInf n)      = uInf n
uFunSort (uProp _)     (uInf n)      = uInf n
uFunSort (uSet _)      (uPropInf n)  = uPropInf n
uFunSort (uProp _)     (uPropInf n)  = uPropInf n

-- Drop the innermost binder `iz` if it does not occur in a level / sort.
uStrengthenIx : ∀ {n} → Ix (suc n) → Maybe (Ix n)
uStrengthenIx iz     = Nothing
uStrengthenIx (is i) = Just i

uStrengthenLevel : ∀ {n} → ULevel (suc n) → Maybe (ULevel n)
uStrengthenLevel (uVar i)   = fmap {{iFunctorMaybe}} uVar (uStrengthenIx i)
uStrengthenLevel uZero      = Just uZero
uStrengthenLevel (uSuc l)   = fmap {{iFunctorMaybe}} uSuc (uStrengthenLevel l)
uStrengthenLevel (uMax a b) with uStrengthenLevel a | uStrengthenLevel b
... | Just a′ | Just b′ = Just (uMax a′ b′)
... | _       | _       = Nothing

uStrengthenSort : ∀ {n} → USort (suc n) → Maybe (USort n)
uStrengthenSort (uSet l)     = fmap {{iFunctorMaybe}} uSet (uStrengthenLevel l)
uStrengthenSort (uProp l)    = fmap {{iFunctorMaybe}} uProp (uStrengthenLevel l)
uStrengthenSort (uInf k)     = Just (uInf k)
uStrengthenSort (uPropInf k) = Just (uPropInf k)

uPiSortAux : ∀ {n} → USort n → USort (suc n) → Maybe (USort n) → USort n
uPiSortAux k _ (Just l′) = uFunSort k l′
uPiSortAux k l Nothing   = if uIsPropSort l then uFunSort k (uPropInf 0) else uFunSort k (uInf 0)

uPiSort : ∀ {n} → USort n → USort (suc n) → USort n
uPiSort k l = uPiSortAux k l (uStrengthenSort l)

------------------------------------------------------------------------
-- 6. Scoped binder contexts and well-formedness judgments

data BinderInfo (n : Nat) : Set where
  bLevel : BinderInfo n
  bType  : USort n → BinderInfo n
  bOther : BinderInfo n

wkBinderInfo : ∀ {n} → BinderInfo n → BinderInfo (suc n)
wkBinderInfo bLevel    = bLevel
wkBinderInfo (bType s) = bType (wkSort s)
wkBinderInfo bOther    = bOther

data UCtx : Nat → Set where
  uEmpty : UCtx zero
  uExt   : ∀ {n} → UCtx n → BinderInfo n → UCtx (suc n)

lookupUCtx : ∀ {n} → UCtx n → Ix n → BinderInfo n
lookupUCtx (uExt _ b) iz     = wkBinderInfo b
lookupUCtx (uExt Γ _) (is i) = wkBinderInfo (lookupUCtx Γ i)

-- Determine what binder kind a domain type `A` introduces into the codomain context.
binderFor : ∀ {n} → UType n → BinderInfo n
binderFor uLevelTy    = bLevel
binderFor (uSortTy s) = bType s
binderFor _           = bOther

data LevelOk {n : Nat} (Γ : UCtx n) : ULevel n → Set where
  lokVar  : ∀ {i} → lookupUCtx Γ i ≡ bLevel → LevelOk Γ (uVar i)
  lokZero : LevelOk Γ uZero
  lokSuc  : ∀ {l} → LevelOk Γ l → LevelOk Γ (uSuc l)
  lokMax  : ∀ {a b} → LevelOk Γ a → LevelOk Γ b → LevelOk Γ (uMax a b)

data SortOk {n : Nat} (Γ : UCtx n) : USort n → Set where
  sokSet     : ∀ {l} → LevelOk Γ l → SortOk Γ (uSet l)
  sokProp    : ∀ {l} → LevelOk Γ l → SortOk Γ (uProp l)
  sokInf     : ∀ {k} → SortOk Γ (uInf k)
  sokPropInf : ∀ {k} → SortOk Γ (uPropInf k)

-- Formation judgment for the signature-independent type fragment:
-- `TypeOk Γ A s` means `A` is well-formed in `Γ` with formation sort `s`
-- (i.e., `Γ ⊢ A : Sort s` in Core).
data TypeOk {n : Nat} (Γ : UCtx n) : UType n → USort n → Set where
  tokLevel : TypeOk Γ uLevelTy (uSet uZero)
  tokSort  : ∀ {s} → SortOk Γ s → TypeOk Γ (uSortTy s) (uSucSort s)
  tokTVar  : ∀ {i s} → lookupUCtx Γ i ≡ bType s → TypeOk Γ (uTVar i) s
  tokPi    : ∀ {v q A B k l}
           → SortOk Γ k
           → SortOk (uExt Γ (binderFor A)) l
           → TypeOk Γ A k
           → TypeOk (uExt Γ (binderFor A)) B l
           → TypeOk Γ (uPi v q A B) (uPiSort k l)
