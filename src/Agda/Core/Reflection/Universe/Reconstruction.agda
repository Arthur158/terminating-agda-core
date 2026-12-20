{-# OPTIONS --erasure #-}

-- Reconstruction of well-scoped universe levels, sorts, and types back into
-- native Agda reflection syntax (`Agda.Builtin.Reflection`), preserving
-- visibility and quantity annotations for future R04 integration.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (primStringFromList)
open import Agda.Core.Prelude
open import Agda.Core.Name using (Qty; Q0; QOmega)
open import Agda.Core.Reflection.Universe.Syntax

module Agda.Core.Reflection.Universe.Reconstruction where

------------------------------------------------------------------------
-- 1. Native ArgInfo helpers and R04 visibility adapter

toRVis : Vis → R.Visibility
toRVis uVis = R.visible
toRVis uHid = R.hidden

toRQty : Qty → R.Quantity
toRQty Q0     = R.quantity-0
toRQty QOmega = R.quantity-ω

mkArgInfo : Vis → Qty → R.ArgInfo
mkArgInfo v q = R.arg-info (toRVis v) (R.modality R.relevant (toRQty q))

visArg : R.Term → R.Arg R.Term
visArg = R.arg (mkArgInfo uVis QOmega)

------------------------------------------------------------------------
-- 2. Level and sort reconstruction

reconstructLevel : ∀ {n} → ULevel n → R.Term
reconstructLevel (uVar i)   = R.var (ixToNat i) []
reconstructLevel uZero      = R.def (quote lzero) []
reconstructLevel (uSuc l)   = R.def (quote lsuc) (visArg (reconstructLevel l) ∷ [])
reconstructLevel (uMax a b) = R.def (quote _⊔_) (visArg (reconstructLevel a) ∷ visArg (reconstructLevel b) ∷ [])

-- Syntactic sort reconstruction: maps `uSet l` to `R.set (reconstructLevel l)`.
-- Note that `uPropInf` has no constructor in Agda 2.8's `R.Sort`, so it is
-- explicitly rejected rather than approximated.
reconstructSort : ∀ {n} → USort n → Either String R.Sort
reconstructSort (uSet l)     = Right (R.set (reconstructLevel l))
reconstructSort (uProp l)    = Right (R.prop (reconstructLevel l))
reconstructSort (uInf k)     = Right (R.inf k)
reconstructSort (uPropInf _) = Left "universe reconstruction: Agda.Builtin.Reflection.Sort has no Propω constructor"

-- Normalized sort reconstruction: collapses closed literal levels `uLit k`
-- to `R.lit k` / `R.propLit k`, matching Agda's internal sort representation.
closedLit : ∀ {n} → ULevel n → Maybe Nat
closedLit uZero    = Just zero
closedLit (uSuc l) = fmap {{iFunctorMaybe}} suc (closedLit l)
closedLit _        = Nothing

reconstructSortNorm : ∀ {n} → USort n → Either String R.Sort
reconstructSortNorm (uSet l) with closedLit l
... | Just k  = Right (R.lit k)
... | Nothing = Right (R.set (reconstructLevel l))
reconstructSortNorm (uProp l) with closedLit l
... | Just k  = Right (R.propLit k)
... | Nothing = Right (R.prop (reconstructLevel l))
reconstructSortNorm (uInf k)     = Right (R.inf k)
reconstructSortNorm (uPropInf _) = Left "universe reconstruction: Agda.Builtin.Reflection.Sort has no Propω constructor"

------------------------------------------------------------------------
-- 3. Type reconstruction

UReconEnv : Set
UReconEnv = List R.Name

lookupDataName : Nat → UReconEnv → Either String R.Name
lookupDataName zero    (d ∷ _)  = Right d
lookupDataName (suc k) (_ ∷ ds) = lookupDataName k ds
lookupDataName _       []       = Left "universe reconstruction: datatype slot out of range"

private
  binderName : Agda.Builtin.String.String
  binderName = primStringFromList "x"

mutual
  reconstructArg : ∀ {n} → UReconEnv → UArg n → Either String (R.Arg R.Term)
  reconstructArg _   (uArgLevel v l) = Right (R.arg (mkArgInfo v QOmega) (reconstructLevel l))
  reconstructArg env (uArgType v A)  = R.arg (mkArgInfo v QOmega) <$> reconstructType env A

  reconstructArgs : ∀ {n} → UReconEnv → List (UArg n) → Either String (List (R.Arg R.Term))
  reconstructArgs _   []       = Right []
  reconstructArgs env (a ∷ as) = _∷_ <$> reconstructArg env a <*> reconstructArgs env as

  reconstructType : ∀ {n} → UReconEnv → UType n → Either String R.Term
  reconstructType _   uLevelTy       = Right (R.def (quote Level) [])
  reconstructType _   (uSortTy s)    = R.agda-sort <$> reconstructSort s
  reconstructType _   (uTVar i)      = Right (R.var (ixToNat i) [])
  reconstructType env (uDataTy d as) = do
    nm   ← lookupDataName d env
    rargs ← reconstructArgs env as
    Right (R.def nm rargs)
  reconstructType env (uPi v q A B)  = do
    rA ← reconstructType env A
    rB ← reconstructType env B
    Right (R.pi (R.arg (mkArgInfo v q) rA) (R.abs binderName rB))
