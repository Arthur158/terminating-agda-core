{-# OPTIONS --erasure #-}

-- Raw-level universe context, sort algebra, level validation, and datatype
-- result-sort instantiation shared by `Discover` and verified against R05's
-- `Agda.Core.Reflection.Universe.*` in `UniverseFidelity`.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reflection using (nthMaybe; quoteLevelLit)

module Agda.Core.Reflection.UniverseRaw where

------------------------------------------------------------------------
-- 1. Raw level/sort shifting, strengthening, and sort algebra

shiftRawLevel : Nat → RawTerm → RawTerm
shiftRawLevel d (RVar i)    = RVar (d + i)
shiftRawLevel _ RLZero      = RLZero
shiftRawLevel d (RLSuc l)   = RLSuc (shiftRawLevel d l)
shiftRawLevel d (RLMax a b) = RLMax (shiftRawLevel d a) (shiftRawLevel d b)
shiftRawLevel _ t           = t

shiftRawSort : Nat → RawSort → RawSort
shiftRawSort d (RSTyp l)     = RSTyp (shiftRawLevel d l)
shiftRawSort d (RSProp l)    = RSProp (shiftRawLevel d l)
shiftRawSort d (RSSSet l)    = RSSSet (shiftRawLevel d l)
shiftRawSort _ (RSInf k)     = RSInf k
shiftRawSort _ (RSPropInf k) = RSPropInf k
shiftRawSort _ (RSSSetInf k) = RSSSetInf k

strengthenRawLevel : RawTerm → Maybe RawTerm
strengthenRawLevel (RVar zero)    = Nothing
strengthenRawLevel (RVar (suc i)) = Just (RVar i)
strengthenRawLevel RLZero         = Just RLZero
strengthenRawLevel (RLSuc l)      = fmap {{iFunctorMaybe}} RLSuc (strengthenRawLevel l)
strengthenRawLevel (RLMax a b) with strengthenRawLevel a | strengthenRawLevel b
... | Just a′ | Just b′ = Just (RLMax a′ b′)
... | _       | _       = Nothing
strengthenRawLevel _              = Nothing

strengthenRawSort : RawSort → Maybe RawSort
strengthenRawSort (RSTyp l)     = fmap {{iFunctorMaybe}} RSTyp (strengthenRawLevel l)
strengthenRawSort (RSProp l)    = fmap {{iFunctorMaybe}} RSProp (strengthenRawLevel l)
strengthenRawSort (RSSSet l)    = fmap {{iFunctorMaybe}} RSSSet (strengthenRawLevel l)
strengthenRawSort (RSInf k)     = Just (RSInf k)
strengthenRawSort (RSPropInf k) = Just (RSPropInf k)
strengthenRawSort (RSSSetInf k) = Just (RSSSetInf k)

rawSucSort : RawSort → RawSort
rawSucSort (RSTyp l)     = RSTyp (RLSuc l)
rawSucSort (RSProp l)    = RSTyp (RLSuc l)
rawSucSort (RSSSet l)    = RSSSet (RLSuc l)
rawSucSort (RSInf k)     = RSInf (suc k)
rawSucSort (RSPropInf k) = RSInf (suc k)
rawSucSort (RSSSetInf k) = RSSSetInf (suc k)

rawIsPropSort : RawSort → Bool
rawIsPropSort (RSProp _)    = True
rawIsPropSort (RSPropInf _) = True
rawIsPropSort _             = False

rawIsStrictSort : RawSort → Bool
rawIsStrictSort (RSSSet _)    = True
rawIsStrictSort (RSSSetInf _) = True
rawIsStrictSort _             = False

rawMaxLevel : RawTerm → RawTerm → RawTerm
rawMaxLevel RLZero    l         = l
rawMaxLevel l         RLZero    = l
rawMaxLevel (RLSuc a) (RLSuc b) = RLSuc (rawMaxLevel a b)
rawMaxLevel a         b         = RLMax a b

rawFunSort : RawSort → RawSort → RawSort
rawFunSort (RSTyp l1)     (RSTyp l2)     = RSTyp (rawMaxLevel l1 l2)
rawFunSort (RSProp l1)    (RSTyp l2)     = RSTyp (rawMaxLevel l1 l2)
rawFunSort (RSTyp l1)     (RSProp l2)    = RSProp (rawMaxLevel l1 l2)
rawFunSort (RSProp l1)    (RSProp l2)    = RSProp (rawMaxLevel l1 l2)
rawFunSort (RSSSet l1)    (RSTyp l2)     = RSSSet (rawMaxLevel l1 l2)
rawFunSort (RSSSet l1)    (RSProp l2)    = RSSSet (rawMaxLevel l1 l2)
rawFunSort (RSSSet l1)    (RSSSet l2)    = RSSSet (rawMaxLevel l1 l2)
rawFunSort (RSTyp l1)     (RSSSet l2)    = RSSSet (rawMaxLevel l1 l2)
rawFunSort (RSProp l1)    (RSSSet l2)    = RSSSet (rawMaxLevel l1 l2)
rawFunSort (RSInf m)      (RSInf n)      = RSInf (max m n)
rawFunSort (RSPropInf m)  (RSInf n)      = RSInf (max m n)
rawFunSort (RSInf m)      (RSPropInf n)  = RSPropInf (max m n)
rawFunSort (RSPropInf m)  (RSPropInf n)  = RSPropInf (max m n)
rawFunSort (RSSSetInf m)  (RSInf n)      = RSSSetInf (max m n)
rawFunSort (RSSSetInf m)  (RSPropInf n)  = RSSSetInf (max m n)
rawFunSort (RSSSetInf m)  (RSSSetInf n)  = RSSSetInf (max m n)
rawFunSort (RSInf m)      (RSSSetInf n)  = RSSSetInf (max m n)
rawFunSort (RSPropInf m)  (RSSSetInf n)  = RSSSetInf (max m n)
rawFunSort (RSInf m)      (RSTyp _)      = RSInf m
rawFunSort (RSInf m)      (RSProp _)     = RSPropInf m
rawFunSort (RSInf m)      (RSSSet _)     = RSSSetInf m
rawFunSort (RSPropInf m)  (RSTyp _)      = RSInf m
rawFunSort (RSPropInf m)  (RSProp _)     = RSPropInf m
rawFunSort (RSPropInf m)  (RSSSet _)     = RSSSetInf m
rawFunSort (RSSSetInf m)  (RSTyp _)      = RSSSetInf m
rawFunSort (RSSSetInf m)  (RSProp _)     = RSSSetInf m
rawFunSort (RSSSetInf m)  (RSSSet _)     = RSSSetInf m
rawFunSort (RSTyp _)      (RSInf n)      = RSInf n
rawFunSort (RSProp _)     (RSInf n)      = RSInf n
rawFunSort (RSSSet _)     (RSInf n)      = RSSSetInf n
rawFunSort (RSTyp _)      (RSPropInf n)  = RSPropInf n
rawFunSort (RSProp _)     (RSPropInf n)  = RSPropInf n
rawFunSort (RSSSet _)     (RSPropInf n)  = RSSSetInf n
rawFunSort (RSTyp _)      (RSSSetInf n)  = RSSSetInf n
rawFunSort (RSProp _)     (RSSSetInf n)  = RSSSetInf n
rawFunSort (RSSSet _)     (RSSSetInf n)  = RSSSetInf n

rawPiSortAux : RawSort → RawSort → Maybe RawSort → RawSort
rawPiSortAux k _ (Just l′) = rawFunSort k l′
rawPiSortAux k l Nothing   =
  if rawIsStrictSort l then rawFunSort k (RSSSetInf 0)
  else if rawIsPropSort l then rawFunSort k (RSPropInf 0)
  else rawFunSort k (RSInf 0)

rawPiSort : RawSort → RawSort → RawSort
rawPiSort k l = rawPiSortAux k l (strengthenRawSort l)

------------------------------------------------------------------------
-- 2. Scoped binder table (`RawScope`) mirroring `Universe.Syntax.UCtx`

data RawBinder : Set where
  rbLevel : RawBinder
  rbType  : RawSort → RawBinder
  rbOther : RawBinder

wkRawBinder : RawBinder → RawBinder
wkRawBinder rbLevel    = rbLevel
wkRawBinder (rbType s) = rbType (shiftRawSort 1 s)
wkRawBinder rbOther    = rbOther

RawScope : Set
RawScope = List RawBinder

lookupRawScope : RawScope → Nat → Maybe RawBinder
lookupRawScope []       _       = Nothing
lookupRawScope (b ∷ _)  zero    = Just (wkRawBinder b)
lookupRawScope (_ ∷ bs) (suc i) = fmap {{iFunctorMaybe}} wkRawBinder (lookupRawScope bs i)

binderForRawType : RawType → RawBinder
binderForRawType (REl _ RLevel)    = rbLevel
binderForRawType (REl _ (RSort s)) = rbType s
binderForRawType _                 = rbOther

------------------------------------------------------------------------
-- 3. Level and sort validation & quotation in `RawScope`

checkRawLevel : RawScope → RawTerm → Either String RawTerm
checkRawLevel scope (RVar i) with lookupRawScope scope i
... | Just rbLevel    = Right (RVar i)
... | Just (rbType _) = Left "universe discovery: type variable used as level"
... | Just rbOther    = Left "universe discovery: term variable used as level"
... | Nothing         = Left "universe discovery: out-of-scope level variable"
checkRawLevel _ RLZero = Right RLZero
checkRawLevel scope (RLSuc l) = RLSuc <$> checkRawLevel scope l
checkRawLevel scope (RLMax a b) = RLMax <$> checkRawLevel scope a <*> checkRawLevel scope b
checkRawLevel _ _ = Left "universe discovery: unsupported level expression"

checkRawSort : RawScope → RawSort → Either String RawSort
checkRawSort scope (RSTyp l)  = RSTyp  <$> checkRawLevel scope l
checkRawSort scope (RSProp l) = RSProp <$> checkRawLevel scope l
checkRawSort _ (RSInf k)      = Right (RSInf k)
checkRawSort _ (RSPropInf k)  = Right (RSPropInf k)
checkRawSort _ _              = Left "universe discovery: unsupported strict sort"

private
  checkVisRelLevel : R.ArgInfo → Either String ⊤
  checkVisRelLevel (R.arg-info R.visible (R.modality R.relevant _)) = Right tt
  checkVisRelLevel (R.arg-info R.hidden _)                          = Left "universe discovery: expected visible level operand"
  checkVisRelLevel (R.arg-info R.instance′ _)                       = Left "universe discovery: unsupported instance argument"
  checkVisRelLevel (R.arg-info R.visible (R.modality R.irrelevant _)) = Left "universe discovery: unsupported irrelevant argument"

quoteRawLevel : RawScope → R.Term → Either String RawTerm
quoteRawLevel scope (R.var i []) = checkRawLevel scope (RVar i)
quoteRawLevel _ (R.var _ (_ ∷ _)) = Left "universe discovery: applied level variable"
quoteRawLevel scope (R.def f args) with R.primQNameEquality f (quote lzero)
... | True with args
...   | [] = Right RLZero
...   | _  = Left "universe discovery: lzero applied to arguments"
quoteRawLevel scope (R.def f args) | False with R.primQNameEquality f (quote lsuc)
... | True with args
...   | R.arg info a ∷ [] = do
        _  ← checkVisRelLevel info
        ra ← quoteRawLevel scope a
        Right (RLSuc ra)
...   | _ = Left "universe discovery: lsuc expects exactly one argument"
quoteRawLevel scope (R.def f args) | False | False with R.primQNameEquality f (quote _⊔_)
... | True with args
...   | R.arg info1 a ∷ R.arg info2 b ∷ [] = do
        _  ← checkVisRelLevel info1
        _  ← checkVisRelLevel info2
        ra ← quoteRawLevel scope a
        rb ← quoteRawLevel scope b
        Right (RLMax ra rb)
...   | _ = Left "universe discovery: _⊔_ expects exactly two arguments"
quoteRawLevel _ (R.def _ _) | False | False | False =
  Left "universe discovery: unsupported definition in level expression"
quoteRawLevel _ R.unknown = Left "universe discovery: unknown term in level expression"
quoteRawLevel _ _ = Left "universe discovery: unsupported level term"

quoteRawSort : RawScope → R.Sort → Either String RawSort
quoteRawSort _     (R.lit k)     = Right (RSTyp (quoteLevelLit k))
quoteRawSort _     (R.propLit k) = Right (RSProp (quoteLevelLit k))
quoteRawSort scope (R.set t)     = RSTyp  <$> quoteRawLevel scope t
quoteRawSort scope (R.prop t)    = RSProp <$> quoteRawLevel scope t
quoteRawSort _     (R.inf k)     = Right (RSInf k)
quoteRawSort _     R.unknown     = Left "universe discovery: unknown sort (refusing to default to Set₀)"

------------------------------------------------------------------------
-- 4. Datatype result-sort instantiation (`substRawSort`)

-- Substitute actual datatype parameter arguments `ps = [p₀, ..., pₖ₋₁]`
-- into a declared result level where `RVar (k - 1)` is `p₀` and `RVar 0` is `pₖ₋₁`.
substRawLevelRev : List RawTerm → RawTerm → Either String RawTerm
substRawLevelRev revPs (RVar i) with nthMaybe i revPs
... | Just t  = Right t
... | Nothing = Left "universe discovery: datatype sort parameter index out of range"
substRawLevelRev _ RLZero = Right RLZero
substRawLevelRev revPs (RLSuc l) = RLSuc <$> substRawLevelRev revPs l
substRawLevelRev revPs (RLMax a b) = RLMax <$> substRawLevelRev revPs a <*> substRawLevelRev revPs b
substRawLevelRev _ _ = Left "universe discovery: unsupported level in datatype result sort"

substRawSort : List RawTerm → RawSort → Either String RawSort
substRawSort ps (RSTyp l)     = RSTyp  <$> substRawLevelRev (reverse ps) l
substRawSort ps (RSProp l)    = RSProp <$> substRawLevelRev (reverse ps) l
substRawSort ps (RSSSet l)    = RSSSet <$> substRawLevelRev (reverse ps) l
substRawSort _  (RSInf k)     = Right (RSInf k)
substRawSort _  (RSPropInf k) = Right (RSPropInf k)
substRawSort _  (RSSSetInf k) = Right (RSSSetInf k)

instantiateDataSort : RawScope → List RawTerm → RawSort → Either String RawSort
instantiateDataSort scope ps dSort = do
  s ← substRawSort ps dSort
  checkRawSort scope s
