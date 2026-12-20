{-# OPTIONS --erasure #-}

-- Executable quotation of native Agda reflection terms and sorts
-- into the well-scoped universe-polymorphic fragment `Universe.Syntax`,
-- plus decidable well-formedness checkers producing `LevelOk`/`SortOk`/`TypeOk`.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude
open import Agda.Core.Name using (Qty; Q0; QOmega)
open import Agda.Core.Reflection.Universe.Syntax

module Agda.Core.Reflection.Universe.Quotation where

------------------------------------------------------------------------
-- 1. Visibility, relevance, and quantity validation

checkVis : R.Visibility → Either String Vis
checkVis R.visible   = Right uVis
checkVis R.hidden    = Right uHid
checkVis R.instance′ = Left "universe quotation: unsupported instance argument"

checkRel : R.Relevance → Either String ⊤
checkRel R.relevant   = Right tt
checkRel R.irrelevant = Left "universe quotation: unsupported irrelevant argument"

quoteQty : R.Quantity → Qty
quoteQty R.quantity-0 = Q0
quoteQty R.quantity-ω = QOmega

checkArgInfo : R.ArgInfo → Either String (Vis × Qty)
checkArgInfo (R.arg-info v (R.modality rel q)) = do
  v′ ← checkVis v
  _  ← checkRel rel
  Right (v′ , quoteQty q)

checkVisibleRel : R.ArgInfo → Either String ⊤
checkVisibleRel (R.arg-info R.visible (R.modality R.relevant _)) = Right tt
checkVisibleRel (R.arg-info R.hidden _)                          = Left "universe quotation: expected visible level operand"
checkVisibleRel (R.arg-info R.instance′ _)                       = Left "universe quotation: unsupported instance argument"
checkVisibleRel (R.arg-info R.visible (R.modality R.irrelevant _)) = Left "universe quotation: unsupported irrelevant argument"

------------------------------------------------------------------------
-- 2. Level and sort quotation

quoteVar : (n : Nat) → Nat → Either String (Ix n)
quoteVar n i with natToIx n i
... | Just ix = Right ix
... | Nothing = Left "universe quotation: out-of-scope de Bruijn index"

quoteLevel : (n : Nat) → R.Term → Either String (ULevel n)
quoteLevel n (R.var i []) = uVar <$> quoteVar n i
quoteLevel _ (R.var _ (_ ∷ _)) = Left "universe quotation: applied level variable"
quoteLevel n (R.def f args) with R.primQNameEquality f (quote lzero)
... | True with args
...   | [] = Right uZero
...   | _  = Left "universe quotation: lzero applied to arguments"
quoteLevel n (R.def f args) | False with R.primQNameEquality f (quote lsuc)
... | True with args
...   | R.arg info a ∷ [] = do
        _  ← checkVisibleRel info
        qa ← quoteLevel n a
        Right (uSuc qa)
...   | _ = Left "universe quotation: lsuc expects exactly one argument"
quoteLevel n (R.def f args) | False | False with R.primQNameEquality f (quote _⊔_)
... | True with args
...   | R.arg info1 a ∷ R.arg info2 b ∷ [] = do
        _  ← checkVisibleRel info1
        _  ← checkVisibleRel info2
        qa ← quoteLevel n a
        qb ← quoteLevel n b
        Right (uMax qa qb)
...   | _ = Left "universe quotation: _⊔_ expects exactly two arguments"
quoteLevel _ (R.def _ _) | False | False | False =
  Left "universe quotation: unsupported definition in level expression"
quoteLevel _ R.unknown = Left "universe quotation: unknown term in level expression"
quoteLevel _ _ = Left "universe quotation: unsupported level term"

quoteSort : (n : Nat) → R.Sort → Either String (USort n)
quoteSort _ (R.lit k)     = Right (uSet (uLit k))
quoteSort _ (R.propLit k) = Right (uProp (uLit k))
quoteSort n (R.set t)     = uSet  <$> quoteLevel n t
quoteSort n (R.prop t)    = uProp <$> quoteLevel n t
quoteSort _ (R.inf k)     = Right (uInf k)
quoteSort _ R.unknown     = Left "universe quotation: unknown sort (refusing to default to Set₀)"

------------------------------------------------------------------------
-- 3. Universe-polymorphic datatype environment and type quotation

data ArgKind : Set where
  akLevel : ArgKind
  akType  : ArgKind

record DataMeta : Set where
  constructor MkDataMeta
  field
    dmName     : R.Name
    dmSlot     : Nat
    dmArgKinds : List ArgKind
open DataMeta public

UQuoteEnv : Set
UQuoteEnv = List DataMeta

lookupDataMeta : R.Name → UQuoteEnv → Maybe DataMeta
lookupDataMeta _ [] = Nothing
lookupDataMeta f (dm ∷ dms) with R.primQNameEquality f (dmName dm)
... | True  = Just dm
... | False = lookupDataMeta f dms

mutual
  quoteArgs : UQuoteEnv → (n : Nat) → List ArgKind → List (R.Arg R.Term) → Either String (List (UArg n))
  quoteArgs _ _ [] [] = Right []
  quoteArgs env n (akLevel ∷ ks) (R.arg info t ∷ ts) = do
    (v , q) ← checkArgInfo info
    l       ← quoteLevel n t
    rest    ← quoteArgs env n ks ts
    Right (uArgLevel v q l ∷ rest)
  quoteArgs env n (akType ∷ ks) (R.arg info t ∷ ts) = do
    (v , q) ← checkArgInfo info
    A       ← quoteType env n t
    rest    ← quoteArgs env n ks ts
    Right (uArgType v q A ∷ rest)
  quoteArgs _ _ _ _ = Left "universe quotation: datatype argument arity mismatch"

  quoteType : UQuoteEnv → (n : Nat) → R.Term → Either String (UType n)
  quoteType _   n (R.agda-sort s) = uSortTy <$> quoteSort n s
  quoteType _   n (R.var i []) = uTVar <$> quoteVar n i
  quoteType _   _ (R.var _ (_ ∷ _)) = Left "universe quotation: applied type variable"
  quoteType env n (R.def f args) with R.primQNameEquality f (quote Level)
  ... | True with args
  ...   | [] = Right uLevelTy
  ...   | _  = Left "universe quotation: Level applied to arguments"
  quoteType env n (R.def f args) | False with lookupDataMeta f env
  ... | Just dm = uDataTy (dmSlot dm) <$> quoteArgs env n (dmArgKinds dm) args
  ... | Nothing = Left "universe quotation: unknown datatype or definition in type"
  quoteType env n (R.pi (R.arg info dom) (R.abs _ cod)) = do
    (v , q) ← checkArgInfo info
    qdom    ← quoteType env n dom
    qcod    ← quoteType env (suc n) cod
    Right (uPi v q qdom qcod)
  quoteType _ _ R.unknown = Left "universe quotation: unknown term in type"
  quoteType _ _ _ = Left "universe quotation: unsupported type term"

------------------------------------------------------------------------
-- 4. Decidable well-formedness checkers producing `LevelOk`/`SortOk`/`TypeOk`

checkLevelOk : ∀ {n} (Γ : UCtx n) (l : ULevel n) → Either String (LevelOk Γ l)
checkLevelOk Γ (uVar i) with lookupUCtx Γ i in eq
... | bLevel  = Right (lokVar eq)
... | bType _ = Left "universe check: type variable used as level"
... | bOther  = Left "universe check: term variable used as level"
checkLevelOk _ uZero = Right lokZero
checkLevelOk Γ (uSuc l) = lokSuc <$> checkLevelOk Γ l
checkLevelOk Γ (uMax a b) = do
  pa ← checkLevelOk Γ a
  pb ← checkLevelOk Γ b
  Right (lokMax pa pb)

checkSortOk : ∀ {n} (Γ : UCtx n) (s : USort n) → Either String (SortOk Γ s)
checkSortOk Γ (uSet l)     = sokSet  <$> checkLevelOk Γ l
checkSortOk Γ (uProp l)    = sokProp <$> checkLevelOk Γ l
checkSortOk _ (uInf _)     = Right sokInf
checkSortOk _ (uPropInf _) = Right sokPropInf

record CheckedType {n : Nat} (Γ : UCtx n) (A : UType n) : Set where
  constructor MkCheckedType
  field
    ctSort : USort n
    ctOk   : TypeOk Γ A ctSort
open CheckedType public

record QuotedChecked {n : Nat} (Γ : UCtx n) : Set where
  constructor MkQuotedChecked
  field
    qcType : UType n
    qcSort : USort n
    qcOk   : TypeOk Γ qcType qcSort
open QuotedChecked public

checkTypeOk : ∀ {n} (Γ : UCtx n) (A : UType n) → Either String (CheckedType Γ A)
checkTypeOk _ uLevelTy = Right (MkCheckedType (uSet uZero) tokLevel)
checkTypeOk Γ (uSortTy s) = do
  ps ← checkSortOk Γ s
  Right (MkCheckedType (uSucSort s) (tokSort ps))
checkTypeOk Γ (uTVar i) with lookupUCtx Γ i in eq
... | bType s = Right (MkCheckedType s (tokTVar eq))
... | bLevel  = Left "universe check: level variable used as type"
... | bOther  = Left "universe check: term variable used as type"
checkTypeOk _ (uDataTy _ _) = Left "universe check: datatype requires signature-specific sort rule"
checkTypeOk Γ (uPi _ _ A B) = do
  MkCheckedType k pA ← checkTypeOk Γ A
  MkCheckedType l pB ← checkTypeOk (uExt Γ (binderFor A)) B
  sk ← checkSortOk Γ k
  sl ← checkSortOk (uExt Γ (binderFor A)) l
  Right (MkCheckedType (uPiSort k l) (tokPi sk sl pA pB))

quoteCheckedType : UQuoteEnv → ∀ {n} (Γ : UCtx n) → R.Term → Either String (QuotedChecked Γ)
quoteCheckedType env Γ t = do
  A ← quoteType env _ t
  MkCheckedType s p ← checkTypeOk Γ A
  Right (MkQuotedChecked A s p)
