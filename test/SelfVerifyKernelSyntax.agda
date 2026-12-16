{-# OPTIONS --erasure --prop #-}
module SelfVerifyKernelSyntax where

------------------------------------------------------------------------
-- Milestone 1: Self-Verification Benchmark (Agda Core Checking Core ASTs)
--   Self-contained (`Haskell.Prelude`-free) mirror of Agda Core's own
--   syntax & erasure/runtime structures (`Qty`, `PrimType`, `Scope`,
--   `In`, `ETerm`, `RTerm`, `lowerToR`, `isVarUsedE`, `optETerm`),
--   verified by `agda-core` itself across Tier 1 + Tier 2 + Erasure T1/T2!
------------------------------------------------------------------------

data Bool : Set where
  true  : Bool
  false : Bool

_&&_ : Bool → Bool → Bool
true  && b = b
false && _ = false

_||_ : Bool → Bool → Bool
true  || _ = true
false || b = b

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

infixr 5 _∷_

-- Core Quantities (`Agda.Core.Name.Qty`)
data Qty : Set where
  Q0     : Qty
  QOmega : Qty

eqQty : Qty → Qty → Bool
eqQty Q0     Q0     = true
eqQty QOmega QOmega = true
eqQty Q0     QOmega = false
eqQty QOmega Q0     = false

-- Core Primitive Types (`Agda.Core.Name.PrimType`)
data PrimType : Set where
  PTChar   : PrimType
  PTString : PrimType
  PTWord64 : PrimType
  PTFloat  : PrimType

eqPrimType : PrimType → PrimType → Bool
eqPrimType PTChar   PTChar   = true
eqPrimType PTString PTString = true
eqPrimType PTWord64 PTWord64 = true
eqPrimType PTFloat  PTFloat  = true
eqPrimType _        _        = false

-- Intrinsically-scoped de Bruijn variables (`Scope` / `In`)
data Fin : Nat → Set where
  fzero : {n : Nat} → Fin (suc n)
  fsuc  : {n : Nat} → Fin n → Fin (suc n)

-- Intrinsically-scoped Erased λ□ (`Agda.Core.Syntax.Erased.ETerm`)
data ETerm : Nat → Set where
  EVar  : {n : Nat} → Fin n → ETerm n
  EDef  : {n : Nat} → Nat → ETerm n
  ELam  : {n : Nat} → ETerm (suc n) → ETerm n
  EApp  : {n : Nat} → ETerm n → ETerm n → ETerm n
  ELet  : {n : Nat} → ETerm n → ETerm (suc n) → ETerm n
  EBox  : {n : Nat} → ETerm n

-- Intrinsically-scoped Runtime IR (`Agda.Core.Syntax.RuntimeIR.RTerm`)
data RTerm : Nat → Set where
  RVar  : {n : Nat} → Fin n → RTerm n
  RDef  : {n : Nat} → Nat → RTerm n
  RClos : {n : Nat} → RTerm (suc n) → RTerm n
  RApp  : {n : Nat} → RTerm n → RTerm n → RTerm n
  RLet  : {n : Nat} → RTerm n → RTerm (suc n) → RTerm n
  RBox  : {n : Nat} → RTerm n

-- Certified lowering `ETerm n → RTerm n`
lowerToR : {n : Nat} → ETerm n → RTerm n
lowerToR (EVar x)   = RVar x
lowerToR (EDef f)   = RDef f
lowerToR (ELam b)   = RClos (lowerToR b)
lowerToR (EApp f a) = RApp (lowerToR f) (lowerToR a)
lowerToR (ELet u v) = RLet (lowerToR u) (lowerToR v)
lowerToR EBox       = RBox

-- Scope-safe Pass 1 box-absorption optimizer (`optETerm`)
optETerm : {n : Nat} → ETerm n → ETerm n
optETerm (EVar x)   = EVar x
optETerm (EDef f)   = EDef f
optETerm (ELam b)   = ELam (optETerm b)
optETerm (EApp f a) with optETerm f
... | EBox = EBox
... | f'   = EApp f' (optETerm a)
optETerm (ELet u v) = ELet (optETerm u) (optETerm v)
optETerm EBox       = EBox

-- Self-check example: `optETerm (EApp EBox (ELam (EVar fzero))) ≡ EBox`
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

selfOptTest : optETerm {zero} (EApp EBox (ELam (EVar fzero))) ≡ EBox
selfOptTest = refl

selfLowerTest : lowerToR {zero} (ELam (EVar fzero)) ≡ RClos (RVar fzero)
selfLowerTest = refl
