open import Agda.Core.Prelude
open import Agda.Core.Name

module Agda.Core.Raw where

-- Unindexed, untrusted raw AST produced by the Haskell frontend (ToCore).
-- All scope, arity, constructor-order, and signature-totality invariants
-- are verified by the Agda-verified ScopeCheck module before typechecking.

data RawSort : Set
data RawTerm : Set
record RawType : Set
data RawBranch : Set

data RawSort where
  RSTyp     : RawTerm → RawSort
  RSProp    : RawTerm → RawSort
  RSSSet    : RawTerm → RawSort
  RSInf     : Nat → RawSort
  RSPropInf : Nat → RawSort
  RSSSetInf : Nat → RawSort

data RawTerm where
  RVar     : Nat → RawTerm
  RDef     : Nat → RawTerm
  RData    : Nat → List RawTerm → List RawTerm → RawTerm
  RRec     : Nat → List RawTerm → RawTerm
  RDataCon : Nat → Nat → List RawTerm → RawTerm
  RRecCon  : Nat → List RawTerm → RawTerm
  RLam     : RawTerm → RawTerm
  RApp     : RawTerm → RawTerm → RawTerm
  RProj    : Nat → RawTerm → Nat → RawTerm
  RCase    : Nat → RawTerm → List RawBranch → RawType → RawTerm
  RPi      : Qty → RawType → RawType → RawTerm
  RSort    : RawSort → RawTerm
  RLevel   : RawTerm
  RLZero   : RawTerm
  RLSuc    : RawTerm → RawTerm
  RLMax    : RawTerm → RawTerm → RawTerm
  RPrimTy  : PrimType → RawTerm
  RLit     : Literal → RawTerm
  RLet     : RawTerm → RawTerm → RawTerm
  RAnn     : RawTerm → RawType → RawTerm

record RawType where
  inductive; no-eta-equality; pattern
  constructor REl
  field
    rawTypeSort : RawSort
    rawUnType   : RawTerm
open RawType public

data RawBranch where
  RBBranch : Nat → RawTerm → RawBranch
  RBAbsurd : Nat → RawBranch

data RawSigDef : Set where
  RFunctionDef : RawTerm → RawSigDef
  RAxiomDef    : RawSigDef

record RawDefEntry : Set where
  no-eta-equality; pattern
  constructor MkRawDefEntry
  field
    rawDefName : String
    rawDefQty  : Qty
    rawDefType : RawType
    rawDefBody : RawSigDef
open RawDefEntry public

record RawConEntry : Set where
  no-eta-equality; pattern
  constructor MkRawConEntry
  field
    rawConName   : String
    rawConFields : List (Qty × RawType)
    rawConIx     : List RawTerm
open RawConEntry public

record RawDataEntry : Set where
  no-eta-equality; pattern
  constructor MkRawDataEntry
  field
    rawDataName : String
    rawDataSort : RawSort
    rawDataPars : List (Qty × RawType)
    rawDataIxs  : List (Qty × RawType)
    rawDataCons : List RawConEntry
open RawDataEntry public

record RawRecEntry : Set where
  no-eta-equality; pattern
  constructor MkRawRecEntry
  field
    rawRecName        : String
    rawRecSort        : RawSort
    rawRecEta         : Bool
    rawRecCoinductive : Bool
    rawRecPars        : List (Qty × RawType)
    rawRecFields      : List (Qty × RawType)
open RawRecEntry public

record RawSignature : Set where
  no-eta-equality; pattern
  constructor MkRawSignature
  field
    rawDefs  : List RawDefEntry
    rawDatas : List RawDataEntry
    rawRecs  : List RawRecEntry
open RawSignature public

{-# COMPILE AGDA2HS RawSort      deriving Show #-}
{-# COMPILE AGDA2HS RawTerm      deriving Show #-}
{-# COMPILE AGDA2HS RawType      deriving Show #-}
{-# COMPILE AGDA2HS RawBranch    deriving Show #-}
{-# COMPILE AGDA2HS RawSigDef    deriving Show #-}
{-# COMPILE AGDA2HS RawDefEntry  deriving Show #-}
{-# COMPILE AGDA2HS RawConEntry  deriving Show #-}
{-# COMPILE AGDA2HS RawDataEntry deriving Show #-}
{-# COMPILE AGDA2HS RawRecEntry  deriving Show #-}
{-# COMPILE AGDA2HS RawSignature deriving Show #-}
