-- | Zero-trust native Agda certificate exporter.
--   Emits a standalone `.agda` file containing the module's `RawSignature`
--   and a formal proof `verified : isRight (Scoped.checkRawSignature rawSig fuel) ≡ True`
--   checked directly by Agda itself — completely bypassing agda2hs and GHC!
module Agda.Core.EmitAgda
  ( emitAgdaCert
  ) where

import Data.List (intercalate)
import Agda.Core.Name (PrimType(..), Literal(..), Qty(..))
import Agda.Core.Raw

emitPrimType :: PrimType -> String
emitPrimType PTChar   = "PTChar"
emitPrimType PTString = "PTString"
emitPrimType PTWord64 = "PTWord64"
emitPrimType PTFloat  = "PTFloat"

emitLiteral :: Literal -> String
emitLiteral (LChar   c) = "(LChar " <> show c <> ")"
emitLiteral (LString s) = "(LString " <> show s <> ")"
emitLiteral (LWord64 w) = "(LWord64 " <> show w <> ")"
emitLiteral (LFloat  f) = "(LFloat " <> show f <> ")"

emitList :: (a -> String) -> [a] -> String
emitList _ [] = "[]"
emitList f xs = "(" <> intercalate " ∷ " (map f xs) <> " ∷ [])"

emitBool :: Bool -> String
emitBool True  = "True"
emitBool False = "False"

emitSort :: RawSort -> String
emitSort (RSTyp l)     = "(RSTyp " <> emitTerm l <> ")"
emitSort (RSProp l)    = "(RSProp " <> emitTerm l <> ")"
emitSort (RSSSet l)    = "(RSSSet " <> emitTerm l <> ")"
emitSort (RSInf n)     = "(RSInf " <> show n <> ")"
emitSort (RSPropInf n) = "(RSPropInf " <> show n <> ")"
emitSort (RSSSetInf n) = "(RSSSetInf " <> show n <> ")"

emitType :: RawType -> String
emitType (REl s t) = "(REl " <> emitSort s <> " " <> emitTerm t <> ")"

emitBranch :: RawBranch -> String
emitBranch (RBBranch c body) = "(RBBranch " <> show c <> " " <> emitTerm body <> ")"
emitBranch (RBAbsurd c)      = "(RBAbsurd " <> show c <> ")"

emitQty :: Qty -> String
emitQty Q0     = "Q0"
emitQty QOmega = "QOmega"

emitTelEntry :: (Qty, RawType) -> String
emitTelEntry (q, ty) = "(" <> emitQty q <> " , " <> emitType ty <> ")"

emitTerm :: RawTerm -> String
emitTerm (RVar n)          = "(RVar " <> show n <> ")"
emitTerm (RDef n)          = "(RDef " <> show n <> ")"
emitTerm (RData d ps is)   = "(RData " <> show d <> " " <> emitList emitTerm ps <> " " <> emitList emitTerm is <> ")"
emitTerm (RRec r ps)       = "(RRec " <> show r <> " " <> emitList emitTerm ps <> ")"
emitTerm (RDataCon d c us) = "(RDataCon " <> show d <> " " <> show c <> " " <> emitList emitTerm us <> ")"
emitTerm (RRecCon r us)    = "(RRecCon " <> show r <> " " <> emitList emitTerm us <> ")"
emitTerm (RLam b)          = "(RLam " <> emitTerm b <> ")"
emitTerm (RApp u v)        = "(RApp " <> emitTerm u <> " " <> emitTerm v <> ")"
emitTerm (RProj r u f)     = "(RProj " <> show r <> " " <> emitTerm u <> " " <> show f <> ")"
emitTerm (RCase d u bs m)  = "(RCase " <> show d <> " " <> emitTerm u <> " " <> emitList emitBranch bs <> " " <> emitType m <> ")"
emitTerm (RPi q a b)       = "(RPi " <> emitQty q <> " " <> emitType a <> " " <> emitType b <> ")"
emitTerm (RSort s)         = "(RSort " <> emitSort s <> ")"
emitTerm RLevel            = "RLevel"
emitTerm RLZero            = "RLZero"
emitTerm (RLSuc u)         = "(RLSuc " <> emitTerm u <> ")"
emitTerm (RLMax u v)       = "(RLMax " <> emitTerm u <> " " <> emitTerm v <> ")"
emitTerm (RPrimTy pt)      = "(RPrimTy " <> emitPrimType pt <> ")"
emitTerm (RLit lit)        = "(RLit " <> emitLiteral lit <> ")"
emitTerm (RLet u v)        = "(RLet " <> emitTerm u <> " " <> emitTerm v <> ")"
emitTerm (RAnn u ty)       = "(RAnn " <> emitTerm u <> " " <> emitType ty <> ")"

emitSigDef :: RawSigDef -> String
emitSigDef (RFunctionDef b) = "(RFunctionDef " <> emitTerm b <> ")"
emitSigDef RAxiomDef        = "RAxiomDef"

emitDefEntry :: RawDefEntry -> String
emitDefEntry (MkRawDefEntry nm q ty body) =
  "MkRawDefEntry " <> show nm <> " " <> emitQty q <> "\n    " <> emitType ty <> "\n    " <> emitSigDef body

emitConEntry :: RawConEntry -> String
emitConEntry (MkRawConEntry nm flds ixs) =
  "MkRawConEntry " <> show nm <> " " <> emitList emitTelEntry flds <> " " <> emitList emitTerm ixs

emitDataEntry :: RawDataEntry -> String
emitDataEntry (MkRawDataEntry nm s pars ixs cons) =
  "MkRawDataEntry " <> show nm <> " " <> emitSort s
    <> "\n    " <> emitList emitTelEntry pars
    <> "\n    " <> emitList emitTelEntry ixs
    <> "\n    " <> emitList (\c -> "(" <> emitConEntry c <> ")") cons

emitRecEntry :: RawRecEntry -> String
emitRecEntry (MkRawRecEntry nm s eta coind pars flds) =
  "MkRawRecEntry " <> show nm <> " " <> emitSort s <> " " <> emitBool eta <> " " <> emitBool coind
    <> "\n    " <> emitList emitTelEntry pars
    <> "\n    " <> emitList emitTelEntry flds

emitIndentedList :: (a -> String) -> [a] -> String
emitIndentedList _ [] = "  []"
emitIndentedList f xs =
  "  ( " <> intercalate "\n  ∷ " (map (\x -> "(" <> f x <> ")") xs) <> "\n  ∷ [])"

-- | Render a complete standalone Agda certificate module for a RawSignature.
emitAgdaCert :: String -> RawSignature -> String
emitAgdaCert modName (MkRawSignature defs datas recs) = unlines
  [ "{-# OPTIONS --erasure --erase-record-parameters #-}"
  , "-- Auto-generated zero-trust Agda Core certificate."
  , "-- Verify natively with Agda (bypassing agda2hs and GHC entirely!):"
  , "--   agda " <> modName <> ".agda"
  , ""
  , "module " <> modName <> " where"
  , ""
  , "open import Agda.Core.Prelude"
  , "open import Agda.Core.Name"
  , "open import Agda.Core.Raw"
  , "open import Agda.Core.Checkers.ScopeCheck"
  , ""
  , "private"
  , "  isRight : ∀ {a b : Set} → Either a b → Bool"
  , "  isRight (Left _)  = False"
  , "  isRight (Right _) = True"
  , ""
  , "  instance"
  , "    {-# TERMINATING #-}"
  , "    fuel : Fuel"
  , "    fuel = More {{fuel}}"
  , ""
  , "rawDefsList : List RawDefEntry"
  , "rawDefsList ="
  , emitIndentedList emitDefEntry defs
  , ""
  , "rawDatasList : List RawDataEntry"
  , "rawDatasList ="
  , emitIndentedList emitDataEntry datas
  , ""
  , "rawRecsList : List RawRecEntry"
  , "rawRecsList ="
  , emitIndentedList emitRecEntry recs
  , ""
  , "rawSig : RawSignature"
  , "rawSig = MkRawSignature rawDefsList rawDatasList rawRecsList"
  , ""
  , "opaque"
  , "  unfolding ScopeThings Scoped.ScopeCheckThings"
  , ""
  , "  @0 verified : isRight (Scoped.checkRawSignature rawSig fuel) ≡ True"
  , "  verified = refl"
  ]
