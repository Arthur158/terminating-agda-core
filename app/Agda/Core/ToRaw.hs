-- | Convert a compiled PreSignature into a dense, unindexed RawSignature
--   suitable for the Agda-verified ScopeCheck boundary, independent derivation
--   verification, and native Agda certificate export.
module Agda.Core.ToRaw
  ( RawPreSig(..)
  , pruneReachable
  , buildRawSignature
  ) where

import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Numeric.Natural (Natural)

import Agda.Core.Name (Qty)
import Agda.Core.Raw
import Agda.Core.PrettyPrint (NameMap(..))
import Agda.Core.UtilsH (indexToNat)
import Agda.Core.Syntax.Term qualified as Core
import Agda.Core.Syntax.Context qualified as Core
import Agda.Core.Syntax.Signature qualified as Core
import Scope.In (Index)

data RawPreSig = RawPreSig
  { rpsDefs     :: Map Natural Core.Definition
  , rpsData     :: Map Natural Core.Datatype
  , rpsDataCons :: Map (Natural, Natural) Core.DataConstructor
  , rpsRecs     :: Map Natural Core.Record
  }

data DenseMaps = DenseMaps
  { dmDefs :: Map Natural Natural
  , dmData :: Map Natural Natural
  , dmRecs :: Map Natural Natural
  , dmNames :: NameMap
  }

lookupDenseNm :: String -> Map Natural String -> Map Natural Natural -> Index -> Either String Natural
lookupDenseNm kind nmMp mp idx =
  let k = indexToNat idx
  in case Map.lookup k mp of
       Just dense -> Right dense
       Nothing    -> Left $ "unresolved " <> kind <> " index " <> show k
                         <> " (" <> Map.findWithDefault "?" k nmMp <> "; likely an uncompiled dependency)"

toRawSort :: DenseMaps -> Core.Sort -> Either String RawSort
toRawSort dm (Core.STyp l)     = RSTyp <$> toRawTerm dm l
toRawSort dm (Core.SProp l)    = RSProp <$> toRawTerm dm l
toRawSort dm (Core.SSSet l)    = RSSSet <$> toRawTerm dm l
toRawSort _  (Core.SInf n)     = Right (RSInf n)
toRawSort _  (Core.SPropInf n) = Right (RSPropInf n)
toRawSort _  (Core.SSSetInf n) = Right (RSSSetInf n)

toRawTermS :: DenseMaps -> Core.TermS -> Either String [RawTerm]
toRawTermS _  Core.TSNil         = Right []
toRawTermS dm (Core.TSCons t ts) = (:) <$> toRawTerm dm t <*> toRawTermS dm ts

toRawBranches :: DenseMaps -> Core.Branches -> Either String [RawBranch]
toRawBranches _  Core.BsNil = Right []
toRawBranches dm (Core.BsCons (Core.BBranch cIdx _ body) rest) = do
  b' <- toRawTerm dm body
  bs' <- toRawBranches dm rest
  Right (RBBranch (indexToNat cIdx) b' : bs')
toRawBranches dm (Core.BsCons (Core.BAbsurd cIdx _) rest) = do
  bs' <- toRawBranches dm rest
  Right (RBAbsurd (indexToNat cIdx) : bs')

toRawType :: DenseMaps -> Core.Type -> Either String RawType
toRawType dm (Core.El s t) = REl <$> toRawSort dm s <*> toRawTerm dm t

toRawTel :: DenseMaps -> Core.Telescope -> Either String [(Qty, RawType)]
toRawTel _  Core.EmptyTel          = Right []
toRawTel dm (Core.ExtendTel q a t) = (\a' t' -> (q, a') : t') <$> toRawType dm a <*> toRawTel dm t

toRawTerm :: DenseMaps -> Core.Term -> Either String RawTerm
toRawTerm _  (Core.TVar x)             = Right (RVar (indexToNat x))
toRawTerm dm (Core.TDef f)             = RDef <$> lookupDenseNm "definition" (nameDefs (dmNames dm)) (dmDefs dm) f
toRawTerm dm (Core.TData d ps is)      = RData <$> lookupDenseNm "datatype" (nameData (dmNames dm)) (dmData dm) d <*> toRawTermS dm ps <*> toRawTermS dm is
toRawTerm dm (Core.TRec r ps)          = RRec <$> lookupDenseNm "record" (nameRecs (dmNames dm)) (dmRecs dm) r <*> toRawTermS dm ps
toRawTerm dm (Core.TDataCon d c us)    = RDataCon <$> lookupDenseNm "datatype" (nameData (dmNames dm)) (dmData dm) d <*> pure (indexToNat c) <*> toRawTermS dm us
toRawTerm dm (Core.TRecCon r us)       = RRecCon <$> lookupDenseNm "record" (nameRecs (dmNames dm)) (dmRecs dm) r <*> toRawTermS dm us
toRawTerm dm (Core.TLam body)          = RLam <$> toRawTerm dm body
toRawTerm dm (Core.TApp u v)           = RApp <$> toRawTerm dm u <*> toRawTerm dm v
toRawTerm dm (Core.TProj r u f)        = RProj <$> lookupDenseNm "record" (nameRecs (dmNames dm)) (dmRecs dm) r <*> toRawTerm dm u <*> pure (indexToNat f)
toRawTerm dm (Core.TCase d _ u bs m)   = RCase <$> lookupDenseNm "datatype" (nameData (dmNames dm)) (dmData dm) d <*> toRawTerm dm u <*> toRawBranches dm bs <*> toRawType dm m
toRawTerm dm (Core.TPi q a b)          = RPi q <$> toRawType dm a <*> toRawType dm b
toRawTerm dm (Core.TSort s)            = RSort <$> toRawSort dm s
toRawTerm _  Core.TLevel               = Right RLevel
toRawTerm _  Core.TLZero               = Right RLZero
toRawTerm dm (Core.TLSuc u)            = RLSuc <$> toRawTerm dm u
toRawTerm dm (Core.TLMax u v)          = RLMax <$> toRawTerm dm u <*> toRawTerm dm v
toRawTerm _  (Core.TPrimTy pt)         = Right (RPrimTy pt)
toRawTerm _  (Core.TLit lit)           = Right (RLit lit)
toRawTerm dm (Core.TLet u v)           = RLet <$> toRawTerm dm u <*> toRawTerm dm v
toRawTerm dm (Core.TAnn u ty)          = RAnn <$> toRawTerm dm u <*> toRawType dm ty

-- | Collect all referenced `(defKeys, dataKeys, recKeys)` inside Core AST nodes.
type Refs = (Set Natural, Set Natural, Set Natural)

emptyRefs :: Refs
emptyRefs = (Set.empty, Set.empty, Set.empty)

unionRefs :: Refs -> Refs -> Refs
unionRefs (a1, b1, c1) (a2, b2, c2) = (Set.union a1 a2, Set.union b1 b2, Set.union c1 c2)

concatRefs :: [Refs] -> Refs
concatRefs = foldr unionRefs emptyRefs

refsSort :: Core.Sort -> Refs
refsSort (Core.STyp l)  = refsTerm l
refsSort (Core.SProp l) = refsTerm l
refsSort (Core.SSSet l) = refsTerm l
refsSort _              = emptyRefs

refsTermS :: Core.TermS -> Refs
refsTermS Core.TSNil         = emptyRefs
refsTermS (Core.TSCons t ts) = unionRefs (refsTerm t) (refsTermS ts)

refsBranches :: Core.Branches -> Refs
refsBranches Core.BsNil = emptyRefs
refsBranches (Core.BsCons (Core.BBranch _ _ b) rest) = unionRefs (refsTerm b) (refsBranches rest)
refsBranches (Core.BsCons (Core.BAbsurd _ _)   rest) = refsBranches rest

refsType :: Core.Type -> Refs
refsType (Core.El s t) = unionRefs (refsSort s) (refsTerm t)

refsTel :: Core.Telescope -> Refs
refsTel Core.EmptyTel          = emptyRefs
refsTel (Core.ExtendTel _ a t) = unionRefs (refsType a) (refsTel t)

refsTerm :: Core.Term -> Refs
refsTerm (Core.TVar _)             = emptyRefs
refsTerm (Core.TDef f)             = (Set.singleton (indexToNat f), Set.empty, Set.empty)
refsTerm (Core.TData d ps is)      = concatRefs [(Set.empty, Set.singleton (indexToNat d), Set.empty), refsTermS ps, refsTermS is]
refsTerm (Core.TRec r ps)          = unionRefs (Set.empty, Set.empty, Set.singleton (indexToNat r)) (refsTermS ps)
refsTerm (Core.TDataCon d _ us)    = unionRefs (Set.empty, Set.singleton (indexToNat d), Set.empty) (refsTermS us)
refsTerm (Core.TRecCon r us)       = unionRefs (Set.empty, Set.empty, Set.singleton (indexToNat r)) (refsTermS us)
refsTerm (Core.TLam b)             = refsTerm b
refsTerm (Core.TApp u v)           = unionRefs (refsTerm u) (refsTerm v)
refsTerm (Core.TProj r u _)        = unionRefs (Set.empty, Set.empty, Set.singleton (indexToNat r)) (refsTerm u)
refsTerm (Core.TCase d _ u bs m)   = concatRefs [(Set.empty, Set.singleton (indexToNat d), Set.empty), refsTerm u, refsBranches bs, refsType m]
refsTerm (Core.TPi _ a b)          = unionRefs (refsType a) (refsType b)
refsTerm (Core.TSort s)            = refsSort s
refsTerm Core.TLevel               = emptyRefs
refsTerm Core.TLZero               = emptyRefs
refsTerm (Core.TLSuc u)            = refsTerm u
refsTerm (Core.TLMax u v)          = unionRefs (refsTerm u) (refsTerm v)
refsTerm (Core.TPrimTy _)          = emptyRefs
refsTerm (Core.TLit _)             = emptyRefs
refsTerm (Core.TLet u v)           = unionRefs (refsTerm u) (refsTerm v)
refsTerm (Core.TAnn u ty)          = unionRefs (refsTerm u) (refsType ty)

-- | Restrict a `RawPreSig` to the exact transitive dependency closure of the
--   given root sets `(rootDefs, rootData, rootRecs)` (100% sound: any uncompiled
--   dependency still referenced by the closure is caught by `buildRawSignature`).
pruneReachable :: Set Natural -> Set Natural -> Set Natural -> RawPreSig -> RawPreSig
pruneReachable rDefs rData rRecs rps@RawPreSig{..} =
  let (visDefs, visData, visRecs) = go (Set.empty, Set.empty, Set.empty) (rDefs, rData, rRecs)
  in RawPreSig
       { rpsDefs     = Map.restrictKeys rpsDefs visDefs
       , rpsData     = Map.restrictKeys rpsData visData
       , rpsDataCons = Map.filterWithKey (\(dKey, _) _ -> Set.member dKey visData) rpsDataCons
       , rpsRecs     = Map.restrictKeys rpsRecs visRecs
       }
  where
    go vis@(vD, vT, vR) (qD, qT, qR)
      | Set.null newD && Set.null newT && Set.null newR = vis
      | otherwise =
          let vis' = (Set.union vD newD, Set.union vT newT, Set.union vR newR)
              refsD = concatRefs
                [ case Map.lookup k rpsDefs of
                    Nothing -> emptyRefs
                    Just Core.Definition{..} -> unionRefs (refsType defType) $ case theDef of
                      Core.FunctionDefn b -> refsTerm b
                      _                   -> emptyRefs
                | k <- Set.toList newD
                ]
              refsT = concatRefs
                [ case Map.lookup k rpsData of
                    Nothing -> emptyRefs
                    Just Core.Datatype{..} -> concatRefs $
                      [ refsSort dataSort, refsTel dataParTel, refsTel dataIxTel ]
                      ++ [ case Map.lookup (k, indexToNat cIdx) rpsDataCons of
                             Nothing -> emptyRefs
                             Just Core.DataConstructor{..} -> unionRefs (refsTel conIndTel) (refsTermS conIx)
                         | cIdx <- dataConstructors
                         ]
                | k <- Set.toList newT
                ]
              refsR = concatRefs
                [ case Map.lookup k rpsRecs of
                    Nothing -> emptyRefs
                    Just Core.Record{..} -> concatRefs [refsSort recSort, refsTel recParTel, refsTel recConArgTel]
                | k <- Set.toList newR
                ]
          in go vis' (concatRefs [refsD, refsT, refsR])
      where
        newD = Set.difference qD vD
        newT = Set.difference qT vT
        newR = Set.difference qR vR

-- | Build a dense, self-contained RawSignature from all successfully compiled declarations.
buildRawSignature :: NameMap -> RawPreSig -> Either String RawSignature
buildRawSignature nm RawPreSig{..} = do
  let defEntries  = Map.toAscList rpsDefs
      dataEntries = Map.toAscList rpsData
      recEntries  = Map.toAscList rpsRecs
      dm = DenseMaps
        { dmDefs  = Map.fromList (zip (map fst defEntries)  [0..])
        , dmData  = Map.fromList (zip (map fst dataEntries) [0..])
        , dmRecs  = Map.fromList (zip (map fst recEntries)  [0..])
        , dmNames = nm
        }

  rawDefList <- traverse (\(_, Core.Definition{..}) -> do
    rTy <- toRawType dm defType
    rBody <- case theDef of
      Core.FunctionDefn body -> RFunctionDef <$> toRawTerm dm body
      Core.AxiomDefn         -> Right RAxiomDef
      _                      -> Left $ "unexpected non-function/axiom in preSigDefs: " <> defName
    Right (MkRawDefEntry defName defQty rTy rBody)
    ) defEntries

  rawDataList <- traverse (\(dKey, Core.Datatype{..}) -> do
    let dName = Map.findWithDefault ("D" <> show dKey) dKey (nameData nm)
    rPars <- toRawTel dm dataParTel
    rIxs  <- toRawTel dm dataIxTel
    rCons <- traverse (\cIdx -> do
      let cKey = indexToNat cIdx
          cName = Map.findWithDefault ("C" <> show cKey) (dKey, cKey) (nameCons nm)
      case Map.lookup (dKey, cKey) rpsDataCons of
        Nothing -> Left $ "missing compiled constructor " <> cName <> " of datatype " <> dName
        Just Core.DataConstructor{..} -> do
          rFields <- toRawTel dm conIndTel
          rIx     <- toRawTermS dm conIx
          Right (MkRawConEntry cName rFields rIx)
      ) dataConstructors
    rSort <- toRawSort dm dataSort
    Right (MkRawDataEntry dName rSort rPars rIxs rCons)
    ) dataEntries

  rawRecList <- traverse (\(rKey, Core.Record{..}) -> do
    let rName = Map.findWithDefault ("R" <> show rKey) rKey (nameRecs nm)
    rSort   <- toRawSort dm recSort
    rPars   <- toRawTel dm recParTel
    rFields <- toRawTel dm recConArgTel
    Right (MkRawRecEntry rName rSort recEta recCoinductive rPars rFields)
    ) recEntries

  Right (MkRawSignature rawDefList rawDataList rawRecList)
