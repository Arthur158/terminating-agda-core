{-# LANGUAGE StandaloneDeriving #-}
{-# OPTIONS_GHC -Wno-orphans #-}
-- | Independent Minimal Derivation Verifier (Translation Validation for agda2hs).
--
--   This module does NOT import or call any agda2hs-compiled checker (`TypeCheck`,
--   `Converter`, `Positivity`, `WellFormed`, `ScopeCheck`, `Reduce`, `Substitute`,
--   `Weakening`). Instead, it implements a small, self-contained, textbook validator
--   directly over `RawSignature` and checks EVERY inference rule in the derivation
--   trees (`WfFullSignature`, `TyTerm`, `ConvType`, `ConvTerm`, `ConvNeutral`,
--   `SPType`, `NoOcc`, `SortLeq`) produced by the agda2hs-compiled kernel!
--
--   If agda2hs ever miscompiles a check (e.g., drops a universe check, skips a case
--   branch, or mangles a de Bruijn index), this independent validator catches it.
module Agda.Core.Verify
  ( verifyFullSignature
  , verifyErasedSignature
  , verifySPType
  ) where

import Control.Monad (unless)
import Numeric.Natural (Natural)

import Agda.Core.Name (PosRanks(..), PrimType(..), Qty(..), litType, eqPrimType, eqLit)
import Agda.Core.Raw
import Scope.In (Index(..))
import Agda.Core.Rules.Conversion qualified as C
import Agda.Core.Rules.Unification qualified as U
import Agda.Core.Rules.Typing qualified as T
import Agda.Core.Rules.Positivity qualified as P
import Agda.Core.Rules.Termination qualified as TM
import Agda.Core.Rules.WellFormed qualified as W
import Agda.Core.Rules.Erasure qualified as ER
import Agda.Core.Syntax.Erased qualified as E
import Agda.Core.Checkers.ScopeCheck qualified as SC

deriving instance Eq RawSort
deriving instance Eq RawBranch
deriving instance Eq RawTerm
deriving instance Eq RawType

indexToNat :: Index -> Natural
indexToNat Zero    = 0
indexToNat (Suc k) = 1 + indexToNat k

-- | Independent context entry (assumption or local let-definition)
data VEntry
  = VVar RawType
  | VLet RawTerm RawType
  deriving (Eq, Show)

type VCtx = [VEntry]   -- head = de Bruijn index 0

type VResult = Either String

-- | Safe 0-based list lookup
at :: String -> [a] -> Natural -> VResult a
at label xs n = go xs n
  where
    go []     _ = Left $ "[Verify] " <> label <> " index out of bounds: " <> show n
    go (y:_)  0 = Right y
    go (_:ys) k = go ys (k - 1)

shiftSortS :: RawSignature -> Natural -> Natural -> RawSort -> RawSort
shiftSortS sig d c (RSTyp l)     = RSTyp (shiftTermS sig d c l)
shiftSortS sig d c (RSProp l)    = RSProp (shiftTermS sig d c l)
shiftSortS sig d c (RSSSet l)    = RSSSet (shiftTermS sig d c l)
shiftSortS _   _ _ (RSInf n)     = RSInf n
shiftSortS _   _ _ (RSPropInf n) = RSPropInf n
shiftSortS _   _ _ (RSSSetInf n) = RSSSetInf n

-- | Signature-aware shifting (correctly shifts under RCase index/field binders!)
shiftTermS :: RawSignature -> Natural -> Natural -> RawTerm -> RawTerm
shiftTermS _   0 _ t = t
shiftTermS sig d c t = case t of
  RVar k           -> RVar (if k >= c then k + d else k)
  RDef f           -> RDef f
  RData dn ps is   -> RData dn (map (shiftTermS sig d c) ps) (map (shiftTermS sig d c) is)
  RRec rn ps       -> RRec rn (map (shiftTermS sig d c) ps)
  RDataCon dn cn u -> RDataCon dn cn (map (shiftTermS sig d c) u)
  RRecCon rn u     -> RRecCon rn (map (shiftTermS sig d c) u)
  RLam b           -> RLam (shiftTermS sig d (c + 1) b)
  RApp u v         -> RApp (shiftTermS sig d c u) (shiftTermS sig d c v)
  RProj rn u f     -> RProj rn (shiftTermS sig d c u) f
  RCase dn u bs m  ->
    let (ixAr, conArs) = case at "data" (rawDatas sig) dn of
          Right dt -> (fromIntegral (length (rawDataIxs dt)), map (fromIntegral . length . rawConFields) (rawDataCons dt))
          Left _   -> (0, repeat 0)
        shiftBr (RBBranch cn b) ar = RBBranch cn (shiftTermS sig d (c + ar) b)
        shiftBr (RBAbsurd cn)   _  = RBAbsurd cn
    in RCase dn (shiftTermS sig d c u) (zipWith shiftBr bs conArs) (shiftTypeS sig d (c + ixAr + 1) m)
  RPi q a b        -> RPi q (shiftTypeS sig d c a) (shiftTypeS sig d (c + 1) b)
  RSort s          -> RSort (shiftSortS sig d c s)
  RLevel           -> RLevel
  RLZero           -> RLZero
  RLSuc u          -> RLSuc (shiftTermS sig d c u)
  RLMax u v        -> RLMax (shiftTermS sig d c u) (shiftTermS sig d c v)
  RPrimTy pt       -> RPrimTy pt
  RLit lit         -> RLit lit
  RLet u v         -> RLet (shiftTermS sig d c u) (shiftTermS sig d (c + 1) v)
  RAnn u a         -> RAnn (shiftTermS sig d c u) (shiftTypeS sig d c a)

shiftTypeS :: RawSignature -> Natural -> Natural -> RawType -> RawType
shiftTypeS sig d c (REl s t) = REl (shiftSortS sig d c s) (shiftTermS sig d c t)

substManySort :: RawSignature -> [RawTerm] -> Natural -> RawSort -> RawSort
substManySort sig subs depth (RSTyp l)     = RSTyp (substMany sig subs depth l)
substManySort sig subs depth (RSProp l)    = RSProp (substMany sig subs depth l)
substManySort sig subs depth (RSSSet l)    = RSSSet (substMany sig subs depth l)
substManySort _   _    _     (RSInf n)     = RSInf n
substManySort _   _    _     (RSPropInf n) = RSPropInf n
substManySort _   _    _     (RSSSetInf n) = RSSSetInf n

-- | Independent parallel substitution: substitute variable `k` with `sub !! k`,
--   or shift down by `length sub` if `k >= length sub`.
substMany :: RawSignature -> [RawTerm] -> Natural -> RawTerm -> RawTerm
substMany sig subs depth t = case t of
  RVar k
    | k < depth -> RVar k
    | let rel = k - depth
    , rel < fromIntegral (length subs) ->
        shiftTermS sig depth 0 (subs !! fromIntegral rel)
    | otherwise -> RVar (k - fromIntegral (length subs))
  RDef f           -> RDef f
  RData dn ps is   -> RData dn (map (substMany sig subs depth) ps) (map (substMany sig subs depth) is)
  RRec rn ps       -> RRec rn (map (substMany sig subs depth) ps)
  RDataCon dn cn u -> RDataCon dn cn (map (substMany sig subs depth) u)
  RRecCon rn u     -> RRecCon rn (map (substMany sig subs depth) u)
  RLam b           -> RLam (substMany sig subs (depth + 1) b)
  RApp u v         -> RApp (substMany sig subs depth u) (substMany sig subs depth v)
  RProj rn u f     -> RProj rn (substMany sig subs depth u) f
  RCase dn u bs m  ->
    let (ixAr, conArs) = case at "data" (rawDatas sig) dn of
          Right dt -> (fromIntegral (length (rawDataIxs dt)), map (fromIntegral . length . rawConFields) (rawDataCons dt))
          Left _   -> (0, repeat 0)
        subBr (RBBranch cn b) ar = RBBranch cn (substMany sig subs (depth + ar) b)
        subBr (RBAbsurd cn)   _  = RBAbsurd cn
    in RCase dn (substMany sig subs depth u) (zipWith subBr bs conArs) (substManyType sig subs (depth + ixAr + 1) m)
  RPi q a b        -> RPi q (substManyType sig subs depth a) (substManyType sig subs (depth + 1) b)
  RSort s          -> RSort (substManySort sig subs depth s)
  RLevel           -> RLevel
  RLZero           -> RLZero
  RLSuc u          -> RLSuc (substMany sig subs depth u)
  RLMax u v        -> RLMax (substMany sig subs depth u) (substMany sig subs depth v)
  RPrimTy pt       -> RPrimTy pt
  RLit lit         -> RLit lit
  RLet u v         -> RLet (substMany sig subs depth u) (substMany sig subs (depth + 1) v)
  RAnn u a         -> RAnn (substMany sig subs depth u) (substManyType sig subs depth a)

substManyType :: RawSignature -> [RawTerm] -> Natural -> RawType -> RawType
substManyType sig subs depth (REl s t) = REl (substManySort sig subs depth s) (substMany sig subs depth t)

substTop1 :: RawSignature -> RawTerm -> RawType -> RawType
substTop1 sig u = substManyType sig [u] 0

substTop1Term :: RawSignature -> RawTerm -> RawTerm -> RawTerm
substTop1Term sig u = substMany sig [u] 0

substTel :: RawSignature -> [RawTerm] -> [RawType] -> [RawType]
substTel sig subs = go 0
  where
    go _ []       = []
    go d (a : as) = substManyType sig subs d a : go (d + 1) as

-- | Instantiate a closed telescope/term/sort with arguments `[a_0, a_1, ..., a_{k-1}]`
--   where `a_0` is outermost (index k-1) and `a_{k-1}` is innermost (index 0).
telTys :: [(Qty, RawType)] -> [RawType]
telTys = map snd

telQtysV :: [(Qty, RawType)] -> [Qty]
telQtysV = map fst

instTel :: RawSignature -> [RawTerm] -> [(Qty, RawType)] -> [RawType]
instTel sig args = substTel sig (reverse args) . telTys

instTerm :: RawSignature -> [RawTerm] -> RawTerm -> RawTerm
instTerm sig args = substMany sig (reverse args) 0

instSort :: RawSignature -> [RawTerm] -> RawSort -> RawSort
instSort sig args = substManySort sig (reverse args) 0

-- | Independent context lookup
lookupCtxVar :: RawSignature -> VCtx -> Natural -> VResult RawType
lookupCtxVar sig ctx k = go 1 ctx k
  where
    go _ [] _ = Left $ "[Verify] var out of scope: " <> show k
    go sh (VVar a : _)   0 = Right (shiftTypeS sig sh 0 a)
    go sh (VLet _ a : _) 0 = Right (shiftTypeS sig sh 0 a)
    go sh (_ : rest)     n = go (sh + 1) rest (n - 1)

lookupCtxLet :: RawSignature -> VCtx -> Natural -> Maybe RawTerm
lookupCtxLet sig ctx k = go 1 ctx k
  where
    go _ [] _ = Nothing
    go _  (VVar _ : _)   0 = Nothing
    go sh (VLet u _ : _) 0 = Just (shiftTermS sig sh 0 u)
    go sh (_ : rest)     n = go (sh + 1) rest (n - 1)

-- | Independent single-step / WHNF evaluator (fuel-bounded, independent of Agda.Core.Reduce!)
whnf :: RawSignature -> VCtx -> Int -> RawTerm -> VResult RawTerm
whnf _   _   0 _ = Left "[Verify] WHNF fuel exhausted"
whnf sig ctx fl t = case t of
  RVar k -> case lookupCtxLet sig ctx k of
    Just u  -> whnf sig ctx (fl - 1) u
    Nothing -> Right (RVar k)
  RDef f -> do
    entry <- at "def" (rawDefs sig) f
    case rawDefBody entry of
      RFunctionDef body -> whnf sig ctx (fl - 1) (shiftTermS sig (fromIntegral (length ctx)) 0 body)
      RAxiomDef         -> Right (RDef f)
  RAnn u _ -> whnf sig ctx (fl - 1) u
  RLet u v -> whnf sig ctx (fl - 1) (substTop1Term sig u v)
  RApp u v -> do
    u' <- whnf sig ctx (fl - 1) u
    case u' of
      RLam body -> whnf sig ctx (fl - 1) (substTop1Term sig v body)
      _         -> Right (RApp u' v)
  RProj rn u fld -> do
    u' <- whnf sig ctx (fl - 1) u
    case u' of
      RRecCon rn' args | rn' == rn -> do
        arg <- at "record field" args fld
        whnf sig ctx (fl - 1) arg
      _ -> Right (RProj rn u' fld)
  RCase dn u bs m -> do
    u' <- whnf sig ctx (fl - 1) u
    case u' of
      RDataCon dn' cn args | dn' == dn -> do
        at "case branch" bs cn >>= \case
          RBBranch cn' body -> do
            unless (cn' == cn) $ Left "[Verify] case branch constructor mismatch"
            whnf sig ctx (fl - 1) (substMany sig (reverse args) 0 body)
          RBAbsurd _ -> Right (RCase dn u' bs m)
      _ -> Right (RCase dn u' bs m)
  _ -> Right t

defaultWhnfFuel :: Int
defaultWhnfFuel = 100000

-- | Helpers matching Typing.agda / Signature.agda / Strengthening.agda
levelSortV :: RawSort
levelSortV = RSTyp RLZero

levelTypeV :: RawType
levelTypeV = REl levelSortV RLevel

isPropSortV :: RawSort -> Bool
isPropSortV (RSProp _)    = True
isPropSortV (RSPropInf _) = True
isPropSortV _             = False

isStrictSortV :: RawSort -> Bool
isStrictSortV (RSSSet _)    = True
isStrictSortV (RSSSetInf _) = True
isStrictSortV _             = False

allBranchesAbsurdV :: [RawBranch] -> Bool
allBranchesAbsurdV = all (\case RBAbsurd _ -> True; RBBranch _ _ -> False)

propElimOkV :: RawSort -> RawSort -> [RawBranch] -> Bool
propElimOkV ds ms bs = not (isPropSortV ds) || isPropSortV ms || allBranchesAbsurdV bs

propProjOkV :: RawSort -> RawSort -> Bool
propProjOkV rs fs = not (isPropSortV rs) || isPropSortV fs

funSortV :: RawSort -> RawSort -> RawSort
funSortV (RSTyp a)     (RSTyp b)     = RSTyp (RLMax a b)
funSortV (RSProp a)    (RSTyp b)     = RSTyp (RLMax a b)
funSortV (RSTyp a)     (RSProp b)    = RSProp (RLMax a b)
funSortV (RSProp a)    (RSProp b)    = RSProp (RLMax a b)
funSortV (RSSSet a)    (RSTyp b)     = RSSSet (RLMax a b)
funSortV (RSSSet a)    (RSProp b)    = RSSSet (RLMax a b)
funSortV (RSSSet a)    (RSSSet b)    = RSSSet (RLMax a b)
funSortV (RSTyp a)     (RSSSet b)    = RSSSet (RLMax a b)
funSortV (RSProp a)    (RSSSet b)    = RSSSet (RLMax a b)
funSortV (RSInf m)     (RSInf n)     = RSInf (max m n)
funSortV (RSPropInf m) (RSInf n)     = RSInf (max m n)
funSortV (RSInf m)     (RSPropInf n) = RSPropInf (max m n)
funSortV (RSPropInf m) (RSPropInf n) = RSPropInf (max m n)
funSortV (RSSSetInf m) (RSInf n)     = RSSSetInf (max m n)
funSortV (RSSSetInf m) (RSPropInf n) = RSSSetInf (max m n)
funSortV (RSSSetInf m) (RSSSetInf n) = RSSSetInf (max m n)
funSortV (RSInf m)     (RSSSetInf n) = RSSSetInf (max m n)
funSortV (RSPropInf m) (RSSSetInf n) = RSSSetInf (max m n)
funSortV (RSInf m)     (RSTyp _)     = RSInf m
funSortV (RSInf m)     (RSProp _)    = RSPropInf m
funSortV (RSInf m)     (RSSSet _)    = RSSSetInf m
funSortV (RSPropInf m) (RSTyp _)     = RSInf m
funSortV (RSPropInf m) (RSProp _)    = RSPropInf m
funSortV (RSPropInf m) (RSSSet _)    = RSSSetInf m
funSortV (RSSSetInf m) (RSTyp _)     = RSSSetInf m
funSortV (RSSSetInf m) (RSProp _)    = RSSSetInf m
funSortV (RSSSetInf m) (RSSSet _)    = RSSSetInf m
funSortV (RSTyp _)     (RSInf n)     = RSInf n
funSortV (RSProp _)    (RSInf n)     = RSInf n
funSortV (RSSSet _)    (RSInf n)     = RSSSetInf n
funSortV (RSTyp _)     (RSPropInf n) = RSPropInf n
funSortV (RSProp _)    (RSPropInf n) = RSPropInf n
funSortV (RSSSet _)    (RSPropInf n) = RSSSetInf n
funSortV (RSTyp _)     (RSSSetInf n) = RSSSetInf n
funSortV (RSProp _)    (RSSSetInf n) = RSSSetInf n
funSortV (RSSSet _)    (RSSSetInf n) = RSSSetInf n

piSortV :: RawSignature -> RawSort -> RawSort -> RawSort
piSortV sig k l = case strengthenDropSortV sig 1 0 l of
  Right l' -> funSortV k l'
  Left _   -> if isStrictSortV l then funSortV k (RSSSetInf 0)
              else if isPropSortV l then funSortV k (RSPropInf 0)
              else funSortV k (RSInf 0)

sucSortV :: RawSort -> RawSort
sucSortV (RSTyp a)     = RSTyp (RLSuc a)
sucSortV (RSProp a)    = RSTyp (RLSuc a)
sucSortV (RSSSet a)    = RSSSet (RLSuc a)
sucSortV (RSInf n)     = RSInf (n + 1)
sucSortV (RSPropInf n) = RSInf (n + 1)
sucSortV (RSSSetInf n) = RSSSetInf (n + 1)

sortTypeV :: RawSort -> RawType
sortTypeV s = REl (sucSortV s) (RSort s)

varRepeat :: Natural -> [RawTerm]
varRepeat 0 = []
varRepeat n = [ RVar (n - 1 - i) | i <- [0 .. n - 1] ]

projTypeAt :: RawSignature -> Natural -> RawRecEntry -> [RawTerm] -> RawTerm -> Natural -> VResult RawType
projTypeAt sig rn recE pars recTerm fIdx = go (instTel sig pars (rawRecFields recE)) 0 []
  where
    go [] _ _ = Left "[Verify] projection field index out of bounds"
    go (a : rest) cur prevArgs
      | cur == fIdx = Right (substManyType sig prevArgs 0 a)
      | otherwise   = go rest (cur + 1) (RProj rn recTerm cur : prevArgs)

addCtxTel :: VCtx -> [RawType] -> VCtx
addCtxTel = foldl (\c a -> VVar a : c)

-- | Independent verification of Max-Plus LevelLeq (`Γ ⊢ u + k ≤ˡ v`)
verifyLevelLeq :: RawSignature -> VCtx -> RawTerm -> Natural -> RawTerm -> C.LevelLeq -> VResult ()
verifyLevelLeq _   _   u 0 v C.LLRefl =
  unless (u == v) $ Left $ "[Verify] LLRefl mismatch: " <> show u <> " vs " <> show v
verifyLevelLeq _   _   RLZero 0 _ C.LLZero = Right ()
verifyLevelLeq sig ctx (RLSuc u) k v (C.LLSucL d) =
  verifyLevelLeq sig ctx u (k + 1) v d
verifyLevelLeq sig ctx u k (RLSuc v) (C.LLSucR d) =
  verifyLevelLeq sig ctx u k v d
verifyLevelLeq sig ctx u k (RLSuc v) (C.LLSucBoth d) | k > 0 =
  verifyLevelLeq sig ctx u (k - 1) v d
verifyLevelLeq sig ctx (RLMax u1 u2) k w (C.LLMaxL d1 d2) = do
  verifyLevelLeq sig ctx u1 k w d1
  verifyLevelLeq sig ctx u2 k w d2
verifyLevelLeq sig ctx u k (RLMax v1 _) (C.LLMaxR1 d) =
  verifyLevelLeq sig ctx u k v1 d
verifyLevelLeq sig ctx u k (RLMax _ v2) (C.LLMaxR2 d) =
  verifyLevelLeq sig ctx u k v2 d
verifyLevelLeq sig ctx u k v (C.LLRedL d) = do
  u' <- whnf sig ctx defaultWhnfFuel u
  verifyLevelLeq sig ctx u' k v d
verifyLevelLeq sig ctx u k v (C.LLRedR d) = do
  v' <- whnf sig ctx defaultWhnfFuel v
  verifyLevelLeq sig ctx u k v' d
verifyLevelLeq sig ctx u 0 v (C.LLNeu cn) = do
  _ <- verifyConvNeutral sig ctx u v cn
  Right ()
verifyLevelLeq _ _ u k v _ =
  Left $ "[Verify] LevelLeq rule mismatch on " <> show u <> " + " <> show k <> " <= " <> show v

-- Replay the level proof even if conversion discarded its redexes.
-- Infinite sorts have no level expression and carry the trivial zero.
annotationLevelV :: RawSort -> RawTerm
annotationLevelV (RSTyp l) = l
annotationLevelV (RSProp l) = l
annotationLevelV (RSSSet l) = l
annotationLevelV (RSInf _) = RLZero
annotationLevelV (RSPropInf _) = RLZero
annotationLevelV (RSSSetInf _) = RLZero

-- | Independent verification of WfSort
verifyWfSort :: RawSignature -> VCtx -> RawSort -> W.WfSort -> VResult ()
verifyWfSort sig ctx (RSTyp l)     (W.WfSortTyp dl)  = verifyTyTermWithConv sig ctx l levelTypeV dl
verifyWfSort sig ctx (RSProp l)    (W.WfSortProp dl) = verifyTyTermWithConv sig ctx l levelTypeV dl
verifyWfSort sig ctx (RSSSet l)    (W.WfSortSSet dl) = verifyTyTermWithConv sig ctx l levelTypeV dl
verifyWfSort _   _   (RSInf _)     W.WfSortInf       = Right ()
verifyWfSort _   _   (RSPropInf _) W.WfSortPropInf   = Right ()
verifyWfSort _   _   (RSSSetInf _) W.WfSortSSetInf   = Right ()
verifyWfSort _   _   s             _                 =
  Left $ "[Verify] WfSort mismatch on " <> show s

-- | Independent verification of SortLeq
verifySortLeq :: RawSignature -> VCtx -> RawSort -> RawSort -> W.SortLeq -> VResult ()
verifySortLeq sig ctx (RSTyp u)     (RSTyp v)     (W.SLeqTyp leq)      = verifyLevelLeq sig ctx u 0 v leq
verifySortLeq sig ctx (RSProp u)    (RSTyp v)     (W.SLeqPropTyp leq)  = verifyLevelLeq sig ctx u 0 v leq
verifySortLeq sig ctx (RSTyp u)     (RSProp v)    (W.SLeqTypProp leq)  = verifyLevelLeq sig ctx u 0 v leq
verifySortLeq sig ctx (RSProp u)    (RSProp v)    (W.SLeqProp leq)     = verifyLevelLeq sig ctx u 0 v leq
verifySortLeq sig ctx (RSTyp u)     (RSSSet v)    (W.SLeqTypSSet leq)  = verifyLevelLeq sig ctx u 0 v leq
verifySortLeq sig ctx (RSProp u)    (RSSSet v)    (W.SLeqPropSSet leq) = verifyLevelLeq sig ctx u 0 v leq
verifySortLeq sig ctx (RSSSet u)    (RSSSet v)    (W.SLeqSSet leq)     = verifyLevelLeq sig ctx u 0 v leq
verifySortLeq _   _   (RSTyp _)     (RSInf _)     W.SLeqTypInf         = Right ()
verifySortLeq _   _   (RSProp _)    (RSInf _)     W.SLeqPropInf1       = Right ()
verifySortLeq _   _   (RSTyp _)     (RSPropInf _) W.SLeqTypPInf        = Right ()
verifySortLeq _   _   (RSProp _)    (RSPropInf _) W.SLeqPropPInf       = Right ()
verifySortLeq _   _   (RSTyp _)     (RSSSetInf _) W.SLeqTypSInf        = Right ()
verifySortLeq _   _   (RSProp _)    (RSSSetInf _) W.SLeqPropSInf       = Right ()
verifySortLeq _   _   (RSSSet _)    (RSSSetInf _) W.SLeqSSetSInf       = Right ()
verifySortLeq _   _   (RSInf m)     (RSInf n)     (W.SLeqInf m' n') = do
  unless (m == m' && n == n' && m <= n) $ Left $ "[Verify] SLeqInf violated: " <> show (m, n, m', n')
verifySortLeq _   _   (RSPropInf m) (RSInf n)     (W.SLeqPInfInf m' n') = do
  unless (m == m' && n == n' && m <= n) $ Left $ "[Verify] SLeqPInfInf violated: " <> show (m, n, m', n')
verifySortLeq _   _   (RSInf m)     (RSPropInf n) (W.SLeqInfPInf m' n') = do
  unless (m == m' && n == n' && m <= n) $ Left $ "[Verify] SLeqInfPInf violated: " <> show (m, n, m', n')
verifySortLeq _   _   (RSPropInf m) (RSPropInf n) (W.SLeqPInf m' n') = do
  unless (m == m' && n == n' && m <= n) $ Left $ "[Verify] SLeqPInf violated: " <> show (m, n, m', n')
verifySortLeq _   _   (RSInf m)     (RSSSetInf n) (W.SLeqInfSInf m' n') = do
  unless (m == m' && n == n' && m <= n) $ Left $ "[Verify] SLeqInfSInf violated: " <> show (m, n, m', n')
verifySortLeq _   _   (RSPropInf m) (RSSSetInf n) (W.SLeqPInfSInf m' n') = do
  unless (m == m' && n == n' && m <= n) $ Left $ "[Verify] SLeqPInfSInf violated: " <> show (m, n, m', n')
verifySortLeq _   _   (RSSSetInf m) (RSSSetInf n) (W.SLeqSSetInf m' n') = do
  unless (m == m' && n == n' && m <= n) $ Left $ "[Verify] SLeqSSetInf violated: " <> show (m, n, m', n')
verifySortLeq _ _ s1 s2 _ =
  Left $ "[Verify] SortLeq rule mismatch on " <> show s1 <> " <= " <> show s2

-- | Independent verification of ConvSort
verifyConvSort :: RawSignature -> VCtx -> RawSort -> RawSort -> C.ConvSort -> VResult ()
verifyConvSort _   _   s1 s2 C.CSortRefl =
  unless (s1 == s2) $ Left $ "[Verify] CSortRefl mismatch: " <> show s1 <> " vs " <> show s2
verifyConvSort sig ctx (RSTyp u) (RSTyp v) (C.CSortTyp leq1 leq2) = do
  verifyLevelLeq sig ctx u 0 v leq1
  verifyLevelLeq sig ctx v 0 u leq2
verifyConvSort sig ctx (RSProp u) (RSProp v) (C.CSortProp leq1 leq2) = do
  verifyLevelLeq sig ctx u 0 v leq1
  verifyLevelLeq sig ctx v 0 u leq2
verifyConvSort sig ctx (RSSSet u) (RSSSet v) (C.CSortSSet leq1 leq2) = do
  verifyLevelLeq sig ctx u 0 v leq1
  verifyLevelLeq sig ctx v 0 u leq2
verifyConvSort _   _   (RSInf m) (RSInf n) (C.CSortInf m' n') = do
  unless (m == m' && n == n' && m == n) $
    Left $ "[Verify] CSortInf mismatch: " <> show (m, n, m', n')
verifyConvSort _   _   (RSPropInf m) (RSPropInf n) (C.CSortPropInf m' n') = do
  unless (m == m' && n == n' && m == n) $
    Left $ "[Verify] CSortPropInf mismatch: " <> show (m, n, m', n')
verifyConvSort _   _   (RSSSetInf m) (RSSSetInf n) (C.CSortSSetInf m' n') = do
  unless (m == m' && n == n' && m == n) $
    Left $ "[Verify] CSortSSetInf mismatch: " <> show (m, n, m', n')
verifyConvSort _ _ s1 s2 _ =
  Left $ "[Verify] ConvSort rule mismatch on " <> show s1 <> " vs " <> show s2

-- | Independent verification of ConvType
verifyConvType :: RawSignature -> VCtx -> RawType -> RawType -> C.ConvType -> VResult ()
verifyConvType _   _   a b C.CTypeRefl =
  unless (a == b) $ Left "[Verify] CTypeRefl on unequal types"
verifyConvType sig ctx (REl sa ta) (REl sb tb) (C.CType cs ct) = do
  verifyConvSort sig ctx sa sb cs
  verifyConvTypeTerm sig ctx ta tb ct

verifyConvTypeTerm :: RawSignature -> VCtx -> RawTerm -> RawTerm -> C.ConvTypeTerm -> VResult ()
verifyConvTypeTerm _   _   u v C.CTRefl =
  unless (u == v) $ Left "[Verify] CTRefl on unequal type terms"
verifyConvTypeTerm sig ctx u v (C.CTRedL d) = do
  u' <- whnf sig ctx defaultWhnfFuel u
  verifyConvTypeTerm sig ctx u' v d
verifyConvTypeTerm sig ctx u v (C.CTRedR d) = do
  v' <- whnf sig ctx defaultWhnfFuel v
  verifyConvTypeTerm sig ctx u v' d
verifyConvTypeTerm sig ctx (RSort k) (RSort l) (C.CTSort cs) =
  verifyConvSort sig ctx k l cs
verifyConvTypeTerm _   _   RLevel RLevel C.CTLevel = Right ()
verifyConvTypeTerm _   _   (RPrimTy pt1) (RPrimTy pt2) (C.CTPrimTy pt1' pt2') =
  unless (pt1 == pt1' && pt2 == pt2' && eqPrimType pt1 pt2) $
    Left "[Verify] CTPrimTy mismatch"
verifyConvTypeTerm sig ctx (RPi q1 a b) (RPi q2 a' b') (C.CTPi ca cb) = do
  unless (q1 == q2) $ Left "[Verify] CTPi runtime quantity mismatch"
  verifyConvType sig ctx a a' ca
  verifyConvType sig (VVar a : ctx) b b' cb
verifyConvTypeTerm sig ctx (RData d ps is) (RData e qs ks) (C.CTData dIdx cps cis) = do
  unless (d == e && d == indexToNat dIdx) $ Left "[Verify] CTData datatype mismatch"
  dt <- at "data" (rawDatas sig) d
  verifyConvTermS sig ctx ps qs (telTys (rawDataPars dt)) cps
  verifyConvTermS sig ctx is ks (instTel sig ps (rawDataIxs dt)) cis
verifyConvTypeTerm sig ctx (RRec rn1 ps1) (RRec rn2 ps2) (C.CTRec rIdx cps) = do
  unless (rn1 == rn2 && rn1 == indexToNat rIdx) $ Left "[Verify] CTRec record mismatch"
  rt <- at "record" (rawRecs sig) rn1
  verifyConvTermS sig ctx ps1 ps2 (telTys (rawRecPars rt)) cps
verifyConvTypeTerm sig ctx u v (C.CTNeu cn) = do
  _ <- verifyConvNeutral sig ctx u v cn
  Right ()
verifyConvTypeTerm _ _ u v _ =
  Left $ "[Verify] ConvTypeTerm rule mismatch on " <> show u <> " vs " <> show v

verifyConvTerm :: RawSignature -> VCtx -> RawTerm -> RawTerm -> RawType -> C.ConvTerm -> VResult ()
verifyConvTerm _   _   u v _ C.CRefl =
  unless (u == v) $ Left "[Verify] CRefl on unequal terms"
verifyConvTerm _   _   _ _ (REl s _) C.CPropIrrel =
  unless (isPropSortV s) $ Left $ "[Verify] CPropIrrel applied to non-Prop sort: " <> show s
verifyConvTerm sig ctx u v (REl sa ta) (C.CTyRed d) = do
  ta' <- whnf sig ctx defaultWhnfFuel ta
  verifyConvTerm sig ctx u v (REl sa ta') d
verifyConvTerm sig ctx u v (REl _ (RPi _ dom cod)) (C.CFunEta d) =
  verifyConvTerm sig (VVar dom : ctx)
    (RApp (shiftTermS sig 1 0 u) (RVar 0))
    (RApp (shiftTermS sig 1 0 v) (RVar 0))
    cod d
verifyConvTerm sig ctx u v (REl _ (RRec rn pars)) (C.CRecEta rIdx _ cfields) = do
  unless (rn == indexToNat rIdx) $ Left "[Verify] CRecEta record mismatch"
  rt <- at "record" (rawRecs sig) rn
  unless (rawRecEta rt) $ Left "[Verify] CRecEta applied to non-eta record!"
  let fIdxs  = take (length (rawRecFields rt)) [0..]
      uProjs = [ RProj rn u i | i <- fIdxs ]
      vProjs = [ RProj rn v i | i <- fIdxs ]
  verifyConvTermS sig ctx uProjs vProjs (instTel sig pars (rawRecFields rt)) cfields
verifyConvTerm sig ctx u v ty (C.CRedL d) = do
  u' <- whnf sig ctx defaultWhnfFuel u
  verifyConvTerm sig ctx u' v ty d
verifyConvTerm sig ctx u v ty (C.CRedR d) = do
  v' <- whnf sig ctx defaultWhnfFuel v
  verifyConvTerm sig ctx u v' ty d
verifyConvTerm sig ctx (RDataCon d1 c1 us) (RDataCon d2 c2 vs) (REl _ (RData d pars _)) (C.CDataCon dIdx cIdx cus) = do
  unless (d1 == d && d2 == d && d == indexToNat dIdx && c1 == c2 && c1 == indexToNat cIdx) $
    Left "[Verify] CDataCon constructor mismatch"
  dt <- at "data" (rawDatas sig) d
  con <- at "constructor" (rawDataCons dt) c1
  verifyConvTermS sig ctx us vs (instTel sig pars (rawConFields con)) cus
verifyConvTerm sig ctx (RRecCon r1 us) (RRecCon r2 vs) (REl _ (RRec rn pars)) (C.CRecCon rIdx cus) = do
  unless (r1 == rn && r2 == rn && rn == indexToNat rIdx) $
    Left "[Verify] CRecCon record mismatch"
  rt <- at "record" (rawRecs sig) rn
  verifyConvTermS sig ctx us vs (instTel sig pars (rawRecFields rt)) cus
verifyConvTerm sig ctx u v (REl _ (RSort _)) (C.CTypeTerm ct) =
  verifyConvTypeTerm sig ctx u v ct
verifyConvTerm sig ctx u v (REl _ RLevel) (C.CLevel leq1 leq2) = do
  verifyLevelLeq sig ctx u 0 v leq1
  verifyLevelLeq sig ctx v 0 u leq2
verifyConvTerm _ _ (RLit l1) (RLit l2) (REl _ (RPrimTy pt)) (C.CLit l1' l2' pt') =
  unless (l1 == l1' && l2 == l2' && pt == pt' && eqPrimType (litType l1) pt && eqLit l1 l2) $
    Left "[Verify] CLit mismatch"
verifyConvTerm sig ctx u v _ (C.CNeu cn) = do
  _ <- verifyConvNeutral sig ctx u v cn
  Right ()
verifyConvTerm _ _ u v ty _ =
  Left $ "[Verify] ConvTerm rule mismatch on " <> show u <> " vs " <> show v <> " at " <> show ty

verifyConvNeutral :: RawSignature -> VCtx -> RawTerm -> RawTerm -> C.ConvNeutral -> VResult RawType
verifyConvNeutral sig ctx (RVar x) (RVar y) (C.CNVar xIdx) = do
  unless (x == y && x == indexToNat xIdx) $ Left "[Verify] CNVar mismatch"
  case lookupCtxLet sig ctx x of
    Just _ -> Left "[Verify] CNVar cannot refer to a let binding"
    Nothing -> lookupCtxVar sig ctx x
verifyConvNeutral sig ctx (RDef f) (RDef g) (C.CNDef fIdx) = do
  unless (f == g && f == indexToNat fIdx) $ Left "[Verify] CNDef mismatch"
  entry <- at "def" (rawDefs sig) f
  case rawDefBody entry of
    RFunctionDef _ -> Left "[Verify] CNDef cannot refer to a reducible definition"
    RAxiomDef -> Right (shiftTypeS sig (fromIntegral (length ctx)) 0 (rawDefType entry))
verifyConvNeutral sig ctx (RApp u w) (RApp u' w') (C.CNApp cu cw) = do
  REl _ ta <- verifyConvNeutral sig ctx u u' cu
  whnf sig ctx defaultWhnfFuel ta >>= \case
    RPi _ dom cod -> do
      verifyConvTerm sig ctx w w' dom cw
      Right (substTop1 sig w cod)
    other -> Left $ "[Verify] CNApp expected Pi, got " <> show other
verifyConvNeutral sig ctx (RProj rn1 u f) (RProj rn2 u' g) (C.CNProj rIdx fIdx _ cu) = do
  unless (rn1 == rn2 && rn1 == indexToNat rIdx && f == g && f == indexToNat fIdx) $
    Left "[Verify] CNProj mismatch"
  REl _ ta <- verifyConvNeutral sig ctx u u' cu
  whnf sig ctx defaultWhnfFuel ta >>= \case
    RRec rn' pars | rn' == rn1 -> do
      rt <- at "record" (rawRecs sig) rn1
      projTypeAt sig rn1 rt pars u f
    other -> Left $ "[Verify] CNProj expected Rec, got " <> show other
verifyConvNeutral sig ctx (RCase d1 u bs1 m1) (RCase d2 u' bs2 m2) (C.CNCase dIdx _ _ _ _ _ _ cu cm cbs) = do
  unless (d1 == d2 && d1 == indexToNat dIdx) $ Left "[Verify] CNCase datatype mismatch"
  REl _ ta <- verifyConvNeutral sig ctx u u' cu
  whnf sig ctx defaultWhnfFuel ta >>= \case
    RData d' pars ixs | d' == d1 -> do
      dt <- at "data" (rawDatas sig) d1
      let nIxs  = fromIntegral (length (rawDataIxs dt))
          ctxIx = addCtxTel ctx (instTel sig pars (rawDataIxs dt))
          pars' = map (shiftTermS sig nIxs 0) pars
          ds'   = instSort sig pars' (rawDataSort dt)
          tx    = REl ds' (RData d1 pars' (varRepeat nIxs))
      verifyConvType sig (VVar tx : ctxIx) m1 m2 cm
      verifyConvBranches sig ctx d1 dt pars m1 bs1 bs2 cbs
      Right (substManyType sig (u : reverse ixs) 0 m1)
    other -> Left $ "[Verify] CNCase expected Data, got " <> show other
verifyConvNeutral _ _ u v _ =
  Left $ "[Verify] ConvNeutral mismatch on " <> show u <> " vs " <> show v

verifyConvTermS :: RawSignature -> VCtx -> [RawTerm] -> [RawTerm] -> [RawType] -> C.ConvTermS -> VResult ()
verifyConvTermS _   _   []     []     []     C.CSNil = Right ()
verifyConvTermS sig ctx (u:us) (v:vs) (a:as) (C.CSCons ch ct) = do
  verifyConvTerm sig ctx u v a ch
  verifyConvTermS sig ctx us vs (substTel sig [u] as) ct
verifyConvTermS _ _ _ _ _ _ = Left "[Verify] ConvTermS arity/rule mismatch"

verifyConvBranches :: RawSignature -> VCtx -> Natural -> RawDataEntry -> [RawTerm] -> RawType -> [RawBranch] -> [RawBranch] -> C.ConvBranches -> VResult ()
verifyConvBranches _   _   _ _  _    _  []       []       C.CBranchesNil = Right ()
verifyConvBranches sig ctx d dt pars m1 (RBBranch c1 t1 : bs1) (RBBranch c2 t2 : bs2)
                   (C.CBranchesCons (C.CBBranch cIdx _ _ _ _ _ ct) rest) = do
  unless (c1 == c2 && c1 == indexToNat cIdx) $ Left "[Verify] ConvBranch constructor mismatch"
  con <- at "constructor" (rawDataCons dt) c1
  let nFlds = fromIntegral (length (rawConFields con))
      ctxBr = addCtxTel ctx (instTel sig pars (rawConFields con))
      cargs = varRepeat nFlds
      pars' = map (shiftTermS sig nFlds 0) pars
      ixs'  = map (instTerm sig (pars' ++ cargs)) (rawConIx con)
      ret'  = substManyType sig (RDataCon d c1 cargs : reverse ixs') 0 (shiftTypeS sig nFlds (fromIntegral (length (rawDataIxs dt)) + 1) m1)
  verifyConvTerm sig ctxBr t1 t2 ret' ct
  verifyConvBranches sig ctx d dt pars m1 bs1 bs2 rest
verifyConvBranches sig ctx d dt pars m1 (RBAbsurd c1 : bs1) (RBAbsurd c2 : bs2)
                   (C.CBranchesCons (C.CBAbsurd cIdx _ _ _) rest) = do
  unless (c1 == c2 && c1 == indexToNat cIdx) $ Left "[Verify] CBAbsurd constructor mismatch"
  verifyConvBranches sig ctx d dt pars m1 bs1 bs2 rest
verifyConvBranches _ _ _ _ _ _ _ _ _ = Left "[Verify] ConvBranches mismatch"

-- | Independent verification of TyTerm
verifyTyTerm :: RawSignature -> VCtx -> RawTerm -> RawType -> T.TyTerm -> VResult ()
verifyTyTerm sig ctx (RVar x) expected (T.TyTVar xIdx) = do
  unless (x == indexToNat xIdx) $ Left "[Verify] TyTVar index mismatch"
  actual <- lookupCtxVar sig ctx x
  unless (actual == expected) $ Left "[Verify] TyTVar type mismatch"

verifyTyTerm sig ctx (RDef f) expected (T.TyDef fIdx) = do
  unless (f == indexToNat fIdx) $ Left "[Verify] TyDef index mismatch"
  entry <- at "def" (rawDefs sig) f
  let actual = shiftTypeS sig (fromIntegral (length ctx)) 0 (rawDefType entry)
  unless (actual == expected) $ Left "[Verify] TyDef type mismatch"

verifyTyTerm sig ctx (RData d ps is) expected (T.TyData dIdx dPs dIs) = do
  unless (d == indexToNat dIdx) $ Left "[Verify] TyData index mismatch"
  dt <- at "data" (rawDatas sig) d
  verifyTyTermS sig ctx ps (telTys (rawDataPars dt)) dPs
  verifyTyTermS sig ctx is (instTel sig ps (rawDataIxs dt)) dIs
  unless (expected == sortTypeV (instSort sig ps (rawDataSort dt))) $ Left "[Verify] TyData sort mismatch"

verifyTyTerm sig ctx (RRec rn ps) expected (T.TyRec rIdx dPs) = do
  unless (rn == indexToNat rIdx) $ Left "[Verify] TyRec index mismatch"
  rt <- at "record" (rawRecs sig) rn
  verifyTyTermS sig ctx ps (telTys (rawRecPars rt)) dPs
  unless (expected == sortTypeV (instSort sig ps (rawRecSort rt))) $ Left "[Verify] TyRec sort mismatch"

verifyTyTerm sig ctx (RDataCon d c us) expected (T.TyDataCon dIdx cIdx dUs) = do
  unless (d == indexToNat dIdx && c == indexToNat cIdx) $ Left "[Verify] TyDataCon index mismatch"
  dt <- at "data" (rawDatas sig) d
  case expected of
    REl s (RData d' pars ixs) | d' == d && s == instSort sig pars (rawDataSort dt) -> do
      con <- at "constructor" (rawDataCons dt) c
      verifyTyTermS sig ctx us (instTel sig pars (rawConFields con)) dUs
      let expectedIxs = map (instTerm sig (pars ++ us)) (rawConIx con)
      unless (ixs == expectedIxs) $ Left "[Verify] TyDataCon index result mismatch"
    _ -> Left "[Verify] TyDataCon expected type mismatch"

verifyTyTerm sig ctx (RRecCon rn args) expected (T.TyRecCon rIdx dArgs) = do
  unless (rn == indexToNat rIdx) $ Left "[Verify] TyRecCon index mismatch"
  rt <- at "record" (rawRecs sig) rn
  case expected of
    REl s (RRec rn' pars) | rn' == rn && s == instSort sig pars (rawRecSort rt) ->
      verifyTyTermS sig ctx args (instTel sig pars (rawRecFields rt)) dArgs
    _ -> Left "[Verify] TyRecCon expected type mismatch"

verifyTyTerm sig ctx (RLam body) expected (T.TyLam dBody) =
  case expected of
    REl k (RPi _ a b) -> do
      unless (k == piSortV sig (rawTypeSort a) (rawTypeSort b)) $
        Left "[Verify] TyLam sort mismatch"
      verifyTyTermWithConv sig (VVar a : ctx) body b dBody
    _ -> Left "[Verify] TyLam expected Pi type"

verifyTyTerm sig ctx (RApp u v) expected (T.TyApp _ du dv) = do
  -- We re-synthesize u's Pi type via `inferTyFromDeriv`!
  inferTyFromDeriv sig ctx u du >>= \case
    REl _ (RPi _ dom cod) -> do
      verifyTyTermWithConv sig ctx v dom dv
      unless (expected == substTop1 sig v cod) $ Left "[Verify] TyApp result type mismatch"
    other -> Left $ "[Verify] TyApp expected Pi type, got " <> show other

verifyTyTerm sig ctx (RCase d u bs m) expected (T.TyCase dIdx _ _ dM dBs du) = do
  unless (d == indexToNat dIdx) $ Left "[Verify] TyCase datatype mismatch"
  (dt, ds, pars, ixs) <- inferCaseScrutinee sig ctx d u du
  unless (propElimOkV ds (rawTypeSort m) bs) $
    Left "[Verify] TyCase violates Prop-to-Set large elimination soundness!"
  let nIxs  = fromIntegral (length (rawDataIxs dt))
      ctxIx = addCtxTel ctx (instTel sig pars (rawDataIxs dt))
      pars' = map (shiftTermS sig nIxs 0) pars
      ds'   = instSort sig pars' (rawDataSort dt)
      tx    = REl ds' (RData d pars' (varRepeat nIxs))
  verifyTyTermWithConv sig (VVar tx : ctxIx) (rawUnType m) (sortTypeV (rawTypeSort m)) dM
  verifyTyBranches sig ctx d dt pars ixs u m bs dBs
  unless (expected == substManyType sig (u : reverse ixs) 0 m) $
    Left "[Verify] TyCase result type mismatch"

verifyTyTerm sig ctx (RProj rn u f) expected (T.TyProj rIdx _ _ fIdx _ _ du) = do
  unless (rn == indexToNat rIdx && f == indexToNat fIdx) $ Left "[Verify] TyProj mismatch"
  inferTyFromDeriv sig ctx u du >>= \case
    REl rs (RRec rn' pars) -> do
      unless (rn' == rn) $ Left "[Verify] TyProj record mismatch"
      rt <- at "record" (rawRecs sig) rn
      actual <- projTypeAt sig rn rt pars u f
      unless (propProjOkV rs (rawTypeSort actual)) $
        Left "[Verify] TyProj violates Prop-record projection soundness!"
      unless (expected == actual) $ Left "[Verify] TyProj result type mismatch"
    other -> Left $ "[Verify] TyProj expected Rec type, got " <> show other

verifyTyTerm sig ctx (RPi _ (REl ku u) (REl kv v)) expected (T.TyPi lu lv du dv) = do
  verifyTyTermWithConv sig ctx (annotationLevelV ku) levelTypeV lu
  verifyTyTermWithConv sig (VVar (REl ku u) : ctx) (annotationLevelV kv) levelTypeV lv
  verifyTyTermWithConv sig ctx u (sortTypeV ku) du
  verifyTyTermWithConv sig (VVar (REl ku u) : ctx) v (sortTypeV kv) dv
  unless (expected == sortTypeV (piSortV sig ku kv)) $ Left "[Verify] TyPi sort mismatch"

verifyTyTerm sig ctx (RSort (RSTyp l)) expected (T.TyType dl) = do
  verifyTyTermWithConv sig ctx l levelTypeV dl
  unless (expected == sortTypeV (RSTyp (RLSuc l))) $ Left "[Verify] TyType sort mismatch"

verifyTyTerm sig ctx (RSort (RSProp l)) expected (T.TyProp dl) = do
  verifyTyTermWithConv sig ctx l levelTypeV dl
  unless (expected == sortTypeV (RSTyp (RLSuc l))) $ Left "[Verify] TyProp sort mismatch"

verifyTyTerm sig ctx (RSort (RSSSet l)) expected (T.TySSet dl) = do
  verifyTyTermWithConv sig ctx l levelTypeV dl
  unless (expected == sortTypeV (RSSSet (RLSuc l))) $ Left "[Verify] TySSet sort mismatch"

verifyTyTerm _ _ (RSort (RSInf n)) expected (T.TyInf n') = do
  unless (n == n') $ Left "[Verify] TyInf level mismatch"
  unless (expected == sortTypeV (RSInf (n + 1))) $ Left "[Verify] TyInf sort mismatch"

verifyTyTerm _ _ (RSort (RSPropInf n)) expected (T.TyPropInf n') = do
  unless (n == n') $ Left "[Verify] TyPropInf level mismatch"
  unless (expected == sortTypeV (RSInf (n + 1))) $ Left "[Verify] TyPropInf sort mismatch"

verifyTyTerm _ _ (RSort (RSSSetInf n)) expected (T.TySSetInf n') = do
  unless (n == n') $ Left "[Verify] TySSetInf level mismatch"
  unless (expected == sortTypeV (RSSSetInf (n + 1))) $ Left "[Verify] TySSetInf sort mismatch"

verifyTyTerm _ _ RLevel expected T.TyLevel =
  unless (expected == sortTypeV levelSortV) $ Left "[Verify] TyLevel sort mismatch"

verifyTyTerm _ _ RLZero expected T.TyLZero =
  unless (expected == levelTypeV) $ Left "[Verify] TyLZero type mismatch"

verifyTyTerm sig ctx (RLSuc u) expected (T.TyLSuc du) = do
  verifyTyTermWithConv sig ctx u levelTypeV du
  unless (expected == levelTypeV) $ Left "[Verify] TyLSuc type mismatch"

verifyTyTerm sig ctx (RLMax u v) expected (T.TyLMax du dv) = do
  verifyTyTermWithConv sig ctx u levelTypeV du
  verifyTyTermWithConv sig ctx v levelTypeV dv
  unless (expected == levelTypeV) $ Left "[Verify] TyLMax type mismatch"

verifyTyTerm _ _ (RPrimTy pt) expected (T.TyPrimTy pt') = do
  unless (pt == pt') $ Left "[Verify] TyPrimTy mismatch"
  unless (expected == sortTypeV levelSortV) $ Left "[Verify] TyPrimTy sort mismatch"

verifyTyTerm _ _ (RLit lit) expected (T.TyLit lit') = do
  unless (lit == lit') $ Left "[Verify] TyLit mismatch"
  unless (expected == REl levelSortV (RPrimTy (litType lit))) $ Left "[Verify] TyLit type mismatch"

verifyTyTerm sig ctx (RLet u v) expected (T.TyLet du dv) = do
  a <- inferTyFromDeriv sig ctx u du
  verifyTyTermWithConv sig (VLet u a : ctx) v (shiftTypeS sig 1 0 expected) dv

verifyTyTerm sig ctx (RAnn u a) expected (T.TyAnn dl da du) = do
  verifyTyTermWithConv sig ctx (annotationLevelV (rawTypeSort a)) levelTypeV dl
  verifyTyTermWithConv sig ctx (rawUnType a) (sortTypeV (rawTypeSort a)) da
  unless (expected == a) $ Left "[Verify] TyAnn type mismatch"
  verifyTyTermWithConv sig ctx u a du

verifyTyTerm sig ctx u expected (T.TyConv du conv) = do
  actual <- inferTyFromDeriv sig ctx u du
  verifyConvType sig ctx actual expected conv

verifyTyTerm _ _ u expected _ =
  Left $ "[Verify] TyTerm constructor mismatch for " <> show u <> " : " <> show expected

-- | Re-infer the exact conclusion type of a `TyTerm` derivation (verifying its sub-derivations!).
inferTyFromDeriv :: RawSignature -> VCtx -> RawTerm -> T.TyTerm -> VResult RawType
inferTyFromDeriv sig ctx (RVar x) (T.TyTVar xIdx) = do
  unless (x == indexToNat xIdx) $ Left "[Verify] infer TyTVar mismatch"
  lookupCtxVar sig ctx x
inferTyFromDeriv sig ctx (RDef f) (T.TyDef fIdx) = do
  unless (f == indexToNat fIdx) $ Left "[Verify] infer TyDef mismatch"
  entry <- at "def" (rawDefs sig) f
  Right (shiftTypeS sig (fromIntegral (length ctx)) 0 (rawDefType entry))
inferTyFromDeriv sig ctx (RData d ps is) (T.TyData dIdx dPs dIs) = do
  unless (d == indexToNat dIdx) $ Left "[Verify] infer TyData mismatch"
  dt <- at "data" (rawDatas sig) d
  verifyTyTermS sig ctx ps (telTys (rawDataPars dt)) dPs
  verifyTyTermS sig ctx is (instTel sig ps (rawDataIxs dt)) dIs
  Right (sortTypeV (instSort sig ps (rawDataSort dt)))
inferTyFromDeriv sig ctx (RRec rn ps) (T.TyRec rIdx dPs) = do
  unless (rn == indexToNat rIdx) $ Left "[Verify] infer TyRec mismatch"
  rt <- at "record" (rawRecs sig) rn
  verifyTyTermS sig ctx ps (telTys (rawRecPars rt)) dPs
  Right (sortTypeV (instSort sig ps (rawRecSort rt)))
inferTyFromDeriv sig ctx (RApp u v) (T.TyApp _ du dv) = do
  inferTyFromDeriv sig ctx u du >>= \case
    REl _ (RPi _ dom cod) -> do
      verifyTyTermWithConv sig ctx v dom dv
      Right (substTop1 sig v cod)
    other -> Left $ "[Verify] infer TyApp expected Pi type, got " <> show other
inferTyFromDeriv sig ctx (RCase d u bs m) (T.TyCase dIdx _ _ dM dBs du) = do
  unless (d == indexToNat dIdx) $ Left "[Verify] infer TyCase mismatch"
  (dt, ds, pars, ixs) <- inferCaseScrutinee sig ctx d u du
  unless (propElimOkV ds (rawTypeSort m) bs) $
    Left "[Verify] infer TyCase violates Prop-to-Set large elimination soundness!"
  let nIxs  = fromIntegral (length (rawDataIxs dt))
      ctxIx = addCtxTel ctx (instTel sig pars (rawDataIxs dt))
      pars' = map (shiftTermS sig nIxs 0) pars
      ds'   = instSort sig pars' (rawDataSort dt)
      tx    = REl ds' (RData d pars' (varRepeat nIxs))
  verifyTyTermWithConv sig (VVar tx : ctxIx) (rawUnType m) (sortTypeV (rawTypeSort m)) dM
  verifyTyBranches sig ctx d dt pars ixs u m bs dBs
  Right (substManyType sig (u : reverse ixs) 0 m)
inferTyFromDeriv sig ctx (RProj rn u f) (T.TyProj rIdx _ _ fIdx _ _ du) = do
  unless (rn == indexToNat rIdx && f == indexToNat fIdx) $ Left "[Verify] infer TyProj mismatch"
  inferTyFromDeriv sig ctx u du >>= \case
    REl rs (RRec rn' pars) -> do
      unless (rn' == rn) $ Left "[Verify] infer TyProj record mismatch"
      rt <- at "record" (rawRecs sig) rn
      actual <- projTypeAt sig rn rt pars u f
      unless (propProjOkV rs (rawTypeSort actual)) $
        Left "[Verify] infer TyProj violates Prop-record projection soundness!"
      Right actual
    other -> Left $ "[Verify] infer TyProj expected Rec type, got " <> show other
inferTyFromDeriv sig ctx (RPi _ (REl ku u) (REl kv v)) (T.TyPi lu lv du dv) = do
  verifyTyTermWithConv sig ctx (annotationLevelV ku) levelTypeV lu
  verifyTyTermWithConv sig (VVar (REl ku u) : ctx) (annotationLevelV kv) levelTypeV lv
  verifyTyTermWithConv sig ctx u (sortTypeV ku) du
  verifyTyTermWithConv sig (VVar (REl ku u) : ctx) v (sortTypeV kv) dv
  Right (sortTypeV (piSortV sig ku kv))
inferTyFromDeriv sig ctx (RSort (RSTyp l)) (T.TyType dl) = do
  verifyTyTermWithConv sig ctx l levelTypeV dl
  Right (sortTypeV (RSTyp (RLSuc l)))
inferTyFromDeriv sig ctx (RSort (RSProp l)) (T.TyProp dl) = do
  verifyTyTermWithConv sig ctx l levelTypeV dl
  Right (sortTypeV (RSTyp (RLSuc l)))
inferTyFromDeriv sig ctx (RSort (RSSSet l)) (T.TySSet dl) = do
  verifyTyTermWithConv sig ctx l levelTypeV dl
  Right (sortTypeV (RSSSet (RLSuc l)))
inferTyFromDeriv _ _ (RSort (RSInf n)) (T.TyInf n') = do
  unless (n == n') $ Left "[Verify] infer TyInf level mismatch"
  Right (sortTypeV (RSInf (n + 1)))
inferTyFromDeriv _ _ (RSort (RSPropInf n)) (T.TyPropInf n') = do
  unless (n == n') $ Left "[Verify] infer TyPropInf level mismatch"
  Right (sortTypeV (RSInf (n + 1)))
inferTyFromDeriv _ _ (RSort (RSSSetInf n)) (T.TySSetInf n') = do
  unless (n == n') $ Left "[Verify] infer TySSetInf level mismatch"
  Right (sortTypeV (RSSSetInf (n + 1)))
inferTyFromDeriv _ _ RLevel T.TyLevel =
  Right (sortTypeV levelSortV)
inferTyFromDeriv _ _ RLZero T.TyLZero =
  Right levelTypeV
inferTyFromDeriv sig ctx (RLSuc u) (T.TyLSuc du) = do
  verifyTyTermWithConv sig ctx u levelTypeV du
  Right levelTypeV
inferTyFromDeriv sig ctx (RLMax u v) (T.TyLMax du dv) = do
  verifyTyTermWithConv sig ctx u levelTypeV du
  verifyTyTermWithConv sig ctx v levelTypeV dv
  Right levelTypeV
inferTyFromDeriv _ _ (RPrimTy pt) (T.TyPrimTy pt') = do
  unless (pt == pt') $ Left "[Verify] infer TyPrimTy mismatch"
  Right (sortTypeV levelSortV)
inferTyFromDeriv _ _ (RLit lit) (T.TyLit lit') = do
  unless (lit == lit') $ Left "[Verify] infer TyLit mismatch"
  Right (REl levelSortV (RPrimTy (litType lit)))
inferTyFromDeriv sig ctx (RLet u v) (T.TyLet du dv) = do
  a <- inferTyFromDeriv sig ctx u du
  b <- inferTyFromDeriv sig (VLet u a : ctx) v dv
  Right (substTop1 sig u b)
inferTyFromDeriv sig ctx (RAnn u a) (T.TyAnn dl da du) = do
  verifyTyTermWithConv sig ctx (annotationLevelV (rawTypeSort a)) levelTypeV dl
  verifyTyTermWithConv sig ctx (rawUnType a) (sortTypeV (rawTypeSort a)) da
  verifyTyTermWithConv sig ctx u a du
  Right a
inferTyFromDeriv sig ctx (RDataCon d c us) (T.TyDataCon dIdx cIdx dUs) =
  -- DataCon under TyConv: recover parameters from the outer expected type in verifyTyTerm!
  Left $ "[Verify] cannot synthesize parameters of RDataCon " <> show (d, c) <> " without expected type"
inferTyFromDeriv _ _ (RRecCon rn _) (T.TyRecCon _ _) =
  Left $ "[Verify] cannot synthesize parameters of RRecCon " <> show rn <> " without expected type"
inferTyFromDeriv _ _ (RLam _) (T.TyLam _) =
  Left "[Verify] cannot synthesize domain of RLam without expected type"
inferTyFromDeriv sig ctx u (T.TyConv du conv) = do
  -- When a non-inferrable term (RDataCon, RRecCon, RLam) sits directly under TyConv,
  -- inferTyFromDeriv is only called from verifyTyTerm (where expected type IS known)
  -- or from TyApp/TyProj/TyCase (where the head is never a non-inferrable intro form).
  case du of
    T.TyDataCon{} -> Left "[Verify] unexpected TyDataCon in infer position"
    T.TyRecCon{}  -> Left "[Verify] unexpected TyRecCon in infer position"
    T.TyLam{}     -> Left "[Verify] unexpected TyLam in infer position"
    _ -> do
      actual <- inferTyFromDeriv sig ctx u du
      -- Follow CTRedL on conv when TyConv is used for WHNF coercion (inferApp/inferProj/inferCase/inferSort)
      target <- followConvTarget sig ctx actual conv
      verifyConvType sig ctx actual target conv
      Right target
inferTyFromDeriv _ _ u _ =
  Left $ "[Verify] cannot infer type from derivation for " <> show u

-- | Recover the target type of a WHNF-coercion `TyConv` in infer position
--   (used by `inferApp`, `inferProj`, `inferCase`, `inferSort` which wrap `TyConv du (CType cs (CTRedL CTRefl))`).
followConvTermTarget :: RawSignature -> VCtx -> RawTerm -> C.ConvTypeTerm -> VResult RawTerm
followConvTermTarget _   _   t C.CTRefl     = Right t
followConvTermTarget sig ctx t (C.CTRedL d) = whnf sig ctx defaultWhnfFuel t >>= \t' -> followConvTermTarget sig ctx t' d
followConvTermTarget _   _   _ _            = Left "[Verify] non-reduction ConvTypeTerm in infer position"

followConvTarget :: RawSignature -> VCtx -> RawType -> C.ConvType -> VResult RawType
followConvTarget _   _   a           C.CTypeRefl = Right a
followConvTarget sig ctx (REl sa ta) (C.CType C.CSortRefl ct) = REl sa <$> followConvTermTarget sig ctx ta ct
followConvTarget _ _ _ _ = Left "[Verify] non-reduction ConvSort in infer position"

-- | Infer and verify a `TyCase` scrutinee, supporting sort conversion via `convSorts` on `instDataSort`.
inferCaseScrutinee :: RawSignature -> VCtx -> Natural -> RawTerm -> T.TyTerm -> VResult (RawDataEntry, RawSort, [RawTerm], [RawTerm])
inferCaseScrutinee sig ctx d u (T.TyConv du' (C.CType cs ct)) = do
  REl sa ta <- inferTyFromDeriv sig ctx u du'
  tb <- followConvTermTarget sig ctx ta ct
  verifyConvTypeTerm sig ctx ta tb ct
  case tb of
    RData d' pars ixs | d' == d -> do
      dt <- at "data" (rawDatas sig) d
      let ds = instSort sig pars (rawDataSort dt)
      verifyConvSort sig ctx sa ds cs
      Right (dt, ds, pars, ixs)
    other -> Left $ "[Verify] TyCase expected Data type after reduction, got " <> show other
inferCaseScrutinee sig ctx d u du = do
  inferTyFromDeriv sig ctx u du >>= \case
    REl ds (RData d' pars ixs) -> do
      unless (d' == d) $ Left "[Verify] TyCase scrutinee datatype mismatch"
      dt <- at "data" (rawDatas sig) d
      unless (ds == instSort sig pars (rawDataSort dt)) $ Left "[Verify] TyCase scrutinee sort mismatch"
      Right (dt, ds, pars, ixs)
    other -> Left $ "[Verify] TyCase expected Data type, got " <> show other

-- | Special-case `verifyTyTerm` for intro forms (`RLam`, `RDataCon`, `RRecCon`) directly under `TyConv`!
verifyTyTermWithConv :: RawSignature -> VCtx -> RawTerm -> RawType -> T.TyTerm -> VResult ()
verifyTyTermWithConv sig ctx (RLam body) expected (T.TyConv (T.TyLam dBody) conv) = do
  REl _ ty <- pure expected
  whnf sig ctx defaultWhnfFuel ty >>= \case
    RPi q dom cod -> do
      let lamSort = piSortV sig (rawTypeSort dom) (rawTypeSort cod)
      verifyTyTermWithConv sig (VVar dom : ctx) body cod dBody
      verifyConvType sig ctx (REl lamSort (RPi q dom cod)) expected conv
    other -> Left $ "[Verify] TyConv/TyLam expected Pi WHNF, got " <> show other
verifyTyTermWithConv sig ctx (RDataCon d c us) expected (T.TyConv (T.TyDataCon dIdx cIdx dUs) conv) = do
  unless (d == indexToNat dIdx && c == indexToNat cIdx) $ Left "[Verify] TyConv/TyDataCon mismatch"
  REl _ ty <- pure expected
  whnf sig ctx defaultWhnfFuel ty >>= \case
    RData d' pars _ | d' == d -> do
      dt  <- at "data" (rawDatas sig) d
      con <- at "constructor" (rawDataCons dt) c
      verifyTyTermS sig ctx us (instTel sig pars (rawConFields con)) dUs
      let cty = REl (instSort sig pars (rawDataSort dt)) (RData d pars (map (instTerm sig (pars ++ us)) (rawConIx con)))
      verifyConvType sig ctx cty expected conv
    other -> Left $ "[Verify] TyConv/TyDataCon expected Data WHNF, got " <> show other
verifyTyTermWithConv sig ctx (RRecCon rn args) expected (T.TyConv (T.TyRecCon rIdx dArgs) conv) = do
  unless (rn == indexToNat rIdx) $ Left "[Verify] TyConv/TyRecCon mismatch"
  REl _ ty <- pure expected
  whnf sig ctx defaultWhnfFuel ty >>= \case
    RRec rn' pars | rn' == rn -> do
      rt <- at "record" (rawRecs sig) rn
      verifyTyTermS sig ctx args (instTel sig pars (rawRecFields rt)) dArgs
      let cty = REl (instSort sig pars (rawRecSort rt)) (RRec rn pars)
      verifyConvType sig ctx cty expected conv
    other -> Left $ "[Verify] TyConv/TyRecCon expected Rec WHNF, got " <> show other
verifyTyTermWithConv sig ctx (RLet u v) expected (T.TyConv (T.TyLet du dv) conv) = do
  a <- inferTyFromDeriv sig ctx u du
  let wty = shiftTypeS sig 1 0 expected
  verifyTyTermWithConv sig (VLet u a : ctx) v wty dv
  verifyConvType sig ctx (substTop1 sig u wty) expected conv
verifyTyTermWithConv sig ctx u expected deriv =
  verifyTyTerm sig ctx u expected deriv

verifyTyTermS :: RawSignature -> VCtx -> [RawTerm] -> [RawType] -> T.TyTermS -> VResult ()
verifyTyTermS _   _   []     []     T.TyNil = Right ()
verifyTyTermS sig ctx (u:us) (a:as) (T.TyCons du dus) = do
  verifyTyTermWithConv sig ctx u a du
  verifyTyTermS sig ctx us (substTel sig [u] as) dus
verifyTyTermS _ _ _ _ _ = Left "[Verify] TyTermS mismatch"

-- | Independent verification of Proof-Relevant Unification (`CtxSwap`, `IsCtxVar`,
--   `CycleProof`, `UnificationStep`, `UnificationStop`, `UnificationSteps`, `UnificationStops`).
data VTelEq = VTelEq [RawTerm] [RawTerm] [RawType]

strengthenDropSortV :: RawSignature -> Natural -> Natural -> RawSort -> VResult RawSort
strengthenDropSortV sig count depth (RSTyp l)     = RSTyp <$> strengthenDropV sig count depth l
strengthenDropSortV sig count depth (RSProp l)    = RSProp <$> strengthenDropV sig count depth l
strengthenDropSortV sig count depth (RSSSet l)    = RSSSet <$> strengthenDropV sig count depth l
strengthenDropSortV _   _     _     (RSInf n)     = Right (RSInf n)
strengthenDropSortV _   _     _     (RSPropInf n) = Right (RSPropInf n)
strengthenDropSortV _   _     _     (RSSSetInf n) = Right (RSSSetInf n)

-- | Strengthen a term past `count` consecutive variables starting at binder depth `depth`.
--   Fails if any free variable falls in `[depth .. depth + count - 1]`.
strengthenDropV :: RawSignature -> Natural -> Natural -> RawTerm -> VResult RawTerm
strengthenDropV sig count depth t = case t of
  RVar k
    | k < depth         -> Right (RVar k)
    | k < depth + count -> Left $ "[Verify] strengthen failed: forbidden var " <> show k
    | otherwise         -> Right (RVar (k - count))
  RDef f           -> Right (RDef f)
  RData dn ps is   -> RData dn <$> traverse (strengthenDropV sig count depth) ps <*> traverse (strengthenDropV sig count depth) is
  RRec rn ps       -> RRec rn <$> traverse (strengthenDropV sig count depth) ps
  RDataCon dn cn u -> RDataCon dn cn <$> traverse (strengthenDropV sig count depth) u
  RRecCon rn u     -> RRecCon rn <$> traverse (strengthenDropV sig count depth) u
  RLam b           -> RLam <$> strengthenDropV sig count (depth + 1) b
  RApp u v         -> RApp <$> strengthenDropV sig count depth u <*> strengthenDropV sig count depth v
  RProj rn u f     -> (\u' -> RProj rn u' f) <$> strengthenDropV sig count depth u
  RCase dn u bs m  -> do
    dt <- at "data" (rawDatas sig) dn
    let ixAr   = fromIntegral (length (rawDataIxs dt))
        conArs = map (fromIntegral . length . rawConFields) (rawDataCons dt)
    u'  <- strengthenDropV sig count depth u
    bs' <- traverse (\(br, ar) -> case br of
              RBBranch cn b -> RBBranch cn <$> strengthenDropV sig count (depth + ar) b
              RBAbsurd cn   -> Right (RBAbsurd cn)
            ) (zip bs conArs)
    m'  <- strengthenDropTypeV sig count (depth + ixAr + 1) m
    Right (RCase dn u' bs' m')
  RPi q a b        -> RPi q <$> strengthenDropTypeV sig count depth a <*> strengthenDropTypeV sig count (depth + 1) b
  RSort s          -> RSort <$> strengthenDropSortV sig count depth s
  RLevel           -> Right RLevel
  RLZero           -> Right RLZero
  RLSuc u          -> RLSuc <$> strengthenDropV sig count depth u
  RLMax u v        -> RLMax <$> strengthenDropV sig count depth u <*> strengthenDropV sig count depth v
  RPrimTy pt       -> Right (RPrimTy pt)
  RLit lit         -> Right (RLit lit)
  RLet u v         -> RLet <$> strengthenDropV sig count depth u <*> strengthenDropV sig count (depth + 1) v
  RAnn u a         -> RAnn <$> strengthenDropV sig count depth u <*> strengthenDropTypeV sig count depth a

strengthenDropTypeV :: RawSignature -> Natural -> Natural -> RawType -> VResult RawType
strengthenDropTypeV sig count depth (REl s t) = REl <$> strengthenDropSortV sig count depth s <*> strengthenDropV sig count depth t

swapPosSortV :: RawSignature -> Natural -> Natural -> RawSort -> RawSort
swapPosSortV sig pos depth (RSTyp l)     = RSTyp (swapPosTermV sig pos depth l)
swapPosSortV sig pos depth (RSProp l)    = RSProp (swapPosTermV sig pos depth l)
swapPosSortV sig pos depth (RSSSet l)    = RSSSet (swapPosTermV sig pos depth l)
swapPosSortV _   _   _     (RSInf n)     = RSInf n
swapPosSortV _   _   _     (RSPropInf n) = RSPropInf n
swapPosSortV _   _   _     (RSSSetInf n) = RSSSetInf n

-- | Rename variables by swapping `pos` and `pos + 1` above binder depth `depth`.
swapPosTermV :: RawSignature -> Natural -> Natural -> RawTerm -> RawTerm
swapPosTermV sig pos depth t = case t of
  RVar k
    | k == depth + pos     -> RVar (depth + pos + 1)
    | k == depth + pos + 1 -> RVar (depth + pos)
    | otherwise            -> RVar k
  RDef f           -> RDef f
  RData dn ps is   -> RData dn (map (swapPosTermV sig pos depth) ps) (map (swapPosTermV sig pos depth) is)
  RRec rn ps       -> RRec rn (map (swapPosTermV sig pos depth) ps)
  RDataCon dn cn u -> RDataCon dn cn (map (swapPosTermV sig pos depth) u)
  RRecCon rn u     -> RRecCon rn (map (swapPosTermV sig pos depth) u)
  RLam b           -> RLam (swapPosTermV sig pos (depth + 1) b)
  RApp u v         -> RApp (swapPosTermV sig pos depth u) (swapPosTermV sig pos depth v)
  RProj rn u f     -> RProj rn (swapPosTermV sig pos depth u) f
  RCase dn u bs m  ->
    let (ixAr, conArs) = case at "data" (rawDatas sig) dn of
          Right dt -> (fromIntegral (length (rawDataIxs dt)), map (fromIntegral . length . rawConFields) (rawDataCons dt))
          Left _   -> (0, repeat 0)
        swBr (RBBranch cn b) ar = RBBranch cn (swapPosTermV sig pos (depth + ar) b)
        swBr (RBAbsurd cn)   _  = RBAbsurd cn
    in RCase dn (swapPosTermV sig pos depth u) (zipWith swBr bs conArs) (swapPosTypeV sig pos (depth + ixAr + 1) m)
  RPi q a b        -> RPi q (swapPosTypeV sig pos depth a) (swapPosTypeV sig pos (depth + 1) b)
  RSort s          -> RSort (swapPosSortV sig pos depth s)
  RLevel           -> RLevel
  RLZero           -> RLZero
  RLSuc u          -> RLSuc (swapPosTermV sig pos depth u)
  RLMax u v        -> RLMax (swapPosTermV sig pos depth u) (swapPosTermV sig pos depth v)
  RPrimTy pt       -> RPrimTy pt
  RLit lit         -> RLit lit
  RLet u v         -> RLet (swapPosTermV sig pos depth u) (swapPosTermV sig pos (depth + 1) v)
  RAnn u a         -> RAnn (swapPosTermV sig pos depth u) (swapPosTypeV sig pos depth a)

swapPosTypeV :: RawSignature -> Natural -> Natural -> RawType -> RawType
swapPosTypeV sig pos depth (REl s t) = REl (swapPosSortV sig pos depth s) (swapPosTermV sig pos depth t)

swapPosTelV :: RawSignature -> Natural -> Natural -> [RawType] -> [RawType]
swapPosTelV _   _   _     []       = []
swapPosTelV sig pos depth (a : as) = swapPosTypeV sig pos depth a : swapPosTelV sig pos (depth + 1) as

shrinkSortV :: RawSignature -> Natural -> RawTerm -> Natural -> RawSort -> RawSort
shrinkSortV sig xIdx u0 depth (RSTyp l)     = RSTyp (shrinkTermV sig xIdx u0 depth l)
shrinkSortV sig xIdx u0 depth (RSProp l)    = RSProp (shrinkTermV sig xIdx u0 depth l)
shrinkSortV sig xIdx u0 depth (RSSSet l)    = RSSSet (shrinkTermV sig xIdx u0 depth l)
shrinkSortV _   _    _  _     (RSInf n)     = RSInf n
shrinkSortV _   _    _  _     (RSPropInf n) = RSPropInf n
shrinkSortV _   _    _  _     (RSSSetInf n) = RSSSetInf n

-- | Substitute variable `xIdx` (where `u0` lives in the context strictly BEFORE `xIdx`)
--   and decrement all indices `> xIdx` by 1!
shrinkTermV :: RawSignature -> Natural -> RawTerm -> Natural -> RawTerm -> RawTerm
shrinkTermV sig xIdx u0 depth t = case t of
  RVar k
    | k < depth + xIdx  -> RVar k
    | k == depth + xIdx -> shiftTermS sig (depth + xIdx) 0 u0
    | otherwise         -> RVar (k - 1)
  RDef f           -> RDef f
  RData dn ps is   -> RData dn (map (shrinkTermV sig xIdx u0 depth) ps) (map (shrinkTermV sig xIdx u0 depth) is)
  RRec rn ps       -> RRec rn (map (shrinkTermV sig xIdx u0 depth) ps)
  RDataCon dn cn u -> RDataCon dn cn (map (shrinkTermV sig xIdx u0 depth) u)
  RRecCon rn u     -> RRecCon rn (map (shrinkTermV sig xIdx u0 depth) u)
  RLam b           -> RLam (shrinkTermV sig xIdx u0 (depth + 1) b)
  RApp u v         -> RApp (shrinkTermV sig xIdx u0 depth u) (shrinkTermV sig xIdx u0 depth v)
  RProj rn u f     -> RProj rn (shrinkTermV sig xIdx u0 depth u) f
  RCase dn u bs m  ->
    let (ixAr, conArs) = case at "data" (rawDatas sig) dn of
          Right dt -> (fromIntegral (length (rawDataIxs dt)), map (fromIntegral . length . rawConFields) (rawDataCons dt))
          Left _   -> (0, repeat 0)
        shBr (RBBranch cn b) ar = RBBranch cn (shrinkTermV sig xIdx u0 (depth + ar) b)
        shBr (RBAbsurd cn)   _  = RBAbsurd cn
    in RCase dn (shrinkTermV sig xIdx u0 depth u) (zipWith shBr bs conArs) (shrinkTypeV sig xIdx u0 (depth + ixAr + 1) m)
  RPi q a b        -> RPi q (shrinkTypeV sig xIdx u0 depth a) (shrinkTypeV sig xIdx u0 (depth + 1) b)
  RSort s          -> RSort (shrinkSortV sig xIdx u0 depth s)
  RLevel           -> RLevel
  RLZero           -> RLZero
  RLSuc u          -> RLSuc (shrinkTermV sig xIdx u0 depth u)
  RLMax u v        -> RLMax (shrinkTermV sig xIdx u0 depth u) (shrinkTermV sig xIdx u0 depth v)
  RPrimTy pt       -> RPrimTy pt
  RLit lit         -> RLit lit
  RLet u v         -> RLet (shrinkTermV sig xIdx u0 depth u) (shrinkTermV sig xIdx u0 (depth + 1) v)
  RAnn u a         -> RAnn (shrinkTermV sig xIdx u0 depth u) (shrinkTypeV sig xIdx u0 depth a)

shrinkTypeV :: RawSignature -> Natural -> RawTerm -> Natural -> RawType -> RawType
shrinkTypeV sig xIdx u0 depth (REl s t) = REl (shrinkSortV sig xIdx u0 depth s) (shrinkTermV sig xIdx u0 depth t)

shrinkTelV :: RawSignature -> Natural -> RawTerm -> Natural -> [RawType] -> [RawType]
shrinkTelV _   _    _  _     []       = []
shrinkTelV sig xIdx u0 depth (a : as) = shrinkTypeV sig xIdx u0 depth a : shrinkTelV sig xIdx u0 (depth + 1) as

shrinkVCtx :: RawSignature -> VCtx -> Natural -> RawTerm -> VResult VCtx
shrinkVCtx _   []     _    _  = Left "[Verify] shrinkVCtx: index out of bounds"
shrinkVCtx _   (_:cs) 0    _  = Right cs
shrinkVCtx sig (e:cs) xIdx u0 = do
  cs' <- shrinkVCtx sig cs (xIdx - 1) u0
  let e' = case e of
        VVar a   -> VVar (shrinkTypeV sig (xIdx - 1) u0 0 a)
        VLet u a -> VLet (shrinkTermV sig (xIdx - 1) u0 0 u) (shrinkTypeV sig (xIdx - 1) u0 0 a)
  Right (e' : cs')

verifyIsCtxVar :: VCtx -> Natural -> U.IsCtxVar -> VResult ()
verifyIsCtxVar (VVar _ : _)   0 U.IsVarHere         = Right ()
verifyIsCtxVar (VVar _ : cs)  k (U.IsVarThereExt p) | k > 0 = verifyIsCtxVar cs (k - 1) p
verifyIsCtxVar (VLet _ _ : cs) k (U.IsVarThereLet p) | k > 0 = verifyIsCtxVar cs (k - 1) p
verifyIsCtxVar _ k _ = Left $ "[Verify] IsCtxVar violated at index " <> show k <> " (likely a CtxLet!)"

verifyCtxSwap :: RawSignature -> VCtx -> U.SwapPos -> U.CtxSwap -> VResult (VCtx, Natural)
verifyCtxSwap sig (VVar ax : VVar ay : rest) U.SPTop U.SwapTop = do
  ax' <- strengthenDropTypeV sig 1 0 ax
  Right (VVar (shiftTypeS sig 1 0 ay) : VVar ax' : rest, 0)
verifyCtxSwap sig (VVar az : rest) (U.SPBind p) (U.SwapExt sw) = do
  (rest', pos) <- verifyCtxSwap sig rest p sw
  Right (VVar (swapPosTypeV sig pos 0 az) : rest', pos + 1)
verifyCtxSwap sig (VLet uz az : rest) (U.SPBind p) (U.SwapLet sw) = do
  (rest', pos) <- verifyCtxSwap sig rest p sw
  Right (VLet (swapPosTermV sig pos 0 uz) (swapPosTypeV sig pos 0 az) : rest', pos + 1)
verifyCtxSwap _ _ _ _ = Left "[Verify] CtxSwap rule mismatch"

verifyInTermS :: RawTerm -> [RawTerm] -> U.InTermS -> VResult ()
verifyInTermS t (u : _)  U.DirectInTermS
  | t == u    = Right ()
  | otherwise = Left "[Verify] DirectInTermS term mismatch"
verifyInTermS t (_ : us) (U.RecInTermS p) = verifyInTermS t us p
verifyInTermS _ _ _ = Left "[Verify] InTermS out of bounds"

verifyCycleProof :: Natural -> RawTerm -> U.CycleProof -> VResult ()
verifyCycleProof x (RDataCon d c args) (U.BasicCycle dIdx cIdx inp) = do
  unless (d == indexToNat dIdx && c == indexToNat cIdx) $ Left "[Verify] BasicCycle constructor mismatch"
  verifyInTermS (RVar x) args inp
verifyCycleProof x (RDataCon d c args) (U.SubCycle dIdx cIdx subP inp) = do
  unless (d == indexToNat dIdx && c == indexToNat cIdx) $ Left "[Verify] SubCycle constructor mismatch"
  -- Find the element pointed to by `inp` and verify `subP` on it!
  v <- elemAtInTermS args inp
  verifyCycleProof x v subP
  where
    elemAtInTermS (a : _)  U.DirectInTermS  = Right a
    elemAtInTermS (_ : as) (U.RecInTermS p) = elemAtInTermS as p
    elemAtInTermS []       _                = Left "[Verify] SubCycle InTermS out of bounds"
verifyCycleProof _ u _ = Left $ "[Verify] CycleProof on non-constructor term: " <> show u

verifyUnifStep
  :: RawSignature -> VCtx -> VTelEq -> U.UnificationStep
  -> VResult (VCtx, VTelEq, RawTerm -> RawTerm, RawType -> RawType)
verifyUnifStep sig ctx (VTelEq (t1:d1) (t2:d2) (a:tel)) (U.UDeletion conv) = do
  verifyConvTerm sig ctx t1 t2 a conv
  Right (ctx, VTelEq d1 d2 (substTel sig [t1] tel), id, id)
verifyUnifStep sig ctx (VTelEq (u:d1) (v:d2) tel) U.URedL = do
  u' <- whnf sig ctx defaultWhnfFuel u
  Right (ctx, VTelEq (u':d1) (v:d2) tel, id, id)
verifyUnifStep sig ctx (VTelEq (u:d1) (v:d2) tel) U.URedR = do
  v' <- whnf sig ctx defaultWhnfFuel v
  Right (ctx, VTelEq (u:d1) (v':d2) tel, id, id)
verifyUnifStep sig ctx (VTelEq lhs rhs (REl sa ta : tel)) U.UTyRed = do
  ta' <- whnf sig ctx defaultWhnfFuel ta
  Right (ctx, VTelEq lhs rhs (REl sa ta' : tel), id, id)
verifyUnifStep sig ctx (VTelEq d1 d2 tel) (U.USwap pos sw) = do
  (ctx', posN) <- verifyCtxSwap sig ctx pos sw
  let d1'  = map (swapPosTermV sig posN 0) d1
      d2'  = map (swapPosTermV sig posN 0) d2
      tel' = swapPosTelV sig posN 0 tel
  Right (ctx', VTelEq d1' d2' tel', swapPosTermV sig posN 0, swapPosTypeV sig posN 0)
verifyUnifStep _ _ (VTelEq _ _ (REl sa _ : _)) _ | isPropSortV sa =
  Left "[Verify] Cannot refine a context by inspecting proof-irrelevant indices"
verifyUnifStep sig ctx (VTelEq (RVar x : d1) (u : d2) (_ : tel)) (U.USolutionL xIdx iv _) = do
  unless (x == indexToNat xIdx) $ Left "[Verify] USolutionL variable mismatch"
  verifyIsCtxVar ctx x iv
  u0   <- strengthenDropV sig (x + 1) 0 u
  ctx' <- shrinkVCtx sig ctx x u0
  let tel1 = substTel sig [u] tel
      d1'  = map (shrinkTermV sig x u0 0) d1
      d2'  = map (shrinkTermV sig x u0 0) d2
      tel' = shrinkTelV sig x u0 0 tel1
  Right (ctx', VTelEq d1' d2' tel', shrinkTermV sig x u0 0, shrinkTypeV sig x u0 0)
verifyUnifStep sig ctx (VTelEq (u : d1) (RVar x : d2) (_ : tel)) (U.USolutionR xIdx iv _) = do
  unless (x == indexToNat xIdx) $ Left "[Verify] USolutionR variable mismatch"
  verifyIsCtxVar ctx x iv
  u0   <- strengthenDropV sig (x + 1) 0 u
  ctx' <- shrinkVCtx sig ctx x u0
  let tel1 = substTel sig [u] tel
      d1'  = map (shrinkTermV sig x u0 0) d1
      d2'  = map (shrinkTermV sig x u0 0) d2
      tel' = shrinkTelV sig x u0 0 tel1
  Right (ctx', VTelEq d1' d2' tel', shrinkTermV sig x u0 0, shrinkTypeV sig x u0 0)
verifyUnifStep sig ctx (VTelEq (RDataCon d1' c1 s1 : d1) (RDataCon d2' c2 s2 : d2) (REl _ (RData d pars _) : tel))
               (U.UInjectivity dIdx cIdx) = do
  let dn = indexToNat dIdx
      cn = indexToNat cIdx
  unless (d == dn && d1' == dn && d2' == dn && c1 == cn && c2 == cn) $
    Left "[Verify] UInjectivity datatype/constructor mismatch"
  dt  <- at "data" (rawDatas sig) dn
  con <- at "constructor" (rawDataCons dt) cn
  let fTel  = instTel sig pars (rawConFields con)
      nFlds = fromIntegral (length (rawConFields con))
      conT  = RDataCon dn cn (varRepeat nFlds)
      -- Replace e0 (var 0 in `tel`) with `conT` (in scope extended by `nFlds`),
      -- and shift outer vars of `tel` by `nFlds`!
      tel'  = goTel 0 tel
      goTel _ [] = []
      goTel dep (a : as) =
        let aShifted = shiftTypeS sig nFlds (dep + 1) a
            aSub     = substManyType sig [conT] dep aShifted
        in aSub : goTel (dep + 1) as
  Right (ctx, VTelEq (s1 ++ d1) (s2 ++ d2) (fTel ++ tel'), id, id)
verifyUnifStep sig ctx (VTelEq (RRecCon r1 s1 : d1) (RRecCon r2 s2 : d2) (REl _ (RRec rn pars) : tel))
               (U.UInjectivityRec rIdx) = do
  let rnN = indexToNat rIdx
  unless (rn == rnN && r1 == rnN && r2 == rnN) $ Left "[Verify] UInjectivityRec record mismatch"
  rt <- at "record" (rawRecs sig) rnN
  let fTel  = instTel sig pars (rawRecFields rt)
      nFlds = fromIntegral (length (rawRecFields rt))
      recT  = RRecCon rnN (varRepeat nFlds)
      tel'  = goTel 0 tel
      goTel _ [] = []
      goTel dep (a : as) =
        let aShifted = shiftTypeS sig nFlds (dep + 1) a
            aSub     = substManyType sig [recT] dep aShifted
        in aSub : goTel (dep + 1) as
  Right (ctx, VTelEq (s1 ++ d1) (s2 ++ d2) (fTel ++ tel'), id, id)
verifyUnifStep _ _ _ _ = Left "[Verify] UnificationStep rule mismatch"

verifyUnifSteps
  :: RawSignature -> VCtx -> VTelEq -> U.UnificationSteps
  -> VResult (VCtx, VTelEq, RawTerm -> RawTerm, RawType -> RawType)
verifyUnifSteps _   ctx eqs U.UStepsNil = Right (ctx, eqs, id, id)
verifyUnifSteps sig ctx eqs (U.UStepsCons st rest) = do
  (ctx1, eqs1, fTm1, fTy1) <- verifyUnifStep sig ctx eqs st
  (ctx2, eqs2, fTm2, fTy2) <- verifyUnifSteps sig ctx1 eqs1 rest
  Right (ctx2, eqs2, fTm2 . fTm1, fTy2 . fTy1)

verifyUnifStop :: VCtx -> VTelEq -> U.UnificationStop -> VResult ()
verifyUnifStop _ (VTelEq _ _ (REl sa _ : _)) _ | isPropSortV sa =
  Left "[Verify] Cannot derive a conflict from proof-irrelevant indices"
verifyUnifStop _ (VTelEq (RDataCon d1 c1 _ : _) (RDataCon d2 c2 _ : _) (_ : _))
               (U.UConflictCon dIdx c1Idx c2Idx) = do
  let dn = indexToNat dIdx
      n1 = indexToNat c1Idx
      n2 = indexToNat c2Idx
  unless (d1 == dn && d2 == dn && c1 == n1 && c2 == n2 && n1 /= n2) $
    Left "[Verify] UConflictCon violated (constructors are equal or mismatched!)"
verifyUnifStop ctx (VTelEq (RVar x : _) (u : _) (_ : _)) (U.UCycleL xIdx iv cp) = do
  unless (x == indexToNat xIdx) $ Left "[Verify] UCycleL variable mismatch"
  verifyIsCtxVar ctx x iv
  verifyCycleProof x u cp
verifyUnifStop ctx (VTelEq (u : _) (RVar x : _) (_ : _)) (U.UCycleR xIdx iv cp) = do
  unless (x == indexToNat xIdx) $ Left "[Verify] UCycleR variable mismatch"
  verifyIsCtxVar ctx x iv
  verifyCycleProof x u cp
verifyUnifStop _ _ _ = Left "[Verify] UnificationStop rule mismatch"

verifyUnifStops :: RawSignature -> VCtx -> VTelEq -> U.UnificationStops -> VResult ()
verifyUnifStops sig ctx eqs (U.UStop steps stp) = do
  (ctx', eqs', _, _) <- verifyUnifSteps sig ctx eqs steps
  verifyUnifStop ctx' eqs' stp

verifyTyBranches :: RawSignature -> VCtx -> Natural -> RawDataEntry -> [RawTerm] -> [RawTerm] -> RawTerm -> RawType -> [RawBranch] -> T.TyBranches -> VResult ()
verifyTyBranches _   _   _ _  _    _   _ _ [] T.TyBsNil = Right ()
verifyTyBranches sig ctx d dt pars ixs u m (RBBranch c rhs : bs) (T.TyBsCons (T.TyBBranch cIdx _ drhs) rest) = do
  unless (c == indexToNat cIdx) $ Left "[Verify] TyBranch constructor mismatch"
  con <- at "constructor" (rawDataCons dt) c
  let nFlds = fromIntegral (length (rawConFields con))
      ctxBr = addCtxTel ctx (instTel sig pars (rawConFields con))
      cargs = varRepeat nFlds
      pars' = map (shiftTermS sig nFlds 0) pars
      ixs'  = map (instTerm sig (pars' ++ cargs)) (rawConIx con)
      ret'  = substManyType sig (RDataCon d c cargs : reverse ixs') 0 (shiftTypeS sig nFlds (fromIntegral (length (rawDataIxs dt)) + 1) m)
  verifyTyTermWithConv sig ctxBr rhs ret' drhs
  verifyTyBranches sig ctx d dt pars ixs u m bs rest
verifyTyBranches sig ctx d dt pars ixs u m (RBBranch c rhs : bs) (T.TyBsCons (T.TyBBranchUnify cIdx _ steps drhs) rest) = do
  unless (c == indexToNat cIdx) $ Left "[Verify] TyBBranchUnify constructor mismatch"
  con <- at "constructor" (rawDataCons dt) c
  let nFlds    = fromIntegral (length (rawConFields con))
      ctxBr    = addCtxTel ctx (instTel sig pars (rawConFields con))
      cargs    = varRepeat nFlds
      pars'    = map (shiftTermS sig nFlds 0) pars
      conIxs   = map (instTerm sig (pars' ++ cargs)) (rawConIx con)
      scrutIxs = map (shiftTermS sig nFlds 0) ixs
      ixTel    = shiftTelS sig nFlds 0 (instTel sig pars (rawDataIxs dt))
      ret'     = substManyType sig (RDataCon d c cargs : reverse conIxs) 0 (shiftTypeS sig nFlds (fromIntegral (length (rawDataIxs dt)) + 1) m)
  (ctx', VTelEq lRem rRem tRem, fTm, fTy) <- verifyUnifSteps sig ctxBr (VTelEq conIxs scrutIxs ixTel) steps
  unless (null lRem && null rRem && null tRem) $
    Left "[Verify] TyBBranchUnify did not solve all index equations!"
  verifyTyTermWithConv sig ctx' (fTm rhs) (fTy ret') drhs
  verifyTyBranches sig ctx d dt pars ixs u m bs rest
verifyTyBranches sig ctx d dt pars ixs u m (RBBranch c rhs : bs) (T.TyBsCons (T.TyBBranchRed cIdx _ drhs) rest) = do
  unless (c == indexToNat cIdx) $ Left "[Verify] TyBBranchRed constructor mismatch"
  whnf sig ctx defaultWhnfFuel u >>= \case
    RDataCon d' c' args0 | d' == d && c' == c -> do
      let subRhs = substMany sig (reverse args0) 0 rhs
          retTy  = substManyType sig (u : reverse ixs) 0 m
      verifyTyTermWithConv sig ctx subRhs retTy drhs
      verifyTyBranches sig ctx d dt pars ixs u m bs rest
    other -> Left $ "[Verify] TyBBranchRed scrutinee did not reduce to matching constructor: " <> show other
verifyTyBranches sig ctx d dt pars ixs u m (RBAbsurd c : bs) (T.TyBsCons (T.TyBAbsurd cIdx stops) rest) = do
  unless (c == indexToNat cIdx) $ Left "[Verify] TyBAbsurd constructor mismatch"
  con <- at "constructor" (rawDataCons dt) c
  let nFlds    = fromIntegral (length (rawConFields con))
      ctxBr    = addCtxTel ctx (instTel sig pars (rawConFields con))
      cargs    = varRepeat nFlds
      pars'    = map (shiftTermS sig nFlds 0) pars
      conIxs   = map (instTerm sig (pars' ++ cargs)) (rawConIx con)
      scrutIxs = map (shiftTermS sig nFlds 0) ixs
      ixTel    = shiftTelS sig nFlds 0 (instTel sig pars (rawDataIxs dt))
  verifyUnifStops sig ctxBr (VTelEq conIxs scrutIxs ixTel) stops
  verifyTyBranches sig ctx d dt pars ixs u m bs rest
verifyTyBranches sig ctx d dt pars ixs u m (RBAbsurd c : bs) (T.TyBsCons (T.TyBAbsurdRed cIdx c0Idx) rest) = do
  unless (c == indexToNat cIdx) $ Left "[Verify] TyBAbsurdRed constructor mismatch"
  whnf sig ctx defaultWhnfFuel u >>= \case
    RDataCon d' c0 _ | d' == d && c0 == indexToNat c0Idx && c0 /= c ->
      verifyTyBranches sig ctx d dt pars ixs u m bs rest
    other -> Left $ "[Verify] TyBAbsurdRed scrutinee did not reduce to a DIFFERENT constructor: " <> show other
verifyTyBranches _ _ _ _ _ _ _ _ _ _ = Left "[Verify] TyBranches mismatch"

shiftTelS :: RawSignature -> Natural -> Natural -> [RawType] -> [RawType]
shiftTelS _   _ _ []     = []
shiftTelS sig d c (a:as) = shiftTypeS sig d c a : shiftTelS sig d (c + 1) as

-- | Independent rank lookup for PosRanks (matches `Agda.Core.Name.lookupIdxNat`)
rankAtV :: [Natural] -> Natural -> Natural
rankAtV rs i =
  let idx = fromIntegral i
  in if idx < length rs then rs !! idx else 0

dataRankV :: PosRanks -> Natural -> Natural
dataRankV pr = rankAtV (dataRanks pr)

recRankV :: PosRanks -> Natural -> Natural
recRankV pr = rankAtV (recRanks pr)

defRankV :: PosRanks -> Natural -> Natural
defRankV pr = rankAtV (defRanks pr)

-- | Independent syntactic rank-bound check for FunctionDef bodies (certifies `NoOccDefRank` soundness).
termRankBoundedV :: PosRanks -> Natural -> RawTerm -> Bool
termRankBoundedV pr r t = case t of
  RVar _           -> True
  RDef g           -> defRankV pr g <= r
  RData d' ps is   -> dataRankV pr d' <= r && all (termRankBoundedV pr r) ps && all (termRankBoundedV pr r) is
  RRec rn ps       -> recRankV pr rn <= r && all (termRankBoundedV pr r) ps
  RDataCon d' _ us -> dataRankV pr d' <= r && all (termRankBoundedV pr r) us
  RRecCon rn us    -> recRankV pr rn <= r && all (termRankBoundedV pr r) us
  RLam b           -> termRankBoundedV pr r b
  RApp u v         -> termRankBoundedV pr r u && termRankBoundedV pr r v
  RProj rn u _     -> recRankV pr rn <= r && termRankBoundedV pr r u
  RCase d' u bs m  ->
    dataRankV pr d' <= r && termRankBoundedV pr r u && typeRankBoundedV pr r m
      && all (\case RBBranch _ rhs -> termRankBoundedV pr r rhs; RBAbsurd _ -> True) bs
  RPi _ a b        -> typeRankBoundedV pr r a && typeRankBoundedV pr r b
  RSort s          -> sortRankBoundedV pr r s
  RLevel           -> True
  RLZero           -> True
  RLSuc u          -> termRankBoundedV pr r u
  RLMax u v        -> termRankBoundedV pr r u && termRankBoundedV pr r v
  RPrimTy _        -> True
  RLit _           -> True
  RLet u v         -> termRankBoundedV pr r u && termRankBoundedV pr r v
  RAnn u a         -> termRankBoundedV pr r u && typeRankBoundedV pr r a

sortRankBoundedV :: PosRanks -> Natural -> RawSort -> Bool
sortRankBoundedV pr r (RSTyp l)     = termRankBoundedV pr r l
sortRankBoundedV pr r (RSProp l)    = termRankBoundedV pr r l
sortRankBoundedV pr r (RSSSet l)    = termRankBoundedV pr r l
sortRankBoundedV _  _ (RSInf _)     = True
sortRankBoundedV _  _ (RSPropInf _) = True
sortRankBoundedV _  _ (RSSSetInf _) = True

typeRankBoundedV :: PosRanks -> Natural -> RawType -> Bool
typeRankBoundedV pr r (REl s u) = sortRankBoundedV pr r s && termRankBoundedV pr r u

verifyWfDefRanks :: PosRanks -> Natural -> [RawDefEntry] -> SC.WfDefRankTab -> VResult ()
verifyWfDefRanks _  _ []     SC.WDRTNil = Right ()
verifyWfDefRanks pr f (d:ds) (SC.WDRTCons wdr rest) = do
  case (rawDefBody d, wdr) of
    (RFunctionDef body, P.WDRFun) ->
      unless (termRankBoundedV pr (defRankV pr f) body) $
        Left $ "[Verify] WfDefRank violated for def " <> rawDefName d <> " (body exceeds defRank!)"
    (RAxiomDef, P.WDRAxiom) -> Right ()
    _ -> Left $ "[Verify] WfDefRank rule mismatch for def " <> rawDefName d
  verifyWfDefRanks pr (f + 1) ds rest
verifyWfDefRanks _ _ _ _ = Left "[Verify] WfDefRankTab length mismatch"

-- | Independent verification of Rank-Indexed Mutual Strict Positivity (`NoOcc`, `SPType`, `SPTelescope`)
verifyNoOcc :: RawSignature -> PosRanks -> Natural -> VCtx -> RawTerm -> P.NoOcc -> VResult ()
verifyNoOcc sig pr r ctx u (P.NoOccRed p) = do
  u' <- whnf sig ctx defaultWhnfFuel u
  verifyNoOcc sig pr r ctx u' p
verifyNoOcc _   _  _ _   (RVar _) (P.NoOccVar _) = Right ()
verifyNoOcc sig _  _ _   (RDef f) (P.NoOccDef fIdx) = do
  unless (f == indexToNat fIdx) $ Left "[Verify] NoOccDef mismatch"
  entry <- at "def" (rawDefs sig) f
  case rawDefBody entry of
    RAxiomDef -> Right ()
    _         -> Left "[Verify] NoOccDef used on non-axiom!"
verifyNoOcc _   pr r _   (RDef f) (P.NoOccDefRank fIdx) = do
  unless (f == indexToNat fIdx && defRankV pr f < r) $
    Left "[Verify] NoOccDefRank: function rank violation (possible alias positivity cycle)!"
verifyNoOcc sig pr r ctx (RData d' ps is) (P.NoOccData dIdx nps nis) = do
  unless (d' == indexToNat dIdx && dataRankV pr d' < r) $
    Left "[Verify] NoOccData: rank violation (possible negative or mutual positivity cycle)!"
  verifyNoOccTermS sig pr r ctx ps nps
  verifyNoOccTermS sig pr r ctx is nis
verifyNoOcc sig pr r ctx (RRec rn ps) (P.NoOccRec rIdx nps) = do
  unless (rn == indexToNat rIdx && recRankV pr rn < r) $
    Left "[Verify] NoOccRec: rank violation (possible negative or mutual positivity cycle)!"
  verifyNoOccTermS sig pr r ctx ps nps
verifyNoOcc sig pr r ctx (RDataCon d' c us) (P.NoOccDataCon dIdx cIdx nus) = do
  unless (d' == indexToNat dIdx && c == indexToNat cIdx && dataRankV pr d' < r) $
    Left "[Verify] NoOccDataCon: rank violation!"
  verifyNoOccTermS sig pr r ctx us nus
verifyNoOcc sig pr r ctx (RRecCon rn us) (P.NoOccRecCon rIdx nus) = do
  unless (rn == indexToNat rIdx && recRankV pr rn < r) $
    Left "[Verify] NoOccRecCon: rank violation!"
  verifyNoOccTermS sig pr r ctx us nus
verifyNoOcc sig pr r ctx (RApp u v) (P.NoOccApp nu nv) =
  verifyNoOcc sig pr r ctx u nu >> verifyNoOcc sig pr r ctx v nv
verifyNoOcc sig pr r ctx (RProj rn u f) (P.NoOccProj rIdx fIdx nu) = do
  unless (rn == indexToNat rIdx && f == indexToNat fIdx && recRankV pr rn < r) $
    Left "[Verify] NoOccProj: rank violation!"
  verifyNoOcc sig pr r ctx u nu
verifyNoOcc sig pr r ctx (RPi _ a b) (P.NoOccPi na nb) = do
  verifyNoOcc sig pr r ctx (rawUnType a) na
  verifyNoOcc sig pr r (VVar a : ctx) (rawUnType b) nb
verifyNoOcc sig pr r ctx (RSort (RSTyp l)) (P.NoOccSortTyp nl) =
  verifyNoOcc sig pr r ctx l nl
verifyNoOcc sig pr r ctx (RSort (RSProp l)) (P.NoOccSortProp nl) =
  verifyNoOcc sig pr r ctx l nl
verifyNoOcc sig pr r ctx (RSort (RSSSet l)) (P.NoOccSortSSet nl) =
  verifyNoOcc sig pr r ctx l nl
verifyNoOcc _   _  _ _   (RSort (RSInf _)) P.NoOccSortInf = Right ()
verifyNoOcc _   _  _ _   (RSort (RSPropInf _)) P.NoOccSortPropInf = Right ()
verifyNoOcc _   _  _ _   (RSort (RSSSetInf _)) P.NoOccSortSSetInf = Right ()
verifyNoOcc _   _  _ _   RLevel P.NoOccLevel = Right ()
verifyNoOcc _   _  _ _   RLZero P.NoOccLZero = Right ()
verifyNoOcc sig pr r ctx (RLSuc u) (P.NoOccLSuc nu) =
  verifyNoOcc sig pr r ctx u nu
verifyNoOcc sig pr r ctx (RLMax u v) (P.NoOccLMax nu nv) =
  verifyNoOcc sig pr r ctx u nu >> verifyNoOcc sig pr r ctx v nv
verifyNoOcc _   _  _ _   (RPrimTy _) P.NoOccPrimTy = Right ()
verifyNoOcc _   _  _ _   (RLit _) P.NoOccLit = Right ()
verifyNoOcc sig pr r ctx (RAnn u a) (P.NoOccAnn nu na) =
  verifyNoOcc sig pr r ctx u nu >> verifyNoOcc sig pr r ctx (rawUnType a) na
verifyNoOcc sig pr r ctx (RLam b) (P.NoOccLam nb) =
  verifyNoOcc sig pr r (VVar (sortTypeV levelSortV) : ctx) b nb
verifyNoOcc sig pr r ctx (RCase d' u bs m) (P.NoOccCase dIdx _ _ _ nu nm nbs) = do
  unless (d' == indexToNat dIdx && dataRankV pr d' < r) $
    Left "[Verify] NoOccCase: rank violation!"
  verifyNoOcc sig pr r ctx u nu
  dt <- at "data" (rawDatas sig) d'
  let dummyPars = replicate (length (rawDataPars dt)) (RSort levelSortV)
      ctxIx     = addCtxTel ctx (instTel sig dummyPars (rawDataIxs dt))
      tx        = REl (instSort sig dummyPars (rawDataSort dt)) (RSort levelSortV)
  verifyNoOcc sig pr r (VVar tx : ctxIx) (rawUnType m) nm
  verifyNoOccBranches sig pr r ctx d' dt bs nbs
verifyNoOcc _ _ _ _ u _ = Left $ "[Verify] NoOcc rule mismatch on " <> show u

verifyNoOccTermS :: RawSignature -> PosRanks -> Natural -> VCtx -> [RawTerm] -> P.NoOccTermS -> VResult ()
verifyNoOccTermS _   _  _ _   []     P.NoOccNil = Right ()
verifyNoOccTermS sig pr r ctx (u:us) (P.NoOccCons nu nus) =
  verifyNoOcc sig pr r ctx u nu >> verifyNoOccTermS sig pr r ctx us nus
verifyNoOccTermS _ _ _ _ _ _ = Left "[Verify] NoOccTermS mismatch"

verifyNoOccBranches :: RawSignature -> PosRanks -> Natural -> VCtx -> Natural -> RawDataEntry -> [RawBranch] -> P.NoOccBranches -> VResult ()
verifyNoOccBranches _   _  _ _   _ _  []                   P.NoOccBsNil = Right ()
verifyNoOccBranches sig pr r ctx d' dt (RBBranch c rhs : bs) (P.NoOccBsCons (P.NoOccBBranch cIdx _ _ nrhs) rest) = do
  unless (c == indexToNat cIdx) $ Left "[Verify] NoOccBranch mismatch"
  con <- at "constructor" (rawDataCons dt) c
  let dummyCtx = replicate (length (rawConFields con)) (VVar (sortTypeV levelSortV)) ++ ctx
  verifyNoOcc sig pr r dummyCtx rhs nrhs
  verifyNoOccBranches sig pr r ctx d' dt bs rest
verifyNoOccBranches sig pr r ctx d' dt (RBAbsurd c : bs) (P.NoOccBsCons (P.NoOccBAbsurd cIdx _) rest) = do
  unless (c == indexToNat cIdx) $ Left "[Verify] NoOccBAbsurd mismatch"
  verifyNoOccBranches sig pr r ctx d' dt bs rest
verifyNoOccBranches _ _ _ _ _ _ _ _ = Left "[Verify] NoOccBranches mismatch"

verifySPBranches :: RawSignature -> PosRanks -> Natural -> VCtx -> Natural -> RawDataEntry -> [RawBranch] -> P.SPBranches -> VResult ()
verifySPBranches _   _  _ _   _ _  []                   P.SPBsNil = Right ()
verifySPBranches sig pr r ctx d' dt (RBBranch c rhs : bs) (P.SPBsCons (P.SPBBranch cIdx _ _ srhs) rest) = do
  unless (c == indexToNat cIdx) $ Left "[Verify] SPBranch mismatch"
  con <- at "constructor" (rawDataCons dt) c
  let dummyCtx = replicate (length (rawConFields con)) (VVar (sortTypeV levelSortV)) ++ ctx
  verifySPType sig pr r dummyCtx rhs srhs
  verifySPBranches sig pr r ctx d' dt bs rest
verifySPBranches sig pr r ctx d' dt (RBAbsurd c : bs) (P.SPBsCons (P.SPBAbsurd cIdx _) rest) = do
  unless (c == indexToNat cIdx) $ Left "[Verify] SPBAbsurd mismatch"
  verifySPBranches sig pr r ctx d' dt bs rest
verifySPBranches _ _ _ _ _ _ _ _ = Left "[Verify] SPBranches mismatch"

varNoOccV :: Natural -> RawTerm -> Bool
varNoOccV k (RVar x)           = x /= k
varNoOccV _ (RDef _)           = True
varNoOccV k (RData _ ps is)    = all (varNoOccV k) ps && all (varNoOccV k) is
varNoOccV k (RRec _ ps)        = all (varNoOccV k) ps
varNoOccV k (RDataCon _ _ us)  = all (varNoOccV k) us
varNoOccV k (RRecCon _ us)     = all (varNoOccV k) us
varNoOccV k (RLam b)           = varNoOccV (k + 1) b
varNoOccV k (RApp u v)         = varNoOccV k u && varNoOccV k v
varNoOccV k (RProj _ u _)      = varNoOccV k u
varNoOccV k (RCase d u bs m)   = varNoOccV k u && all (varNoOccBrV k) bs && varNoOccTypeV k m
  where
    varNoOccBrV _ (RBAbsurd _)   = True
    varNoOccBrV j (RBBranch _ b) = varNoOccV j b  -- conservative: only called with exact shifts below
varNoOccV k (RPi _ a b)        = varNoOccTypeV k a && varNoOccTypeV (k + 1) b
varNoOccV k (RSort s)          = varNoOccSortV k s
varNoOccV _ RLevel             = True
varNoOccV _ RLZero             = True
varNoOccV k (RLSuc l)          = varNoOccV k l
varNoOccV k (RLMax l1 l2)      = varNoOccV k l1 && varNoOccV k l2
varNoOccV _ (RPrimTy _)        = True
varNoOccV _ (RLit _)           = True
varNoOccV k (RLet u v)         = varNoOccV k u && varNoOccV (k + 1) v
varNoOccV k (RAnn u a)         = varNoOccV k u && varNoOccTypeV k a

varNoOccSortV :: Natural -> RawSort -> Bool
varNoOccSortV k (RSTyp l)  = varNoOccV k l
varNoOccSortV k (RSProp l) = varNoOccV k l
varNoOccSortV k (RSSSet l) = varNoOccV k l
varNoOccSortV _ _          = True

varNoOccTypeV :: Natural -> RawType -> Bool
varNoOccTypeV k (REl s u) = varNoOccSortV k s && varNoOccV k u

varNoOccTelV :: Natural -> [(Qty, RawType)] -> Bool
varNoOccTelV _ []             = True
varNoOccTelV k ((_, a) : tel) = varNoOccTypeV k a && varNoOccTelV (k + 1) tel

varStrictPosDataV :: Natural -> Natural -> Natural -> RawTerm -> Bool
varStrictPosDataV _ _ _ (RVar _) = True
varStrictPosDataV d' tPos k (RPi _ a b) =
  varNoOccTypeV k a && varStrictPosDataV d' tPos (k + 1) (rawUnType b)
varStrictPosDataV d' tPos k (RData d'' ps is)
  | d'' == d' = all checkP (zip [0..] ps) && all (varNoOccV k) is
  | otherwise = all (varNoOccV k) ps && all (varNoOccV k) is
  where
    checkP (cPos, RVar x) | x == k = cPos == tPos
                          | otherwise = True
    checkP (_, u) = varNoOccV k u
varStrictPosDataV _ _ k (RRec _ ps) = all (varNoOccV k) ps
varStrictPosDataV d' tPos k (RAnn u a) = varStrictPosDataV d' tPos k u && varNoOccTypeV k a
varStrictPosDataV _ _ k u = varNoOccV k u

varStrictPosDataTelV :: Natural -> Natural -> Natural -> [(Qty, RawType)] -> Bool
varStrictPosDataTelV _ _ _ [] = True
varStrictPosDataTelV d' tPos k ((_, a) : tel) =
  varStrictPosDataV d' tPos k (rawUnType a) && varStrictPosDataTelV d' tPos (k + 1) tel

dataParamStrictPosV :: RawSignature -> Natural -> VResult [Bool]
dataParamStrictPosV sig d' = do
  dt <- at "data" (rawDatas sig) d'
  let nPars = fromIntegral (length (rawDataPars dt)) :: Natural
  pure
    [ let remK = nPars - 1 - curPos
      in varNoOccTelV remK (rawDataIxs dt)
         && all (\con -> varStrictPosDataTelV d' curPos remK (rawConFields con)
                      && all (varNoOccV (fromIntegral (length (rawConFields con)) + remK)) (rawConIx con))
                (rawDataCons dt)
    | curPos <- [0 .. nPars - 1]
    ]

varStrictPosRecV :: Natural -> RawTerm -> Bool
varStrictPosRecV _ (RVar _)    = True
varStrictPosRecV k (RPi _ a b) = varNoOccTypeV k a && varStrictPosRecV (k + 1) (rawUnType b)
varStrictPosRecV k (RAnn u a)  = varStrictPosRecV k u && varNoOccTypeV k a
varStrictPosRecV k u           = varNoOccV k u

varStrictPosRecTelV :: Natural -> [(Qty, RawType)] -> Bool
varStrictPosRecTelV _ []             = True
varStrictPosRecTelV k ((_, a) : tel) = varStrictPosRecV k (rawUnType a) && varStrictPosRecTelV (k + 1) tel

recParamStrictPosV :: RawSignature -> Natural -> VResult [Bool]
recParamStrictPosV sig rn = do
  rt <- at "rec" (rawRecs sig) rn
  let nPars = fromIntegral (length (rawRecPars rt)) :: Natural
  pure [ varStrictPosRecTelV (nPars - 1 - curPos) (rawRecFields rt) | curPos <- [0 .. nPars - 1] ]

verifySPParTermS :: RawSignature -> PosRanks -> Natural -> VCtx -> [Bool] -> [RawTerm] -> P.SPParTermS -> VResult ()
verifySPParTermS _ _ _ _ [] [] P.SPParNil = Right ()
verifySPParTermS sig pr r ctx (False : ms) (u : us) (P.SPParConsNoOcc nu rest) = do
  verifyNoOcc sig pr r ctx u nu
  verifySPParTermS sig pr r ctx ms us rest
verifySPParTermS sig pr r ctx (True : ms) (u : us) (P.SPParConsSP su rest) = do
  verifySPType sig pr r ctx u su
  verifySPParTermS sig pr r ctx ms us rest
verifySPParTermS _ _ _ _ _ _ _ = Left "[Verify] SPParTermS mask/arity mismatch!"

verifySPType :: RawSignature -> PosRanks -> Natural -> VCtx -> RawTerm -> P.SPType -> VResult ()
verifySPType sig pr r ctx u (P.SPNoOcc n) = verifyNoOcc sig pr r ctx u n
verifySPType sig pr r ctx u (P.SPRed p)   = whnf sig ctx defaultWhnfFuel u >>= \u' -> verifySPType sig pr r ctx u' p
verifySPType sig pr r ctx (RData d' ps is) (P.SPData dIdx nps nis) = do
  unless (d' == indexToNat dIdx && dataRankV pr d' <= r) $
    Left "[Verify] SPData rank/datatype violation!"
  verifyNoOccTermS sig pr r ctx ps nps
  verifyNoOccTermS sig pr r ctx is nis
verifySPType sig pr r ctx (RData d' ps is) (P.SPDataNested dIdx sps nis) = do
  unless (d' == indexToNat dIdx && dataRankV pr d' < r) $
    Left "[Verify] SPDataNested rank/datatype violation!"
  mask <- dataParamStrictPosV sig d'
  verifySPParTermS sig pr r ctx mask ps sps
  verifyNoOccTermS sig pr r ctx is nis
verifySPType sig pr r ctx (RRec rn ps) (P.SPRec rIdx nps) = do
  unless (rn == indexToNat rIdx && recRankV pr rn <= r) $
    Left "[Verify] SPRec rank/record violation!"
  verifyNoOccTermS sig pr r ctx ps nps
verifySPType sig pr r ctx (RRec rn ps) (P.SPRecNested rIdx sps) = do
  unless (rn == indexToNat rIdx && recRankV pr rn < r) $
    Left "[Verify] SPRecNested rank/record violation!"
  mask <- recParamStrictPosV sig rn
  verifySPParTermS sig pr r ctx mask ps sps
verifySPType sig pr r ctx (RPi _ a b) (P.SPPi na sb) = do
  verifyNoOcc sig pr r ctx (rawUnType a) na
  verifySPType sig pr r (VVar a : ctx) (rawUnType b) sb
verifySPType sig pr r ctx (RCase d' u bs m) (P.SPCase dIdx _ _ _ nu nm sbs) = do
  unless (d' == indexToNat dIdx && dataRankV pr d' < r) $
    Left "[Verify] SPCase rank violation!"
  verifyNoOcc sig pr r ctx u nu
  dt <- at "data" (rawDatas sig) d'
  let dummyPars = replicate (length (rawDataPars dt)) (RSort levelSortV)
      ctxIx     = addCtxTel ctx (instTel sig dummyPars (rawDataIxs dt))
      tx        = REl (instSort sig dummyPars (rawDataSort dt)) (RSort levelSortV)
  verifyNoOcc sig pr r (VVar tx : ctxIx) (rawUnType m) nm
  verifySPBranches sig pr r ctx d' dt bs sbs
verifySPType _ _ _ _ u _ = Left $ "[Verify] SPType rule mismatch on " <> show u

verifySPTel :: RawSignature -> PosRanks -> Natural -> VCtx -> [RawType] -> P.SPTelescope -> VResult ()
verifySPTel _   _  _ _   []     P.SPTelEmpty = Right ()
verifySPTel sig pr r ctx (a:as) (P.SPTelExtend sp rest) = do
  verifySPType sig pr r ctx (rawUnType a) sp
  verifySPTel sig pr r (VVar a : ctx) as rest
verifySPTel _ _ _ _ _ _ = Left "[Verify] SPTelescope mismatch"

-- | Independent verification of Well-Formedness tables
verifyWfTel :: RawSignature -> VCtx -> [RawType] -> W.WfTelescope -> VResult ()
verifyWfTel _   _   []     W.WfTelEmpty = Right ()
verifyWfTel sig ctx (a:as) (W.WfTelExtend da rest) = do
  verifyTyTermWithConv sig ctx (rawUnType a) (sortTypeV (rawTypeSort a)) da
  verifyWfTel sig (VVar a : ctx) as rest
verifyWfTel _ _ _ _ = Left "[Verify] WfTelescope mismatch"

verifyWfTelB :: RawSignature -> VCtx -> RawSort -> Bool -> [RawType] -> W.WfTelescopeBounded -> VResult ()
verifyWfTelB _   _   _ _     []     W.WfTelBEmpty = Right ()
verifyWfTelB sig ctx k isRec (a:as) (W.WfTelBExtend da leq rest) = do
  unless (not isRec || propProjOkV k (rawTypeSort a)) $
    Left "[Verify] WfTelescopeBounded: relevant (Set) field inside Prop record!"
  verifyTyTermWithConv sig ctx (rawUnType a) (sortTypeV (rawTypeSort a)) da
  verifySortLeq sig ctx (rawTypeSort a) k leq
  verifyWfTelB sig (VVar a : ctx) (shiftSortS sig 1 0 k) isRec as rest
verifyWfTelB _ _ _ _ _ _ = Left "[Verify] WfTelescopeBounded mismatch"

verifyWfDatas :: RawSignature -> Natural -> [RawDataEntry] -> SC.WfDataTab -> VResult ()
verifyWfDatas _   _ []      SC.WDTNil = Right ()
verifyWfDatas sig d (dt:ds) (SC.WDTCons (W.MkWfDatatype dIdx wPars wSort wIxs) rest) = do
  unless (d == indexToNat dIdx) $ Left "[Verify] WfDatatype index mismatch"
  let ctxPars = addCtxTel [] (telTys (rawDataPars dt))
  verifyWfTel sig [] (telTys (rawDataPars dt)) wPars
  verifyWfSort sig ctxPars (rawDataSort dt) wSort
  verifyWfTel sig ctxPars (telTys (rawDataIxs dt)) wIxs
  verifyWfDatas sig (d + 1) ds rest
verifyWfDatas _ _ _ _ = Left "[Verify] WfDataTab length mismatch"

verifyWfConsForData :: RawSignature -> PosRanks -> Natural -> RawDataEntry -> Natural -> [RawConEntry] -> SC.WfConTab -> VResult ()
verifyWfConsForData _   _  _ _  _ []       SC.WCTNil = Right ()
verifyWfConsForData sig pr d dt c (con:cs) (SC.WCTCons (W.MkWfDataConstructor dIdx cIdx wfFlds spFlds tyIx) rest) = do
  unless (d == indexToNat dIdx && c == indexToNat cIdx) $ Left "[Verify] WfDataConstructor index mismatch"
  let ctxPars = addCtxTel [] (telTys (rawDataPars dt))
      ctxCon  = addCtxTel ctxPars (telTys (rawConFields con))
      nFlds   = fromIntegral (length (rawConFields con))
      ixTel'  = shiftTelS sig nFlds 0 (telTys (rawDataIxs dt))
  verifyWfTelB sig ctxPars (rawDataSort dt) False (telTys (rawConFields con)) wfFlds
  verifySPTel  sig pr (dataRankV pr d) ctxPars (telTys (rawConFields con)) spFlds
  verifyTyTermS sig ctxCon (rawConIx con) ixTel' tyIx
  verifyWfConsForData sig pr d dt (c + 1) cs rest
verifyWfConsForData _ _ _ _ _ _ _ = Left "[Verify] WfConTab mismatch"

verifyWfAllCons :: RawSignature -> PosRanks -> Natural -> [RawDataEntry] -> SC.WfAllConTab -> VResult ()
verifyWfAllCons _   _  _ []      SC.WACTNil = Right ()
verifyWfAllCons sig pr d (dt:ds) (SC.WACTCons ctab rest) = do
  verifyWfConsForData sig pr d dt 0 (rawDataCons dt) ctab
  verifyWfAllCons sig pr (d + 1) ds rest
verifyWfAllCons _ _ _ _ _ = Left "[Verify] WfAllConTab mismatch"

verifyWfRecs :: RawSignature -> PosRanks -> Natural -> [RawRecEntry] -> SC.WfRecTab -> VResult ()
verifyWfRecs _   _  _ []      SC.WRTNil = Right ()
verifyWfRecs sig pr r (rt:rs) (SC.WRTCons (W.MkWfRecord rIdx wPars wSort wFlds spFlds) rest) = do
  unless (r == indexToNat rIdx) $ Left "[Verify] WfRecord index mismatch"
  unless (not (rawRecCoinductive rt && rawRecEta rt)) $
    Left "[Verify] WfRecord: coinductive record cannot have eta-equality!"
  let ctxPars = addCtxTel [] (telTys (rawRecPars rt))
  verifyWfTel sig [] (telTys (rawRecPars rt)) wPars
  verifyWfSort sig ctxPars (rawRecSort rt) wSort
  verifyWfTelB sig ctxPars (rawRecSort rt) True (telTys (rawRecFields rt)) wFlds
  verifySPTel  sig pr (recRankV pr r) ctxPars (telTys (rawRecFields rt)) spFlds
  verifyWfRecs sig pr (r + 1) rs rest
verifyWfRecs _ _ _ _ _ = Left "[Verify] WfRecTab mismatch"

verifyWfDefs :: RawSignature -> Natural -> [RawDefEntry] -> SC.WfDefTab -> VResult ()
verifyWfDefs _   _ []        SC.WDFTNil = Right ()
verifyWfDefs sig f (def:dfs) (SC.WDFTCons wf rest) = do
  case (rawDefBody def, wf) of
    (RFunctionDef body, W.MkWfFunDef fIdx wfTy tyBody) -> do
      unless (f == indexToNat fIdx) $ Left "[Verify] WfFunDef index mismatch"
      let ty = rawDefType def
      verifyTyTermWithConv sig [] (rawUnType ty) (sortTypeV (rawTypeSort ty)) wfTy
      verifyTyTermWithConv sig [] body ty tyBody
    (RAxiomDef, W.MkWfAxiomDef fIdx wfTy) -> do
      unless (f == indexToNat fIdx) $ Left "[Verify] WfAxiomDef index mismatch"
      let ty = rawDefType def
      verifyTyTermWithConv sig [] (rawUnType ty) (sortTypeV (rawTypeSort ty)) wfTy
    _ -> Left $ "[Verify] WfDef mismatch for " <> rawDefName def
  verifyWfDefs sig (f + 1) dfs rest
verifyWfDefs _ _ _ _ = Left "[Verify] WfDefTab mismatch"

-- | Independent verification of Size-Change Termination (`WfTermination`, `DefCallsCovered`,
--   `PeelCallsCovered`, `TermCallsCovered`, transitive closure, and idempotent diagonal descent).
--   Implements all matrix, environment, and pattern-equation logic independently over `RawSignature`.
type VSizeRow = [TM.Order]
type VCallMat = [VSizeRow]

data VPatEq = VPatEq Natural Natural [Natural] Natural

shiftPatEqsV :: Natural -> [VPatEq] -> [VPatEq]
shiftPatEqsV 0 eqs = eqs
shiftPatEqsV d eqs = map (\(VPatEq dn cn args sc) -> VPatEq dn cn (map (+ d) args) (sc + d)) eqs

compOrderV :: TM.Order -> TM.Order -> TM.Order
compOrderV TM.OLt TM.OLt = TM.OLt
compOrderV TM.OLt TM.OLe = TM.OLt
compOrderV TM.OLe TM.OLt = TM.OLt
compOrderV TM.OLe TM.OLe = TM.OLe
compOrderV _      _      = TM.OUn

minOrderV :: TM.Order -> TM.Order -> TM.Order
minOrderV TM.OLt _      = TM.OLt
minOrderV _      TM.OLt = TM.OLt
minOrderV TM.OLe _      = TM.OLe
minOrderV _      TM.OLe = TM.OLe
minOrderV TM.OUn TM.OUn = TM.OUn

descOrderV :: TM.Order -> TM.Order
descOrderV TM.OLt = TM.OLt
descOrderV TM.OLe = TM.OLt
descOrderV TM.OUn = TM.OUn

appStrictOrderV :: TM.Order -> TM.Order
appStrictOrderV TM.OLt = TM.OLt
appStrictOrderV _      = TM.OUn

unknownRowV :: Natural -> VSizeRow
unknownRowV n = replicate (fromIntegral n) TM.OUn

unitRowV :: Natural -> Natural -> VSizeRow
unitRowV pos total =
  [ if i == pos then TM.OLe else TM.OUn | i <- take (fromIntegral total) [0..] ]

mulRowMatV :: Natural -> VSizeRow -> VCallMat -> VSizeRow
mulRowMatV ar [] _ = unknownRowV ar
mulRowMatV ar _ [] = unknownRowV ar
mulRowMatV ar (c : cs) (r : rows) =
  let scaled = map (compOrderV c) r
      rest   = mulRowMatV ar cs rows
  in zipWith minOrderV scaled rest

mulMatV :: Natural -> VCallMat -> VCallMat -> VCallMat
mulMatV ar m2 m1 = map (\r2 -> mulRowMatV ar r2 m1) m2

edgeEqV :: Natural -> Natural -> VCallMat -> TM.CallEdge -> Bool
edgeEqV s d m (TM.MkCallEdge s' _ d' m') = s == s' && d == d' && m == m'

edgeInV :: Natural -> Natural -> VCallMat -> [TM.CallEdge] -> Bool
edgeInV s d m = any (edgeEqV s d m)

hasStrictDiagV :: VCallMat -> Bool
hasStrictDiagV m =
  any (\(i, row) -> i < length row && row !! i == TM.OLt) (zip [0..] m)

rawFunArity :: RawTerm -> Natural
rawFunArity (RLam b) = 1 + rawFunArity b
rawFunArity _        = 0

rawUnAppSpine :: RawTerm -> (RawTerm, [RawTerm])
rawUnAppSpine t = go t []
  where
    go (RApp u v) acc = go u (v : acc)
    go hd         acc = (hd, acc)

findPatEqV :: Natural -> Natural -> [Natural] -> [VPatEq] -> Maybe Natural
findPatEqV _ _ _ [] = Nothing
findPatEqV dn cn args (VPatEq dn' cn' args' sc : rest)
  | dn == dn' && cn == cn' && args == args' = Just sc
  | otherwise = findPatEqV dn cn args rest

evalRawTermVar :: [VPatEq] -> RawTerm -> Maybe Natural
evalRawTermVar _   (RVar x) = Just x
evalRawTermVar eqs (RAnn u _) = evalRawTermVar eqs u
evalRawTermVar eqs (RDataCon d c args) =
  traverse (evalRawTermVar eqs) args >>= \vs -> findPatEqV d c vs eqs
evalRawTermVar _ _ = Nothing

lookupSizeRowV :: [VSizeRow] -> Natural -> VResult VSizeRow
lookupSizeRowV = at "size env"

nullaryRowV :: Natural -> [VSizeRow] -> VSizeRow
nullaryRowV ar = foldr (\r acc -> zipWith minOrderV (map appStrictOrderV r) acc) (unknownRowV ar)

termSizeRowV :: Natural -> [VSizeRow] -> [VPatEq] -> RawTerm -> VResult VSizeRow
termSizeRowV _  env _   (RVar x)   = lookupSizeRowV env x
termSizeRowV ar env eqs (RAnn u _) = termSizeRowV ar env eqs u
termSizeRowV ar env eqs (RApp u _) = map appStrictOrderV <$> termSizeRowV ar env eqs u
termSizeRowV ar env eqs (RDataCon d c []) =
  let base = nullaryRowV ar env
  in case findPatEqV d c [] eqs of
       Just sc -> zipWith minOrderV base <$> lookupSizeRowV env sc
       Nothing -> Right base
termSizeRowV ar env eqs (RDataCon d c args) =
  case traverse (evalRawTermVar eqs) args >>= \vs -> findPatEqV d c vs eqs of
    Just sc -> lookupSizeRowV env sc
    Nothing -> Right (unknownRowV ar)
termSizeRowV ar _ _ _ = Right (unknownRowV ar)

guardStepV :: Bool -> TM.Order -> TM.Order
guardStepV True  TM.OLe = TM.OLt
guardStepV True  TM.OLt = TM.OLt
guardStepV True  TM.OUn = TM.OUn
guardStepV False g      = g

buildArgRowsV :: Natural -> Natural -> [VSizeRow] -> [VPatEq] -> [RawTerm] -> VResult VCallMat
buildArgRowsV _  0 _   _   _        = Right []
buildArgRowsV ar m env eqs []       = ((TM.OUn : unknownRowV ar) :) <$> buildArgRowsV ar (m - 1) env eqs []
buildArgRowsV ar m env eqs (a:rest) = (:) <$> ((TM.OUn :) <$> termSizeRowV ar env eqs a) <*> buildArgRowsV ar (m - 1) env eqs rest

buildCallMatV :: TM.Order -> Natural -> Natural -> [VSizeRow] -> [VPatEq] -> [RawTerm] -> VResult VCallMat
buildCallMatV gd ar m env eqs args = ((gd : unknownRowV ar) :) <$> buildArgRowsV ar m env eqs args

verifySortCalls :: RawSignature -> [TM.CallEdge] -> Natural -> Natural -> [VSizeRow] -> [VPatEq] -> RawSort -> TM.SortCallsCovered -> VResult ()
verifySortCalls sig g c ar env eqs (RSTyp l)     (TM.SCSortTyp dl)  = verifyTermCalls sig g c ar TM.OUn env eqs l dl
verifySortCalls sig g c ar env eqs (RSProp l)    (TM.SCSortProp dl) = verifyTermCalls sig g c ar TM.OUn env eqs l dl
verifySortCalls sig g c ar env eqs (RSSSet l)    (TM.SCSortSSet dl) = verifyTermCalls sig g c ar TM.OUn env eqs l dl
verifySortCalls _   _ _ _  _   _   (RSInf _)     TM.SCSortInf       = Right ()
verifySortCalls _   _ _ _  _   _   (RSPropInf _) TM.SCSortPropInf   = Right ()
verifySortCalls _   _ _ _  _   _   (RSSSetInf _) TM.SCSortSSetInf   = Right ()
verifySortCalls _   _ _ _  _   _   s             _                  = Left $ "[Verify] SortCallsCovered mismatch on " <> show s

verifyTypeCalls :: RawSignature -> [TM.CallEdge] -> Natural -> Natural -> [VSizeRow] -> [VPatEq] -> RawType -> TM.TypeCallsCovered -> VResult ()
verifyTypeCalls sig g c ar env eqs (REl s u) (TM.TCType ds du) =
  verifySortCalls sig g c ar env eqs s ds >> verifyTermCalls sig g c ar TM.OUn env eqs u du

verifyTermSCalls :: RawSignature -> [TM.CallEdge] -> Natural -> Natural -> TM.Order -> [VSizeRow] -> [VPatEq] -> [RawTerm] -> TM.TermSCallsCovered -> VResult ()
verifyTermSCalls _   _ _ _  _  _   _   []     TM.TCSNil           = Right ()
verifyTermSCalls sig g c ar gd env eqs (u:us) (TM.TCSCons du dus) =
  verifyTermCalls sig g c ar gd env eqs u du >> verifyTermSCalls sig g c ar gd env eqs us dus
verifyTermSCalls _ _ _ _ _ _ _ _ _ = Left "[Verify] TermSCallsCovered mismatch"

verifyListCalls :: RawSignature -> [TM.CallEdge] -> Natural -> Natural -> [VSizeRow] -> [VPatEq] -> [RawTerm] -> TM.ListCallsCovered -> VResult ()
verifyListCalls _   _ _ _  _   _   []     TM.TCLNil           = Right ()
verifyListCalls sig g c ar env eqs (u:us) (TM.TCLCons du dus) =
  verifyTermCalls sig g c ar TM.OUn env eqs u du >> verifyListCalls sig g c ar env eqs us dus
verifyListCalls _ _ _ _ _ _ _ _ = Left "[Verify] ListCallsCovered mismatch"

verifyBranchesCalls
  :: RawSignature -> [TM.CallEdge] -> Natural -> Natural -> TM.Order -> [VSizeRow] -> [VPatEq]
  -> VSizeRow -> Maybe Natural -> Natural -> RawDataEntry -> [RawBranch] -> TM.BranchesCallsCovered -> VResult ()
verifyBranchesCalls _ _ _ _ _ _ _ _ _ _ _ [] TM.TCBsNil = Right ()
verifyBranchesCalls sig g caller ar gd env eqs srow msc dn dt (RBBranch cn rhs : bs) (TM.TCBsCons (TM.TCBBranch cIdx _ drhs) rest) = do
  unless (cn == indexToNat cIdx) $ Left "[Verify] TCBBranch constructor mismatch"
  con <- at "constructor" (rawDataCons dt) cn
  let nFlds = fromIntegral (length (rawConFields con)) :: Natural
      env'  = replicate (fromIntegral nFlds) (map descOrderV srow) ++ env
      eqs'  = case msc of
        Nothing -> shiftPatEqsV nFlds eqs
        Just v  ->
          let argVars = if nFlds == 0 then [] else [ nFlds - 1 - i | i <- [0 .. nFlds - 1] ]
          in VPatEq dn cn argVars (v + nFlds) : shiftPatEqsV nFlds eqs
  verifyTermCalls sig g caller ar gd env' eqs' rhs drhs
  verifyBranchesCalls sig g caller ar gd env eqs srow msc dn dt bs rest
verifyBranchesCalls sig g caller ar gd env eqs srow msc dn dt (RBAbsurd cn : bs) (TM.TCBsCons (TM.TCBAbsurd cIdx _) rest) = do
  unless (cn == indexToNat cIdx) $ Left "[Verify] TCBAbsurd constructor mismatch"
  verifyBranchesCalls sig g caller ar gd env eqs srow msc dn dt bs rest
verifyBranchesCalls _ _ _ _ _ _ _ _ _ _ _ _ _ = Left "[Verify] BranchesCallsCovered mismatch"

verifyBranchesSpineCalls
  :: RawSignature -> [TM.CallEdge] -> Natural -> Natural -> TM.Order -> [VSizeRow] -> [VPatEq]
  -> VSizeRow -> Maybe Natural -> [VSizeRow] -> Natural -> RawDataEntry -> [RawBranch] -> TM.BranchesSpineCallsCovered -> VResult ()
verifyBranchesSpineCalls _ _ _ _ _ _ _ _ _ _ _ _ [] TM.SCSBsNil = Right ()
verifyBranchesSpineCalls sig g caller ar gd env eqs srow msc argRows dn dt (RBBranch cn rhs : bs) (TM.SCSBsCons (TM.SCSBBranch cIdx _ drhs) rest) = do
  unless (cn == indexToNat cIdx) $ Left "[Verify] SCSBBranch constructor mismatch"
  con <- at "constructor" (rawDataCons dt) cn
  let nFlds = fromIntegral (length (rawConFields con)) :: Natural
      env'  = replicate (fromIntegral nFlds) (map descOrderV srow) ++ env
      eqs'  = case msc of
        Nothing -> shiftPatEqsV nFlds eqs
        Just v  ->
          let argVars = if nFlds == 0 then [] else [ nFlds - 1 - i | i <- [0 .. nFlds - 1] ]
          in VPatEq dn cn argVars (v + nFlds) : shiftPatEqsV nFlds eqs
  verifySpineCalls sig g caller ar gd env' eqs' argRows rhs drhs
  verifyBranchesSpineCalls sig g caller ar gd env eqs srow msc argRows dn dt bs rest
verifyBranchesSpineCalls sig g caller ar gd env eqs srow msc argRows dn dt (RBAbsurd cn : bs) (TM.SCSBsCons (TM.SCSBAbsurd cIdx _) rest) = do
  unless (cn == indexToNat cIdx) $ Left "[Verify] SCSBAbsurd constructor mismatch"
  verifyBranchesSpineCalls sig g caller ar gd env eqs srow msc argRows dn dt bs rest
verifyBranchesSpineCalls _ _ _ _ _ _ _ _ _ _ _ _ _ _ = Left "[Verify] BranchesSpineCallsCovered mismatch"

verifySpineCalls :: RawSignature -> [TM.CallEdge] -> Natural -> Natural -> TM.Order -> [VSizeRow] -> [VPatEq] -> [VSizeRow] -> RawTerm -> TM.SpineCallsCovered -> VResult ()
verifySpineCalls sig g c ar gd env eqs [] t (TM.SCSDone dt) =
  verifyTermCalls sig g c ar gd env eqs t dt
verifySpineCalls sig g c ar _ env eqs _ t (TM.SCSDrop dt) =
  verifyTermCalls sig g c ar TM.OUn env eqs t dt
verifySpineCalls sig g c ar gd env eqs (r : rs) (RLam body) (TM.SCSLam db) =
  verifySpineCalls sig g c ar gd (r : env) (shiftPatEqsV 1 eqs) rs body db
verifySpineCalls sig g c ar gd env eqs rs (RAnn u a) (TM.SCSAnn du da) =
  verifySpineCalls sig g c ar gd env eqs rs u du >> verifyTypeCalls sig g c ar env eqs a da
verifySpineCalls sig g c ar gd env eqs rs (RLet u v) (TM.SCSLet du dv) = do
  verifyTermCalls sig g c ar TM.OUn env eqs u du
  uRow <- termSizeRowV ar env eqs u
  verifySpineCalls sig g c ar gd (uRow : env) (shiftPatEqsV 1 eqs) rs v dv
verifySpineCalls sig g c ar gd env eqs rs (RCase d (RVar v) bs m) (TM.SCSCaseVar dIdx _ vIdx dm dbs) = do
  unless (d == indexToNat dIdx && v == indexToNat vIdx) $ Left "[Verify] SCSCaseVar mismatch"
  dt <- at "data" (rawDatas sig) d
  let nIxs = fromIntegral (length (rawDataIxs dt)) :: Natural
      envM = replicate (fromIntegral (nIxs + 1)) (unknownRowV ar) ++ env
      eqsM = shiftPatEqsV (nIxs + 1) eqs
  srow <- lookupSizeRowV env v
  verifyTypeCalls sig g c ar envM eqsM m dm
  verifyBranchesSpineCalls sig g c ar gd env eqs srow (Just v) rs d dt bs dbs
verifySpineCalls sig g c ar gd env eqs rs (RCase d u bs m) (TM.SCSCaseTerm dIdx _ du dm dbs) = do
  unless (d == indexToNat dIdx) $ Left "[Verify] SCSCaseTerm mismatch"
  dt <- at "data" (rawDatas sig) d
  let nIxs = fromIntegral (length (rawDataIxs dt)) :: Natural
      envM = replicate (fromIntegral (nIxs + 1)) (unknownRowV ar) ++ env
      eqsM = shiftPatEqsV (nIxs + 1) eqs
  verifyTermCalls sig g c ar TM.OUn env eqs u du
  srow <- termSizeRowV ar env eqs u
  verifyTypeCalls sig g c ar envM eqsM m dm
  verifyBranchesSpineCalls sig g c ar gd env eqs srow Nothing rs d dt bs dbs
verifySpineCalls _ _ _ _ _ _ _ rs t _ =
  Left $ "[Verify] SpineCallsCovered mismatch (argRows=" <> show (length rs) <> ") on " <> show t

verifyTermCalls :: RawSignature -> [TM.CallEdge] -> Natural -> Natural -> TM.Order -> [VSizeRow] -> [VPatEq] -> RawTerm -> TM.TermCallsCovered -> VResult ()
verifyTermCalls _ _ _ _ _ _ _ (RVar x) (TM.TCVar xIdx) =
  unless (x == indexToNat xIdx) $ Left "[Verify] TCVar index mismatch"
verifyTermCalls sig g caller ar gd env eqs t (TM.TCFunCall hIdx dargs) = do
  let h = indexToNat hIdx
  case rawUnAppSpine t of
    (RDef h', args) | h' == h -> do
      entry <- at "def" (rawDefs sig) h
      case rawDefBody entry of
        RFunctionDef hBody -> do
          let hAr = rawFunArity hBody
          mat <- buildCallMatV gd ar hAr env eqs args
          unless (edgeInV caller h mat g) $
            Left $ "[Verify] TCFunCall edge missing from call graph: " <> show (caller, h, mat)
          verifyListCalls sig g caller ar env eqs args dargs
        RAxiomDef -> Left "[Verify] TCFunCall used on AxiomDef"
    other -> Left $ "[Verify] TCFunCall spine mismatch: " <> show other
verifyTermCalls sig g caller ar _ env eqs t (TM.TCAxiomCall hIdx dargs) = do
  let h = indexToNat hIdx
  case rawUnAppSpine t of
    (RDef h', args) | h' == h -> do
      entry <- at "def" (rawDefs sig) h
      case rawDefBody entry of
        RAxiomDef -> verifyListCalls sig g caller ar env eqs args dargs
        RFunctionDef _ -> Left "[Verify] TCAxiomCall used on FunctionDef (cannot bypass termination!)"
    other -> Left $ "[Verify] TCAxiomCall spine mismatch: " <> show other
verifyTermCalls sig g c ar _ env eqs (RData d ps is) (TM.TCData dIdx dps dis) = do
  unless (d == indexToNat dIdx) $ Left "[Verify] TCData index mismatch"
  verifyTermSCalls sig g c ar TM.OUn env eqs ps dps
  verifyTermSCalls sig g c ar TM.OUn env eqs is dis
verifyTermCalls sig g c ar _ env eqs (RRec rn ps) (TM.TCRec rIdx dps) = do
  unless (rn == indexToNat rIdx) $ Left "[Verify] TCRec index mismatch"
  verifyTermSCalls sig g c ar TM.OUn env eqs ps dps
verifyTermCalls sig g c ar gd env eqs (RDataCon d cn us) (TM.TCDataCon dIdx cIdx dus) = do
  unless (d == indexToNat dIdx && cn == indexToNat cIdx) $ Left "[Verify] TCDataCon mismatch"
  verifyTermSCalls sig g c ar gd env eqs us dus
verifyTermCalls sig g c ar gd env eqs (RRecCon rn us) (TM.TCRecCon rIdx dus) = do
  unless (rn == indexToNat rIdx) $ Left "[Verify] TCRecCon mismatch"
  rt <- at "record" (rawRecs sig) rn
  verifyTermSCalls sig g c ar (guardStepV (rawRecCoinductive rt) gd) env eqs us dus
verifyTermCalls sig g c ar gd env eqs (RLam body) (TM.TCLam db) =
  verifyTermCalls sig g c ar gd (unknownRowV ar : env) (shiftPatEqsV 1 eqs) body db
verifyTermCalls sig g c ar _ env eqs (RApp u v) (TM.TCApp du dv) =
  verifyTermCalls sig g c ar TM.OUn env eqs u du >> verifyTermCalls sig g c ar TM.OUn env eqs v dv
verifyTermCalls sig g c ar _ env eqs (RProj rn u f) (TM.TCProj rIdx fIdx du) = do
  unless (rn == indexToNat rIdx && f == indexToNat fIdx) $ Left "[Verify] TCProj mismatch"
  verifyTermCalls sig g c ar TM.OUn env eqs u du
verifyTermCalls sig g c ar gd env eqs (RCase d (RVar v) bs m) (TM.TCCaseVar dIdx _ vIdx dm dbs) = do
  unless (d == indexToNat dIdx && v == indexToNat vIdx) $ Left "[Verify] TCCaseVar mismatch"
  dt <- at "data" (rawDatas sig) d
  let nIxs = fromIntegral (length (rawDataIxs dt)) :: Natural
      envM = replicate (fromIntegral (nIxs + 1)) (unknownRowV ar) ++ env
      eqsM = shiftPatEqsV (nIxs + 1) eqs
  srow <- lookupSizeRowV env v
  verifyTypeCalls sig g c ar envM eqsM m dm
  verifyBranchesCalls sig g c ar gd env eqs srow (Just v) d dt bs dbs
verifyTermCalls sig g c ar gd env eqs (RCase d u bs m) (TM.TCCaseTerm dIdx _ du dm dbs) = do
  unless (d == indexToNat dIdx) $ Left "[Verify] TCCaseTerm mismatch"
  dt <- at "data" (rawDatas sig) d
  let nIxs = fromIntegral (length (rawDataIxs dt)) :: Natural
      envM = replicate (fromIntegral (nIxs + 1)) (unknownRowV ar) ++ env
      eqsM = shiftPatEqsV (nIxs + 1) eqs
  verifyTermCalls sig g c ar TM.OUn env eqs u du
  srow <- termSizeRowV ar env eqs u
  verifyTypeCalls sig g c ar envM eqsM m dm
  verifyBranchesCalls sig g c ar gd env eqs srow Nothing d dt bs dbs
verifyTermCalls sig g c ar _ env eqs (RPi _ a b) (TM.TCPi da db) = do
  verifyTypeCalls sig g c ar env eqs a da
  verifyTypeCalls sig g c ar (unknownRowV ar : env) (shiftPatEqsV 1 eqs) b db
verifyTermCalls sig g c ar _ env eqs (RSort s) (TM.TCSort ds) =
  verifySortCalls sig g c ar env eqs s ds
verifyTermCalls _ _ _ _ _ _ _ RLevel TM.TCLevel = Right ()
verifyTermCalls _ _ _ _ _ _ _ RLZero TM.TCLZero = Right ()
verifyTermCalls sig g c ar _ env eqs (RLSuc u) (TM.TCLSuc du) =
  verifyTermCalls sig g c ar TM.OUn env eqs u du
verifyTermCalls sig g c ar _ env eqs (RLMax u v) (TM.TCLMax du dv) =
  verifyTermCalls sig g c ar TM.OUn env eqs u du >> verifyTermCalls sig g c ar TM.OUn env eqs v dv
verifyTermCalls _ _ _ _ _ _ _ (RPrimTy _) TM.TCPrimTy = Right ()
verifyTermCalls _ _ _ _ _ _ _ (RLit _) TM.TCLit = Right ()
verifyTermCalls sig g c ar gd env eqs (RLet u v) (TM.TCLet du dv) = do
  verifyTermCalls sig g c ar TM.OUn env eqs u du
  uRow <- termSizeRowV ar env eqs u
  verifyTermCalls sig g c ar gd (uRow : env) (shiftPatEqsV 1 eqs) v dv
verifyTermCalls sig g c ar gd env eqs (RAnn u a) (TM.TCAnn du da) =
  verifyTermCalls sig g c ar gd env eqs u du >> verifyTypeCalls sig g c ar env eqs a da
verifyTermCalls sig g c ar gd env eqs t (TM.TCSpine dargs dh) = do
  let (h, args) = rawUnAppSpine t
  verifyListCalls sig g c ar env eqs args dargs
  argRows <- mapM (termSizeRowV ar env eqs) args
  verifySpineCalls sig g c ar gd env eqs argRows h dh
verifyTermCalls _ _ _ _ _ _ _ t _ = Left $ "[Verify] TermCallsCovered rule mismatch on " <> show t

verifyPeelCalls :: RawSignature -> [TM.CallEdge] -> Natural -> Natural -> Natural -> [VSizeRow] -> RawTerm -> TM.PeelCallsCovered -> VResult ()
verifyPeelCalls sig g c totalAr cur env (RLam body) (TM.PLLam rest) =
  verifyPeelCalls sig g c totalAr (cur + 1) (unitRowV cur totalAr : env) body rest
verifyPeelCalls sig g c totalAr _ env body (TM.PLBody dt) =
  verifyTermCalls sig g c totalAr TM.OLe env [] body dt
verifyPeelCalls _ _ _ _ _ _ t _ = Left $ "[Verify] PeelCallsCovered mismatch on " <> show t

verifyWfTermTab :: RawSignature -> [TM.CallEdge] -> Natural -> [RawDefEntry] -> SC.WfTermTab -> VResult ()
verifyWfTermTab _ _ _ [] SC.WTTNil = Right ()
verifyWfTermTab sig g f (def : dfs) (SC.WTTCons dcc rest) = do
  case (rawDefBody def, dcc) of
    (RFunctionDef body, TM.DCCFun fIdx peel) -> do
      unless (f == indexToNat fIdx) $ Left "[Verify] DCCFun def index mismatch"
      verifyPeelCalls sig g f (rawFunArity body) 0 [] body peel
    (RAxiomDef, TM.DCCAxiom fIdx) ->
      unless (f == indexToNat fIdx) $ Left "[Verify] DCCAxiom def index mismatch"
    _ -> Left $ "[Verify] DefCallsCovered mismatch for " <> rawDefName def
  verifyWfTermTab sig g (f + 1) dfs rest
verifyWfTermTab _ _ _ _ _ = Left "[Verify] WfTermTab length mismatch"

verifyWfTermination :: RawSignature -> SC.WfTermination -> VResult ()
verifyWfTermination sig (SC.MkWfTermination g wTab) = do
  -- 1. Independently verify every edge's caller arity (+1 for guard col) matches RawSignature!
  mapM_ (\(TM.MkCallEdge src srcAr dst mat) -> do
    srcDef <- at "callEdge src" (rawDefs sig) src
    dstDef <- at "callEdge dst" (rawDefs sig) dst
    case (rawDefBody srcDef, rawDefBody dstDef) of
      (RFunctionDef srcBody, RFunctionDef dstBody) -> do
        let sDim = rawFunArity srcBody + 1
            dDim = rawFunArity dstBody + 1
        unless (indexToNat srcAr == sDim) $
          Left "[Verify] CallEdge caller arity mismatch"
        unless (fromIntegral (length mat) == dDim && all (\r -> fromIntegral (length r) == sDim) mat) $
          Left "[Verify] CallEdge matrix dimensions mismatch"
      _ -> Left "[Verify] CallEdge references AxiomDef"
    ) g
  -- 2. Independently verify transitive closure of `g`!
  mapM_ (\e1@(TM.MkCallEdge s1 s1Ar d1 m1) ->
    mapM_ (\e2@(TM.MkCallEdge s2 _ d2 m2) ->
      if d1 == s2
        then let mComp = mulMatV (indexToNat s1Ar) m2 m1
             in unless (edgeInV s1 d2 mComp g) $
                  Left $ "[Verify] Termination call graph is NOT transitively closed for " <> show (e1, e2)
        else Right ()
      ) g
    ) g
  -- 3. Independently verify every idempotent self-loop has OLt on its diagonal!
  mapM_ (\e@(TM.MkCallEdge s sAr d m) ->
    if s == d && mulMatV (indexToNat sAr) m m == m
      then unless (hasStrictDiagV m) $
             Left $ "[Verify] NON-TERMINATING idempotent self-loop detected: " <> show e
      else Right ()
    ) g
  -- 4. Independently verify all syntactic calls in all functions are covered by `g`!
  verifyWfTermTab sig g 0 (rawDefs sig) wTab

-- | Top-level independent validator for an entire `WfFullSignature` derivation!
verifyFullSignature :: RawSignature -> SC.WfFullSignature -> VResult ()
verifyFullSignature sig (SC.MkWfFullSignature pr wDatas wDefRanks wCons wRecs wDefs wTerm) = do
  verifyWfDatas       sig 0 (rawDatas sig) wDatas
  verifyWfDefRanks    pr  0 (rawDefs sig)  wDefRanks
  verifyWfAllCons     sig pr 0 (rawDatas sig) wCons
  verifyWfRecs        sig pr 0 (rawRecs sig)  wRecs
  verifyWfDefs        sig 0 (rawDefs sig)  wDefs
  verifyWfTermination sig wTerm

-- | Independent Tier 2 type inference helper for raw terms in `verifyErases`.
inferRawTypeV :: RawSignature -> VCtx -> RawTerm -> VResult RawType
inferRawTypeV sig ctx t = case t of
  RVar x -> lookupCtxVar sig ctx x
  RDef f -> do
    entry <- at "def" (rawDefs sig) f
    Right (shiftTypeS sig (fromIntegral (length ctx)) 0 (rawDefType entry))
  RApp u v -> do
    REl _ tu <- inferRawTypeV sig ctx u
    whnf sig ctx defaultWhnfFuel tu >>= \case
      RPi _ _ cod -> Right (substTop1 sig v cod)
      other     -> Left $ "[Verify/Erasure] RApp head not a Pi: " <> show other
  RProj rn u f -> do
    REl _ tu <- inferRawTypeV sig ctx u
    whnf sig ctx defaultWhnfFuel tu >>= \case
      RRec rn' pars | rn' == rn -> do
        rt <- at "record" (rawRecs sig) rn
        projTypeAt sig rn rt pars u f
      other -> Left $ "[Verify/Erasure] RProj target not record: " <> show other
  RCase d u _ m -> do
    REl _ tu <- inferRawTypeV sig ctx u
    whnf sig ctx defaultWhnfFuel tu >>= \case
      RData d' _ ixs | d' == d ->
        Right (substManyType sig (u : reverse ixs) 0 m)
      other -> Left $ "[Verify/Erasure] RCase scrutinee not datatype: " <> show other
  RAnn _ a -> Right a
  RLet u v -> do
    a <- inferRawTypeV sig ctx u
    b <- inferRawTypeV sig (VLet u a : ctx) v
    Right (substTop1 sig u b)
  RLit lit -> Right (REl levelSortV (RPrimTy (litType lit)))
  RPrimTy _ -> Right (sortTypeV levelSortV)
  RLevel -> Right (sortTypeV levelSortV)
  RLZero -> Right levelTypeV
  RLSuc _ -> Right levelTypeV
  RLMax _ _ -> Right levelTypeV
  RSort s -> Right (sortTypeV (sucSortV s))
  _ -> Left $ "[Verify/Erasure] cannot infer type of non-inferrable raw term: " <> show t

-- | Conservative relevant fallback type (`String : Set 0`) matching `Checkers/Erasure.agda`
--   when traversing un-unified GADT/indexed branches where a type family cannot reduce without
--   outer index unification. Never Prop, never Sort, never Level, and inhabited.
relevantFallbackTyV :: RawType
relevantFallbackTyV = REl (RSTyp RLZero) (RPrimTy PTString)

type VQtyEnv = [Qty]

natToIndexV :: Natural -> Index
natToIndexV 0 = Zero
natToIndexV n = Suc (natToIndexV (n - 1))

-- | Independent Tier 2 de Bruijn shift on `E.ETerm` (exact inverse of `substEBoxes` when
--   none of the `nFlds` `@0`-bound variables appear free in `erhs`!).
shiftETermV :: Natural -> Natural -> E.ETerm -> E.ETerm
shiftETermV d c t = case t of
  E.EBox -> E.EBox
  E.EVar k ->
    let n = indexToNat k
    in E.EVar (if n >= c then natToIndexV (n + d) else k)
  E.EDef f        -> E.EDef f
  E.ECon dn cn us -> E.ECon dn cn (map (shiftETermV d c) us)
  E.ERecCon rn us -> E.ERecCon rn (map (shiftETermV d c) us)
  E.ELam body     -> E.ELam (shiftETermV d (c + 1) body)
  E.EApp u v      -> E.EApp (shiftETermV d c u) (shiftETermV d c v)
  E.EProj rn u f  -> E.EProj rn (shiftETermV d c u) f
  E.ECase dn u bs -> E.ECase dn (shiftETermV d c u) (shiftEBranchesV d c bs)
  E.ELit l        -> E.ELit l
  E.ELet u v      -> E.ELet (shiftETermV d c u) (shiftETermV d (c + 1) v)

shiftEBranchesV :: Natural -> Natural -> E.EBranches -> E.EBranches
shiftEBranchesV _ _ E.EBsNil = E.EBsNil
shiftEBranchesV d c (E.EBsCons (E.EBBranch cIdx rF body) rest) =
  E.EBsCons (E.EBBranch cIdx rF (shiftETermV d (c + fromIntegral (length rF)) body)) (shiftEBranchesV d c rest)
shiftEBranchesV d c (E.EBsCons (E.EBAbsurd cIdx rF) rest) =
  E.EBsCons (E.EBAbsurd cIdx rF) (shiftEBranchesV d c rest)

verifyAllAbsurdV :: [RawBranch] -> ER.AllAbsurdBranches -> VResult ()
verifyAllAbsurdV []                ER.AAbsNil        = Right ()
verifyAllAbsurdV (RBAbsurd _ : bs) (ER.AAbsCons rest) = verifyAllAbsurdV bs rest
verifyAllAbsurdV _ _ = Left "[Verify/Erasure] AllAbsurdBranches mismatch (non-absurd branch present!)"

-- | Independent Tier 2 verification of Certified Erasure & `@0` QTT soundness.
verifyErasesTermS :: RawSignature -> VCtx -> VQtyEnv -> [Qty] -> [RawTerm] -> Maybe [RawType] -> [E.ETerm] -> ER.ErasesTermS -> VResult ()
verifyErasesTermS _   _   _    []             []     (Just [])     []          ER.ErNil = Right ()
verifyErasesTermS _   _   _    []             []     Nothing       []          ER.ErNil = Right ()
verifyErasesTermS sig ctx qenv (QOmega : qs) (u:us) (Just (a:as)) (e:es)      (ER.ErCons er ers) = do
  verifyErases sig ctx qenv u (Just a) e er
  verifyErasesTermS sig ctx qenv qs us (Just (substTel sig [u] as)) es ers
verifyErasesTermS sig ctx qenv (QOmega : qs) (u:us) Nothing       (e:es)      (ER.ErCons er ers) = do
  verifyErases sig ctx qenv u Nothing e er
  verifyErasesTermS sig ctx qenv qs us Nothing es ers
verifyErasesTermS sig ctx qenv (Q0 : qs)     (u:us) (Just (_:as)) (E.EBox:es) (ER.ErCons0 ers) =
  verifyErasesTermS sig ctx qenv qs us (Just (substTel sig [u] as)) es ers
verifyErasesTermS sig ctx qenv (Q0 : qs)     (_:us) Nothing       (E.EBox:es) (ER.ErCons0 ers) =
  verifyErasesTermS sig ctx qenv qs us Nothing es ers
verifyErasesTermS _ _ _ _ _ _ _ _ = Left "[Verify/Erasure] ErasesTermS mismatch (quantity or arity)"

verifyErasesBranches :: RawSignature -> VCtx -> VQtyEnv -> Natural -> RawDataEntry -> [RawTerm] -> RawType -> [RawBranch] -> E.EBranches -> ER.ErasesBranches -> VResult ()
verifyErasesBranches _   _   _    _ _  _    _ [] E.EBsNil ER.ErBsNil = Right ()
verifyErasesBranches sig ctx qenv d dt pars m (RBBranch c rhs : bs) (E.EBsCons (E.EBBranch cIdx1 _ erhs) erest) (ER.ErBsCons (ER.ErBBranch cIdx2 _ drhs) drest) = do
  unless (c == indexToNat cIdx1 && c == indexToNat cIdx2) $ Left "[Verify/Erasure] ErBBranch constructor mismatch"
  con <- at "constructor" (rawDataCons dt) c
  let nFlds  = fromIntegral (length (rawConFields con))
      ctxBr  = addCtxTel ctx (instTel sig pars (rawConFields con))
      qenvBr = reverse (telQtysV (rawConFields con)) ++ qenv
      cargs  = varRepeat nFlds
      pars'  = map (shiftTermS sig nFlds 0) pars
      ixs'   = map (instTerm sig (pars' ++ cargs)) (rawConIx con)
      ret'   = substManyType sig (RDataCon d c cargs : reverse ixs') 0 (shiftTypeS sig nFlds (fromIntegral (length (rawDataIxs dt)) + 1) m)
  verifyErases sig ctxBr qenvBr rhs (Just ret') erhs drhs
  verifyErasesBranches sig ctx qenv d dt pars m bs erest drest
verifyErasesBranches sig ctx qenv d dt pars m (RBAbsurd c : bs) (E.EBsCons (E.EBAbsurd cIdx1 _) erest) (ER.ErBsCons (ER.ErBAbsurd cIdx2 _) drest) = do
  unless (c == indexToNat cIdx1 && c == indexToNat cIdx2) $ Left "[Verify/Erasure] ErBAbsurd constructor mismatch"
  verifyErasesBranches sig ctx qenv d dt pars m bs erest drest
verifyErasesBranches _ _ _ _ _ _ _ _ _ _ = Left "[Verify/Erasure] ErasesBranches mismatch"

verifyForcedBranchV :: RawSignature -> VCtx -> VQtyEnv -> Natural -> RawDataEntry -> [RawTerm] -> RawType -> [RawBranch] -> E.ETerm -> ER.ForcedBranchErased -> VResult ()
verifyForcedBranchV sig ctx qenv d dt pars m (RBBranch c rhs : bs) e (ER.FBHere cIdx _ drhs aabs) = do
  unless (c == indexToNat cIdx) $ Left "[Verify/Erasure] FBHere constructor mismatch"
  verifyAllAbsurdV bs aabs
  con <- at "constructor" (rawDataCons dt) c
  let nFlds  = fromIntegral (length (rawConFields con))
      ctxBr  = addCtxTel ctx (instTel sig pars (rawConFields con))
      qenvBr = replicate (fromIntegral nFlds) Q0 ++ qenv
      cargs  = varRepeat nFlds
      pars'  = map (shiftTermS sig nFlds 0) pars
      ixs'   = map (instTerm sig (pars' ++ cargs)) (rawConIx con)
      ret'   = substManyType sig (RDataCon d c cargs : reverse ixs') 0 (shiftTypeS sig nFlds (fromIntegral (length (rawDataIxs dt)) + 1) m)
      erhs   = shiftETermV nFlds 0 e
  verifyErases sig ctxBr qenvBr rhs (Just ret') erhs drhs
verifyForcedBranchV sig ctx qenv d dt pars m (RBAbsurd c : bs) e (ER.FBSkip cIdx _ fb) = do
  unless (c == indexToNat cIdx) $ Left "[Verify/Erasure] FBSkip constructor mismatch"
  verifyForcedBranchV sig ctx qenv d dt pars m bs e fb
verifyForcedBranchV _ _ _ _ _ _ _ _ _ _ = Left "[Verify/Erasure] ForcedBranchErased mismatch"

verifyErases :: RawSignature -> VCtx -> VQtyEnv -> RawTerm -> Maybe RawType -> E.ETerm -> ER.Erases -> VResult ()
verifyErases sig ctx _ u mty E.EBox (ER.ErBoxProp du) = do
  ty@(REl s _) <- maybe (inferRawTypeV sig ctx u) Right mty
  unless (isPropSortV s) $
    Left $ "[Verify/Erasure] ErBoxProp applied to non-Prop sort: " <> show s
  verifyTyTermWithConv sig ctx u ty du
verifyErases sig ctx _ u mty E.EBox (ER.ErBoxType du) = do
  ty@(REl _ ta) <- maybe (inferRawTypeV sig ctx u) Right mty
  ta' <- whnf sig ctx defaultWhnfFuel ta
  case ta' of
    RSort _ -> verifyTyTermWithConv sig ctx u ty du
    other   -> Left $ "[Verify/Erasure] ErBoxType target type did not reduce to Sort: " <> show other
verifyErases sig ctx _ u mty E.EBox (ER.ErBoxLevel du) = do
  ty@(REl _ ta) <- maybe (inferRawTypeV sig ctx u) Right mty
  ta' <- whnf sig ctx defaultWhnfFuel ta
  case ta' of
    RLevel -> verifyTyTermWithConv sig ctx u ty du
    other  -> Left $ "[Verify/Erasure] ErBoxLevel target type did not reduce to Level: " <> show other
verifyErases _ _ qenv (RVar x) _ (E.EVar x1) (ER.ErVar x2) = do
  unless (x == indexToNat x1 && x == indexToNat x2) $ Left "[Verify/Erasure] ErVar index mismatch"
  qx <- at "qenv" qenv x
  unless (qx == QOmega) $ Left "[Verify/Erasure] ErVar: @0 erased variable used in runtime position!"
verifyErases sig _ _ (RDef f) _ (E.EDef f1) (ER.ErDef f2) = do
  unless (f == indexToNat f1 && f == indexToNat f2) $ Left "[Verify/Erasure] ErDef index mismatch"
  entry <- at "def" (rawDefs sig) f
  unless (rawDefQty entry == QOmega) $ Left "[Verify/Erasure] ErDef: @0 erased definition used in runtime position!"
verifyErases sig ctx qenv (RDataCon d c us) mty (E.ECon d1 c1 es) (ER.ErDataCon d2 c2 ers) = do
  unless (d == indexToNat d1 && d == indexToNat d2 && c == indexToNat c1 && c == indexToNat c2) $
    Left "[Verify/Erasure] ErDataCon mismatch"
  dt  <- at "data" (rawDatas sig) d
  con <- at "constructor" (rawDataCons dt) c
  let qs = telQtysV (rawConFields con)
      mFields = case mty of
        Just (REl _ ta) -> case whnf sig ctx defaultWhnfFuel ta of
          Right (RData d' pars _) | d' == d -> Just (instTel sig pars (rawConFields con))
          _ -> Nothing
        Nothing -> Nothing
  verifyErasesTermS sig ctx qenv qs us mFields es ers
verifyErases sig ctx qenv (RRecCon rn us) mty (E.ERecCon r1 es) (ER.ErRecCon r2 ers) = do
  unless (rn == indexToNat r1 && rn == indexToNat r2) $ Left "[Verify/Erasure] ErRecCon mismatch"
  rt <- at "record" (rawRecs sig) rn
  let qs = telQtysV (rawRecFields rt)
      mFields = case mty of
        Just (REl _ ta) -> case whnf sig ctx defaultWhnfFuel ta of
          Right (RRec rn' pars) | rn' == rn -> Just (instTel sig pars (rawRecFields rt))
          _ -> Nothing
        Nothing -> Nothing
  verifyErasesTermS sig ctx qenv qs us mFields es ers
verifyErases sig ctx qenv (RLam body) mty (E.ELam ebody) (ER.ErLam qCert dr) =
  case mty of
    Just (REl _ ta) -> case whnf sig ctx defaultWhnfFuel ta of
      Right (RPi q dom cod) -> do
        unless (q == qCert) $ Left "[Verify/Erasure] ErLam quantity mismatch with Pi type!"
        verifyErases sig (VVar dom : ctx) (q : qenv) body (Just cod) ebody dr
      _ -> do
        unless (qCert == QOmega) $ Left "[Verify/Erasure] ErLam: cannot forge Q0 lambda without Pi Q0 type!"
        verifyErases sig (VVar relevantFallbackTyV : ctx) (QOmega : qenv) body Nothing ebody dr
    Nothing -> do
      unless (qCert == QOmega) $ Left "[Verify/Erasure] ErLam: cannot forge Q0 lambda without Pi Q0 type!"
      verifyErases sig (VVar relevantFallbackTyV : ctx) (QOmega : qenv) body Nothing ebody dr
verifyErases sig ctx qenv (RApp u v) _ (E.EApp eu ev) (ER.ErApp dru drv) =
  case inferRawTypeV sig ctx u of
    Right tu@(REl _ tau) -> case whnf sig ctx defaultWhnfFuel tau of
      Right (RPi _ dom _) -> do
        verifyErases sig ctx qenv u (Just tu) eu dru
        verifyErases sig ctx qenv v (Just dom) ev drv
      _ -> do
        verifyErases sig ctx qenv u Nothing eu dru
        verifyErases sig ctx qenv v Nothing ev drv
    Left _ -> do
      verifyErases sig ctx qenv u Nothing eu dru
      verifyErases sig ctx qenv v Nothing ev drv
verifyErases sig ctx qenv (RApp u _) _ (E.EApp eu E.EBox) (ER.ErApp0 du dru) = do
  tu@(REl _ tau) <- inferTyFromDeriv sig ctx u du
  whnf sig ctx defaultWhnfFuel tau >>= \case
    RPi Q0 _ _ -> verifyErases sig ctx qenv u (Just tu) eu dru
    other      -> Left $ "[Verify/Erasure] ErApp0 requires Pi Q0 head type, got " <> show other
verifyErases sig ctx qenv (RProj rn u f) _ (E.EProj r1 eu f1) (ER.ErProj r2 f2 dru) = do
  unless (rn == indexToNat r1 && rn == indexToNat r2 && f == indexToNat f1 && f == indexToNat f2) $
    Left "[Verify/Erasure] ErProj mismatch"
  rt <- at "record" (rawRecs sig) rn
  qf <- at "recFieldQty" (telQtysV (rawRecFields rt)) f
  unless (qf == QOmega) $ Left "[Verify/Erasure] ErProj: cannot project @0 erased record field in runtime position!"
  let mtu = either (const Nothing) Just (inferRawTypeV sig ctx u)
  verifyErases sig ctx qenv u mtu eu dru
verifyErases sig ctx qenv (RCase d u bs m) _ (E.ECase d1 eu ebs) (ER.ErCase d2 dru drbs) = do
  unless (d == indexToNat d1 && d == indexToNat d2) $ Left "[Verify/Erasure] ErCase mismatch"
  tu@(REl _ tau) <- inferRawTypeV sig ctx u
  whnf sig ctx defaultWhnfFuel tau >>= \case
    RData d' pars _ | d' == d -> do
      dt <- at "data" (rawDatas sig) d
      verifyErases sig ctx qenv u (Just tu) eu dru
      verifyErasesBranches sig ctx qenv d dt pars m bs ebs drbs
    other -> Left $ "[Verify/Erasure] ErCase scrutinee not datatype: " <> show other
verifyErases _ _ _ (RCase d _ bs _) _ E.EBox (ER.ErCaseEmpty d2 aabs) = do
  unless (d == indexToNat d2) $ Left "[Verify/Erasure] ErCaseEmpty datatype mismatch"
  verifyAllAbsurdV bs aabs
verifyErases sig ctx qenv (RCase d u bs m) _ e (ER.ErCaseForced d2 fb) = do
  unless (d == indexToNat d2) $ Left "[Verify/Erasure] ErCaseForced datatype mismatch"
  REl _ tau <- inferRawTypeV sig ctx u
  whnf sig ctx defaultWhnfFuel tau >>= \case
    RData d' pars _ | d' == d -> do
      dt <- at "data" (rawDatas sig) d
      verifyForcedBranchV sig ctx qenv d dt pars m bs e fb
    other -> Left $ "[Verify/Erasure] ErCaseForced scrutinee not datatype: " <> show other
verifyErases _ _ _ (RLit l) _ (E.ELit l1) (ER.ErLit l2) =
  unless (l == l1 && l == l2) $ Left "[Verify/Erasure] ErLit mismatch"
verifyErases sig ctx qenv (RLet u v) mty (E.ELet eu ev) (ER.ErLet dru drv) = do
  let mtu   = either (const Nothing) Just (inferRawTypeV sig ctx u)
      tuCtx = maybe relevantFallbackTyV id mtu
  verifyErases sig ctx qenv u mtu eu dru
  verifyErases sig (VLet u tuCtx : ctx) (QOmega : qenv) v (fmap (shiftTypeS sig 1 0) mty) ev drv
verifyErases sig ctx qenv (RLet u v) mty (E.ELet E.EBox ev) (ER.ErLet0 drv) = do
  let mtu   = either (const Nothing) Just (inferRawTypeV sig ctx u)
      tuCtx = maybe relevantFallbackTyV id mtu
  verifyErases sig (VLet u tuCtx : ctx) (Q0 : qenv) v (fmap (shiftTypeS sig 1 0) mty) ev drv
verifyErases sig ctx qenv (RAnn u _) mty eu (ER.ErAnn dru) =
  verifyErases sig ctx qenv u mty eu dru
verifyErases _ _ _ u _ e _ =
  Left $ "[Verify/Erasure] Erases rule mismatch on " <> show u <> " ~> " <> show e

verifyErasedDefs :: RawSignature -> Natural -> [RawDefEntry] -> SC.ErasedDefTab -> VResult ()
verifyErasedDefs _   _ []        SC.EDTNil = Right ()
verifyErasedDefs sig f (def:dfs) (SC.EDTCons me der rest) = do
  case (rawDefBody def, me, der) of
    (RFunctionDef body, Just ebody, ER.DEFun fIdx er) -> do
      unless (f == indexToNat fIdx) $ Left "[Verify/Erasure] DEFun index mismatch"
      unless (rawDefQty def == QOmega) $ Left "[Verify/Erasure] DEFun used on Q0 definition"
      verifyErases sig [] [] body (Just (rawDefType def)) ebody er
    (RFunctionDef _, Just E.EBox, ER.DEFun0 fIdx) -> do
      unless (f == indexToNat fIdx) $ Left "[Verify/Erasure] DEFun0 index mismatch"
      unless (rawDefQty def == Q0) $ Left "[Verify/Erasure] DEFun0 used on QOmega definition!"
    (RAxiomDef, Nothing, ER.DEAxiom fIdx) ->
      unless (f == indexToNat fIdx) $ Left "[Verify/Erasure] DEAxiom index mismatch"
    _ -> Left $ "[Verify/Erasure] DefErased mismatch for " <> rawDefName def
  verifyErasedDefs sig (f + 1) dfs rest
verifyErasedDefs _ _ _ _ = Left "[Verify/Erasure] ErasedDefTab length mismatch"

verifyErasedSignature :: RawSignature -> SC.ErasedDefTab -> VResult ()
verifyErasedSignature sig = verifyErasedDefs sig 0 (rawDefs sig)
