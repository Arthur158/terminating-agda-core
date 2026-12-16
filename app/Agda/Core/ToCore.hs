{-# LANGUAGE TypeFamilies, OverloadedStrings #-}
{-# OPTIONS_GHC -Wunused-imports #-}

-- | Conversion from Agda's internal syntax to core representation
module Agda.Core.ToCore
  ( ToCore(..)
  , Data(..)
  , Constructor(..)
  , RecInfo(..)
  , RecConInfo(..)
  , ProjInfo(..)
  , ToCoreM
  , ToCoreGlobal(..)
  , convert
  ) where

import Control.Monad.Reader (ReaderT, runReaderT, MonadReader, asks, local)
import Control.Monad.Except (ExceptT, runExceptT, MonadError(throwError), withError)
import Control.Monad.Trans.Class (lift)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text qualified as Text
import GHC.Natural (Natural)

import Agda.Syntax.Common ( Arg(unArg), NamedArg, Nat, HasEta'(YesEta), Induction(CoInductive), Quantity(Quantity0), getQuantity, namedArg )
import Agda.Syntax.Abstract.Name (QName)
import Agda.Syntax.Literal qualified as Lit
import Agda.Syntax.Internal (unDom)
import Agda.Syntax.Internal.Elim (allApplyElims)
import Agda.Syntax.Common.Pretty ( Doc, Pretty(pretty), (<+>), nest, multiLineText )
import Agda.TypeChecking.Substitute ()
import Agda.TypeChecking.Substitute.Class (Subst, absBody, raise)
import Agda.TypeChecking.Telescope (telViewUpTo)
import Agda.TypeChecking.Reduce (reduce)
import Agda.TypeChecking.Monad.Context (addContext)
import Agda.Utils.Maybe (isNothing, caseMaybe)
import Agda.Utils.Either (maybeRight)

import Agda.TypeChecking.Monad  qualified as I
import Agda.Syntax.Internal     qualified as I
import Agda.Syntax.Common.Pretty qualified as Pretty
import Agda.TypeChecking.Substitute qualified as I
import Agda.TypeChecking.CompiledClause qualified as CC

import Agda.Core.Name (PrimType(..), Literal(..), Qty(..))
import Agda.Core.Syntax.Term (Term(..), Sort(..))
import Agda.Core.Syntax.Term          qualified as Core
import Agda.Core.Syntax.Context       qualified as Core
import Agda.Core.Syntax.Signature     qualified as Core
import Agda.Core.Syntax.Substitute    qualified as Core
import Agda.Core.Syntax.Weakening     qualified as Core
import Agda.Core.Syntax.Strengthening qualified as Core

import Agda.Core.UtilsH (intToIndex, indexToNat)

import Scope.In (Index)
import Scope.In qualified as Scope
import Scope.Core (rbind)
import Scope.Sub qualified as Scope

-- | Representation of a datatype; stores its index, parameter count, index count,
--   and its constructors in declaration order.
data Data = Data
  { dataIndex    :: Index
  , dataParsCnt  :: Nat
  , dataIxsCnt   :: Nat
  , dataConsQNs  :: [QName]
  }

-- | Representation of a data constructor; stores its index within its datatype,
--   its field arity, and its datatype.
data Constructor = Constructor
  { conIndex :: Index
  , conArity :: Nat
  , conData  :: Data
  }

-- | Representation of a record type; stores its index, parameter count, field names,
--   and the Agda internal telescope (parameters + fields) for exact copattern motive typing.
data RecInfo = RecInfo
  { recIndex    :: Index
  , recParsCnt  :: Nat
  , recFieldQNs :: [QName]
  , recFullTel  :: I.Telescope
  , recIsEta    :: Bool
  }

-- | Representation of a record constructor; stores its record index and field count.
data RecConInfo = RecConInfo
  { rcRecIndex :: Index
  , rcFieldCnt :: Nat
  }

-- | Representation of a record projection; stores its record index, field index, and parameter count.
data ProjInfo = ProjInfo
  { projRecIndex   :: Index
  , projFieldIndex :: Index
  , projRecPars    :: Nat
  }

type RenamingList = [Term]

idRen :: Int -> RenamingList
idRen k = [ TVar (intToIndex i) | i <- [0 .. k - 1] ]

data ToCoreGlobal = ToCoreGlobal
  { globalDefs      :: Map QName Index
  , globalDatas     :: Map QName Data
  , globalRecs      :: Map QName RecInfo
  , globalCons      :: Map QName Constructor
  , globalRecCons   :: Map QName RecConInfo
  , globalProjs     :: Map QName ProjInfo
  , globalNat       :: Maybe (Index, Index, Index)  -- ^ (Nat data idx, zero con idx, suc con idx)
  , globalDefBodies :: Map Natural Term             -- ^ Compiled function bodies for WHNF reduction of type families
  , renamingList    :: RenamingList
  }

-- | Custom monad used for translating to core syntax (layered over Agda's TCM
--   so type synonyms can be reduced via Agda's `telViewUpTo` / `reduce`).
newtype ToCoreM a = ToCoreM { runToCore :: ReaderT ToCoreGlobal (ExceptT Doc I.TCM) a }
  deriving newtype (Functor, Applicative, Monad, MonadError Doc)
  deriving newtype (MonadReader ToCoreGlobal)

liftTCM :: I.TCM a -> ToCoreM a
liftTCM = ToCoreM . lift . lift

lookupDef :: QName -> ToCoreM (Maybe Index)
lookupDef qn = asks (\g -> globalDefs g Map.!? qn)

lookupData :: QName -> ToCoreM (Maybe Data)
lookupData qn = asks (\g -> globalDatas g Map.!? qn)

lookupRec :: QName -> ToCoreM (Maybe RecInfo)
lookupRec qn = asks (\g -> globalRecs g Map.!? qn)

lookupCon :: QName -> ToCoreM (Maybe Constructor)
lookupCon qn = asks (\g -> globalCons g Map.!? qn)

lookupRecCon :: QName -> ToCoreM (Maybe RecConInfo)
lookupRecCon qn = asks (\g -> globalRecCons g Map.!? qn)

lookupProj :: QName -> ToCoreM (Maybe ProjInfo)
lookupProj qn = asks (\g -> globalProjs g Map.!? qn)

localRenamings :: (RenamingList -> RenamingList) -> ToCoreM a -> ToCoreM a
localRenamings f = local (\g -> g { renamingList = f (renamingList g) })

lookupOffsetTerm :: Int -> ToCoreM Term
lookupOffsetTerm k = do
  rs <- asks renamingList
  if k >= 0 && k < length rs
    then pure (rs !! k)
    else throwError $ "de Bruijn index out of range:" <+> pretty k <+> "in renaming list of length" <+> pretty (length rs)

lookupOffsetVar :: Int -> ToCoreM Int
lookupOffsetVar k = lookupOffsetTerm k >>= \case
  TVar x -> pure (fromIntegral (indexToNat x))
  _      -> throwError $ "case scrutinee at de Bruijn index" <+> pretty k <+> "was substituted by a non-variable term"

-- Insert/update values, specialized to drop the value of the old variable
insertOffsets :: Int -> [Term] -> RenamingList -> RenamingList
insertOffsets pos inserted xs = take pos xs ++ inserted ++ drop (pos + 1) xs

-- Updates the list of offsets to reflect a pattern match from a case expression.
-- In Agda Core, the constructor's fields are pushed onto the scope (indices 0..arity-1),
-- while the existing variables shift up by arity.
updateDBMapLocal :: Int -> Int -> ToCoreM a -> ToCoreM a
updateDBMapLocal paramIndexAgda constructParamCount =
  localRenamings
    ( insertOffsets paramIndexAgda (idRen constructParamCount)
    . map (weakenTermBy constructParamCount)
    )

-- Enter a single binder (lambda, Pi codomain, telescope binder)
updateDbMapLocalLam :: ToCoreM a -> ToCoreM a
updateDbMapLocalLam = localRenamings (\l -> TVar Scope.inHere : map (weakenTermBy 1) l)

-- Enter k binders at once (matches Agda's `raise k`)
updateDbMapLocalLams :: Int -> ToCoreM a -> ToCoreM a
updateDbMapLocalLams 0 m = m
updateDbMapLocalLams k m = updateDbMapLocalLam (updateDbMapLocalLams (k - 1) m)

-- | Class for things that can be converted to core syntax
class ToCore a where
  type CoreOf a
  toCore :: a -> ToCoreM (CoreOf a)

toCoreQty :: Quantity -> Qty
toCoreQty (Quantity0 _) = Q0
toCoreQty _             = QOmega

-- | Convert some term to Agda's core representation.
convert :: ToCore a => ToCoreGlobal -> a -> I.TCM (Either Doc (CoreOf a))
convert tcg t = runExceptT (runReaderT (runToCore $ toCore t) tcg)

toTermS :: [Term] -> Core.TermS
toTermS = foldr Core.TSCons Core.TSNil

-- | Smart record projection constructor: reduces `(TRecCon _ fs) . fld` immediately
--   so an un-annotated `TRecCon` never appears in an infer position.
mkProj :: Index -> Term -> Index -> Term
mkProj recIdx (TRecCon _ fs) fieldIdx =
  let flist = fromTermS fs
      idx   = fromIntegral (indexToNat fieldIdx)
  in if idx < length flist then flist !! idx else TProj recIdx (TRecCon recIdx fs) fieldIdx
mkProj recIdx u fieldIdx = TProj recIdx u fieldIdx

-- | Apply a core term to a list of Agda eliminations (both Apply and Proj).
applyElims :: Term -> [I.Elim] -> ToCoreM Term
applyElims t [] = return t
applyElims t (I.Apply arg : elims) = do
  compiledArg <- toCore arg
  applyElims (TApp t compiledArg) elims
applyElims t (I.Proj _ qn : elims) = do
  lookupProj qn >>= \case
    Just (ProjInfo recIdx fieldIdx _) ->
      applyElims (mkProj recIdx t fieldIdx) elims
    Nothing ->
      throwError $ "[When applying I.Proj] Unknown record projection:" <+> pretty qn
applyElims _ (I.IApply{} : _) =
  throwError "cubical endpoint application not supported"

-- | Helper for translating (possibly partially applied) datatype or record type applications.
compileToTDataOrTRec :: [I.Elim] -> Index -> Int -> Int -> Bool -> ToCoreM Term
compileToTDataOrTRec elims idx fullAmountOfParams fullAmountOfIndices toTData = do
  let totalExpected = fullAmountOfParams + fullAmountOfIndices
  case allApplyElims elims of
    Nothing -> throwError "non-Apply elimination on datatype/record type not supported"
    Just args -> do
      let totalMissing = max 0 (totalExpected - length args)
      let additionalVars = reverse $ take totalMissing $ TVar <$> iterate Scope.inThere Scope.inHere
      compiledArgs <- updateDbMapLocalLams totalMissing $
        fmap (++ additionalVars) (toCore (raise totalMissing args))
      let paramTermS = toTermS (take fullAmountOfParams compiledArgs)
      let idxTermS   = toTermS (drop fullAmountOfParams compiledArgs)
      let baseTerm =
            if toTData
            then TData idx paramTermS idxTermS
            else TRec idx paramTermS
      return (iterate TLam baseTerm !! totalMissing)

-- | Build a Peano natural number term from `Agda.Builtin.Nat.Nat` constructors.
mkPeanoNat :: Index -> Index -> Index -> Integer -> Term
mkPeanoNat natIdx zeroIdx sucIdx n
  | n <= 0    = TDataCon natIdx zeroIdx Core.TSNil
  | otherwise = TDataCon natIdx sucIdx (Core.TSCons (mkPeanoNat natIdx zeroIdx sucIdx (n - 1)) Core.TSNil)

-- | O(log n) let-doubling Peano Nat construction for arbitrary large `LitNat`
--   (e.g., `2⁶⁴` / `2⁶³` in `Haskell.Prim.Word`), 100% well-typed at `Agda.Builtin.Nat.Nat`!
mkBinaryPeanoNat :: Index -> Index -> Index -> Index -> Integer -> Term
mkBinaryPeanoNat natIdx zeroIdx sucIdx addIdx n
  | n <= 16   = mkPeanoNat natIdx zeroIdx sucIdx n
  -- Let inference needs an annotation when the half is a constructor.
  | even n    =
      let half = mkBinaryPeanoNat natIdx zeroIdx sucIdx addIdx (n `div` 2)
          natTy = Core.El (STyp TLZero) (TData natIdx Core.TSNil Core.TSNil)
          x = TVar Scope.Zero
      in TLet (TAnn half natTy) (TApp (TApp (TDef addIdx) x) x)
  | otherwise = TDataCon natIdx sucIdx (Core.TSCons (mkBinaryPeanoNat natIdx zeroIdx sucIdx addIdx (n - 1)) Core.TSNil)

{- ────────────────────────────────────────────────────────────────────────────────────────────── -}
{-                                      Instances of ToCore                                       -}
{- ────────────────────────────────────────────────────────────────────────────────────────────── -}

instance ToCore I.Term where
  type CoreOf I.Term = Term
  toCore :: I.Term -> ToCoreM Term

  toCore (I.Var k es) = do
    t <- lookupOffsetTerm k
    applyElims t es

  toCore (I.Lam _ t) =
    TLam <$> updateDbMapLocalLam (toCore t)

  toCore (I.Lit lit) = case lit of
    Lit.LitNat n
      | n < 0     -> throwError $ "negative Nat literal not supported:" <+> pretty n
      | otherwise -> asks globalNat >>= \case
          Just (natIdx, zeroIdx, sucIdx)
            | n <= 256  -> pure (mkPeanoNat natIdx zeroIdx sucIdx n)
            | otherwise -> do
                defs <- asks globalDefs
                let mAdd = [ idx | (qn, idx) <- Map.toList defs
                                 , show (Pretty.pretty (I.qnameModule qn)) == "Agda.Builtin.Nat"
                                 , show (Pretty.pretty (I.qnameName qn))   == "_+_" ]
                case mAdd of
                  (addIdx : _) -> pure (mkBinaryPeanoNat natIdx zeroIdx sucIdx addIdx n)
                  [] | n <= 10000 -> pure (mkPeanoNat natIdx zeroIdx sucIdx n)
                     | otherwise  -> throwError $ "Nat literal too large for Peano desugaring:" <+> pretty n
          Nothing -> throwError "Nat literal encountered without Agda.Builtin.Nat.Nat in scope"
    Lit.LitChar c   -> pure (TLit (LChar c))
    Lit.LitString s -> pure (TLit (LString (Text.unpack s)))
    Lit.LitWord64 w -> pure (TLit (LWord64 (fromIntegral w)))
    Lit.LitFloat d  -> pure (TLit (LFloat (show d)))
    other           -> throwError $ "unsupported literal:" <+> pretty other

  toCore (I.Def qn es) = do
    let modStr = show (Pretty.pretty (I.qnameModule qn))
        namStr = show (Pretty.pretty (I.qnameName qn))
    case (modStr, namStr) of
      ("Agda.Primitive", "Level") -> applyElims TLevel es
      ("Agda.Primitive", "lzero") -> applyElims TLZero es
      ("Agda.Primitive", "lsuc")  -> case es of
        [I.Apply a] -> TLSuc <$> toCore a
        []          -> pure (TLam (TLSuc (TVar Scope.inHere)))
        _           -> throwError "unexpected eliminations on Agda.Primitive.lsuc"
      ("Agda.Primitive", "_⊔_")   -> case es of
        [I.Apply a, I.Apply b] -> TLMax <$> toCore a <*> toCore b
        [I.Apply a]            -> TLam . (\a' -> TLMax a' (TVar Scope.inHere)) <$> updateDbMapLocalLam (toCore (raise 1 a))
        []                     -> pure (TLam (TLam (TLMax (TVar (Scope.inThere Scope.inHere)) (TVar Scope.inHere))))
        _                      -> throwError "unexpected eliminations on Agda.Primitive._⊔_"
      ("Agda.Builtin.Char",   "Char")   -> applyElims (TPrimTy PTChar) es
      ("Agda.Builtin.String", "String") -> applyElims (TPrimTy PTString) es
      ("Agda.Builtin.Word",   "Word64") -> applyElims (TPrimTy PTWord64) es
      ("Agda.Builtin.Float",  "Float")  -> applyElims (TPrimTy PTFloat) es
      _ -> lookupDef qn >>= \case
        Just idx -> applyElims (TDef idx) es
        Nothing -> lookupData qn >>= \case
          Just (Data idx pars ixs _) ->
            compileToTDataOrTRec es idx pars ixs True
          Nothing -> lookupRec qn >>= \case
            Just (RecInfo idx pars _ _ _) ->
              compileToTDataOrTRec es idx pars 0 False
            Nothing -> lookupProj qn >>= \case
              Just (ProjInfo recIdx fieldIdx recPars) -> do
                -- Prefix projection: takes `recPars` parameters followed by the record value,
                -- followed by any remaining eliminations.
                if length es >= recPars + 1
                  then do
                    let recElim = es !! recPars
                    let restElims = drop (recPars + 1) es
                    case recElim of
                      I.Apply recArg -> do
                        coreRec <- toCore recArg
                        applyElims (mkProj recIdx coreRec fieldIdx) restElims
                      _ -> throwError $ "expected Apply argument for record in projection" <+> pretty qn
                  else do
                    -- Partially applied projection: η-expand the missing parameters and record argument.
                    let missing = (recPars + 1) - length es
                    let projBody = TProj recIdx (TVar Scope.inHere) fieldIdx
                    pure (iterate TLam projBody !! missing)
              Nothing ->
                throwError $ "[When compiling an I.Def] Trying to access an unknown definition:" <+> pretty qn

  toCore (I.Con ch _ es)
    | Just args <- allApplyElims es =
      lookupCon (I.conName ch) >>= \case
        Just (Constructor con arity (Data dt _ _ _)) -> do
          let l = max 0 (arity - length args)
          let additionalVars = reverse $ take l $ TVar <$> iterate Scope.inThere Scope.inHere
          compiledArgs <- updateDbMapLocalLams l $
            fmap (++ additionalVars) (toCore (raise l args))
          let t = TDataCon dt con (toTermS compiledArgs)
          pure (iterate TLam t !! l)
        Nothing -> lookupRecCon (I.conName ch) >>= \case
          Just (RecConInfo recIdx fieldCnt) -> do
            let l = max 0 (fieldCnt - length args)
            let additionalVars = reverse $ take l $ TVar <$> iterate Scope.inThere Scope.inHere
            compiledArgs <- updateDbMapLocalLams l $
              fmap (++ additionalVars) (toCore (raise l args))
            let t = TRecCon recIdx (toTermS compiledArgs)
            pure (iterate TLam t !! l)
          Nothing ->
            throwError $ "[When compiling a Con] Trying to access an unknown constructor:" <+> pretty (I.conName ch)

  toCore I.Con{} = throwError "cubical endpoint application to constructors not supported"

  toCore (I.Pi dom codom) = TPi (toCoreQty (getQuantity dom)) <$> toCore dom <*> updateDbMapLocalLam (toCore codom)

  toCore (I.Sort s) = TSort <$> toCore s

  toCore (I.Level l)    = toCore l
  toCore I.MetaV{}      = throwError "encountered metavariable"
  toCore (I.DontCare t) = toCore t
  toCore I.Dummy{}      = throwError "encountered Dummy constructor"

mkConstLevel :: Integer -> Term
mkConstLevel n
  | n <= 0    = TLZero
  | otherwise = TLSuc (mkConstLevel (n - 1))

toCorePlusLevel :: I.PlusLevel -> ToCoreM Term
toCorePlusLevel (I.Plus k t) = do
  t' <- toCore t
  pure (iterate TLSuc t' !! fromInteger k)

instance ToCore I.Level where
  type CoreOf I.Level = Term
  toCore (I.Max c []) = pure (mkConstLevel c)
  toCore (I.Max c ps) = do
    ps' <- traverse toCorePlusLevel ps
    let combined = if c == 0 then ps' else mkConstLevel c : ps'
    pure (foldl1 TLMax combined)

instance ToCore I.Univ where
  type CoreOf I.Univ = Term -> Sort
  toCore I.UType = pure STyp
  toCore I.UProp = pure SProp
  toCore I.USSet = pure SSSet

instance ToCore I.Sort where
  type CoreOf I.Sort = Sort
  toCore (I.Univ univ l)     = toCore univ <*> toCore l
  toCore (I.Inf I.UType n)   = pure (SInf (fromInteger n))
  toCore (I.Inf I.UProp n)   = pure (SPropInf (fromInteger n))
  toCore (I.Inf I.USSet n)   = pure (SSSetInf (fromInteger n))
  toCore I.LevelUniv         = pure (STyp TLZero)
  toCore (I.UnivSort s)      = Core.sucSort <$> toCore s
  toCore (I.FunSort s1 s2)   = Core.funSort <$> toCore s1 <*> toCore s2
  toCore (I.PiSort _ s1 s2)  = Core.piSort <$> toCore s1 <*> updateDbMapLocalLam (toCore s2)
  toCore s                   = throwError $ "sort" <+> pretty s <+> "not supported"

instance ToCore I.Type where
  type CoreOf I.Type = Core.Type
  toCore (I.El sort t) = Core.El <$> toCore sort <*> toCore t

instance ToCore I.Telescope where
  type CoreOf I.Telescope = Core.Telescope
  toCore I.EmptyTel = pure Core.EmptyTel
  toCore (I.ExtendTel ty t) = Core.ExtendTel (toCoreQty (getQuantity ty)) <$> toCore ty <*> updateDbMapLocalLam (toCore t)

-- | Drop `n` leading bindings from an Agda internal Telescope.
dropTel :: Int -> I.Telescope -> I.Telescope
dropTel 0 tel = tel
dropTel _ I.EmptyTel = I.EmptyTel
dropTel n (I.ExtendTel _ rest) = dropTel (n - 1) (absBody rest)

-- | Count leading non-projection patterns on the left of a clause (excludes copattern `ProjP`).
isProjPat :: NamedArg I.DeBruijnPattern -> Bool
isProjPat np = case namedArg np of
  I.ProjP{} -> True
  _         -> False

getClauseArgCount :: [I.Clause] -> Int
getClauseArgCount (cl : _) = length (takeWhile (not . isProjPat) (I.namedClausePats cl))
getClauseArgCount []       = 0

-- | Gets how many value parameters were placed before any copattern on the left of the first clause.
getLHSCount :: I.FunctionData -> Int
getLHSCount f = getClauseArgCount (I._funClauses f)

-- | Extract the datatype index if a Core.Type is headed by `TData`.
headDataOf :: Core.Type -> Maybe Index
headDataOf ty = case Core.unType ty of
  TData d _ _ -> Just d
  _           -> Nothing

-- | Unnest `n` Pi types from an Agda internal `Type` (reducing type synonyms
--   via Agda's `telViewUpTo` and WHNF-reducing each domain and the codomain so
--   datatype/record type synonyms expose their head `TData`/`TRec`), returning
--   the argument types in Core de Bruijn order (head = innermost binder = Core
--   TVar 0, stored in the scope where it was bound) and the return type under
--   `n` binders.
unnestAgdaPi :: Int -> I.Type -> ToCoreM ([(Qty, Maybe Core.Type)], Core.Type)
unnestAgdaPi n ty = do
  I.TelV tel coreTy <- liftTCM (telViewUpTo n ty)
  (redDoms, redCoreTy) <- liftTCM $ reduceTelAndCore tel coreTy
  let go 0 [] acc = do
        c <- toCore redCoreTy
        pure (acc, c)
      go k (dom : rest) acc = do
        cDom <- toCore dom
        let q = toCoreQty (getQuantity dom)
        updateDbMapLocalLam $ go (k - 1) rest ((q, Just cDom) : acc)
      go _ _ _ = throwError "Incorrect Type, expected Pi"
  localRenamings (const []) $ go n redDoms []
  where
    reduceTelAndCore I.EmptyTel ct = do
      ct' <- reduce ct
      pure ([], ct')
    reduceTelAndCore (I.ExtendTel dom absRest) ct = do
      dom' <- traverse reduce dom
      let singleTel = I.ExtendTel dom (I.NoAbs (I.absName absRest) I.EmptyTel)
      (rest', ct') <- addContext singleTel $ reduceTelAndCore (absBody absRest) ct
      pure (dom' : rest', ct')

-- | Check whether de Bruijn variable `target` occurs free in a Core Term/Type/Sort.
occursSort :: Int -> Sort -> Bool
occursSort target (STyp l)     = occursTerm target l
occursSort target (SProp l)    = occursTerm target l
occursSort target (SSSet l)    = occursTerm target l
occursSort _      (SInf _)     = False
occursSort _      (SPropInf _) = False
occursSort _      (SSSetInf _) = False

occursType :: Int -> Core.Type -> Bool
occursType target (Core.El s t) = occursSort target s || occursTerm target t

occursTermS :: Int -> Core.TermS -> Bool
occursTermS _      Core.TSNil         = False
occursTermS target (Core.TSCons u us) = occursTerm target u || occursTermS target us

occursBranches :: Int -> Core.Branches -> Bool
occursBranches _      Core.BsNil = False
occursBranches target (Core.BsCons br rest) =
  (case br of
    Core.BBranch _ r body -> occursTerm (target + length r) body
    Core.BAbsurd _ _      -> False)
  || occursBranches target rest

occursTerm :: Int -> Term -> Bool
occursTerm target t = case t of
  TVar x           -> fromIntegral (indexToNat x) == target
  TDef _           -> False
  TData _ ps is    -> occursTermS target ps || occursTermS target is
  TRec _ ps        -> occursTermS target ps
  TDataCon _ _ us  -> occursTermS target us
  TRecCon _ us     -> occursTermS target us
  TLam b           -> occursTerm (target + 1) b
  TApp u v         -> occursTerm target u || occursTerm target v
  TProj _ u _      -> occursTerm target u
  TCase _ r u bs m -> occursTerm target u || occursBranches target bs || occursType (target + length r + 1) m
  TPi _ a b        -> occursType target a || occursType (target + 1) b
  TSort s          -> occursSort target s
  TLevel           -> False
  TLZero           -> False
  TLSuc u          -> occursTerm target u
  TLMax u v        -> occursTerm target u || occursTerm target v
  TPrimTy _        -> False
  TLit _           -> False
  TLet u v         -> occursTerm target u || occursTerm (target + 1) v
  TAnn u ty        -> occursTerm target u || occursType target ty

-- | Apply a depth-aware variable remapping `(depth -> varIdx -> Term)` across Core syntax.
mapVarsSort :: (Int -> Int -> Term) -> Int -> Sort -> Sort
mapVarsSort f d (STyp l)     = STyp (mapVarsTerm f d l)
mapVarsSort f d (SProp l)    = SProp (mapVarsTerm f d l)
mapVarsSort f d (SSSet l)    = SSSet (mapVarsTerm f d l)
mapVarsSort _ _ (SInf n)     = SInf n
mapVarsSort _ _ (SPropInf n) = SPropInf n
mapVarsSort _ _ (SSSetInf n) = SSSetInf n

mapVarsType :: (Int -> Int -> Term) -> Int -> Core.Type -> Core.Type
mapVarsType f d (Core.El s t) = Core.El (mapVarsSort f d s) (mapVarsTerm f d t)

mapVarsTermS :: (Int -> Int -> Term) -> Int -> Core.TermS -> Core.TermS
mapVarsTermS _ _ Core.TSNil         = Core.TSNil
mapVarsTermS f d (Core.TSCons u us) = Core.TSCons (mapVarsTerm f d u) (mapVarsTermS f d us)

mapVarsBranches :: (Int -> Int -> Term) -> Int -> Core.Branches -> Core.Branches
mapVarsBranches _ _ Core.BsNil = Core.BsNil
mapVarsBranches f d (Core.BsCons br rest) = Core.BsCons br' (mapVarsBranches f d rest)
  where
    br' = case br of
      Core.BBranch c r body -> Core.BBranch c r (mapVarsTerm f (d + length r) body)
      Core.BAbsurd c r      -> Core.BAbsurd c r

mapVarsTerm :: (Int -> Int -> Term) -> Int -> Term -> Term
mapVarsTerm f d t = case t of
  TVar x           -> f d (fromIntegral (indexToNat x))
  TDef fn          -> TDef fn
  TData dt ps is   -> TData dt (mapVarsTermS f d ps) (mapVarsTermS f d is)
  TRec rn ps       -> TRec rn (mapVarsTermS f d ps)
  TDataCon dt c us -> TDataCon dt c (mapVarsTermS f d us)
  TRecCon rn us    -> TRecCon rn (mapVarsTermS f d us)
  TLam b           -> TLam (mapVarsTerm f (d + 1) b)
  TApp u v         -> TApp (mapVarsTerm f d u) (mapVarsTerm f d v)
  TProj rn u fld   -> TProj rn (mapVarsTerm f d u) fld
  TCase dt r u bs m ->
    TCase dt r (mapVarsTerm f d u) (mapVarsBranches f d bs) (mapVarsType f (d + length r + 1) m)
  TPi q a b        -> TPi q (mapVarsType f d a) (mapVarsType f (d + 1) b)
  TSort s          -> TSort (mapVarsSort f d s)
  TLevel           -> TLevel
  TLZero           -> TLZero
  TLSuc u          -> TLSuc (mapVarsTerm f d u)
  TLMax u v        -> TLMax (mapVarsTerm f d u) (mapVarsTerm f d v)
  TPrimTy pt       -> TPrimTy pt
  TLit lit         -> TLit lit
  TLet u v         -> TLet (mapVarsTerm f d u) (mapVarsTerm f (d + 1) v)
  TAnn u ty        -> TAnn (mapVarsTerm f d u) (mapVarsType f d ty)

-- | Build a dependent Pi type from quantity, domain, and codomain, computing the exact Core `piSort`.
mkCorePi :: Qty -> Core.Type -> Core.Type -> Core.Type
mkCorePi q dom cod = Core.El (Core.piSort (Core.typeSort dom) (Core.typeSort cod)) (TPi q dom cod)

-- | Convert a Core.TermS to a Haskell list of Core.Term.
fromTermS :: Core.TermS -> [Term]
fromTermS Core.TSNil         = []
fromTermS (Core.TSCons u us) = u : fromTermS us

-- | Extract `(pars, ixs)` if a Core.Type is headed by `TData`.
splitDataType :: Core.Type -> Maybe ([Term], [Term])
splitDataType ty = case Core.unType ty of
  TData _ ps is -> Just (fromTermS ps, fromTermS is)
  _             -> Nothing

-- | Build the map from outer index variable (in current scope N) to motive index
--   variable (`1 .. idcs`, where `idcs` is first index and `1` is last index)
--   for distinct free index variables that do not occur in the datatype parameters
--   and are distinct from the scrutinee `s`.
buildIxVarMapCur :: Int -> Maybe Core.Type -> Map Int Int
buildIxVarMapCur s mScrutTyCur = case mScrutTyCur >>= splitDataType of
  Nothing -> Map.empty
  Just (pars, ixs) ->
    let idcs = length ixs
        candidates =
          [ (v, idcs - m)
          | (m, TVar x) <- zip [0..] ixs
          , let v = fromIntegral (indexToNat x)
          , v /= s
          , not (any (occursTerm v) pars)
          ]
        -- Only keep distinct index variables (avoid collapsing non-linear indices like `D x x`)
        counts = Map.fromListWith (+) [ (v, 1 :: Int) | (v, _) <- candidates ]
    in Map.fromList [ (v, mIdx) | (v, mIdx) <- candidates, Map.findWithDefault 0 v counts == 1 ]

-- | Compute the instantiated index terms (length `idcs`, living in scope `N + ar`,
--   where `0..ar-1` are the constructor fields and `ar..ar+N-1` are outer vars)
--   for constructor `conQN` of a datatype with `dtPars` parameters and `idcs` indices.
conInstIxTerms :: QName -> Int -> Int -> Int -> Maybe Core.Type -> ToCoreM [Term]
conInstIxTerms _ _ 0 _ _ = pure []
conInstIxTerms conQN dtPars _ ar mScrutTyCur =
  case mScrutTyCur >>= \t -> case Core.unType t of TData _ ps _ -> Just ps; _ -> Nothing of
    Nothing -> pure []
    Just parsTermS -> do
      cdef <- liftTCM (I.getConstInfo conQN)
      I.TelV{theTel = parTel, theCore = tyInd} <- liftTCM (telViewUpTo dtPars (I.defType cdef))
      I.TelV{theTel = indTel, theCore = conResTy0} <- liftTCM (addContext parTel (telViewUpTo ar tyInd))
      I.El{unEl = tyCon} <- liftTCM (addContext parTel (addContext indTel (reduce conResTy0)))
      case tyCon of
        I.Def _ elims | Just ixArgs <- allApplyElims (drop dtPars elims) -> do
          coreIxs <- localRenamings (const (idRen (dtPars + ar))) $ toCore ixArgs
          let sub = Core.substExtScopeKeep (replicate ar ()) (Core.extSubst Core.SNil parsTermS)
          pure (map (Core.subst sub) coreIxs)
        _ -> pure []

-- | Look up a `Data` entry by its Core `Index`.
lookupDataByIndex :: Index -> ToCoreM (Maybe Data)
lookupDataByIndex idx = do
  ds <- asks globalDatas
  let target = indexToNat idx
  pure $ case [ d | d <- Map.elems ds, indexToNat (dataIndex d) == target ] of
    (d : _) -> Just d
    []      -> Nothing

lookupRecByIndex :: Index -> ToCoreM (Maybe RecInfo)
lookupRecByIndex idx = do
  rs <- asks globalRecs
  let target = indexToNat idx
  pure $ case [ r | r <- Map.elems rs, indexToNat (recIndex r) == target ] of
    (r : _) -> Just r
    []      -> Nothing

-- | Find the position (0-based from left) of an absurd pattern in a function's clauses, if any.
findAbsurdPatPos :: [I.Clause] -> Maybe Int
findAbsurdPatPos [] = Nothing
findAbsurdPatPos (cl : cls) =
  case [ i | (i, np) <- zip [0..] (I.namedClausePats cl), isAbsurdPat (namedArg np) ] of
    (i : _) -> Just i
    []      -> findAbsurdPatPos cls
  where
    isAbsurdPat (I.LitP _ _)    = False
    isAbsurdPat (I.VarP info _) = I.patOrigin info == I.PatOAbsurd
    isAbsurdPat (I.ConP _ _ ps) = any (isAbsurdPat . namedArg) ps
    isAbsurdPat (I.DotP _ _)    = False
    isAbsurdPat (I.ProjP _ _)   = False
    isAbsurdPat (I.IApplyP{})   = False
    isAbsurdPat (I.DefP _ _ ps) = any (isAbsurdPat . namedArg) ps

-- | Build an all-absurd `TCase` on variable `coreIdx` of datatype `dtInfo`.
buildAbsurdCaseTerm :: Core.Term -> Data -> Core.Type -> ToCoreM Core.Term
buildAbsurdCaseTerm scrutTerm (Data dt _ idcs orderedCons) ty = do
  let iRun = iterate rbind [] !! idcs
      motiveTy = weakenTypeBy (idcs + 1) ty
  absBranches <- mapM (\conQN -> do
    Constructor conIdx conAr _ <-
      lookupCon conQN >>= maybe (throwError $ "constructor not found:" <+> pretty conQN) return
    pure (Core.BAbsurd conIdx (iterate rbind [] !! conAr))
    ) orderedCons
  let branches = foldr Core.BsCons Core.BsNil absBranches
  pure $ TCase dt iRun scrutTerm branches motiveTy

buildAbsurdCase :: Int -> Data -> Core.Type -> ToCoreM Core.Term
buildAbsurdCase coreIdx = buildAbsurdCaseTerm (TVar $ intToIndex coreIdx)

-- | Reduce β-redexes `(λ x. b) a` and record projection redexes `(RecCon fs) . f_i`
--   inside Core terms/types (used after instantiating field telescopes or η-expanding records).
subst0Term :: Term -> Term -> Term
subst0Term arg = mapVarsTerm go 0
  where
    go d v
      | v < d     = TVar (intToIndex v)
      | v == d    = weakenTermBy d arg
      | otherwise = TVar (intToIndex (v - 1))

betaProjReduceSort :: Sort -> Sort
betaProjReduceSort (STyp l)  = STyp (betaProjReduceTerm l)
betaProjReduceSort (SProp l) = SProp (betaProjReduceTerm l)
betaProjReduceSort (SSSet l) = SSSet (betaProjReduceTerm l)
betaProjReduceSort s         = s

betaProjReduceType :: Core.Type -> Core.Type
betaProjReduceType (Core.El s t) = Core.El (betaProjReduceSort s) (betaProjReduceTerm t)

betaProjReduceTermS :: Core.TermS -> Core.TermS
betaProjReduceTermS Core.TSNil         = Core.TSNil
betaProjReduceTermS (Core.TSCons u us) = Core.TSCons (betaProjReduceTerm u) (betaProjReduceTermS us)

betaProjReduceBranches :: Core.Branches -> Core.Branches
betaProjReduceBranches Core.BsNil = Core.BsNil
betaProjReduceBranches (Core.BsCons br rest) = Core.BsCons br' (betaProjReduceBranches rest)
  where
    br' = case br of
      Core.BBranch c r body -> Core.BBranch c r (betaProjReduceTerm body)
      Core.BAbsurd c r      -> Core.BAbsurd c r

betaProjReduceTerm :: Term -> Term
betaProjReduceTerm t = case t of
  TApp u v ->
    let u' = betaProjReduceTerm u
        v' = betaProjReduceTerm v
    in case u' of
      TLam body -> betaProjReduceTerm (subst0Term v' body)
      _         -> TApp u' v'
  TProj rn u fld ->
    let u' = betaProjReduceTerm u
    in case u' of
      TRecCon _ fs ->
        let flist = fromTermS fs
            idx   = fromIntegral (indexToNat fld)
        in if idx < length flist then flist !! idx else TProj rn u' fld
      _ -> TProj rn u' fld
  TData dt ps is    -> TData dt (betaProjReduceTermS ps) (betaProjReduceTermS is)
  TRec rn ps        -> TRec rn (betaProjReduceTermS ps)
  TDataCon dt c us  -> TDataCon dt c (betaProjReduceTermS us)
  TRecCon rn us     -> TRecCon rn (betaProjReduceTermS us)
  TLam b            -> TLam (betaProjReduceTerm b)
  TCase dt r u bs m -> TCase dt r (betaProjReduceTerm u) (betaProjReduceBranches bs) (betaProjReduceType m)
  TPi q a b         -> TPi q (betaProjReduceType a) (betaProjReduceType b)
  TSort s           -> TSort (betaProjReduceSort s)
  TLSuc u           -> TLSuc (betaProjReduceTerm u)
  TLMax u v         -> TLMax (betaProjReduceTerm u) (betaProjReduceTerm v)
  TLet u v          -> TLet (betaProjReduceTerm u) (betaProjReduceTerm v)
  TAnn u ty         -> TAnn (betaProjReduceTerm u) (betaProjReduceType ty)
  _                 -> t

-- | Convert an instantiated Core.Telescope (living in the current scope N) into
--   `varTypes` entries (innermost binder first, each stored in the scope where it was bound),
--   β/proj-reducing each domain so unreduced lambda applications (e.g. `(λ _. B) • x` from `×`)
--   never leak into infer positions in `TCase` motives.
telToVarTypes :: Core.Telescope -> [(Qty, Maybe Core.Type)]
telToVarTypes = go []
  where
    go acc Core.EmptyTel              = acc
    go acc (Core.ExtendTel q dom tel) = go ((q, Just (betaProjReduceType dom)) : acc) tel

-- | Compute the instantiated field types `(Qty, Maybe Core.Type)` (innermost first)
--   for a datatype constructor `conQN` of arity `ar`, given the scrutinee's type
--   (already weakened into the current scope N).
conFieldVarTypes :: QName -> Int -> Int -> Maybe Core.Type -> ToCoreM [(Qty, Maybe Core.Type)]
conFieldVarTypes _ _ 0 _ = pure []
conFieldVarTypes conQN pars ar mScrutTyCur =
  case mScrutTyCur >>= \t -> case Core.unType t of TData _ ps _ -> Just ps; _ -> Nothing of
    Nothing -> pure (replicate ar (QOmega, Nothing))
    Just parsTermS -> do
      cdef <- liftTCM (I.getConstInfo conQN)
      I.TelV{theTel = parTel, theCore = tyInd} <- liftTCM (telViewUpTo pars (I.defType cdef))
      I.TelV{theTel = internalIndTel} <- liftTCM (addContext parTel (telViewUpTo ar tyInd))
      coreFieldTel <- localRenamings (const (idRen pars)) $ toCore internalIndTel
      let instTel = Core.subst (Core.extSubst Core.SNil parsTermS) coreFieldTel
          vts     = telToVarTypes instTel
      pure $ if length vts == ar then vts else replicate ar (QOmega, Nothing)

-- | Compute the instantiated field types `(Qty, Maybe Core.Type)` (innermost first)
--   for a record `recIdx` of arity `ar`, given the scrutinee's type (weakened into scope N).
recFieldVarTypes :: Index -> Int -> Maybe Core.Type -> ToCoreM [(Qty, Maybe Core.Type)]
recFieldVarTypes _ 0 _ = pure []
recFieldVarTypes recIdx ar mScrutTyCur =
  case mScrutTyCur >>= \t -> case Core.unType t of TRec _ ps -> Just ps; _ -> Nothing of
    Nothing -> pure (replicate ar (QOmega, Nothing))
    Just parsTermS -> do
      recs <- asks globalRecs
      case [ ri | ri <- Map.elems recs, indexToNat (recIndex ri) == indexToNat recIdx ] of
        (RecInfo _ recPars _ fullRecTel _ : _) -> do
          fieldCoreTel <- localRenamings (const (idRen recPars)) $
            toCore (dropTel recPars fullRecTel)
          let instTel = Core.subst (Core.extSubst Core.SNil parsTermS) fieldCoreTel
              vts     = telToVarTypes instTel
          pure $ if length vts == ar then vts else replicate ar (QOmega, Nothing)
        [] -> pure (replicate ar (QOmega, Nothing))

-- | Simultaneous substitution of `ar` constructor field arguments `[a0, ..., a_{ar-1}]`
--   (where `a_{ar-1}` is var 0 and `a0` is var `ar - 1`) in a `TCase` branch body.
substConArgs :: [Term] -> Term -> Term
substConArgs argList = mapVarsTerm go 0
  where
    ar = length argList
    go d v
      | v < d      = TVar (intToIndex v)
      | v < d + ar = weakenTermBy d (argList !! (ar - 1 - (v - d)))
      | otherwise  = TVar (intToIndex (v - ar))

-- | Fuel-bounded WHNF evaluator for Core terms using already-compiled function bodies,
--   so large-elimination type families (e.g. `C (inl x) = x₀ ＝ x`) expose their head
--   `TData` / `TRec` during nested pattern-matching compilation.
whnfCoreTerm :: Int -> Map Natural Term -> Term -> Term
whnfCoreTerm 0 _ t = t
whnfCoreTerm fuel defs t = case t of
  TDef idx -> case Map.lookup (indexToNat idx) defs of
    Just body -> whnfCoreTerm (fuel - 1) defs body
    Nothing   -> t
  TAnn u _ -> whnfCoreTerm (fuel - 1) defs u
  TLet u v -> whnfCoreTerm (fuel - 1) defs (subst0Term u v)
  TApp u v -> case whnfCoreTerm (fuel - 1) defs u of
    TLam body -> whnfCoreTerm (fuel - 1) defs (subst0Term v body)
    u'        -> TApp u' v
  TProj rn u fld -> case whnfCoreTerm (fuel - 1) defs u of
    TRecCon _ fs ->
      let flist = fromTermS fs
          idx   = fromIntegral (indexToNat fld)
      in if idx < length flist then whnfCoreTerm (fuel - 1) defs (flist !! idx) else TProj rn (TRecCon rn fs) fld
    u' -> TProj rn u' fld
  TCase dt r u bs m -> case whnfCoreTerm (fuel - 1) defs u of
    TDataCon _ conIdx args ->
      case findBranch conIdx bs of
        Just body -> whnfCoreTerm (fuel - 1) defs (substConArgs (fromTermS args) body)
        Nothing   -> TCase dt r (TDataCon dt conIdx args) bs m
    u' -> TCase dt r u' bs m
  _ -> t
  where
    findBranch _ Core.BsNil = Nothing
    findBranch cIdx (Core.BsCons br rest) = case br of
      Core.BBranch bIdx _ b | indexToNat bIdx == indexToNat cIdx -> Just b
      _ -> findBranch cIdx rest

whnfCoreTypeM :: Core.Type -> ToCoreM Core.Type
whnfCoreTypeM (Core.El s t) = do
  defs <- asks globalDefBodies
  pure (Core.El s (whnfCoreTerm 200 defs t))

-- | Look up the scrutinee's type weakened into the current scope N, WHNF-reduced
--   so type families / type synonyms expose their head `TData` / `TRec`.
lookupScrutTyCur :: Int -> [(Qty, Maybe Core.Type)] -> ToCoreM (Maybe Core.Type)
lookupScrutTyCur coreIdx varTypes = case drop coreIdx varTypes of
  ((_, Just scrTy0) : _) -> Just <$> whnfCoreTypeM (weakenTypeBy (coreIdx + 1) scrTy0)
  _                      -> pure Nothing

-- | Helper to weaken Core terms/sorts/types/term-lists by `k` variables.
weakenTermBy :: Int -> Term -> Term
weakenTermBy 0 t = t
weakenTermBy k t = mapVarsTerm (\d v -> if v < d then TVar (intToIndex v) else TVar (intToIndex (v + k))) 0 t

weakenSortBy :: Int -> Sort -> Sort
weakenSortBy 0 s = s
weakenSortBy k s = mapVarsSort (\d v -> if v < d then TVar (intToIndex v) else TVar (intToIndex (v + k))) 0 s

weakenTermSBy :: Int -> Core.TermS -> Core.TermS
weakenTermSBy 0 ts = ts
weakenTermSBy k ts = mapVarsTermS (\d v -> if v < d then TVar (intToIndex v) else TVar (intToIndex (v + k))) 0 ts

weakenTypeBy :: Int -> Core.Type -> Core.Type
weakenTypeBy 0 ty = ty
weakenTypeBy k ty = Core.weakenType (Scope.subExtScope (iterate rbind [] !! k) Scope.subRefl) ty

-- | Strengthen a Sort by 2 variables if neither var 0 nor var 1 occurs free in it
--   and the sort is small enough to be quantified over (not Setω/Propω/SSetω).
strengthenSort2Small :: Sort -> Maybe Sort
strengthenSort2Small s
  | occursSort 0 s || occursSort 1 s = Nothing
  | otherwise = case s of
      SInf _     -> Nothing
      SPropInf _ -> Nothing
      SSSetInf _ -> Nothing
      _          -> Just $ mapVarsSort (\d v -> if v < d then TVar (intToIndex v) else TVar (intToIndex (v - 2))) 0 s

-- | Enclosing catchall fallback `(catchallCC, savedRenamingList, savedLhsCount)` for
--   nested Agda `CompiledClauses` where inner `Case` splits omit constructors covered by
--   an outer `catchallBranch` (e.g. `Agda.Builtin.Nat._==_`).
type FallBack = (CC.CompiledClauses, RenamingList, Int)

shiftFallBack :: (Term -> Term) -> Maybe FallBack -> Maybe FallBack
shiftFallBack f = fmap (\(cc, ren, n) -> (cc, map f ren, n))

-- | Peel `k` leading `TPi` binders from a Core type (WHNF-unfolding type synonyms/families),
--   returning `(newVarTypes, bodyType)` where `newVarTypes` has the innermost binder at head
--   (matching `varTypes` de Bruijn convention).
peelCorePis :: Int -> Core.Type -> ToCoreM ([(Qty, Maybe Core.Type)], Core.Type)
peelCorePis 0 ty = pure ([], ty)
peelCorePis k ty = do
  tyW <- whnfCoreTypeM ty
  case Core.unType tyW of
    TPi q dom cod -> do
      (rest, resTy) <- peelCorePis (k - 1) cod
      pure (rest ++ [(q, Just dom)], resTy)
    _ ->
      pure (replicate k (QOmega, Nothing), tyW)

-- | Converts Agda's CompiledClauses (case tree) to a Core Term.
clauseToCore :: CC.CompiledClauses -> Core.Type -> Int -> [(Qty, Maybe Core.Type)] -> Maybe Int -> Maybe FallBack -> ToCoreM Core.Term
clauseToCore (CC.Done xs body) _ lhsCount _ _ _ = do
  let extra = max 0 (length xs - lhsCount)
  b <- updateDbMapLocalLams extra (toCore body)
  pure (iterate TLam b !! extra)
clauseToCore cc@(CC.Case matchTarget c) ty lhsCount varTypes mAbsPos mFall
  -- Case 0: Post-copattern (or under-eta-expanded) arguments!
  --   If `matchTarget` refers to an argument beyond `lhsCount` (e.g. a copattern branch
  --   whose field type is itself a function `x y → ...` that pattern-matches on `x`),
  --   peel the needed `TPi` binders into `TLam`s first.
  | let needed = if CC.projPatterns c then unArg matchTarget else unArg matchTarget + 1
  , needed > lhsCount = do
      let extra = needed - lhsCount
      (extraVTs, ty') <- peelCorePis extra ty
      body <- updateDbMapLocalLams extra $
        clauseToCore cc ty' needed (extraVTs ++ varTypes) mAbsPos (shiftFallBack (weakenTermBy extra) mFall)
      pure (iterate TLam body !! extra)
  -- Case 1: η-record pattern match (`etaBranch`) — desugar via TLet projections
  --   (or directly substitute fields if the record was already η-expanded into `TRecCon`).
  | Just (conHead, wthAr) <- CC.etaBranch c = do
      lookupRecCon (I.conName conHead) >>= \case
        Nothing -> throwError $ "unknown record constructor in etaBranch:" <+> pretty (I.conName conHead)
        Just (RecConInfo recIdx _) -> do
          let ar = CC.arity wthAr
          let indexAgda = lhsCount - unArg matchTarget - 1
          scrutVal <- lookupOffsetTerm indexAgda
          curRen <- asks renamingList
          let activeFall = case CC.catchallBranch c of
                Just fb -> Just (fb, curRen, lhsCount)
                Nothing -> mFall
          case scrutVal of
            TRecCon _ fs | let flist = fromTermS fs, length flist == ar ->
              -- Already η-expanded: replace the record variable with its field terms directly.
              localRenamings (insertOffsets indexAgda (reverse flist)) $
                clauseToCore (CC.content wthAr) ty (ar + lhsCount - 1) varTypes Nothing activeFall
            TVar x -> do
              let indexCore = fromIntegral (indexToNat x)
                  fieldIndices = take ar (iterate Scope.inRThere Scope.inRHere)
              mScrutR <- lookupScrutTyCur indexCore varTypes
              let nScope = length varTypes
                  etaReabs = snd $ foldl
                    (\(depSet, acc) v ->
                      if Set.member v depSet
                        then (depSet, acc)
                        else case varTypes !! v of
                          (q_v, Just dom_v) ->
                            let domCur = weakenTypeBy (v + 1) dom_v
                            in if any (`occursType` domCur) (Set.toList depSet)
                                 then (Set.insert v depSet, acc ++ [(v, q_v, dom_v)])
                                 else (depSet, acc)
                          (_, Nothing) -> (depSet, acc))
                    (Set.singleton indexCore, [])
                    [nScope - 1, nScope - 2 .. 0]
                  depOnRec = not (null etaReabs) || occursType indexCore ty
              fieldVTs <- recFieldVarTypes recIdx ar mScrutR
              case (depOnRec, traverse (\(q, mt) -> fmap (q,) mt) (reverse fieldVTs)) of
                (True, Just fieldList) -> do
                  -- Dependent η-record match (e.g. `ap-pr₁-to-Σ-＝ (refl , refl) = refl`):
                  -- abstract fields + dependent variables via annotated λ-application so
                  -- `w` is replaced by `(f0, ..., fm-1)` in `ty` and downstream types.
                  let etaK   = length etaReabs
                      etaPos = Map.fromList [ (v, p) | (p, (v, _, _)) <- zip [0..] etaReabs ]
                      substEtaType j = betaProjReduceType . mapVarsType remap 0
                        where
                          remap d v
                            | v < d     = TVar (intToIndex v)
                            | otherwise =
                                let u = v - d in
                                if u == indexCore
                                  then TRecCon recIdx (toTermS [ TVar (intToIndex (d + j + ar - 1 - i)) | i <- [0 .. ar - 1] ])
                                  else case Map.lookup u etaPos of
                                    Just p  -> TVar (intToIndex (d + (j - 1 - p)))
                                    Nothing -> TVar (intToIndex (d + j + ar + u))
                      substEtaTerm = betaProjReduceTerm . mapVarsTerm remap 0
                        where
                          remap d v
                            | v < d     = TVar (intToIndex v)
                            | otherwise =
                                let u = v - d in
                                if u == indexCore
                                  then TRecCon recIdx (toTermS [ TVar (intToIndex (d + etaK + ar - 1 - i)) | i <- [0 .. ar - 1] ])
                                  else case Map.lookup u etaPos of
                                    Just p  -> TVar (intToIndex (d + (etaK - 1 - p)))
                                    Nothing -> TVar (intToIndex (d + etaK + ar + u))
                      innerRet      = substEtaType etaK ty
                      reabsDoms     =
                        [ (q_j, substEtaType j (weakenTypeBy (v_j + 1) dom_j))
                        | (j, (v_j, q_j, dom_j)) <- zip [0..] etaReabs
                        ]
                      afterFieldsPi = foldr (\(q, a) acc -> mkCorePi q a acc) innerRet reabsDoms
                      etaPiTy       = foldr (\(q, a) acc -> mkCorePi q a acc) afterFieldsPi fieldList
                      varTypes'     = reverse [ (q_j, Just d_j) | (q_j, d_j) <- reabsDoms ] ++ fieldVTs ++ varTypes
                      fieldTerms    = [ TVar (intToIndex (etaK + j)) | j <- [0 .. ar - 1] ]
                  innerBody <- localRenamings (insertOffsets indexAgda fieldTerms . map substEtaTerm) $
                    clauseToCore (CC.content wthAr) innerRet (ar + lhsCount - 1) varTypes' Nothing (shiftFallBack substEtaTerm activeFall)
                  let fieldProjArgs = [ TProj recIdx (TVar (intToIndex indexCore)) fIdx | fIdx <- fieldIndices ]
                      reabsArgs     = [ TVar (intToIndex v) | (v, _, _) <- etaReabs ]
                      annLam        = TAnn (iterate TLam innerBody !! (ar + etaK)) etaPiTy
                  pure (foldl TApp annLam (fieldProjArgs ++ reabsArgs))
                _ -> do
                  let ty' = weakenTypeBy ar ty
                      varTypes' = fieldVTs ++ varTypes
                  body <- updateDBMapLocal indexAgda ar $
                    clauseToCore (CC.content wthAr) ty' (ar + lhsCount - 1) varTypes' Nothing (shiftFallBack (weakenTermBy ar) activeFall)
                  let wrapLets [] _ acc = acc
                      wrapLets (fIdx : rest) curCoreIdx acc =
                        TLet (TProj recIdx (TVar (intToIndex curCoreIdx)) fIdx)
                             (wrapLets rest (curCoreIdx + 1) acc)
                  pure (wrapLets fieldIndices indexCore body)
            _ -> throwError $ "etaBranch scrutinee at de Bruijn index" <+> pretty indexAgda <+> "is neither variable nor record constructor"

  -- Case 2: Copattern match on record projections (`projPatterns = True`)
  | CC.projPatterns c = do
      let branchList = Map.toList (CC.conBranches c)
      case branchList of
        [] -> throwError "empty projection pattern match"
        ((firstProj, _) : _) ->
          lookupProj firstProj >>= \case
            Nothing -> throwError $ "unknown projection in copattern match:" <+> pretty firstProj
            Just (ProjInfo recIdx _ _) -> do
              recs <- asks globalRecs
              let mRec = [ ri | ri <- Map.elems recs, indexToNat (recIndex ri) == indexToNat recIdx ]
              case mRec of
                (RecInfo _ recPars fieldQNs fullRecTel _ : _) -> do
                  -- Compute exact instantiated field telescope so nested `Case` expressions
                  -- inside copattern branches receive each field's true expected type!
                  mInstTel <- case Core.unType ty of
                    TRec _ parsTermS -> do
                      fieldCoreTel <- localRenamings (const (idRen recPars)) $
                        toCore (dropTel recPars fullRecTel)
                      pure (Just (Core.subst (Core.extSubst Core.SNil parsTermS) fieldCoreTel))
                    _ -> pure Nothing
                  let compileFields [] _ = pure []
                      compileFields (fQN : restQNs) mTel = do
                        let (fieldTy, nextTelFn) = case mTel of
                              Just (Core.ExtendTel _ fTy restTel) ->
                                (fTy, \t -> Just (Core.substTop (replicate (length varTypes) ()) t restTel))
                              _ ->
                                (ty, const Nothing)
                        fTerm <- case Map.lookup fQN (CC.conBranches c) of
                          Just wthAr -> clauseToCore (CC.content wthAr) fieldTy lhsCount varTypes Nothing Nothing
                          Nothing -> throwError $ "missing copattern branch for field:" <+> pretty fQN
                        restTerms <- compileFields restQNs (nextTelFn fTerm)
                        pure (fTerm : restTerms)
                  fieldTerms <- compileFields fieldQNs mInstTel
                  pure (TRecCon recIdx (toTermS fieldTerms))
                [] -> throwError "record info not found for copattern"

  -- Case 2b: Literal branches (`litBranches` non-empty)
  --   * Nat literals: desugar into nested `TCase Nat`
  --   * Char/String/Word64/Float literals: desugar into `TCase Bool` on `prim*Equality`
  | not (Map.null (CC.litBranches c)) = do
      let litList = Map.toList (CC.litBranches c)
          indexAgda = lhsCount - unArg matchTarget - 1
      indexCore <- lookupOffsetVar indexAgda
      curRen <- asks renamingList
      let activeFall = case CC.catchallBranch c of
            Just fb -> Just (fb, curRen, lhsCount)
            Nothing -> mFall
          compileCatch curTy curVarTypes curFall = case curFall of
            Just (fallCC, fallRen, fallLhs) ->
              localRenamings (const fallRen) $
                clauseToCore fallCC curTy fallLhs curVarTypes Nothing Nothing
            Nothing -> throwError "non-exhaustive literal case split without catchall"
      case traverse (\(l, br) -> case l of Lit.LitNat n -> Just (n, br); _ -> Nothing) litList of
        Just natPairs -> asks globalNat >>= \case
          Nothing -> throwError "Nat literal case split without Agda.Builtin.Nat.Nat in scope"
          Just (natIdx, zeroIdx, sucIdx) -> do
            let natMap = Map.fromList natPairs
                maxN   = maximum (map fst natPairs)
                go curVal curCoreIdx curTy curVarTypes curFall
                  | curVal > maxN = compileCatch curTy curVarTypes curFall
                  | otherwise = do
                      zBody <- case Map.lookup curVal natMap of
                        Just br -> clauseToCore br curTy lhsCount curVarTypes Nothing curFall
                        Nothing -> compileCatch curTy curVarTypes curFall
                      let curTy1 = weakenTypeBy 1 curTy
                          natTy  = Core.El (STyp TLZero) (TData natIdx Core.TSNil Core.TSNil)
                          curVT1 = (QOmega, Just natTy) : curVarTypes
                      sBody <- localRenamings (map (weakenTermBy 1)) $
                        go (curVal + 1) 0 curTy1 curVT1 (shiftFallBack (weakenTermBy 1) curFall)
                      let brs = Core.BsCons (Core.BBranch zeroIdx [] zBody)
                              ( Core.BsCons (Core.BBranch sucIdx [()] sBody)
                                Core.BsNil )
                      pure $ TCase natIdx [] (TVar (intToIndex curCoreIdx)) brs (weakenTypeBy 1 curTy)
            go 0 indexCore ty varTypes activeFall
        Nothing -> do
          -- Non-Nat literals (Char / String / Word64 / Float): desugar via Bool + prim*Equality
          let eqPrimName = case litList of
                (Lit.LitChar _, _)   : _ -> Just "Agda.Builtin.Char.primCharEquality"
                (Lit.LitString _, _) : _ -> Just "Agda.Builtin.String.primStringEquality"
                (Lit.LitWord64 _, _) : _ -> Just "Agda.Builtin.Word.primWord64Equality"
                (Lit.LitFloat _, _)  : _ -> Just "Agda.Builtin.Float.primFloatEquality"
                _                        -> Nothing
              toLitTerm = \case
                Lit.LitChar ch   -> Just (TLit (LChar ch))
                Lit.LitString s  -> Just (TLit (LString (Text.unpack s)))
                Lit.LitWord64 w  -> Just (TLit (LWord64 (fromIntegral w)))
                Lit.LitFloat d   -> Just (TLit (LFloat (show d)))
                _                -> Nothing
          gDatas <- asks globalDatas
          gDefs  <- asks globalDefs
          let mBool = [ d | (qn, d) <- Map.toList gDatas
                          , show (Pretty.pretty qn) == "Agda.Builtin.Bool.Bool" ]
              mEq   = case eqPrimName of
                Just nm -> [ idx | (qn, idx) <- Map.toList gDefs
                                 , show (Pretty.pretty qn) == nm ]
                Nothing -> []
          case (mBool, mEq, traverse (\(l, br) -> (, br) <$> toLitTerm l) litList) of
            (Data boolIdx _ _ boolCons : _, eqDefIdx : _, Just primPairs) -> do
              let goPrim [] = compileCatch ty varTypes activeFall
                  goPrim ((litTerm, br) : rest) = do
                    brBody   <- clauseToCore br ty lhsCount varTypes Nothing activeFall
                    restBody <- goPrim rest
                    let eqScrut = TApp (TApp (TDef eqDefIdx) (TVar (intToIndex indexCore))) litTerm
                        mkBoolBr conQN = do
                          Constructor cIdx _ _ <- lookupCon conQN >>= maybe (throwError $ "Bool constructor not found:" <+> pretty conQN) return
                          let lastNm = show (Pretty.pretty (last (I.qnameToList0 conQN)))
                              bBody  = if lastNm == "true" then brBody else restBody
                          pure (Core.BBranch cIdx [] bBody)
                    brList <- traverse mkBoolBr boolCons
                    let brs = foldr Core.BsCons Core.BsNil brList
                    pure $ TCase boolIdx [] eqScrut brs (weakenTypeBy 1 ty)
              goPrim primPairs
            _ -> throwError "pattern matching on non-Nat literals requires Agda.Builtin.Bool.Bool and the corresponding prim*Equality in scope"

  -- Case 3: Standard or indexed datatype case split (`conBranches`)
  | otherwise = do
      let branchMap = CC.conBranches c
          indexAgda = lhsCount - unArg matchTarget - 1
      curRen <- asks renamingList
      let activeFall = case CC.catchallBranch c of
            Just fb -> Just (fb, curRen, lhsCount)
            Nothing -> mFall
      scrutVal <- lookupOffsetTerm indexAgda
      case scrutVal of
        -- Scrutinee already substituted by a known constructor (e.g. inside a catchall or nested split):
        -- dispatch directly to the matching branch without emitting a redundant `TCase`!
        TDataCon _ conIdx fs -> do
          let flist = fromTermS fs
              findMatch [] = pure Nothing
              findMatch ((cQN, wthAr) : rest) = lookupCon cQN >>= \case
                Just (Constructor cIdx _ _) | indexToNat cIdx == indexToNat conIdx -> pure (Just wthAr)
                _ -> findMatch rest
          findMatch (Map.toList branchMap) >>= \case
            Just wthAr ->
              let ar = CC.arity wthAr
              in localRenamings (insertOffsets indexAgda (reverse flist)) $
                   clauseToCore (CC.content wthAr) ty (ar + lhsCount - 1) varTypes Nothing activeFall
            Nothing -> case activeFall of
              Just (fallCC, fallRen, fallLhs) ->
                localRenamings (const fallRen) $
                  clauseToCore fallCC ty fallLhs varTypes Nothing Nothing
              Nothing -> throwError "known-constructor scrutinee has no matching branch or catchall"
        TRecCon _ fs -> do
          let flist = fromTermS fs
          case Map.toList branchMap of
            [(_, wthAr)] ->
              let ar = CC.arity wthAr
              in localRenamings (insertOffsets indexAgda (reverse flist)) $
                   clauseToCore (CC.content wthAr) ty (ar + lhsCount - 1) varTypes Nothing activeFall
            _ -> case activeFall of
              Just (fallCC, fallRen, fallLhs) ->
                localRenamings (const fallRen) $
                  clauseToCore fallCC ty fallLhs varTypes Nothing Nothing
              Nothing -> throwError "known-record scrutinee has no matching branch or catchall"
        _ -> do
          indexAgdaCore <- lookupOffsetVar indexAgda
          mRecPat <- case Map.toList branchMap of
            [(recConQN, recWthAr)] -> fmap (, recWthAr) <$> lookupRecCon recConQN
            _                      -> pure Nothing
          case (mRecPat, Map.toList branchMap) of
            (Just (RecConInfo recIdx _, recWthAr), _) -> do
              -- `no-eta-equality; pattern` record match (e.g. `Haskell.Prim.Tuple._×_×_`):
              -- desugar into `TLet` field projections (does not require η-equality!).
              let ar = CC.arity recWthAr
                  fieldIndices = take ar (iterate Scope.inRThere Scope.inRHere)
              mScrutR <- lookupScrutTyCur indexAgdaCore varTypes
              fieldVTs <- recFieldVarTypes recIdx ar mScrutR
              let ty' = weakenTypeBy ar ty
                  varTypes' = fieldVTs ++ varTypes
              body <- updateDBMapLocal indexAgda ar $
                clauseToCore (CC.content recWthAr) ty' (ar + lhsCount - 1) varTypes' Nothing (shiftFallBack (weakenTermBy ar) activeFall)
              let wrapLets [] _ acc = acc
                  wrapLets (fIdx : rest) curCoreIdx acc =
                    TLet (TProj recIdx (TVar (intToIndex curCoreIdx)) fIdx)
                         (wrapLets rest (curCoreIdx + 1) acc)
              pure (wrapLets fieldIndices indexAgdaCore body)
            (Nothing, []) ->
              -- Empty case split (e.g. absurd split on empty or impossible indexed datatype)
              case activeFall of
                Just (fallCC, fallRen, fallLhs) ->
                  localRenamings (const fallRen) $
                    clauseToCore fallCC ty fallLhs varTypes Nothing Nothing
                Nothing ->
                  case drop indexAgdaCore varTypes of
                    ((_, Just scrTy) : _) | Just dtIdx <- headDataOf scrTy ->
                      lookupDataByIndex dtIdx >>= \case
                        Just dtInfo -> buildAbsurdCase indexAgdaCore dtInfo ty
                        Nothing     -> throwError "empty case split: datatype info not found"
                    _ -> throwError "empty case split on non-datatype variable"
            (Nothing, ((firstCon, _) : _)) -> do
              Constructor _ _ (Data dt dtPars idcs orderedCons) <-
                lookupCon firstCon >>= maybe (throwError $ "constructor not found:" <+> pretty firstCon) return

              let iRun = iterate rbind [] !! idcs
                  isLazySplit = CC.lazyMatch c
              mScrutTyCur <- lookupScrutTyCur indexAgdaCore varTypes
              let scrutTerm = case (isLazySplit, mScrutTyCur) of
                    (True, Just scrTyCur) -> TAnn (TVar (intToIndex indexAgdaCore)) scrTyCur
                    _                     -> TVar (intToIndex indexAgdaCore)
                  ixVarMap = buildIxVarMapCur indexAgdaCore mScrutTyCur
                  nScope = length varTypes
                  -- Helper: dependency closure of a root variable set in outer-to-inner order.
                  computeReabs roots = snd $ foldl
                    (\(depSet, acc) v ->
                      if Set.member v roots
                        then (depSet, acc)
                        else case varTypes !! v of
                          (q_v, Just dom_v) ->
                            let domCur = weakenTypeBy (v + 1) dom_v
                            in if any (`occursType` domCur) (Set.toList depSet)
                                 then (Set.insert v depSet, acc ++ [(v, q_v, dom_v)])
                                 else (depSet, acc)
                          (_, Nothing) -> (depSet, acc))
                    (roots, [])
                    [nScope - 1, nScope - 2 .. 0]

              -- η-record pre-expansion: if an index of the scrutinee contains `TProj recIdx (TVar r) _`
              -- for an η-record variable `r` (e.g. `p : pr₁ σ ＝ pr₁ τ` in `to-×-＝'` / `to-Σ-＝`),
              -- η-expand `r` via an annotated λ-application `(λ f0..fm-1 reabs. ...) (r.f0)..(r.fm-1) reabs`
              -- so `r.f_i` reduces to a genuine free variable `f_i` before eliminating `TCase`.
              let findEtaProjInTerm :: Term -> [(Index, Int)]
                  findEtaProjInTerm t = case t of
                    TProj rn (TVar x) _ ->
                      let r = fromIntegral (indexToNat x)
                      in [(rn, r) | r /= indexAgdaCore]
                    TProj _ u _        -> findEtaProjInTerm u
                    TApp u v           -> findEtaProjInTerm u ++ findEtaProjInTerm v
                    TData _ ps is      -> concatMap findEtaProjInTerm (fromTermS ps ++ fromTermS is)
                    TRec _ ps          -> concatMap findEtaProjInTerm (fromTermS ps)
                    TDataCon _ _ us    -> concatMap findEtaProjInTerm (fromTermS us)
                    TRecCon _ us       -> concatMap findEtaProjInTerm (fromTermS us)
                    _                  -> []
                  etaProjCandidates = case mScrutTyCur >>= splitDataType of
                    Just (_, ixs) -> concatMap findEtaProjInTerm ixs
                    Nothing       -> []
              mEtaExpand <- case etaProjCandidates of
                [] -> pure Nothing
                _  -> do
                  recs <- asks globalRecs
                  let lookupEtaRec rn = case [ ri | ri <- Map.elems recs, indexToNat (recIndex ri) == indexToNat rn, recIsEta ri ] of
                        (ri : _) -> Just ri
                        []       -> Nothing
                  validCands <- fmap concat $ mapM (\(rn, r) ->
                    case lookupEtaRec rn of
                      Just ri | not (null (recFieldQNs ri)) -> do
                        mScrR <- lookupScrutTyCur r varTypes
                        pure $ case mScrR of
                          Just scrR | case Core.unType scrR of TRec _ _ -> True; _ -> False -> [(rn, r, ri, Just scrR)]
                          _ -> []
                      _ -> pure []) etaProjCandidates
                  case validCands of
                    ((recIdx, r, RecInfo _ _ fieldQNs _ _, mScrR) : _) -> do
                      let m = length fieldQNs
                      fieldVTs <- recFieldVarTypes recIdx m mScrR
                      case traverse (\(q, mt) -> fmap (q,) mt) (reverse fieldVTs) of
                        Nothing -> pure Nothing
                        Just fieldList -> do
                          let etaReabs = computeReabs (Set.singleton r)
                              etaK     = length etaReabs
                              etaPos   = Map.fromList [ (v, p) | (p, (v, _, _)) <- zip [0..] etaReabs ]
                              substEtaType j = betaProjReduceType . mapVarsType remap 0
                                where
                                  remap d v
                                    | v < d     = TVar (intToIndex v)
                                    | otherwise =
                                        let u = v - d in
                                        if u == r
                                          then TRecCon recIdx (toTermS [ TVar (intToIndex (d + j + m - 1 - i)) | i <- [0 .. m - 1] ])
                                          else case Map.lookup u etaPos of
                                            Just p  -> TVar (intToIndex (d + (j - 1 - p)))
                                            Nothing -> TVar (intToIndex (d + j + m + u))
                              substEtaTerm = betaProjReduceTerm . mapVarsTerm remap 0
                                where
                                  remap d v
                                    | v < d     = TVar (intToIndex v)
                                    | otherwise =
                                        let u = v - d in
                                        if u == r
                                          then TRecCon recIdx (toTermS [ TVar (intToIndex (d + etaK + m - 1 - i)) | i <- [0 .. m - 1] ])
                                          else case Map.lookup u etaPos of
                                            Just p  -> TVar (intToIndex (d + (etaK - 1 - p)))
                                            Nothing -> TVar (intToIndex (d + etaK + m + u))
                              innerRet      = substEtaType etaK ty
                              reabsDoms     =
                                [ (q_j, substEtaType j (weakenTypeBy (v_j + 1) dom_j))
                                | (j, (v_j, q_j, dom_j)) <- zip [0..] etaReabs
                                ]
                              afterFieldsPi = foldr (\(q, a) acc -> mkCorePi q a acc) innerRet reabsDoms
                              etaPiTy       = foldr (\(q, a) acc -> mkCorePi q a acc) afterFieldsPi fieldList
                              varTypes'     = reverse [ (q_j, Just d_j) | (q_j, d_j) <- reabsDoms ] ++ fieldVTs ++ varTypes
                          innerBody <- localRenamings (map substEtaTerm) $
                            clauseToCore (CC.Case matchTarget c) innerRet lhsCount varTypes' mAbsPos (shiftFallBack substEtaTerm mFall)
                          let fieldProjArgs = [ TProj recIdx (TVar (intToIndex r)) fIdx | fIdx <- take m (iterate Scope.inRThere Scope.inRHere) ]
                              reabsArgs     = [ TVar (intToIndex v) | (v, _, _) <- etaReabs ]
                              annLam        = TAnn (iterate TLam innerBody !! (m + etaK)) etaPiTy
                          pure (Just (foldl TApp annLam (fieldProjArgs ++ reabsArgs)))
                    [] -> pure Nothing

              -- η-record packing: for a 2-index identity type `t ＝ (v0, ..., vm-1)` or
              -- `(v0, ..., vm-1) ＝ t` where one index is a constructor of an η-record of
              -- distinct free variables (e.g. `(x, refl) ＝ (x', p')` in `from-identifications-in-fibers`),
              -- pack `(v0, ..., vm-1)` into a single fresh variable `σ' : Rec` via annotated
              -- λ-application so the recursive call immediately triggers Paulin-Mohring Based-J!
              mEtaPack <- case (mEtaExpand, idcs, orderedCons, mScrutTyCur) of
                (Nothing, 2, [conQN], Just (Core.El _ (TData _ parsTermS (Core.TSCons ix0 (Core.TSCons ix1 Core.TSNil)))))
                  | Just wthAr <- Map.lookup conQN branchMap
                  , CC.arity wthAr == 1 -> do
                    Constructor _ conAr _ <-
                      lookupCon conQN >>= maybe (throwError $ "constructor not found:" <+> pretty conQN) return
                    conIxTerms <- conInstIxTerms conQN dtPars 2 1 mScrutTyCur
                    let isReflCon = conAr == 1 && case conIxTerms of
                          [TVar z0, TVar z1] -> indexToNat z0 == 0 && indexToNat z1 == 0
                          _                  -> False
                    if not isReflCon
                      then pure Nothing
                      else do
                        fieldVTs1 <- conFieldVarTypes conQN dtPars 1 mScrutTyCur
                        case fieldVTs1 of
                          [(_, Just idxTy0)] -> do
                            recTy <- whnfCoreTypeM idxTy0
                            case Core.unType recTy of
                              TRec recIdx _ -> do
                                recs <- asks globalRecs
                                let isEta = any (\ri -> indexToNat (recIndex ri) == indexToNat recIdx && recIsEta ri) (Map.elems recs)
                                    parsList = fromTermS parsTermS
                                    checkPack candidate otherIx = case candidate of
                                      TRecCon rn fs
                                        | indexToNat rn == indexToNat recIdx
                                        , Just vs <- traverse (\t -> case t of TVar x -> Just (fromIntegral (indexToNat x)); _ -> Nothing) (fromTermS fs)
                                        , not (null vs)
                                        , length vs == Set.size (Set.fromList vs)
                                        , all (\v -> v /= indexAgdaCore
                                                  && not (occursTerm v otherIx)
                                                  && not (any (occursTerm v) parsList)
                                                  && not (occursType v recTy)) vs
                                        -> Just vs
                                      _ -> Nothing
                                    mPackVars =
                                      if not isEta then Nothing
                                      else case checkPack ix1 ix0 of
                                        Just vs -> Just vs
                                        Nothing -> checkPack ix0 ix1
                                case mPackVars of
                                  Nothing -> pure Nothing
                                  Just packedVars -> do
                                    let packedSet    = Set.fromList packedVars
                                        packedPos    = Map.fromList (zip packedVars [0..])
                                        fieldIdxList = take (length packedVars) (iterate Scope.inRThere Scope.inRHere)
                                        packReabs    = computeReabs packedSet
                                        packK        = length packReabs
                                        packReabsPos = Map.fromList [ (r, p) | (p, (r, _, _)) <- zip [0..] packReabs ]
                                        isPackedCon d (TRecCon rn fs) =
                                          indexToNat rn == indexToNat recIdx &&
                                          let flist = fromTermS fs in
                                          length flist == length packedVars &&
                                          and [ case t of TVar x -> fromIntegral (indexToNat x) == d + v; _ -> False
                                              | (t, v) <- zip flist packedVars ]
                                        isPackedCon _ _ = False
                                        substPackTermAt j = goTerm 0
                                          where
                                            goSort d (STyp l)  = STyp (goTerm d l)
                                            goSort d (SProp l) = SProp (goTerm d l)
                                            goSort d (SSSet l) = SSSet (goTerm d l)
                                            goSort _ s         = s
                                            goType d (Core.El s t) = Core.El (goSort d s) (goTerm d t)
                                            goTS _ Core.TSNil = Core.TSNil
                                            goTS d (Core.TSCons u us) = Core.TSCons (goTerm d u) (goTS d us)
                                            goBrs _ Core.BsNil = Core.BsNil
                                            goBrs d (Core.BsCons br rest) = Core.BsCons br' (goBrs d rest)
                                              where
                                                br' = case br of
                                                  Core.BBranch c' r' b' -> Core.BBranch c' r' (goTerm (d + length r') b')
                                                  Core.BAbsurd c' r'    -> Core.BAbsurd c' r'
                                            goTerm d t
                                              | isPackedCon d t = TVar (intToIndex (d + j))
                                              | otherwise = case t of
                                                  TVar x ->
                                                    let v = fromIntegral (indexToNat x) in
                                                    if v < d then TVar x
                                                    else
                                                      let u = v - d in
                                                      case Map.lookup u packedPos of
                                                        Just fi -> TProj recIdx (TVar (intToIndex (d + j))) (fieldIdxList !! fi)
                                                        Nothing -> case Map.lookup u packReabsPos of
                                                          Just p  -> TVar (intToIndex (d + (j - 1 - p)))
                                                          Nothing -> TVar (intToIndex (d + j + 1 + u))
                                                  TDef fn            -> TDef fn
                                                  TData dt' ps is    -> TData dt' (goTS d ps) (goTS d is)
                                                  TRec rn ps         -> TRec rn (goTS d ps)
                                                  TDataCon dt' c' us -> TDataCon dt' c' (goTS d us)
                                                  TRecCon rn us      -> TRecCon rn (goTS d us)
                                                  TLam b             -> TLam (goTerm (d + 1) b)
                                                  TApp u v           -> TApp (goTerm d u) (goTerm d v)
                                                  TProj rn u fld     -> mkProj rn (goTerm d u) fld
                                                  TCase dt' r' u bs m ->
                                                    TCase dt' r' (goTerm d u) (goBrs d bs) (goType (d + length r' + 1) m)
                                                  TPi q a b          -> TPi q (goType d a) (goType (d + 1) b)
                                                  TSort s            -> TSort (goSort d s)
                                                  TLSuc u            -> TLSuc (goTerm d u)
                                                  TLMax u v          -> TLMax (goTerm d u) (goTerm d v)
                                                  TLet u v           -> TLet (goTerm d u) (goTerm (d + 1) v)
                                                  TAnn u ty0         -> TAnn (goTerm d u) (goType d ty0)
                                                  _                  -> t
                                        substPackTypeAt j (Core.El s t) =
                                          let s' = case s of
                                                STyp l  -> STyp (substPackTermAt j l)
                                                SProp l -> SProp (substPackTermAt j l)
                                                SSSet l -> SSSet (substPackTermAt j l)
                                                _       -> s
                                          in betaProjReduceType (Core.El s' (substPackTermAt j t))
                                        innerRet   = substPackTypeAt packK ty
                                        reabsDoms  =
                                          [ (q_j, substPackTypeAt j (weakenTypeBy (r_j + 1) dom_j))
                                          | (j, (r_j, q_j, dom_j)) <- zip [0..] packReabs
                                          ]
                                        packPiTy   = mkCorePi QOmega recTy (foldr (\(q, a) acc -> mkCorePi q a acc) innerRet reabsDoms)
                                        varTypes'  = reverse [ (q_j, Just d_j) | (q_j, d_j) <- reabsDoms ] ++ [(QOmega, Just recTy)] ++ varTypes
                                        shTerm     = betaProjReduceTerm . substPackTermAt packK
                                    innerBody <- localRenamings (map shTerm) $
                                      clauseToCore (CC.Case matchTarget c) innerRet lhsCount varTypes' mAbsPos (shiftFallBack shTerm mFall)
                                    let packedArg = TRecCon recIdx (toTermS [ TVar (intToIndex v) | v <- packedVars ])
                                        reabsArgs = [ TVar (intToIndex r) | (r, _, _) <- packReabs ]
                                        annLam    = TAnn (iterate TLam innerBody !! (1 + packK)) packPiTy
                                    pure (Just (foldl TApp annLam (packedArg : reabsArgs)))
                              _ -> pure Nothing
                          _ -> pure Nothing
                _ -> pure Nothing

              -- Paulin-Mohring Based-J desugaring for 2-index identity types (`t ＝ y` or `y ＝ t`)
              -- when one index is a free variable `y` and the other is a non-variable term `t`
              -- (e.g. `q : f z ＝ y` in `UF.Base.transport-fiber`):
              --   (Case _＝_ scrut of { refl w => λ P' d'. d' }
              --     : (i0 i1 q') ↦ ∀ (P' : (z : X) → i0 ＝ z → U). P' i0 (refl i0) → P' i1 q')
              --   • (λ y' q'. ∀ reabs. ty) • (λ reabs. body) • reabsArgs
              mPMRes <- case (mEtaExpand, mEtaPack, idcs, orderedCons, mScrutTyCur) of
                (Nothing, Nothing, 2, [conQN], Just (Core.El scrutSort (TData _ parsTermS (Core.TSCons ix0 (Core.TSCons ix1 Core.TSNil)))))
                  | Just wthAr <- Map.lookup conQN branchMap
                  , CC.arity wthAr == 1 -> do
                    Constructor conIdx conAr _ <-
                      lookupCon conQN >>= maybe (throwError $ "constructor not found:" <+> pretty conQN) return
                    conIxTerms <- conInstIxTerms conQN dtPars 2 1 mScrutTyCur
                    let isReflCon = conAr == 1 && case conIxTerms of
                          [TVar z0, TVar z1] -> indexToNat z0 == 0 && indexToNat z1 == 0
                          _                  -> False
                        parsList = fromTermS parsTermS
                        isFreeEnd v other =
                          v /= indexAgdaCore
                            && not (occursTerm v other)
                            && not (any (occursTerm v) parsList)
                        mChoice = case (ix0, ix1) of
                          (_, TVar yVar)
                            | let y = fromIntegral (indexToNat yVar)
                            , isFreeEnd y ix0
                            , not (case ix0 of TVar xVar -> Map.member (fromIntegral (indexToNat xVar)) ixVarMap; _ -> False)
                            -> Just (True, y, ix0)
                          (TVar yVar, _)
                            | let y = fromIntegral (indexToNat yVar)
                            , isFreeEnd y ix1
                            , not (case ix1 of TVar xVar -> Map.member (fromIntegral (indexToNat xVar)) ixVarMap; _ -> False)
                            -> Just (False, y, ix1)
                          _ -> Nothing
                    case (isReflCon, mChoice) of
                      (True, Just (isRightVar, y, tTerm))
                        | (_, Just yDom0) <- varTypes !! y -> do
                          let idxType   = weakenTypeBy (y + 1) yDom0
                              pmRoots   = Set.fromList [indexAgdaCore, y]
                              pmReabs   = computeReabs pmRoots
                              pmK       = length pmReabs
                              pmPos     = Map.fromList [ (r, p) | (p, (r, _, _)) <- zip [0..] pmReabs ]
                              remapToP j = mapVarsType remap 0
                                where
                                  remap d v
                                    | v < d     = TVar (intToIndex v)
                                    | otherwise =
                                        let u = v - d in
                                        if u == indexAgdaCore then TVar (intToIndex (d + j))
                                        else if u == y        then TVar (intToIndex (d + j + 1))
                                        else case Map.lookup u pmPos of
                                          Just p  -> TVar (intToIndex (d + (j - 1 - p)))
                                          Nothing -> TVar (intToIndex (d + j + 2 + u))
                              pBodyRet  = remapToP pmK ty
                              pBodyDoms =
                                [ (q_j, remapToP j (weakenTypeBy (r_j + 1) dom_j))
                                | (j, (r_j, q_j, dom_j)) <- zip [0..] pmReabs
                                ]
                              pBodyTy   = foldr (\(q, a) acc -> mkCorePi q a acc) pBodyRet pBodyDoms
                          case strengthenSort2Small (Core.typeSort pBodyTy) of
                            Nothing -> pure Nothing
                            Just sP_N -> do
                              let pTerm      = TLam (TLam (Core.unType pBodyTy))
                                  idxTy3     = weakenTypeBy 3 idxType
                                  pars3      = weakenTermSBy 3 parsTermS
                                  sP3        = weakenSortBy 3 sP_N
                                  scrutSort3 = weakenSortBy 3 scrutSort
                                  eqIxs      = if isRightVar
                                                 then [TVar (intToIndex 3), TVar (intToIndex 0)]
                                                 else [TVar (intToIndex 0), TVar (intToIndex 2)]
                                  eqTy       = Core.El (weakenSortBy 1 scrutSort3)
                                                 (TData dt (weakenTermSBy 1 pars3) (toTermS eqIxs))
                                  codTy      = Core.El (Core.sucSort (weakenSortBy 2 sP3))
                                                 (TSort (weakenSortBy 2 sP3))
                                  pPrimeTy   = mkCorePi QOmega idxTy3 (mkCorePi QOmega eqTy codTy)
                                  baseEnd    = TVar (intToIndex (if isRightVar then 3 else 2))
                                  dPrimeTy   = Core.El (weakenSortBy 1 sP3)
                                                 (TApp (TApp (TVar (intToIndex 0)) baseEnd)
                                                   (TDataCon dt conIdx (toTermS [baseEnd])))
                                  freeEnd    = TVar (intToIndex (if isRightVar then 3 else 4))
                                  retTy      = Core.El (weakenSortBy 2 sP3)
                                                 (TApp (TApp (TVar (intToIndex 1)) freeEnd) (TVar (intToIndex 2)))
                                  pmMotive   = mkCorePi QOmega pPrimeTy (mkCorePi QOmega dPrimeTy retTy)

                                  substTermPM j = mapVarsTerm remap 0
                                    where
                                      shiftT d = weakenTermBy (d + j) tTerm
                                      remap d v
                                        | v < d     = TVar (intToIndex v)
                                        | otherwise =
                                            let u = v - d in
                                            if u == indexAgdaCore then TDataCon dt conIdx (toTermS [shiftT d])
                                            else if u == y        then shiftT d
                                            else case Map.lookup u pmPos of
                                              Just p  -> TVar (intToIndex (d + (j - 1 - p)))
                                              Nothing -> TVar (intToIndex (d + j + u))
                                  substTypePM j = mapVarsType (\d v ->
                                    if v < d then TVar (intToIndex v)
                                    else
                                      let u = v - d
                                          shiftT = weakenTermBy (d + j) tTerm
                                      in if u == indexAgdaCore then TDataCon dt conIdx (toTermS [shiftT])
                                         else if u == y        then shiftT
                                         else case Map.lookup u pmPos of
                                           Just p  -> TVar (intToIndex (d + (j - 1 - p)))
                                           Nothing -> TVar (intToIndex (d + j + u))) 0
                                  ty'        = substTypePM pmK ty
                                  reabsVTs'  =
                                    [ (q_j, Just (substTypePM j (weakenTypeBy (r_j + 1) dom_j)))
                                    | (j, (r_j, q_j, dom_j)) <- zip [0..] pmReabs
                                    ]
                                  varTypes'  = reverse reabsVTs' ++ varTypes
                                  shTerm     = substTermPM pmK
                                  tK         = weakenTermBy pmK tTerm
                              branchBody <- localRenamings (insertOffsets indexAgda [tK] . map shTerm) $
                                clauseToCore (CC.content wthAr) ty' lhsCount varTypes' Nothing (shiftFallBack shTerm activeFall)
                              let dTerm    = iterate TLam branchBody !! pmK
                                  pmBranch = Core.BBranch conIdx [()] (TLam (TLam (TVar Scope.inHere)))
                                  caseTerm = TCase dt iRun scrutTerm (Core.BsCons pmBranch Core.BsNil) pmMotive
                                  reabsArgs = [ TVar (intToIndex r) | (r, _, _) <- pmReabs ]
                              pure (Just (foldl TApp (TApp (TApp caseTerm pTerm) dTerm) reabsArgs))
                      _ -> pure Nothing
                _ -> pure Nothing

              case (mEtaExpand, mEtaPack, mPMRes) of
                (Just etaTerm, _, _)    -> pure etaTerm
                (_, Just packTerm, _)   -> pure packTerm
                (_, _, Just pmTerm)     -> pure pmTerm
                (Nothing, Nothing, Nothing) -> do
                  let genRoots = Set.insert indexAgdaCore (Map.keysSet ixVarMap)
                      reabs = computeReabs genRoots
                      depOnScrut = not (null reabs) || any (`occursType` ty) (Set.toList genRoots)

                  if depOnScrut
                    then do
                      -- Dependent / indexed elimination: generalize the scrutinee, any distinct
                      -- index variables, and the dependency closure `reabs` into the `TCase` motive,
                      -- then apply the resulting `TCase` to `[TVar r | (r, _, _) <- reabs]`.
                      let k = length reabs
                          reabsPos = Map.fromList [ (r, p) | (p, (r, _, _)) <- zip [0..] reabs ]
                          remapToMotive j = mapVarsType remap 0
                            where
                              remap d v
                                | v < d     = TVar (intToIndex v)
                                | otherwise =
                                    let u = v - d in
                                    if u == indexAgdaCore
                                      then TVar (intToIndex (d + j))
                                      else case Map.lookup u ixVarMap of
                                        Just mIdx -> TVar (intToIndex (d + j + mIdx))
                                        Nothing   -> case Map.lookup u reabsPos of
                                          Just p  -> TVar (intToIndex (d + (j - 1 - p)))
                                          Nothing -> TVar (intToIndex (d + j + idcs + 1 + u))
                          motiveRet = remapToMotive k ty
                          motiveDoms =
                            [ (q_j, remapToMotive j (weakenTypeBy (r_j + 1) dom_j))
                            | (j, (r_j, q_j, dom_j)) <- zip [0..] reabs
                            ]
                          motiveTy = foldr (\(q, a) acc -> mkCorePi q a acc) motiveRet motiveDoms

                          substInGenBranch conIdx ar conIxTerms j = mapVarsType remap 0
                            where
                              shiftConIx d = mapVarsTerm (\d2 v2 -> if v2 < d2 then TVar (intToIndex v2) else TVar (intToIndex (v2 + d + j))) 0
                              remap d v
                                | v < d     = TVar (intToIndex v)
                                | otherwise =
                                    let u = v - d in
                                    if u == indexAgdaCore
                                      then
                                        let fieldVars = [ TVar (intToIndex (d + j + ar - 1 - f)) | f <- [0 .. ar - 1] ]
                                        in TDataCon dt conIdx (toTermS fieldVars)
                                      else case Map.lookup u ixVarMap of
                                        Just mIdx | let m = idcs - mIdx, m >= 0 && m < length conIxTerms ->
                                          shiftConIx d (conIxTerms !! m)
                                        _ -> case Map.lookup u reabsPos of
                                          Just p  -> TVar (intToIndex (d + (j - 1 - p)))
                                          Nothing -> TVar (intToIndex (d + j + ar + u))

                          shiftTermGen conIdx ar conIxTerms = mapVarsTerm remap 0
                            where
                              remap d v
                                | v < d     = TVar (intToIndex v)
                                | otherwise =
                                    let u = v - d in
                                    if u == indexAgdaCore
                                      then
                                        let fieldVars = [ TVar (intToIndex (d + k + ar - 1 - f)) | f <- [0 .. ar - 1] ]
                                        in TDataCon dt conIdx (toTermS fieldVars)
                                      else case Map.lookup u reabsPos of
                                        Just p  -> TVar (intToIndex (d + (k - 1 - p)))
                                        Nothing -> case Map.lookup u ixVarMap of
                                          Just mIdx
                                            | let m = idcs - mIdx
                                            , m >= 0 && m < length conIxTerms
                                            , TVar f <- conIxTerms !! m ->
                                                TVar (intToIndex (d + fromIntegral (indexToNat f) + k))
                                          _ -> TVar (intToIndex (d + u + ar + k))

                      coreBranchList <- mapM (\conQN -> do
                        Constructor conIdx conAr _ <-
                          lookupCon conQN >>= maybe (throwError $ "constructor not found:" <+> pretty conQN) return
                        case Map.lookup conQN branchMap of
                          Just wthAr -> do
                            let ar = CC.arity wthAr
                            conIxTerms <- conInstIxTerms conQN dtPars idcs ar mScrutTyCur
                            let ty' = substInGenBranch conIdx ar conIxTerms k ty
                                reabsVTs' =
                                  [ (q_j, Just (substInGenBranch conIdx ar conIxTerms j (weakenTypeBy (r_j + 1) dom_j)))
                                  | (j, (r_j, q_j, dom_j)) <- zip [0..] reabs
                                  ]
                            fieldVTs <- conFieldVarTypes conQN dtPars ar mScrutTyCur
                            let varTypes' = reverse reabsVTs' ++ fieldVTs ++ varTypes
                                fieldTerms = [ TVar (intToIndex (k + j)) | j <- [0 .. ar - 1] ]
                                sh = shiftTermGen conIdx ar conIxTerms
                            clause <- localRenamings (insertOffsets indexAgda fieldTerms . map sh) $
                              clauseToCore (CC.content wthAr) ty' (ar + lhsCount - 1) varTypes' Nothing (shiftFallBack sh activeFall)
                            pure (Core.BBranch conIdx (iterate rbind [] !! ar) (iterate TLam clause !! k))
                          Nothing -> case activeFall of
                            Just (fallCC, fallRen, fallLhs) -> do
                              conIxTerms <- conInstIxTerms conQN dtPars idcs conAr mScrutTyCur
                              let ty' = substInGenBranch conIdx conAr conIxTerms k ty
                                  reabsVTs' =
                                    [ (q_j, Just (substInGenBranch conIdx conAr conIxTerms j (weakenTypeBy (r_j + 1) dom_j)))
                                    | (j, (r_j, q_j, dom_j)) <- zip [0..] reabs
                                    ]
                              fieldVTs <- conFieldVarTypes conQN dtPars conAr mScrutTyCur
                              let varTypes' = reverse reabsVTs' ++ fieldVTs ++ varTypes
                                  sh = shiftTermGen conIdx conAr conIxTerms
                              clause <- localRenamings (const (map sh fallRen)) $
                                clauseToCore fallCC ty' fallLhs varTypes' Nothing Nothing
                              pure (Core.BBranch conIdx (iterate rbind [] !! conAr) (iterate TLam clause !! k))
                            Nothing ->
                              pure (Core.BAbsurd conIdx (iterate rbind [] !! conAr))
                        ) orderedCons

                      let branches = foldr Core.BsCons Core.BsNil coreBranchList
                          caseTerm = TCase dt iRun scrutTerm branches motiveTy
                          reabsArgs = [ TVar (intToIndex r) | (r, _, _) <- reabs ]
                      pure (foldl TApp caseTerm reabsArgs)

                    else do
                      -- Non-dependent case split: constant weakened motive, zero extra lambdas.
                      let motiveTy = weakenTypeBy (idcs + 1) ty

                      coreBranchList <- mapM (\conQN -> do
                        Constructor conIdx conAr _ <-
                          lookupCon conQN >>= maybe (throwError $ "constructor not found:" <+> pretty conQN) return
                        case Map.lookup conQN branchMap of
                          Just wthAr -> do
                            let ar = CC.arity wthAr
                            let ty' = weakenTypeBy ar ty
                            fieldVTs <- conFieldVarTypes conQN dtPars ar mScrutTyCur
                            let varTypes' = fieldVTs ++ varTypes
                            clause <- updateDBMapLocal indexAgda ar $
                              clauseToCore (CC.content wthAr) ty' (ar + lhsCount - 1) varTypes' Nothing (shiftFallBack (weakenTermBy ar) activeFall)
                            pure (Core.BBranch conIdx (iterate rbind [] !! ar) clause)
                          Nothing -> case activeFall of
                            Just (fallCC, fallRen, fallLhs) -> do
                              let ty' = weakenTypeBy conAr ty
                              fieldVTs <- conFieldVarTypes conQN dtPars conAr mScrutTyCur
                              let varTypes' = fieldVTs ++ varTypes
                              clause <- localRenamings (const (map (weakenTermBy conAr) fallRen)) $
                                clauseToCore fallCC ty' fallLhs varTypes' Nothing Nothing
                              pure (Core.BBranch conIdx (iterate rbind [] !! conAr) clause)
                            Nothing ->
                              -- Omitted constructor branch on indexed datatype: mark as BAbsurd
                              -- (the Agda kernel will formally verify `UnificationStops`!).
                              pure (Core.BAbsurd conIdx (iterate rbind [] !! conAr))
                        ) orderedCons

                      let branches = foldr Core.BsCons Core.BsNil coreBranchList
                      pure $ TCase dt iRun scrutTerm branches motiveTy

clauseToCore (CC.Fail _) ty lhsCount varTypes mAbsPos mFall = case mFall of
  Just (fallCC, fallRen, fallLhs) ->
    localRenamings (const fallRen) $
      clauseToCore fallCC ty fallLhs varTypes Nothing Nothing
  Nothing -> do
    -- Absurd function body (`CC.Fail`): locate the absurd datatype argument in scope
    -- and emit an all-absurd `TCase` (verified by the Agda kernel!).
    let findCandidate = do
          -- 1. If we know the exact absurd pattern position from `_funClauses`, use it.
          mFromPat <- case mAbsPos of
            Just pos -> do
              let idxAgda = lhsCount - pos - 1
              if idxAgda >= 0 && idxAgda < lhsCount
                then do
                  coreIdx <- lookupOffsetVar idxAgda
                  case drop coreIdx varTypes of
                    ((_, Just scrTy) : _) | Just dtIdx <- headDataOf scrTy ->
                      fmap (\d -> (TVar (intToIndex coreIdx), d)) <$> lookupDataByIndex dtIdx
                    _ -> pure Nothing
                else pure Nothing
            Nothing -> pure Nothing
          case mFromPat of
            Just res -> pure (Just res)
            Nothing -> do
              -- 2. Otherwise search in-scope variables (WHNF-unfolding type families like `FromIntegerOK`):
              --    prefer empty datatypes, then indexed datatypes.
              whnfVTs <- mapM (\i -> (i,) <$> lookupScrutTyCur i varTypes) [0 .. length varTypes - 1]
              let indexedHeads = [ (i, dtIdx) | (i, Just scrTy) <- whnfVTs, Just dtIdx <- [headDataOf scrTy] ]
              infos <- mapM (\(i, dtIdx) -> fmap (i,) <$> lookupDataByIndex dtIdx) indexedHeads
              let valid = [ p | Just p <- infos ]
                  empties = [ p | p@(_, Data _ _ _ []) <- valid ]
                  indexed = [ p | p@(_, Data _ _ ixs _) <- valid, ixs > 0 ]
              case empties ++ indexed of
                ((i, d) : _) -> pure (Just (TVar (intToIndex i), d))
                [] -> do
                  -- 3. Also check wrapper/existential records (e.g., `agda-stdlib`'s `⊥ = Irrelevant Empty`
                  --    or `scope`'s `x ∈ mempty = ∃ Index (IsNth x [])`) whose fields are empty/indexed datatypes!
                  let recCands = [ (i, rn, scrTy, ps) | (i, Just scrTy) <- whnfVTs
                                                      , TRec rn ps <- [Core.unType scrTy] ]
                  let termSList Core.TSNil = []
                      termSList (Core.TSCons t ts) = t : termSList ts
                  recMatches <- mapM (\(i, rn, scrTy, ps) -> do
                    mRec <- lookupRecByIndex rn
                    case mRec of
                      Just (RecInfo _ _ fieldQNs _ _) -> do
                        let nFlds = length fieldQNs
                        -- Fast path for 1-field wrapper records (e.g. `Irrelevant Empty`)
                        fastHits <- if nFlds == 1
                          then do
                            let dtIdxs = [ d | TData d _ _ <- termSList ps ]
                            dts <- mapM lookupDataByIndex dtIdxs
                            pure [ (TProj rn (TVar (intToIndex i)) Scope.Zero, d) | Just d@(Data _ _ _ []) <- dts ]
                          else pure []
                        if not (null fastHits)
                          then pure fastHits
                          else do
                            fVTs <- reverse <$> recFieldVarTypes rn nFlds (Just scrTy)
                            let substPrev k t =
                                  -- `fVTs !! k` is in scope `N + k` where vars `0..k-1` are previous fields `k-1..0`!
                                  let go d v
                                        | v < d     = TVar (intToIndex v)
                                        | v < d + k = weakenTermBy d (TProj rn (TVar (intToIndex i)) (intToIndex (k - 1 - (v - d))))
                                        | otherwise = TVar (intToIndex (v - k))
                                  in mapVarsType go 0 t
                            fHits <- mapM (\(k, (_, mFTy)) -> case mFTy of
                              Nothing -> pure []
                              Just fTy -> do
                                fTyW <- whnfCoreTypeM (substPrev k fTy)
                                case headDataOf fTyW of
                                  Just dtIdx -> lookupDataByIndex dtIdx >>= \case
                                    Just d@(Data _ _ ixs cs) | null cs || ixs > 0 ->
                                      pure [(TProj rn (TVar (intToIndex i)) (intToIndex k), d)]
                                    _ -> pure []
                                  Nothing -> pure []
                              ) (zip [0..] fVTs)
                            pure (concat fHits)
                      _ -> pure []
                    ) recCands
                  pure $ case concat recMatches of
                    (p : _) -> Just p
                    []      -> Nothing
    findCandidate >>= \case
      Just (scrutTerm, dtInfo) -> buildAbsurdCaseTerm scrutTerm dtInfo ty
      Nothing -> do
        tyW <- whnfCoreTypeM ty
        case Core.unType tyW of
          TPi q dom cod -> do
            body <- updateDbMapLocalLam $
              clauseToCore (CC.Fail []) cod (lhsCount + 1) ((q, Just dom) : varTypes) mAbsPos Nothing
            pure (TLam body)
          _ -> throwError "unsupported CompiledClauses (Fail): no empty or indexed datatype argument in scope"

{- ────────────────────────────────────────────────────────────────────────────────────────────── -}
-- Defn (helper for Definition below)
toCoreDefn :: I.Defn -> I.Type -> ToCoreM Core.Defn
toCoreDefn (I.AxiomDefn _) _ =
  pure Core.AxiomDefn

toCoreDefn (I.DataOrRecSigDefn _) _ =
  throwError "encountered the unexpected case of a not fully defined data or record type"

toCoreDefn (I.GeneralizableVar _) _ =
  throwError "generalizable vars are not supported"

toCoreDefn (I.AbstractDefn d) ty =
  toCoreDefn d ty

toCoreDefn (I.FunctionDefn def) ty =
  withError (\e -> multiLineText $ "function definition failure:\n" <> Pretty.render (nest 1 e)) $ do
  case def of
    I.FunctionData{..}
      | isNothing (maybeRight _funProjection >>= I.projProper)
      , Just compiledClauses <- _funCompiled
      -> do
        -- Agda's projection-like optimization drops `projIndex - 1` leading
        -- unused parameters from `funCompiled` and `namedClausePats`.
        let droppedPars = case maybeRight _funProjection of
              Just p | I.projIndex p > 0 -> I.projIndex p - 1
              _                          -> 0
        let lhscount = getLHSCount def
        (varTypes, corety) <- unnestAgdaPi (droppedPars + lhscount) ty
        let mAbsPos = findAbsurdPatPos _funClauses
        body <- localRenamings (const (idRen lhscount)) $
          clauseToCore compiledClauses corety lhscount varTypes mAbsPos Nothing
        pure $ Core.FunctionDefn (iterate TLam body !! (droppedPars + lhscount))

    I.FunctionData{..}
      | isNothing (maybeRight _funProjection >>= I.projProper)
      , [cl]      <- _funClauses
      , []        <- I.clausePats cl
      , Just body <- I.clauseBody cl
      -> Core.FunctionDefn <$> toCore body

    I.FunctionData{_funProjection = Right p}
      | Just qn <- I.projProper p
      -> do
        lookupRec qn >>= \case
          Nothing -> throwError $ "Trying to access an unknown record definition:" <+> pretty qn
          Just _  -> pure Core.ProjDefn

    I.FunctionData{} ->
      throwError "unsupported function definition"

toCoreDefn (I.DatatypeDefn dt) ty =
  withError (\e -> multiLineText $ "datatype definition failure:\n" <> Pretty.render (nest 1 e)) $ do
  let I.DatatypeData{ _dataPars = pars
                    , _dataIxs  = ixs
                    , _dataCons = cons
                    , _dataSort = sort } = dt
  I.TelV{theTel = internalParsTel, theCore = ty1} <- liftTCM (telViewUpTo pars ty)
  I.TelV{theTel = internalIxsTel}                 <- liftTCM (addContext internalParsTel (telViewUpTo ixs ty1))
  parsTel <- localRenamings (const []) $ toCore internalParsTel
  ixsTel  <- localRenamings (const (idRen pars)) $ toCore internalIxsTel
  sort'   <- localRenamings (const (idRen pars)) $ toCore sort
  cons_indexes <- traverse (\qn -> lookupCon qn >>= \case
    Nothing -> throwError $ "[When compiling a DatatypeDefn] Trying to access an unknown constructor:" <+> pretty qn
    Just (Constructor cIndex _ _) -> pure cIndex
    ) cons
  let d = Core.Datatype
        { dataSort         = sort'
        , dataParTel       = parsTel
        , dataIxTel        = ixsTel
        , dataConstructors = cons_indexes
        }
  pure $ Core.DatatypeDefn d

toCoreDefn (I.RecordDefn rd) ty =
  withError (\e -> multiLineText $ "record definition failure:\n" <> Pretty.render (nest 1 e)) $ do
  let I.RecordData{ _recPars         = pars
                  , _recTel          = fullRecTel
                  , _recEtaEquality' = etaEq
                  , _recInduction    = recInd } = rd
  let isCoind = recInd == Just CoInductive
      isEta   = not isCoind && I.theEtaEquality etaEq == YesEta
  I.TelV{theTel = internalParsTel, theCore = coreSortTy0} <- liftTCM (telViewUpTo pars ty)
  coreSortTy <- liftTCM (addContext internalParsTel (reduce coreSortTy0))
  parsTel <- localRenamings (const []) $ toCore internalParsTel
  recSort' <- case I.unEl coreSortTy of
    I.Sort s -> localRenamings (const (idRen pars)) $ toCore s
    other    -> throwError $ "expected Sort as record type core, got:" <+> pretty other
  let fieldTel = dropTel pars fullRecTel
  conArgTel <- localRenamings (const (idRen pars)) $ toCore fieldTel
  let r = Core.Record
        { recSort        = recSort'
        , recEta         = isEta
        , recCoinductive = isCoind
        , recParTel      = parsTel
        , recConArgTel   = conArgTel
        }
  pure $ Core.RecordDefn r

toCoreDefn (I.ConstructorDefn cs) ty =
  withError (\e -> multiLineText $ "constructor definition failure:\n" <> Pretty.render (nest 1 e)) $ do
  let I.ConstructorData{ _conPars   = pars
                       , _conArity  = arity
                       , _conSrcCon = I.ConHead{ conDataRecord = dataOrRecord } } = cs
  case dataOrRecord of
    I.IsRecord _ -> pure Core.RecordConstructorDefn
    I.IsData -> do
      I.TelV{ theTel = parTel, theCore = tyInd } <- liftTCM (telViewUpTo pars ty)
      I.TelV{ theTel = internalIndTel, theCore = conResTy0 } <- liftTCM (addContext parTel (telViewUpTo arity tyInd))
      I.El{ unEl = tyCon } <- liftTCM (addContext parTel (addContext internalIndTel (reduce conResTy0)))
      indTel <- localRenamings (const (idRen pars)) $ toCore internalIndTel
      case tyCon of
        I.Def _ elims ->
          caseMaybe (I.allApplyElims $ drop pars elims) (throwError "index using variable not in scope")
            $ \ixs_m -> localRenamings (const (idRen (pars + arity))) $ do
              ixs' <- toCore ixs_m
              let c = Core.DataConstructor
                    { conIndTel = indTel
                    , conIx     = toTermS ixs'
                    }
              pure $ Core.DataConstructorDefn c
        _ ->
          throwError $ "expected" <+> Pretty.pretty tyCon <+> "to be a Def"

toCoreDefn (I.PrimitiveDefn pd) ty =
  withError (\e -> multiLineText $ "primitive definition failure:\n" <> Pretty.render (nest 1 e)) $
  case I._primCompiled pd of
    Just compiledClauses -> do
      let lhscount = getClauseArgCount (I._primClauses pd)
      (varTypes, corety) <- unnestAgdaPi lhscount ty
      let mAbsPos = findAbsurdPatPos (I._primClauses pd)
      body <- localRenamings (const (idRen lhscount)) $
        clauseToCore compiledClauses corety lhscount varTypes mAbsPos Nothing
      pure $ Core.FunctionDefn (iterate TLam body !! lhscount)
    Nothing ->
      pure Core.AxiomDefn

toCoreDefn (I.PrimitiveSortDefn _) _ =
  pure Core.AxiomDefn

{- ────────────────────────────────────────────────────────────────────────────────────────────── -}
-- Definition
instance ToCore I.Definition where
  type CoreOf I.Definition = Core.Definition
  toCore def = do
    let I.Defn{defName, defType, theDef} = def
        name = show $ Pretty.pretty $ last $ I.qnameToList0 defName
        qty  = toCoreQty (getQuantity def)
    ty  <- withError (\e -> multiLineText $ "type conversion failed:\n" <> Pretty.render (nest 1 e)) $
             localRenamings (const []) (toCore defType)
    res <- toCoreDefn theDef defType
    pure Core.Definition{ defName = name, defQty = qty, defType = ty, theDef = res }

instance (Subst a, ToCore a) => ToCore (I.Abs a) where
  type CoreOf (I.Abs a) = CoreOf a
  toCore = toCore . absBody

instance ToCore a => ToCore (Arg a) where
  type CoreOf (Arg a) = CoreOf a
  toCore = toCore . unArg

instance ToCore a => ToCore (I.Dom a) where
  type CoreOf (I.Dom a) = CoreOf a
  toCore = toCore . unDom

instance ToCore a => ToCore [a] where
  type CoreOf [a] = [CoreOf a]
  toCore = traverse toCore
