module Main where

import Data.Foldable (for_)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text qualified as Text
import Data.Version (showVersion)

import Control.Monad.IO.Class (liftIO)
import Control.Monad.Except (MonadError(throwError))
import Control.DeepSeq (NFData(..))

import Agda.TypeChecking.Monad (genericDocError)
import Agda.Main (runAgda')
import Agda.Syntax.Builtin (BuiltinId(BuiltinNat, BuiltinZero, BuiltinSuc))
import Agda.TypeChecking.Monad.Builtin (getBuiltinName')
import Agda.TypeChecking.Pretty (Doc, text, prettyTCM, (<+>))
import Agda.Compiler.Backend
  ( Flag, IsMain(..), Backend', Backend_boot(Backend), Backend'_boot(Backend')
  , TCM, Recompile(Recompile, Skip), reportSDoc, getConstInfo )
import Agda.Compiler.Backend qualified as Internal
import Agda.Syntax.Common (HasEta'(YesEta), Induction(CoInductive))
import Agda.Syntax.Internal (unDom)
import Agda.Syntax.Internal qualified as Internal
import Agda.Syntax.TopLevelModuleName (TopLevelModuleName)
import Agda.Syntax.Common.Pretty qualified as Pretty
import Agda.Interaction.Options (OptDescr(Option), ArgDescr(NoArg, ReqArg))
import Agda.Utils.IORef (IORef, newIORef, readIORef, writeIORef)
import System.Environment (getArgs, withArgs)

import Agda.Core.PrettyPrint (prettyCore, NameMap(..))
import Agda.Core.ToCore
  ( convert, ToCoreGlobal(..), Data(..), Constructor(..)
  , RecInfo(..), RecConInfo(..), ProjInfo(..) )
import Agda.Core.ToRaw (RawPreSig(..), pruneReachable, buildRawSignature)
import Agda.Core.Verify (verifyFullSignature, verifyErasedSignature)
import Agda.Core.EmitAgda (emitAgdaCert)
import Agda.Core.EmitCore (emitCore)
import Agda.Core.EmitHaskell (emitHaskellFromList)
import Agda.Core.UtilsH
  ( indexToNat, boxInDoc, lineInDoc )
import Agda.Core.Syntax.Signature qualified as Core
import Agda.Core.Prelude qualified as Core
import Agda.Core.Raw qualified as Raw
import Agda.Core.Checkers.ScopeCheck qualified as ScopeCheck

import Scope.In (Index(..))
import Paths_agda_core (version)
import GHC.Natural (Natural)
import System.FilePath (takeBaseName)

import System.Console.ANSI
  ( setSGR, Color(..), ColorIntensity(Vivid), ConsoleIntensity(BoldIntensity)
  , ConsoleLayer(Foreground), SGR(SetColor, SetConsoleIntensity) )

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- main function

failCore :: TCM Doc -> TCM a
failCore message = message >>= genericDocError

main :: IO ()
main = do
  args <- getArgs
  let skipFlag = any (`elem` ["--help", "-?", "--version", "-V", "--projection-like", "--no-projection-like"]) args
      args'    = if skipFlag then args else "--no-projection-like" : args
  withArgs args' $ runAgda' [Backend backend]

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- command line options

data AgdaCoreOptions = Options
  { optIsEnabled         :: Bool
  , optTypecheck         :: Bool
  , optVerifyDerivations :: Bool
  , optVerifyEachModule  :: Bool
  , optEmitCore          :: Maybe FilePath
  , optEmitAgdaCert      :: Maybe FilePath
  , optEmitHaskell       :: Maybe FilePath
  }

instance NFData AgdaCoreOptions where
  rnf _ = ()

defaultOptions :: AgdaCoreOptions
defaultOptions = Options
  { optIsEnabled         = True
  , optTypecheck         = True
  , optVerifyDerivations = True
  , optVerifyEachModule  = False
  , optEmitCore          = Nothing
  , optEmitAgdaCert      = Nothing
  , optEmitHaskell       = Nothing
  }

disableOpt :: Flag AgdaCoreOptions
disableOpt opts = return opts { optIsEnabled = False }

disableTypecheck :: Flag AgdaCoreOptions
disableTypecheck opts = return opts { optTypecheck = False }

disableVerifyDerivations :: Flag AgdaCoreOptions
disableVerifyDerivations opts = return opts { optVerifyDerivations = False }

enableVerifyEachModule :: Flag AgdaCoreOptions
enableVerifyEachModule opts = return opts { optVerifyEachModule = True }

setEmitCore :: FilePath -> Flag AgdaCoreOptions
setEmitCore fp opts = return opts { optEmitCore = Just fp }

setEmitAgdaCert :: FilePath -> Flag AgdaCoreOptions
setEmitAgdaCert fp opts = return opts { optEmitAgdaCert = Just fp }

setEmitHaskell :: FilePath -> Flag AgdaCoreOptions
setEmitHaskell fp opts = return opts { optEmitHaskell = Just fp }

agdaCoreCommandLineFlags :: [OptDescr (Flag AgdaCoreOptions)]
agdaCoreCommandLineFlags =
  [ Option ['d'] ["disable-backend"] (NoArg disableOpt) "Disable backend"
  , Option [] ["no-typecheck"] (NoArg disableTypecheck) "Disable typechecking from agda-core (Agda still typechecks)"
  , Option [] ["no-verify-derivations"] (NoArg disableVerifyDerivations) "Disable independent Haskell derivation verification (Tier 2)"
  , Option [] ["verify-each-module"] (NoArg enableVerifyEachModule) "Run full kernel verification after every imported module (slower on multi-module projects)"
  , Option [] ["emit-core"] (ReqArg setEmitCore "FILE") "Emit human-readable Agda Core (.agdacore) for the verified signature"
  , Option [] ["emit-agda-cert"] (ReqArg setEmitAgdaCert "FILE") "Emit a standalone zero-trust Agda certificate proving kernel acceptance (Tier 3)"
  , Option [] ["emit-haskell"] (ReqArg setEmitHaskell "FILE") "Erase to certified λ□ (verifying erasure in Tiers 1 & 2) and emit runnable Haskell"
  ]

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- The backend

backend :: Backend' AgdaCoreOptions ACEnv ACMEnv ACMod ACSyntax
backend = Backend'
  { backendName           = "agda-core"
  , backendVersion        = Just $ Text.pack $ showVersion version
  , options               = defaultOptions
  , commandLineFlags      = agdaCoreCommandLineFlags
  , isEnabled             = optIsEnabled
  , preCompile            = agdaCorePreCompile
  , postCompile           = agdaCorePostCompile
  , preModule             = agdaCorePreModule
  , postModule            = agdaCorePostModule
  , compileDef            = agdaCoreCompile
  , scopeCheckingSuffices = False
  , mayEraseType          = \_ -> pure True
  , backendInteractTop    = Nothing
  , backendInteractHole   = Nothing
  }

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- PreCompile

data PreSignature = PreSignature
  { preSigDefs     :: Map Natural Core.Definition
  , preSigData     :: Map Natural Core.Datatype
  , preSigDataCons :: Map (Natural, Natural) Core.DataConstructor
  , preSigRecs     :: Map Natural Core.Record
  }

data ACEnv = ACEnv
  { toCoreGlobal            :: IORef ToCoreGlobal
  , toCoreNames             :: IORef NameMap
  , toCorePreSignature      :: IORef PreSignature
  , toCoreCounterID         :: IORef Index
  , toCoreIsTypechecking    :: Bool
  , toCoreVerifyDerivations :: Bool
  , toCoreVerifyEachModule  :: Bool
  , toCoreEmitCore          :: Maybe FilePath
  , toCoreEmitAgdaCert      :: Maybe FilePath
  , toCoreEmitHaskell       :: Maybe FilePath
  }

agdaCorePreCompile :: AgdaCoreOptions -> TCM ACEnv
agdaCorePreCompile Options{optTypecheck, optVerifyDerivations, optVerifyEachModule, optEmitCore, optEmitAgdaCert, optEmitHaskell} = do
  tcg    <- liftIO $ newIORef $ ToCoreGlobal Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing Map.empty []
  names  <- liftIO $ newIORef $ NameMap Map.empty Map.empty Map.empty Map.empty Map.empty
  preSig <- liftIO $ newIORef $ PreSignature Map.empty Map.empty Map.empty Map.empty
  i      <- liftIO $ newIORef Zero
  pure ACEnv
    { toCoreGlobal            = tcg
    , toCoreNames             = names
    , toCorePreSignature      = preSig
    , toCoreCounterID         = i
    , toCoreIsTypechecking    = optTypecheck
    , toCoreVerifyDerivations = optVerifyDerivations
    , toCoreVerifyEachModule  = optVerifyEachModule
    , toCoreEmitCore          = optEmitCore
    , toCoreEmitAgdaCert      = optEmitAgdaCert
    , toCoreEmitHaskell       = optEmitHaskell
    }

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- PreModule

type ACMEnv = ()
type ACMod  = ()

agdaCorePreModule :: ACEnv -> IsMain -> TopLevelModuleName -> Maybe FilePath -> TCM (Recompile ACMEnv ACMod)
agdaCorePreModule _ _ tlm _ =
  let name = show (Pretty.pretty tlm) in
  case name of
    "Agda.Primitive" -> pure $ Skip ()
    _ -> do
      reportSDoc "agda-core.check" 2 lineInDoc
      liftIO $ setSGR [ SetConsoleIntensity BoldIntensity, SetColor Foreground Vivid Magenta ]
      reportSDoc "agda-core.check" 1 . boxInDoc $ "Compiling module " <> name
      liftIO $ setSGR []
      reportSDoc "agda-core.check" 2 lineInDoc
      pure $ Recompile ()

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- Compilation (Pass 1 collects definitions; Pass 2 in PostModule registers all
-- declarations first for mutual/forward references, then converts and verifies!)

type ACSyntax = Internal.Definition

-- | Query Agda for the field arity of a data constructor QName.
lookupConArity :: Internal.QName -> TCM Int
lookupConArity qn = do
  cdef <- getConstInfo qn
  case Internal.theDef cdef of
    Internal.Constructor{Internal.conArity = ar} -> pure ar
    _ -> pure 0

agdaCoreCompile :: ACEnv -> ACMEnv -> IsMain -> Internal.Definition -> TCM ACSyntax
agdaCoreCompile _ _ _ def = pure def

-- | Built-in primitive types mapped directly to Core `TPrimTy` (not registered as axioms).
isBuiltinPrimType :: Internal.QName -> Bool
isBuiltinPrimType qn =
  let m = show (Pretty.pretty (Internal.qnameModule qn))
      n = show (Pretty.pretty (Internal.qnameName qn))
  in (m, n) `elem`
       [ ("Agda.Builtin.Char",   "Char")
       , ("Agda.Builtin.String", "String")
       , ("Agda.Builtin.Word",   "Word64")
       , ("Agda.Builtin.Float",  "Float")
       ]

-- | Pass 1a: Pre-register all Datatype and Record declarations (with their
--   constructors and projections) so declaration order never causes forward-reference misses.
registerTypeDecls :: ACEnv -> [Internal.Definition] -> TCM ()
registerTypeDecls env defs = for_ defs \def -> do
  let ACEnv{toCoreGlobal = ioTcg, toCoreCounterID = ioIndex, toCoreNames = ioNames} = env
      Internal.Defn{defName, theDef} = def
      name = show $ Pretty.pretty $ last $ Internal.qnameToList0 defName
  case theDef of
    Internal.Datatype{dataPars, dataIxs, dataCons} -> do
      tcg <- liftIO $ readIORef ioTcg
      nm@NameMap{nameData} <- liftIO $ readIORef ioNames
      index <- liftIO $ readIORef ioIndex
      arities <- traverse lookupConArity dataCons
      let dataObj = Data index dataPars dataIxs dataCons
          ntcg_datas   = Map.insert defName dataObj (globalDatas tcg)
          nnames_datas = Map.insert (indexToNat index) name nameData
          tcg_data_cons = Map.fromList
            [ (cQN, Constructor cIdx ar dataObj)
            | (cQN, ar, cIdx) <- zip3 dataCons arities (iterate Suc Zero)
            ]
          ntcg_cons = Map.union (globalCons tcg) tcg_data_cons
          modStr = show (Pretty.pretty (Internal.qnameModule defName))
          newNat =
            if modStr == "Agda.Builtin.Nat" && name == "Nat" && dataPars == 0 && dataIxs == 0 && arities == [0, 1]
              then Just (index, Zero, Suc Zero)
              else globalNat tcg
      reportSDoc "agda-core.check" 3 $ text ("  Pre-registered datatype " <> name <> " constructors:") <+> prettyTCM dataCons
      liftIO $ writeIORef ioTcg   (tcg { globalDatas = ntcg_datas, globalCons = ntcg_cons, globalNat = newNat, renamingList = [] })
      liftIO $ writeIORef ioNames (nm { nameData = nnames_datas })
      liftIO $ writeIORef ioIndex (Suc index)

    Internal.Record{recPars, recFields, recConHead, recTel, recEtaEquality', recInduction} -> do
      tcg <- liftIO $ readIORef ioTcg
      nm@NameMap{nameRecs, nameRecFields} <- liftIO $ readIORef ioNames
      index <- liftIO $ readIORef ioIndex
      let conName  = Internal.conName recConHead
          fieldQNs = map unDom recFields
          isEta    = recInduction /= Just CoInductive && Internal.theEtaEquality recEtaEquality' == YesEta
          recInfo  = RecInfo index recPars fieldQNs recTel isEta
          ntcg_recs    = Map.insert defName recInfo (globalRecs tcg)
          nnames_recs  = Map.insert (indexToNat index) name nameRecs
          new_rec_flds = Map.fromList
            [ ((indexToNat index, fNum), show (Pretty.pretty (last (Internal.qnameToList0 fQN))))
            | (fQN, fNum) <- zip fieldQNs [0 :: Natural ..]
            ]
          nnames_rec_flds = Map.union nameRecFields new_rec_flds
          ntcg_reccons = Map.insert conName (RecConInfo index (length fieldQNs)) (globalRecCons tcg)
          new_projs    = Map.fromList
            [ (fQN, ProjInfo index fIdx recPars)
            | (fQN, fIdx) <- zip fieldQNs (iterate Suc Zero)
            ]
          ntcg_projs = Map.union (globalProjs tcg) new_projs
      reportSDoc "agda-core.check" 3 $ text ("  Pre-registered record " <> name <> " projections:") <+> prettyTCM fieldQNs
      liftIO $ writeIORef ioTcg   (tcg { globalRecs = ntcg_recs, globalRecCons = ntcg_reccons, globalProjs = ntcg_projs, renamingList = [] })
      liftIO $ writeIORef ioNames (nm { nameRecs = nnames_recs, nameRecFields = nnames_rec_flds })
      liftIO $ writeIORef ioIndex (Suc index)

    _ -> pure ()

-- | Pass 1b: Pre-register all functions, axioms, and constructor names (skipping
--   surface-only GeneralizableVar and already-registered datatypes/records/projections).
registerValueDecls :: ACEnv -> [Internal.Definition] -> TCM ()
registerValueDecls env defs = for_ defs \def -> do
  let ACEnv{toCoreGlobal = ioTcg, toCoreCounterID = ioIndex, toCoreNames = ioNames} = env
      Internal.Defn{defName, theDef} = def
      name = show $ Pretty.pretty $ last $ Internal.qnameToList0 defName
  tcg <- liftIO $ readIORef ioTcg
  nm@NameMap{nameDefs, nameCons} <- liftIO $ readIORef ioNames
  index <- liftIO $ readIORef ioIndex
  case theDef of
    Internal.Datatype{}         -> pure ()
    Internal.Record{}           -> pure ()
    Internal.GeneralizableVar{} ->
      reportSDoc "agda-core.check" 3 $ text $ "  Skipping surface GeneralizableVar: " <> name
    _ | isBuiltinPrimType defName ->
      reportSDoc "agda-core.check" 3 $ text $ "  Skipping built-in primitive type (mapped to TPrimTy): " <> name
    Internal.Constructor{} | Just (Constructor cID _ (Data dID _ _ _)) <- Map.lookup defName (globalCons tcg) -> do
      let nnames_cons = Map.insert (indexToNat dID, indexToNat cID) name nameCons
      liftIO $ writeIORef ioNames (nm { nameCons = nnames_cons })
    Internal.Constructor{} | Map.member defName (globalRecCons tcg) -> pure ()
    Internal.Function{}    | Map.member defName (globalProjs tcg)   -> pure ()
    _ -> do
      let nnames_defs = Map.insert (indexToNat index) name nameDefs
          ntcg_defs   = Map.insert defName index (globalDefs tcg)
      liftIO $ writeIORef ioTcg   (tcg { globalDefs = ntcg_defs, renamingList = [] })
      liftIO $ writeIORef ioNames (nm { nameDefs = nnames_defs })
      liftIO $ writeIORef ioIndex (Suc index)

-- | Refresh `globalNat` from Agda's registered `BUILTIN NATURAL` / `ZERO` / `SUC`,
--   supporting both `Agda.Builtin.Nat.Nat` and custom datatypes bound via `{-# BUILTIN NATURAL #-}`.
refreshBuiltinNat :: ACEnv -> TCM ()
refreshBuiltinNat ACEnv{toCoreGlobal = ioTcg} = do
  tcg <- liftIO $ readIORef ioTcg
  case globalNat tcg of
    Just _  -> pure ()
    Nothing -> do
      mNat <- getBuiltinName' BuiltinNat
      mZer <- getBuiltinName' BuiltinZero
      mSuc <- getBuiltinName' BuiltinSuc
      case (mNat, mZer, mSuc) of
        (Just natQN, Just zQN, Just sQN)
          | Just (Data natIdx 0 0 _)     <- Map.lookup natQN (globalDatas tcg)
          , Just (Constructor zIdx 0 _)  <- Map.lookup zQN   (globalCons tcg)
          , Just (Constructor sIdx 1 _)  <- Map.lookup sQN   (globalCons tcg)
          -> liftIO $ writeIORef ioTcg (tcg { globalNat = Just (natIdx, zIdx, sIdx) })
        _ -> pure ()

-- | Pass 2: Convert all module declarations using the complete module-wide symbol table.
convertModuleDecls :: ACEnv -> IsMain -> [Internal.Definition] -> TCM ()
convertModuleDecls env isMain defs = do
  refreshBuiltinNat env
  let ACEnv{toCoreGlobal = ioTcg, toCoreNames = ioNames, toCorePreSignature = ioPreSig} = env
  names <- liftIO $ readIORef ioNames
  for_ defs \def -> do
    tcg <- liftIO $ readIORef ioTcg
    let Internal.Defn{defName, defType, theDef} = def
        name = show $ Pretty.pretty $ last $ Internal.qnameToList0 defName
    case theDef of
      Internal.GeneralizableVar{} -> pure ()
      _ | isBuiltinPrimType defName -> pure ()
      _ -> do
        reportSDoc "agda-core.check" 2 $ text $ "Compilation of " <> name <> " :"
        reportSDoc "agda-core.check" 4 $ text "  Agda type: " <> prettyTCM defType
        reportSDoc "agda-core.check" 5 $ text "  Agda definition: " <> text (show $ Pretty.pretty theDef)
        convRes <- convert tcg def
        case convRes of
          -- Imported modules can contain unused declarations outside Core.
          -- A reachable missing dependency fails when buildRawSignature closes
          -- the pruned signature. Roots must fail here to avoid silently dropping them.
          Left e
            | isMain == IsMain || toCoreVerifyEachModule env ->
                failCore $ text ("  Failed to convert '" <> name <> "' to core syntax: ") <> pure e
            | otherwise ->
                reportSDoc "agda-core.check" 2 $
                  text ("  Could not translate imported declaration '" <> name <> "': ") <> pure e
          Right def' -> do
            let Core.Definition{defType = ty', theDef = defn'} = def'
            reportSDoc "agda-core.check" 4 $ text $ "  Agda Core Type: " <> prettyCore names ty'
            reportSDoc "agda-core.check" 4 $ text $ "  Agda Core Definition: " <> prettyCore names defn'
            preSig <- liftIO $ readIORef ioPreSig
            case defn' of
              Core.FunctionDefn bodyTerm ->
                case Map.lookup defName (globalDefs tcg) of
                  Just idx -> do
                    let natIdx = indexToNat idx
                    liftIO $ writeIORef ioPreSig preSig
                      { preSigDefs = Map.insert natIdx def' (preSigDefs preSig) }
                    liftIO $ writeIORef ioTcg tcg
                      { globalDefBodies = Map.insert natIdx bodyTerm (globalDefBodies tcg) }
                    reportSDoc "agda-core.check" 2 $ text $ "Compiled definition " <> name
                  Nothing ->
                    failCore $ text $ "  Internal error: missing pre-registered def " <> name
              Core.AxiomDefn ->
                case Map.lookup defName (globalDefs tcg) of
                  Just idx -> do
                    liftIO $ writeIORef ioPreSig preSig
                      { preSigDefs = Map.insert (indexToNat idx) def' (preSigDefs preSig) }
                    reportSDoc "agda-core.check" 2 $ text $ "Compiled axiom " <> name
                  Nothing ->
                    failCore $ text $ "  Internal error: missing pre-registered axiom " <> name
              Core.DatatypeDefn dt ->
                case Map.lookup defName (globalDatas tcg) of
                  Just (Data idx _ _ _) -> do
                    liftIO $ writeIORef ioPreSig preSig
                      { preSigData = Map.insert (indexToNat idx) dt (preSigData preSig) }
                    reportSDoc "agda-core.check" 2 $ text $ "Compiled datatype " <> name
                  Nothing ->
                    failCore $ text $ "  Internal error: missing pre-registered datatype " <> name
              Core.DataConstructorDefn cons ->
                case Map.lookup defName (globalCons tcg) of
                  Just (Constructor cID _ (Data dID _ _ _)) -> do
                    liftIO $ writeIORef ioPreSig preSig
                      { preSigDataCons = Map.insert (indexToNat dID, indexToNat cID) cons (preSigDataCons preSig) }
                    reportSDoc "agda-core.check" 2 $ text $ "Compiled constructor " <> name
                  Nothing ->
                    failCore $ text $ "  Internal error: missing pre-registered constructor " <> name
              Core.RecordDefn coreRecord ->
                case Map.lookup defName (globalRecs tcg) of
                  Just (RecInfo idx _ _ _ _) -> do
                    liftIO $ writeIORef ioPreSig preSig
                      { preSigRecs = Map.insert (indexToNat idx) coreRecord (preSigRecs preSig) }
                    reportSDoc "agda-core.check" 2 $ text $ "Compiled record " <> name
                  Nothing ->
                    failCore $ text $ "  Internal error: missing pre-registered record " <> name
              Core.ProjDefn ->
                reportSDoc "agda-core.check" 2 $ text $ "Auxiliary record projection " <> name <> " (checked via record)"
              Core.RecordConstructorDefn ->
                reportSDoc "agda-core.check" 2 $ text $ "Auxiliary record constructor " <> name <> " (checked via record)"

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- PostModule

agdaCorePostModule :: ACEnv -> ACMEnv -> IsMain -> TopLevelModuleName -> [ACSyntax] -> TCM ACMod
agdaCorePostModule env _ isMain tlm defs = do
  registerTypeDecls env defs
  registerValueDecls env defs
  convertModuleDecls env isMain defs

  if not (toCoreIsTypechecking env) || (isMain /= IsMain && not (toCoreVerifyEachModule env))
    then pure ()
    else do
      let ACEnv{toCorePreSignature = ioPreSig, toCoreNames = ioNames, toCoreVerifyDerivations = doVerify, toCoreEmitCore = mCorePath, toCoreEmitAgdaCert = mCertPath, toCoreEmitHaskell = mHsPath} = env
      reportSDoc "agda-core.check" 2 lineInDoc
      liftIO $ setSGR [ SetConsoleIntensity BoldIntensity, SetColor Foreground Vivid Cyan ]
      reportSDoc "agda-core.check" 1 . boxInDoc $ "Typechecking module " <> show (Pretty.pretty tlm)
      liftIO $ setSGR []
      reportSDoc "agda-core.check" 2 lineInDoc

      PreSignature{preSigDefs, preSigData, preSigDataCons, preSigRecs} <- liftIO $ readIORef ioPreSig
      nm <- liftIO $ readIORef ioNames
      tcg <- liftIO $ readIORef (toCoreGlobal env)
      let modNames = [ Internal.defName d | d <- defs ]
          rootDefs = Set.fromList [ indexToNat idx | qn <- modNames, Just idx <- [Map.lookup qn (globalDefs tcg)] ]
          rootData = Set.fromList [ indexToNat (dataIndex di) | qn <- modNames, Just di <- [Map.lookup qn (globalDatas tcg)] ]
          rootRecs = Set.fromList [ indexToNat (recIndex ri) | qn <- modNames, Just ri <- [Map.lookup qn (globalRecs tcg)] ]
          rawPreFull = RawPreSig
            { rpsDefs     = preSigDefs
            , rpsData     = preSigData
            , rpsDataCons = preSigDataCons
            , rpsRecs     = preSigRecs
            }
          rawPre = if Set.null rootDefs && Set.null rootData && Set.null rootRecs
                     then rawPreFull
                     else pruneReachable rootDefs rootData rootRecs rawPreFull
      case buildRawSignature nm rawPre of
        Left err ->
          failCore $ text $ "  [Tier 1] Cannot close RawSignature: " <> err
        Right rawSig -> do
          let fl = Core.More fl
              nDefs  = length (Raw.rawDefs rawSig)
              nDatas = length (Raw.rawDatas rawSig)
              nRecs  = length (Raw.rawRecs rawSig)
          case ScopeCheck.checkRawSignature rawSig fl of
            Left err ->
              failCore $ text $ "  [Tier 1] Kernel verification failed: " <> err
            Right (sig, wfFull) -> do
              reportSDoc "agda-core.check" 1 $ text $
                "  [Tier 1] Agda-verified Raw->Scoped->WellFormed kernel passed ("
                  <> show nDefs <> " defs, " <> show nDatas <> " datatypes, " <> show nRecs <> " records)"
              if doVerify
                then case verifyFullSignature rawSig wfFull of
                  Left err ->
                    failCore $ text $
                      "  [Tier 2] INDEPENDENT DERIVATION VERIFICATION FAILED: " <> err
                  Right () ->
                    reportSDoc "agda-core.check" 1 $ text
                      "  [Tier 2] Independent Haskell derivation verification passed"
                else
                  reportSDoc "agda-core.check" 2 $ text
                    "  [Tier 2] Independent derivation verification skipped (--no-verify-derivations)"
              case (isMain, mCorePath) of
                (IsMain, Just corePath) -> do
                  let recDenseMap = Map.fromList (zip (Map.keys preSigRecs) [0 :: Natural ..])
                      denseRecFields = Map.fromList
                        [ ((denseR, fIdx), fName)
                        | ((sparseR, fIdx), fName) <- Map.toList (nameRecFields nm)
                        , Just denseR <- [Map.lookup sparseR recDenseMap]
                        ]
                      coreSrc = emitCore (show (Pretty.pretty tlm)) denseRecFields rawSig
                  liftIO $ writeFile corePath coreSrc
                  reportSDoc "agda-core.check" 1 $ text $
                    "  [Core] Wrote readable Agda Core to " <> corePath
                _ -> pure ()
              case (isMain, mCertPath) of
                (IsMain, Just certPath) -> do
                  let modName = takeBaseName certPath
                      certSrc = emitAgdaCert modName rawSig
                  liftIO $ writeFile certPath certSrc
                  reportSDoc "agda-core.check" 1 $ text $
                    "  [Tier 3] Wrote zero-trust Agda certificate to " <> certPath
                _ -> pure ()
              case isMain of
                IsMain ->
                  case ScopeCheck.eraseSignatureFromWf rawSig sig fl wfFull of
                    Left err ->
                      failCore $ text $
                        "  [Erasure T1] Certified erasure / @0 quantity check failed: " <> err
                    Right etab -> do
                      reportSDoc "agda-core.check" 1 $ text
                        "  [Erasure T1] Agda-verified erasure & @0 quantity check succeeded"
                      case verifyErasedSignature rawSig etab of
                        Left err ->
                          failCore $ text $
                            "  [Erasure T2] INDEPENDENT ERASURE VERIFICATION FAILED: " <> err
                        Right () -> do
                          reportSDoc "agda-core.check" 1 $ text
                            "  [Erasure T2] Independent Haskell erasure & @0 verification passed"
                          case mHsPath of
                            Just hsPath -> do
                              let optDefs = ScopeCheck.optimizeErasedSignature rawSig sig fl etab
                                  modName = takeBaseName hsPath
                                  hsSrc   = emitHaskellFromList modName rawSig optDefs
                              liftIO $ writeFile hsPath hsSrc
                              reportSDoc "agda-core.check" 1 $ text $
                                "  [Opt λ□] Scope-safe box-absorption + fn/ctor/record arity stripping applied"
                              reportSDoc "agda-core.check" 1 $ text $
                                "  [Extract] Wrote verified Haskell module to " <> hsPath
                            Nothing -> pure ()
                NotMain -> pure ()

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- PostCompile

agdaCorePostCompile :: ACEnv -> IsMain -> Map TopLevelModuleName ACMod -> TCM ()
agdaCorePostCompile _ _ _ = pure ()
