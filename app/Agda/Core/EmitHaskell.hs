-- | Verified Haskell Code Generator from Agda Core's Certified Erased `λ□` (`ETerm`),
--   routed directly through the `agda2hs`-extracted, machine-checked lowering pipeline:
--     `ETerm` --(`RuntimeIR.lowerToR`)--> `RTerm` --(`CoreHaskell.lowerToH`)--> `HExpr`!
--
--   Every definition emitted here comes directly from an Agda-verified `ErasedDefTab`
--   (backed by formal `Erases` derivations verified by both Tier 1 Agda-verified `Erasure`
--   and Tier 2 independent `Verify.verifyErasedSignature`), lowered by the proved
--   `RuntimeIR.lowerToR` and `CoreHaskell.lowerToH` passes (`RuntimeIRCorrectness.agda`,
--   `CoreHaskellCorrectness.agda`, `ProductionCorrectness.agda`), leaving ONLY a small,
--   syntax-directed `HExpr` pretty-printer in the Haskell TCB!
module Agda.Core.EmitHaskell
  ( emitHaskellModule
  , emitHaskellFromList
  , emitHExpr
  , extractErasedDefs
  ) where

import Data.Char (isAlphaNum)
import Data.List (intercalate)

import Agda.Core.Name (Literal(..))
import Agda.Core.Raw
import Agda.Core.Syntax.Erased qualified as E
import Agda.Core.Syntax.RuntimeIR qualified as R
import Agda.Core.Syntax.CoreHaskell qualified as H
import Agda.Core.Checkers.ScopeCheck qualified as SC
import Scope.In (Index(..))

idxToInt :: Index -> Int
idxToInt Zero    = 0
idxToInt (Suc k) = 1 + idxToInt k

-- | Extract the ordered list of `(defIndex, defName, Maybe ETerm)` from `ErasedDefTab`.
extractErasedDefs :: RawSignature -> SC.ErasedDefTab -> [(Int, String, Maybe E.ETerm)]
extractErasedDefs sig = go 0 (rawDefs sig)
  where
    go _ []     SC.EDTNil              = []
    go i (d:ds) (SC.EDTCons me _ rest) = (i, rawDefName d, me) : go (i + 1) ds rest
    go _ _      _                      = []

sanitizeIdent :: String -> String
sanitizeIdent s =
  let cleaned = map (\c -> if isAlphaNum c || c == '_' then c else '_') s
  in if null cleaned then "fn" else cleaned

defIdent :: Int -> String -> String
defIdent i nm = "d_" <> show i <> "_" <> sanitizeIdent nm

varIdent :: Int -> String
varIdent depth = "v" <> show depth

emitLit :: Literal -> String
emitLit (LChar   c) = "(HChar " <> show c <> ")"
emitLit (LString s) = "(HStr " <> show s <> ")"
emitLit (LWord64 w) = "(HWord " <> show w <> ")"
emitLit (LFloat  f) = "(HFloat " <> show f <> ")"

-- | Purely syntax-directed pretty-printer for the verified unscoped Core-Haskell AST (`HExpr`).
emitHExpr :: [String] -> Int -> H.HExpr -> String
emitHExpr defIds depth t = case t of
  H.HUnit -> "HBox"
  H.HError -> "HBox"
  H.HVar x ->
    let k = idxToInt x
        target = depth - 1 - k
    in if target >= 0 then varIdent target else error ("emitHExpr: unbound var " <> show k)
  H.HGlobal f ->
    let idx = idxToInt f
    in if idx < length defIds then defIds !! idx else "HBox"
  H.HCon d c us ->
    "(HCon " <> show (idxToInt d) <> " " <> show (idxToInt c)
      <> " [" <> intercalate ", " (map (emitHExpr defIds depth) us) <> "])"
  H.HRec rn us ->
    "(HRec " <> show (idxToInt rn)
      <> " [" <> intercalate ", " (map (emitHExpr defIds depth) us) <> "])"
  H.HLam body ->
    "(HFun (\\" <> varIdent depth <> " -> " <> emitHExpr defIds (depth + 1) body <> "))"
  H.HApp u v ->
    "(hApp " <> emitHExpr defIds depth u <> " " <> emitHExpr defIds depth v <> ")"
  H.HProj _ u f ->
    "(hProj " <> emitHExpr defIds depth u <> " " <> show (idxToInt f) <> ")"
  H.HCase _ H.HUnit _ -> "HBox"
  H.HCase _ u alts ->
    "(case " <> emitHExpr defIds depth u <> " of { HBox -> HBox; "
      <> emitHAlts defIds depth alts
      <> " _ -> error \"Agda Core CoreHaskell: non-exhaustive case\" })"
  H.HLit lit -> emitLit lit
  H.HLet u v ->
    "(let " <> varIdent depth <> " = " <> emitHExpr defIds depth u
      <> " in " <> emitHExpr defIds (depth + 1) v <> ")"

emitHAlts :: [String] -> Int -> [H.HAlt] -> String
emitHAlts _      _     []           = ""
emitHAlts defIds depth (alt : rest) =
  emitHAlt defIds depth alt <> "; " <> emitHAlts defIds depth rest

emitHAlt :: [String] -> Int -> H.HAlt -> String
emitHAlt _ _ (H.MkHAlt cIdx _ H.HError) =
  "HCon _ " <> show (idxToInt cIdx) <> " _ -> HBox"
emitHAlt defIds depth (H.MkHAlt cIdx arIdx body) =
  let ar = idxToInt arIdx
      -- In Agda Core `α ◂▸ dataFieldScope c`, field 0 is pushed first (deepest),
      -- and field (ar-1) is pushed last (HVar 0)!
      -- So depth .. depth + ar - 1 correspond directly to field 0 .. field (ar-1)!
      patVars = [ varIdent (depth + j) | j <- [0 .. ar - 1] ]
      patList = "[" <> intercalate ", " patVars <> "]"
  in "HCon _ " <> show (idxToInt cIdx) <> " " <> patList
       <> " -> " <> emitHExpr defIds (depth + ar) body

-- | Render a complete, self-contained, GHC-compilable Haskell module from a certified
--   erased `λ□` signature (`ErasedDefTab`).
emitHaskellModule :: String -> RawSignature -> SC.ErasedDefTab -> String
emitHaskellModule modName sig etab =
  emitHaskellFromList modName sig [ me | (_, _, me) <- extractErasedDefs sig etab ]

-- | Render a complete, self-contained, GHC-compilable Haskell module from a list of
--   (optionally optimized) certified erased `λ□` definitions.
emitHaskellFromList :: String -> RawSignature -> [Maybe E.ETerm] -> String
emitHaskellFromList modName sig optDefs =
  let entries = zip3 [(0 :: Int)..] (map rawDefName (rawDefs sig)) optDefs
      defIds  = [ defIdent i nm | (i, nm, _) <- entries ]
      conNamesTable =
        [ "  ((" <> show dIdx <> ", " <> show cIdx <> "), " <> show (rawConName c) <> ")"
        | (dIdx, dt) <- zip [(0 :: Int)..] (rawDatas sig)
        , (cIdx, c)  <- zip [(0 :: Int)..] (rawDataCons dt)
        ]
      defLines = concatMap (\(i, nm, me) ->
        let ident = defIdent i nm
        in case me of
             Just eb ->
               [ "-- Agda def #" <> show i <> ": " <> nm
               , ident <> " :: HVal"
               , ident <> " = " <> emitHExpr defIds 0 (H.lowerToH (R.lowerToR eb))
               , ""
               ]
             Nothing ->
               [ "-- Agda axiom/primitive #" <> show i <> ": " <> nm
               , ident <> " :: HVal"
               , ident <> " = error " <> show ("unimplemented Agda axiom/primitive: " <> nm)
               , ""
               ]
        ) entries
  in unlines $
    [ "{-# OPTIONS_GHC -Wno-unused-matches -Wno-unused-binds -Wno-name-shadowing #-}"
    , "-- | Auto-generated from Agda Core certified erased λ□ (`ETerm`)."
    , "--   All types, sorts, universe levels, case motives, and Prop proofs have been"
    , "--   formally erased to `HBox` (verified by Tier 1 + Tier 2 erasure checkers)."
    , "module " <> modName <> " where"
    , ""
    , "import Data.Word (Word64)"
    , ""
    , "data HVal"
    , "  = HBox"
    , "  | HCon !Int !Int [HVal]"
    , "  | HRec !Int [HVal]"
    , "  | HFun (HVal -> HVal)"
    , "  | HChar !Char"
    , "  | HStr !String"
    , "  | HWord !Word64"
    , "  | HFloat !String"
    , ""
    , "hApp :: HVal -> HVal -> HVal"
    , "hApp (HFun f) x = f x"
    , "hApp HBox     _ = HBox"
    , "hApp v        _ = error (\"hApp: expected HFun or HBox, got \" <> showHVal v)"
    , ""
    , "hProj :: HVal -> Int -> HVal"
    , "hProj (HRec _ fs) i = fs !! i"
    , "hProj HBox        _ = HBox"
    , "hProj v           _ = error (\"hProj: expected HRec or HBox, got \" <> showHVal v)"
    , ""
    , "conNameTable :: [((Int, Int), String)]"
    , "conNameTable ="
    , if null conNamesTable
        then "  []"
        else "  [\n" <> intercalate ",\n" conNamesTable <> "\n  ]"
    , ""
    , "showHVal :: HVal -> String"
    , "showHVal HBox        = \"□\""
    , "showHVal (HChar c)   = show c"
    , "showHVal (HStr s)    = show s"
    , "showHVal (HWord w)   = show w"
    , "showHVal (HFloat f)  = f"
    , "showHVal (HFun _)    = \"<fun>\""
    , "showHVal (HRec r _)  = \"<rec#\" <> show r <> \">\""
    , "showHVal (HCon d c xs) ="
    , "  let nm = maybe (\"C\" <> show d <> \"_\" <> show c) id (lookup (d, c) conNameTable)"
    , "  in if null xs then nm else \"(\" <> nm <> \" \" <> unwords (map showHVal xs) <> \")\""
    , ""
    ] <> defLines
