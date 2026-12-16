-- | Human-readable `.agdacore` formatter for verified Agda Core `RawSignature`s.
--   Renders datatypes, records (with eta/coinductive flags and field names), and
--   definitions with named local binders, minimal parentheses, aligned `case`/`let`
--   blocks, and `@0` quantity annotations.
module Agda.Core.EmitCore
  ( emitCore
  ) where

import Data.List (intercalate)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Numeric.Natural (Natural)

import Agda.Core.Name (PrimType(..), Literal(..), Qty(..))
import Agda.Core.Raw

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- Lookup context built from RawSignature + dense record field names

data Ctx = Ctx
  { ctxDefs      :: [RawDefEntry]
  , ctxDatas     :: [RawDataEntry]
  , ctxRecs      :: [RawRecEntry]
  , ctxRecFields :: Map (Natural, Natural) String
  , ctxReserved  :: Set String  -- ^ Top-level names referenced in current decl (avoid local shadowing)
  }

nthSafe :: [a] -> Natural -> Maybe a
nthSafe xs n =
  let i = fromIntegral n :: Int
  in if i >= 0 && i < length xs then Just (xs !! i) else Nothing

defNameOf :: Ctx -> Natural -> String
defNameOf ctx n = maybe ("#def" <> show n) rawDefName (nthSafe (ctxDefs ctx) n)

dataNameOf :: Ctx -> Natural -> String
dataNameOf ctx d = maybe ("#data" <> show d) rawDataName (nthSafe (ctxDatas ctx) d)

recNameOf :: Ctx -> Natural -> String
recNameOf ctx r = maybe ("#rec" <> show r) rawRecName (nthSafe (ctxRecs ctx) r)

conEntryOf :: Ctx -> Natural -> Natural -> Maybe RawConEntry
conEntryOf ctx d c = do
  dt <- nthSafe (ctxDatas ctx) d
  nthSafe (rawDataCons dt) c

conNameOf :: Ctx -> Natural -> Natural -> String
conNameOf ctx d c = maybe ("#con" <> show d <> "_" <> show c) rawConName (conEntryOf ctx d c)

conArityOf :: Ctx -> Natural -> Natural -> Int
conArityOf ctx d c = maybe 0 (length . rawConFields) (conEntryOf ctx d c)

dataIxCountOf :: Ctx -> Natural -> Int
dataIxCountOf ctx d = maybe 0 (length . rawDataIxs) (nthSafe (ctxDatas ctx) d)

recFieldNameOf :: Ctx -> Natural -> Natural -> String
recFieldNameOf ctx r f = Map.findWithDefault ("field" <> subInt (fromIntegral f)) (r, f) (ctxRecFields ctx)

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- Free-variable occurrence checks (for non-dependent arrows & case motives)

occursTermExact :: Ctx -> Natural -> RawTerm -> Bool
occursTermExact ctx k = \case
  RVar n          -> n == k
  RDef _          -> False
  RData _ ps is   -> any (occursTermExact ctx k) ps || any (occursTermExact ctx k) is
  RRec _ ps       -> any (occursTermExact ctx k) ps
  RDataCon _ _ us -> any (occursTermExact ctx k) us
  RRecCon _ us    -> any (occursTermExact ctx k) us
  RLam b          -> occursTermExact ctx (k + 1) b
  RApp u v        -> occursTermExact ctx k u || occursTermExact ctx k v
  RProj _ u _     -> occursTermExact ctx k u
  RCase d u bs m  ->
    let idcs = fromIntegral (dataIxCountOf ctx d)
    in occursTermExact ctx k u
         || any (occursBranchExact k d) bs
         || occursTypeExact ctx (k + idcs + 1) m
  RPi _ a b       -> occursTypeExact ctx k a || occursTypeExact ctx (k + 1) b
  RSort s         -> occursSortExact ctx k s
  RLevel          -> False
  RLZero          -> False
  RLSuc u         -> occursTermExact ctx k u
  RLMax u v       -> occursTermExact ctx k u || occursTermExact ctx k v
  RPrimTy _       -> False
  RLit _          -> False
  RLet u v        -> occursTermExact ctx k u || occursTermExact ctx (k + 1) v
  RAnn u ty       -> occursTermExact ctx k u || occursTypeExact ctx k ty
  where
    occursBranchExact n d (RBBranch c b) =
      let ar = fromIntegral (conArityOf ctx d c)
      in occursTermExact ctx (n + ar) b
    occursBranchExact _ _ (RBAbsurd _) = False

occursSortExact :: Ctx -> Natural -> RawSort -> Bool
occursSortExact ctx k (RSTyp l)  = occursTermExact ctx k l
occursSortExact ctx k (RSProp l) = occursTermExact ctx k l
occursSortExact ctx k (RSSSet l) = occursTermExact ctx k l
occursSortExact _ _ _            = False

occursTypeExact :: Ctx -> Natural -> RawType -> Bool
occursTypeExact ctx k (REl s t) = occursSortExact ctx k s || occursTermExact ctx k t

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- Smart local binder naming (de Bruijn -> readable, capture-free local names)

subDigit :: Char -> Char
subDigit = \case
  '0' -> '₀'
  '1' -> '₁'
  '2' -> '₂'
  '3' -> '₃'
  '4' -> '₄'
  '5' -> '₅'
  '6' -> '₆'
  '7' -> '₇'
  '8' -> '₈'
  '9' -> '₉'
  c   -> c

subInt :: Int -> String
subInt n = map subDigit (show n)

-- | Collect all top-level definition/datatype/record/constructor names referenced in a term
--   so local binder names never shadow a global symbol used in the same declaration.
refsTerm :: Ctx -> RawTerm -> Set String
refsTerm ctx = \case
  RVar _          -> Set.empty
  RDef n          -> Set.singleton (defNameOf ctx n)
  RData d ps is   -> Set.unions (Set.singleton (dataNameOf ctx d) : map (refsTerm ctx) (ps ++ is))
  RRec r ps       -> Set.unions (Set.singleton (recNameOf ctx r) : map (refsTerm ctx) ps)
  RDataCon d c us -> Set.unions (Set.singleton (conNameOf ctx d c) : map (refsTerm ctx) us)
  RRecCon r us    -> Set.unions (Set.singleton (recNameOf ctx r) : map (refsTerm ctx) us)
  RLam b          -> refsTerm ctx b
  RApp u v        -> refsTerm ctx u <> refsTerm ctx v
  RProj _ u _     -> refsTerm ctx u
  RCase d u bs m  -> Set.unions ([Set.singleton (dataNameOf ctx d), refsTerm ctx u, refsType ctx m] ++ map (refsBr d) bs)
  RPi _ a b       -> refsType ctx a <> refsType ctx b
  RSort s         -> refsSort ctx s
  RLSuc u         -> refsTerm ctx u
  RLMax u v       -> refsTerm ctx u <> refsTerm ctx v
  RLet u v        -> refsTerm ctx u <> refsTerm ctx v
  RAnn u ty       -> refsTerm ctx u <> refsType ctx ty
  _               -> Set.empty
  where
    refsBr d (RBBranch c b) = Set.singleton (conNameOf ctx d c) <> refsTerm ctx b
    refsBr _ (RBAbsurd _)   = Set.empty

refsSort :: Ctx -> RawSort -> Set String
refsSort ctx (RSTyp l)  = refsTerm ctx l
refsSort ctx (RSProp l) = refsTerm ctx l
refsSort ctx (RSSSet l) = refsTerm ctx l
refsSort _ _            = Set.empty

refsType :: Ctx -> RawType -> Set String
refsType ctx (REl s t) = refsSort ctx s <> refsTerm ctx t

pickFresh :: Ctx -> [String] -> [String] -> String
pickFresh ctx env bases = case filter isAvail candidates of
  (x : _) -> x
  []      -> "_"
  where
    isAvail nm = nm `notElem` env && Set.notMember nm (ctxReserved ctx)
    base0 = case bases of
      (b : _) -> b
      []      -> "x"
    candidates =
      bases
        ++ [ base0 <> subInt i | i <- [1 :: Int ..] ]

freshForDomain :: Ctx -> [String] -> RawTerm -> String
freshForDomain ctx env dom = case dom of
  RLevel -> pickFresh ctx env ["ℓ", "ℓ₁", "ℓ₂", "ℓ₃"]
  RSort _ -> pickFresh ctx env ["A", "B", "C", "D"]
  RApp (RDef f) _ | defNameOf ctx f == "_̇" -> pickFresh ctx env ["A", "B", "C", "D"]
  RPi _ _ _ -> pickFresh ctx env ["f", "g", "h"]
  RData d _ _
    | dataNameOf ctx d `elem` ["_＝_", "_≡_", "Id"] -> pickFresh ctx env ["p", "q", "r"]
    | dataNameOf ctx d `elem` ["ℕ", "Nat"]          -> pickFresh ctx env ["n", "m", "k"]
  RRec r _
    | recNameOf ctx r == "Σ" -> pickFresh ctx env ["σ", "τ", "w"]
  _ -> pickFresh ctx env ["x", "y", "z", "u", "v"]

freshGeneric :: Ctx -> [String] -> String -> String
freshGeneric ctx env base = pickFresh ctx env [base]

lookupVar :: [String] -> Natural -> String
lookupVar env n =
  let i = fromIntegral n :: Int
  in if i >= 0 && i < length env then env !! i else "#" <> show n

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- Precedence & formatting primitives

data Prec = PLow | PAnn | PMax | PApp | PProj | PAtom
  deriving (Eq, Ord)

parensIf :: Bool -> String -> String
parensIf True  s = "(" <> s <> ")"
parensIf False s = s

indentStr :: Int -> String
indentStr n = replicate n ' '

qtyPrefix :: Qty -> String
qtyPrefix Q0     = "@0 "
qtyPrefix QOmega = ""

-- | Decode `lsuc^k (base)` for compact level printing (`0`, `1`, `ℓ + 1`, `ℓ + 2`).
peelLevelSuc :: RawTerm -> (Int, RawTerm)
peelLevelSuc (RLSuc t) = let (k, base) = peelLevelSuc t in (k + 1, base)
peelLevelSuc t         = (0, t)

fmtLevel :: Ctx -> [String] -> Prec -> RawTerm -> String
fmtLevel ctx env prec t = case peelLevelSuc t of
  (k, RLZero) -> show k
  (0, RLMax u v) ->
    parensIf (prec > PMax) $
      fmtLevel ctx env PMax u <> " ⊔ " <> fmtLevel ctx env PMax v
  (k, base)
    | k > 0 ->
        parensIf (prec > PMax) $
          fmtTerm ctx env 0 PApp base <> " + " <> show k
    | otherwise ->
        fmtTerm ctx env 0 prec base

-- | Collapse long unary Peano chains (`suc (suc (... zero))` with depth >= 4)
--   into compact `suc^k zero` notation for readability.
peelPeano :: Ctx -> RawTerm -> Maybe (String, Int, String)
peelPeano ctx (RDataCon d c [u])
  | dataNameOf ctx d `elem` ["Nat", "ℕ"]
  , conNameOf ctx d c `elem` ["suc", "succ"] = go 1 u
  where
    snm = conNameOf ctx d c
    go !k (RDataCon d' c' [v])
      | d' == d && c' == c = go (k + 1) v
    go !k (RDataCon d' c' [])
      | d' == d && k >= 4 = Just (snm, k, conNameOf ctx d' c')
    go _ _ = Nothing
peelPeano _ _ = Nothing

fmtSort :: Ctx -> [String] -> Prec -> RawSort -> String
fmtSort ctx env prec = \case
  RSTyp RLZero -> "Set"
  RSTyp l      -> parensIf (prec > PApp) ("Set " <> fmtLevel ctx env PAtom l)
  RSProp RLZero -> "Prop"
  RSProp l     -> parensIf (prec > PApp) ("Prop " <> fmtLevel ctx env PAtom l)
  RSSSet RLZero -> "SSet"
  RSSSet l     -> parensIf (prec > PApp) ("SSet " <> fmtLevel ctx env PAtom l)
  RSInf 0      -> "Setω"
  RSInf n      -> "Setω" <> subInt (fromIntegral n)
  RSPropInf 0  -> "Propω"
  RSPropInf n  -> "Propω" <> subInt (fromIntegral n)
  RSSSetInf 0  -> "SSetω"
  RSSSetInf n  -> "SSetω" <> subInt (fromIntegral n)

fmtPrimType :: PrimType -> String
fmtPrimType PTChar   = "Char"
fmtPrimType PTString = "String"
fmtPrimType PTWord64 = "Word64"
fmtPrimType PTFloat  = "Float"

fmtLiteral :: Literal -> String
fmtLiteral (LChar   c) = show c
fmtLiteral (LString s) = show s
fmtLiteral (LWord64 w) = show w <> "u64"
fmtLiteral (LFloat  f) = f

-- | Flatten nested left-associated applications `((f a1) a2) ...`
flattenApp :: RawTerm -> (RawTerm, [RawTerm])
flattenApp (RApp u v) = let (hd, args) = flattenApp u in (hd, args ++ [v])
flattenApp t          = (t, [])

-- | Flatten nested `RLam`s using suggested binder names (when aligned with a Pi type).
peelLams :: Ctx -> [String] -> [Maybe String] -> RawTerm -> ([String], [String], RawTerm)
peelLams ctx env hints (RLam b) =
  let (nm, restHints) = case hints of
        (Just h : hs) -> (pickFresh ctx env [h], hs)
        (Nothing : hs) -> (freshGeneric ctx env "x", hs)
        [] -> (freshGeneric ctx env "x", [])
      (nms, env', body) = peelLams ctx (nm : env) restHints b
  in (nm : nms, env', body)
peelLams _ env _ t = ([], env, t)

-- | Flatten nested `RLet`s for aligned multi-line `let` blocks.
peelLets :: Ctx -> [String] -> RawTerm -> ([(String, RawTerm)], [String], RawTerm)
peelLets ctx env (RLet u v) =
  let nm = freshGeneric ctx env "v"
      (bindings, env', body) = peelLets ctx (nm : env) v
  in ((nm, u) : bindings, env', body)
peelLets _ env t = ([], env, t)

-- | Extract suggested binder names from a Pi type (to align a function's `λ` binders).
piHints :: Ctx -> [String] -> RawTerm -> [Maybe String]
piHints ctx env (RPi _ (REl _ dom) (REl _ cod)) =
  let nm = freshForDomain ctx env dom
  in Just nm : piHints ctx (nm : env) cod
piHints _ _ _ = []

-- | Format a telescope `[(Qty, RawType)]`, returning `(formattedBinders, extendedEnv)`.
fmtTelBinders :: Ctx -> [String] -> [(Qty, RawType)] -> ([String], [String])
fmtTelBinders _ env [] = ([], env)
fmtTelBinders ctx env ((q, REl _ dom) : rest) =
  let nm = freshForDomain ctx env dom
      domStr = fmtTerm ctx env 0 PLow dom
      binder = "(" <> qtyPrefix q <> nm <> " : " <> domStr <> ")"
      (restStrs, env') = fmtTelBinders ctx (nm : env) rest
  in (binder : restStrs, env')

-- | Format a Core `RawTerm` at indentation level `ind` and precedence `prec`.
fmtTerm :: Ctx -> [String] -> Int -> Prec -> RawTerm -> String
fmtTerm ctx env ind prec term = case term of
  RVar n -> lookupVar env n
  RDef n -> defNameOf ctx n
  RLevel -> "Level"
  RLZero -> "0"
  RLSuc _ -> fmtLevel ctx env prec term
  RLMax _ _ -> fmtLevel ctx env prec term
  RSort s -> fmtSort ctx env prec s
  RPrimTy pt -> fmtPrimType pt
  RLit lit -> fmtLiteral lit

  RData d ps is ->
    let allArgs = ps ++ is
    in if null allArgs
         then dataNameOf ctx d
         else parensIf (prec > PApp) $
                unwords (dataNameOf ctx d : map (fmtTerm ctx env ind PAtom) allArgs)

  RRec r ps ->
    if null ps
      then recNameOf ctx r
      else parensIf (prec > PApp) $
             unwords (recNameOf ctx r : map (fmtTerm ctx env ind PAtom) ps)

  RDataCon d c us ->
    case peelPeano ctx term of
      Just (snm, k, znm) ->
        parensIf (prec > PApp) (snm <> "^" <> show k <> " " <> znm)
      Nothing ->
        let cnm = conNameOf ctx d c
        in if null us
             then cnm
             else parensIf (prec > PApp) $
                    unwords (cnm : map (fmtTerm ctx env ind PAtom) us)

  RRecCon r us ->
    let rnm = recNameOf ctx r
    in if null us
         then rnm <> " {}"
         else
           let entries =
                 [ recFieldNameOf ctx r i <> " = " <> fmtTerm ctx env ind PLow u
                 | (i, u) <- zip [0..] us
                 ]
           in rnm <> " { " <> intercalate " ; " entries <> " }"

  RProj r u f ->
    parensIf (prec > PProj) $
      fmtTerm ctx env ind PProj u <> " ." <> recFieldNameOf ctx r f

  RApp _ _ ->
    let (hd, args) = flattenApp term
        hdStr   = fmtTerm ctx env ind PApp hd
        argStrs = map (fmtTerm ctx env ind PAtom) args
    in parensIf (prec > PApp) (unwords (hdStr : argStrs))

  RAnn u (REl _ ty) ->
    parensIf (prec > PAnn) $
      fmtTerm ctx env ind PApp u <> " : " <> fmtTerm ctx env ind PLow ty

  RPi q (REl _ dom) (REl _ cod) ->
    parensIf (prec > PLow) $
      fmtPiChain ctx env ind (RPi q (REl (RSTyp RLZero) dom) (REl (RSTyp RLZero) cod))

  RLam _ ->
    let (nms, env', body) = peelLams ctx env [] term
    in parensIf (prec > PLow) $ fmtLamBody ctx env' ind nms body

  RLet _ _ ->
    let (bindings, env', body) = peelLets ctx env term
        fmtBind iEnv (nm, rhs) =
          (nm : iEnv, nm <> " = " <> fmtTerm ctx iEnv (ind + 4) PLow rhs)
        (_, bindLines) = foldl (\(e, acc) b -> let (e', s) = fmtBind e b in (e', acc ++ [s])) (env, []) bindings
        block = case bindLines of
          []       -> ""
          (b : bs) ->
            "let " <> b
              <> concatMap (\l -> "\n" <> indentStr (ind + 4) <> l) bs
              <> "\n" <> indentStr ind <> "in " <> fmtTerm ctx env' ind PLow body
    in parensIf (prec > PLow) block

  RCase d u bs m ->
    let dnm  = dataNameOf ctx d
        idcs = dataIxCountOf ctx d
        uStr = fmtTerm ctx env ind PAtom u
        ixNames = reverse $ foldl (\acc i -> freshGeneric ctx (acc ++ env) ("i" <> subInt i) : acc) [] [0 .. idcs - 1]
        envIx   = reverse ixNames ++ env
        scrName = freshGeneric ctx envIx "s"
        envM    = scrName : envIx
        motiveUsed = any (\k -> occursTypeExact ctx k m) [0 .. fromIntegral idcs]
        motiveHdr =
          if motiveUsed
            then "motive (" <> intercalate ", " (ixNames ++ [scrName]) <> ") → "
            else "motive _ → "
        REl _ mTerm = m
        mStr = fmtTerm ctx envM (ind + 4) PLow mTerm
        fmtBr = \case
          RBBranch c body ->
            let cnm = conNameOf ctx d c
                ar  = conArityOf ctx d c
                fNms = reverse $ foldl (\acc _ -> freshGeneric ctx (acc ++ env) "a" : acc) [] [1 .. ar]
                envB = reverse fNms ++ env
                pat  = unwords (cnm : fNms)
                bStr = fmtTerm ctx envB (ind + 4) PLow body
            in if '\n' `elem` bStr
                 then indentStr (ind + 2) <> "| " <> pat <> " →\n" <> indentStr (ind + 4) <> bStr
                 else indentStr (ind + 2) <> "| " <> pat <> " → " <> bStr
          RBAbsurd c ->
            indentStr (ind + 2) <> "| " <> conNameOf ctx d c <> " → absurd"
        brsBlock =
          if null bs
            then "of {}"
            else "of\n" <> intercalate "\n" (map fmtBr bs)
        caseBlock =
          "case " <> dnm <> " " <> uStr <> "\n"
            <> indentStr (ind + 2) <> motiveHdr <> mStr <> "\n"
            <> indentStr ind <> brsBlock
    in parensIf (prec > PLow) caseBlock

fmtLamBody :: Ctx -> [String] -> Int -> [String] -> RawTerm -> String
fmtLamBody ctx env' ind nms body =
  let prefix = "λ " <> unwords nms <> " →"
      bodyStr = fmtTerm ctx env' (ind + 2) PLow body
  in if '\n' `elem` bodyStr || length prefix + 1 + length bodyStr > 96
       then prefix <> "\n" <> indentStr (ind + 2) <> bodyStr
       else prefix <> " " <> bodyStr

-- | Format a chain of Pi types, breaking onto continuation lines when long.
fmtPiChain :: Ctx -> [String] -> Int -> RawTerm -> String
fmtPiChain ctx env0 ind t0 =
  let (segs, retStr) = go env0 t0
      oneLine = intercalate " → " (segs ++ [retStr])
  in if '\n' `notElem` oneLine && length oneLine <= 96
       then oneLine
       else
         let pad = indentStr ind
         in intercalate ("\n" <> pad <> "→ ") (segs ++ [retStr])
  where
    go env (RPi q (REl _ dom) (REl _ cod)) =
      let dep = occursTermExact ctx 0 cod
          domStr = fmtTerm ctx env (ind + 2) (if dep then PLow else PApp) dom
          (seg, env') =
            if dep
              then
                let nm = freshForDomain ctx env dom
                in ("(" <> qtyPrefix q <> nm <> " : " <> domStr <> ")", nm : env)
              else
                (qtyPrefix q <> domStr, "_" : env)
          (restSegs, ret) = go env' cod
      in (seg : restSegs, ret)
    go env other = ([], fmtTerm ctx env (ind + 2) PLow other)

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
-- Top-level declarations (datatypes, records, definitions)

-- | Format a constructor field telescope, omitting binder names on non-dependent fields.
fmtConFields :: Ctx -> [String] -> [(Qty, RawType)] -> [RawTerm] -> ([String], [String])
fmtConFields _ env [] _ = ([], env)
fmtConFields ctx env ((q, REl _ dom) : rest) conIxs =
  let restLen = length rest
      usedInRest = any (\(i, (_, ty)) -> occursTypeExact ctx (fromIntegral i) ty) (zip [0 :: Int ..] rest)
      usedInIxs  = any (occursTermExact ctx (fromIntegral restLen)) conIxs
      dep = usedInRest || usedInIxs
      domStr = fmtTerm ctx env 4 (if dep then PLow else PApp) dom
      (seg, env') =
        if dep
          then
            let nm = freshForDomain ctx env dom
            in ("(" <> qtyPrefix q <> nm <> " : " <> domStr <> ")", nm : env)
          else
            (qtyPrefix q <> domStr, "_" : env)
      (restStrs, envFinal) = fmtConFields ctx env' rest conIxs
  in (seg : restStrs, envFinal)

fmtDataDecl :: Ctx -> Int -> RawDataEntry -> String
fmtDataDecl ctx idx (MkRawDataEntry nm sort pars ixs cons) =
  let (parStrs, envP) = fmtTelBinders ctx [] pars
      (ixStrs, _)     = fmtTelBinders ctx envP ixs
      sortStr = fmtSort ctx envP PLow sort
      hdrSig  = case ixStrs of
        [] -> sortStr
        _  -> intercalate " → " (ixStrs ++ [sortStr])
      parPart = if null parStrs then "" else " " <> unwords parStrs
      header  = "data " <> nm <> parPart <> " : " <> hdrSig <> " where"
      fmtCon (MkRawConEntry cnm flds conIxs) =
        let (fldStrs, envF) = fmtConFields ctx envP flds conIxs
            parVars = reverse (take (length pars) envP)
            ixTerms = map (fmtTerm ctx envF 4 PAtom) conIxs
            resType = unwords (nm : parVars ++ ixTerms)
            conSig  = intercalate " → " (fldStrs ++ [resType])
        in "  " <> cnm <> " : " <> conSig
  in unlines $
       [ "-- data #" <> show idx
       , header
       ] ++ map fmtCon cons

fmtRecDecl :: Ctx -> Int -> RawRecEntry -> String
fmtRecDecl ctx idx (MkRawRecEntry nm sort isEta isCoind pars flds) =
  let (parStrs, envP) = fmtTelBinders ctx [] pars
      sortStr = fmtSort ctx envP PLow sort
      flags   = "[" <> (if isCoind then "coinductive" else "inductive")
                  <> ", " <> (if isEta then "eta" else "no-eta") <> "]"
      parPart = if null parStrs then "" else " " <> unwords parStrs
      header  = "record " <> flags <> " " <> nm <> parPart <> " : " <> sortStr <> " where"
      fmtFields _ _ [] = []
      fmtFields env fIdx ((q, REl _ fDom) : rest) =
        let fnm = recFieldNameOf ctx (fromIntegral idx) fIdx
            domStr = fmtTerm ctx env 4 PLow fDom
            line = "  " <> qtyPrefix q <> fnm <> " : " <> domStr
        in line : fmtFields (fnm : env) (fIdx + 1) rest
  in unlines $
       [ "-- record #" <> show idx
       , header
       ] ++ fmtFields envP 0 flds

fmtDefDecl :: Ctx -> Int -> RawDefEntry -> String
fmtDefDecl ctx0 idx (MkRawDefEntry nm qty ty@(REl sort tyTerm) body) =
  let reserved = Set.insert nm $ refsType ctx0 ty <> case body of
        RFunctionDef term -> refsTerm ctx0 term
        RAxiomDef         -> Set.empty
      ctx = ctx0 { ctxReserved = reserved }
      sortComment = "-- def #" <> show idx <> "  [" <> fmtSort ctx [] PLow sort <> "]"
      sigPrefix   = qtyPrefix qty <> nm <> " : "
      sigStr      = fmtPiChain ctx [] (length sigPrefix) tyTerm
      sigLine     = sigPrefix <> sigStr
      bodyBlock   = case body of
        RAxiomDef -> "postulate " <> qtyPrefix qty <> nm
        RFunctionDef term ->
          let hints = piHints ctx [] tyTerm
              (nms, env', inner) = peelLams ctx [] hints term
              rendered =
                if null nms
                  then fmtTerm ctx [] 2 PLow inner
                  else fmtLamBody ctx env' 2 nms inner
          in if '\n' `elem` rendered || length nm + 3 + length rendered > 96
               then nm <> " =\n  " <> rendered
               else nm <> " = " <> rendered
  in unlines [sortComment, sigLine, bodyBlock]

sectionBanner :: String -> String
sectionBanner title = unlines
  [ "-- " <> replicate 78 '═'
  , "-- " <> title
  , "-- " <> replicate 78 '═'
  ]

-- | Emit a complete human-readable `.agdacore` document for a verified `RawSignature`.
emitCore :: String -> Map (Natural, Natural) String -> RawSignature -> String
emitCore modName recFields (MkRawSignature defs datas recs) =
  let ctx = Ctx defs datas recs recFields Set.empty
      header = unlines
        [ "-- Agda Core (.agdacore)"
        , "-- Module : " <> modName
        , "-- Stats  : " <> show (length defs) <> " definitions, "
                         <> show (length datas) <> " datatypes, "
                         <> show (length recs) <> " records"
        , "-- Status : Verified by Agda Core kernel (Tier 1 + Tier 2)"
        ]
      dataSec =
        if null datas then ""
        else sectionBanner ("Datatypes (" <> show (length datas) <> ")")
               <> "\n"
               <> intercalate "\n" (zipWith (fmtDataDecl ctx) [0..] datas)
      recSec =
        if null recs then ""
        else sectionBanner ("Records (" <> show (length recs) <> ")")
               <> "\n"
               <> intercalate "\n" (zipWith (fmtRecDecl ctx) [0..] recs)
      defSec =
        sectionBanner ("Definitions (" <> show (length defs) <> ")")
          <> "\n"
          <> intercalate "\n" (zipWith (fmtDefDecl ctx) [0..] defs)
  in intercalate "\n" (filter (not . null) [header, dataSec, recSec, defSec])
