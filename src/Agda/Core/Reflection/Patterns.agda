{-# OPTIONS --erasure #-}

-- Split disjoint constructor patterns. Core retains the original
-- scrutinees in scope and binds fresh fields at every branch.
import Agda.Builtin.Reflection as R
open import Agda.Builtin.Sigma using () renaming (snd to telArg)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility

module Agda.Core.Reflection.Patterns where

len : ∀ {A : Set} → List A → Nat
len [] = 0
len (_ ∷ xs) = suc (len xs)

-- Rename variables in expressions and small types. Encountering a case
-- here would need the branch telescopes, so reject it explicitly.
mutual
  rename : (Nat → Either String Nat) → RawTerm → Either String RawTerm
  rename f (RVar i) = RVar <$> f i
  rename f (RApp t u) = RApp <$> rename f t <*> rename f u
  rename f (RLam t) = RLam <$> rename (lift f) t
  rename f (RProj i t j) = (λ u → RProj i u j) <$> rename f t
  rename f (RData d ps ix) = RData d <$> many f ps <*> many f ix
  rename f (RDataCon d c ts) = RDataCon d c <$> many f ts
  rename f (RRec d ps) = RRec d <$> many f ps
  rename f (RRecCon d ts) = RRecCon d <$> many f ts
  rename f (RAnn t a) = RAnn <$> rename f t <*> renameTy f a
  rename f (RPi q a b) = RPi q <$> renameTy f a <*> renameTy (lift f) b
  rename f (RLet t b) = RLet <$> rename f t <*> rename (lift f) b
  rename f (RCase _ _ _ _) = Left "expected a clause leaf"
  rename f (RSort s) = RSort <$> renameSort f s
  rename f (RLSuc t) = RLSuc <$> rename f t
  rename f (RLMax u v) = RLMax <$> rename f u <*> rename f v
  rename _ t = Right t

  renameSort : (Nat → Either String Nat) → RawSort → Either String RawSort
  renameSort f (RSTyp l)     = RSTyp <$> rename f l
  renameSort f (RSProp l)    = RSProp <$> rename f l
  renameSort f (RSSSet l)    = RSSSet <$> rename f l
  renameSort _ (RSInf n)     = Right (RSInf n)
  renameSort _ (RSPropInf n) = Right (RSPropInf n)
  renameSort _ (RSSSetInf n) = Right (RSSSetInf n)

  lift : (Nat → Either String Nat) → Nat → Either String Nat
  lift f zero = Right 0
  lift f (suc n) = suc <$> f n

  many : (Nat → Either String Nat) → List RawTerm → Either String (List RawTerm)
  many _ [] = Right []
  many f (x ∷ xs) = _∷_ <$> rename f x <*> many f xs

  renameTy : (Nat → Either String Nat) → RawType → Either String RawType
  renameTy f (REl s t) = REl <$> renameSort f s <*> rename f t

private
  Pats = List (R.Arg R.Pattern)
  Slots = List (Nat × R.Pattern)

  mutual
    checkPat : R.Pattern → Either String ⊤
    checkPat (R.con _ args) = checkPats args
    checkPat _              = Right tt

    checkPats : Pats → Either String ⊤
    checkPats [] = Right tt
    checkPats (R.arg info p ∷ ps) = do
      _ ← checkArgInfo info
      _ ← checkPat p
      checkPats ps

  patternSlots : Pats → Slots
  patternSlots [] = []
  patternSlots (R.arg _ p ∷ ps) = (len ps , p) ∷ patternSlots ps

  record Row : Set where
    constructor row
    field
      slots : Slots
      rhs : R.Term
  open Row

  mutual
    cost : R.Pattern → Nat
    cost (R.con _ ps) = suc (costs ps)
    cost _ = 0
    costs : Pats → Nat
    costs [] = 0
    costs (R.arg _ p ∷ ps) = cost p + costs ps

  rows : Nat → List R.Clause → Either String (Nat × List Row)
  rows _ [] = Right (0 , [])
  rows n (R.clause tel ps t ∷ rest) = do
    if n == len ps then Right tt else Left "inconsistent clause arity"
    _ ← checkPats ps
    (k , rs) ← rows n rest
    Right (costs ps + k , row (patternSlots ps) t ∷ rs)
  rows _ _ = Left "unsupported explicit absurd clause"

  findVar : Slots → Nat → Either String Nat
  findVar [] _ = Left "unbound pattern variable"
  findVar ((i , R.var j) ∷ ps) x = if x == j then Right i else findVar ps x
  findVar (_ ∷ ps) x = findVar ps x

  splitAtVar : QuoteEnv → Slots → Either String (Maybe (Nat × Nat))
  splitAtVar _ [] = Right Nothing
  splitAtVar env ((_ , R.var _) ∷ ps) = splitAtVar env ps
  -- Already elaborated dot patterns bind no variable and request no split.
  splitAtVar env ((_ , R.dot _) ∷ ps) = splitAtVar env ps
  splitAtVar env ((i , R.con c _) ∷ ps) with lookupQName c (qeCons env)
  ... | Just (d , _) = Right (Just (i , d))
  ... | Nothing = Left "nested record pattern or unknown constructor"
  splitAtVar _ _ = Left "unsupported literal or projection pattern"

  removeSlot : Nat → Slots → Either String (R.Pattern × Slots)
  removeSlot _ [] = Left "missing pattern column"
  removeSlot i ((j , p) ∷ ps) =
    if i == j then Right (p , ps)
    else (λ q → fst q , ((j , p) ∷ snd q)) <$> removeSlot i ps

  selectRows : QuoteEnv → Nat → Nat → Nat → Nat → List Row → Either String (List Row)
  selectRows _ _ _ _ _ [] = Right []
  selectRows env i d j n (row ps t ∷ rs) = do
    (p , others) ← removeSlot i ps
    tailRows ← selectRows env i d j n rs
    case p of λ where
      (R.con c args) → case lookupQName c (qeCons env) of λ where
        Nothing → Left "unknown constructor in pattern"
        (Just (d′ , j′)) →
          if not (d == d′) then Left "mixed datatype column"
          else if not (j == j′) then Right tailRows
          else if n == len args then
            Right (row (patternSlots args ++ map (λ q → (n + fst q) , snd q) others) t ∷ tailRows)
          else Left "constructor pattern field count mismatch"
      _ → Left "overlapping or catch-all pattern column"

  remainder : Nat → RawType → Either String RawType
  remainder zero a = Right a
  remainder (suc n) (REl _ (RPi _ _ b)) = remainder n b
  remainder _ _ = Left "clause arity exceeds function type"

  lambdas : Nat → RawTerm → RawTerm
  lambdas zero t = t
  lambdas (suc n) t = RLam (lambdas n t)

module Compiler (env : QuoteEnv) (ds : List RawDataEntry) (pc : Nat → Nat) where
  private
    mutual
      tree : Nat → RawType → List Row → Either String RawTerm
      tree _ _ [] = Left "missing branch"
      tree zero _ (_ ∷ _) = Left "pattern split budget exhausted"
      tree (suc k) a rs@(r ∷ rest) = do
        pivot ← splitAtVar env (slots r)
        case pivot of λ where
          Nothing → case rest of λ where
            [] → Quotation.reflectTerm pc env (rhs r) >>= rename (findVar (slots r))
            _ → Left "overlapping clauses"
          (Just (i , d)) → case nthMaybe d ds of λ where
            Nothing → Left "missing datatype for pattern"
            (Just dat) → do
              let n = len (rawDataIxs dat)
              motive ← renameTy (λ j → Right (if i == j then 0 else suc (n + j))) a
              bs ← branches k a rs i d n 0 (rawDataCons dat)
              Right (RCase d (RVar i) bs motive)

      branches : Nat → RawType → List Row → Nat → Nat → Nat → Nat → List RawConEntry →
        Either String (List RawBranch)
      branches _ _ _ _ _ _ _ [] = Right []
      branches k a rs i d n j (c ∷ cs) = do
        let ar = len (rawConFields c)
        chosen ← selectRows env i d j ar rs
        br ← case chosen of λ where
          [] → if n == 0 then Left "missing constructor pattern" else Right (RBAbsurd j)
          (_ ∷ _) → do
            shifted ← renameTy (λ x → Right (ar + x)) a
            RBBranch j <$> tree k shifted chosen
        rest ← branches k a rs i d n (suc j) cs
        Right (br ∷ rest)

  compile : RawType → List R.Clause → Either String RawTerm
  compile ty cs@(R.clause _ ps _ ∷ _) = do
    let n = len ps
    (k , rs) ← rows n cs
    a ← remainder n ty
    lambdas n <$> tree (suc k) a rs
  compile _ _ = Left "expected nonempty function clauses"

-- Follow the original clause's path through a translated tree. Translate
-- field indices back to native telescope indices before elaboration.
private
  native : List R.Pattern → Nat → Either String Nat
  native ps i with nthMaybe i ps
  ... | Just (R.var j) = Right j
  ... | _ = Left "generated leaf references a scrutinee without a native binder"

  follow : QuoteEnv → Nat → List R.Pattern → RawTerm → Either String RawTerm
  follow _ zero _ _ = Left "case tree exceeds source pattern depth"
  follow env (suc k) ps (RCase d (RVar i) bs _) with nthMaybe i ps
  ... | Just (R.con c args) with lookupQName c (qeCons env)
  ...   | Just (d′ , j) with nthMaybe j bs
  ...     | Just (RBBranch j′ t) =
    if (d == d′) && (j == j′) then follow env k (reverse (map unArg args) ++ ps) t
    else Left "case and source constructor disagree"
  ...     | _ = Left "missing ordinary branch"
  follow env (suc k) ps (RCase d (RVar i) bs _) | Just (R.con c args) | Nothing =
    Left "unknown constructor in native clause"
  follow env (suc k) ps (RCase d (RVar i) bs _) | _ = Left "case split differs from native pattern"
  follow _ (suc _) ps t = rename (native ps) t

  strip : Nat → RawTerm → Either String RawTerm
  strip zero t = Right t
  strip (suc k) (RLam t) = strip k t
  strip (suc _) _ = Left "expected a lambda for each pattern"

hasSplit : RawTerm → Bool
hasSplit (RLam t) = hasSplit t
hasSplit (RCase _ _ _ _) = True
hasSplit _ = False

rebuild : QuoteEnv → UnquoteEnv → List R.Clause → RawTerm → Either String (List R.Clause)
rebuild _ _ [] _ = Right []
rebuild env inv (R.clause tel ps _ ∷ cs) t = do
  b ← strip (len ps) t
  leaf ← follow env (suc (costs ps)) (reverse (map unArg ps)) b
  u ← unquoteRawTerm inv leaf
  rest ← rebuild env inv cs t
  Right (R.clause tel ps u ∷ rest)
rebuild _ _ _ _ = Left "unsupported native absurd clause"

private
  dropVis : Nat → VisType → VisType
  dropVis zero vt = vt
  dropVis (suc n) (vPi _ _ cod) = dropVis n cod
  dropVis (suc _) vAtom = vAtom

rebuildWithVis : QuoteEnv → UnquoteEnv → VisEnv → VisType → List R.Clause → RawTerm
               → Either String (List R.Clause)
rebuildWithVis _ _ _ _ [] _ = Right []
rebuildWithVis env inv vEnv fnVis (R.clause tel ps _ ∷ cs) t = do
  b ← strip (len ps) t
  leaf ← follow env (suc (costs ps)) (reverse (map unArg ps)) b
  ctx ← extractVisCtx (reverse (map telArg tel))
  u ← unquoteForInstall inv vEnv ctx (dropVis (len ps) fnVis) leaf
  rest ← rebuildWithVis env inv vEnv fnVis cs t
  Right (R.clause tel ps u ∷ rest)
rebuildWithVis _ _ _ _ _ _ = Left "unsupported native absurd clause"
