{-# OPTIONS --erasure #-}

-- Context-aware, universe-correct quotation resolving R06's
-- `rpi-sort-loss-counterexample`, plus compatibility proofs connecting
-- integrated quotation to R05's `Universe.Syntax` / `Universe.Translation`.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (primStringToList; primStringFromList)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.MetadataConsistency using (programParamCount)
open import Agda.Core.Reflection.VisibilityFidelity using (rpiSortLossTerm)
open import Agda.Core.Reflection.UniverseRaw
open import Agda.Core.Reflection.UniverseFidelity
open import Agda.Core.Reflection.Discover using (Program; dependencies; forward)
open import Agda.Core.Reflection.Universe.Syntax
open import Agda.Core.Reflection.Universe.Translation using (levelToRaw; sortToRaw; typeOkToRawTerm; typeOkToRaw)

module Agda.Core.Reflection.UniverseQuotation where

------------------------------------------------------------------------
-- 1. Universe-aware quotation context (`UQuoteContext`)

record UQuoteContext : Set where
  constructor mkUQuoteContext
  field
    uqcEnv       : QuoteEnv
    uqcParCount  : Nat → Nat
    uqcDataSorts : List RawSort
open UQuoteContext public

emptyUQuoteContext : UQuoteContext
emptyUQuoteContext = mkUQuoteContext (MkQuoteEnv [] [] [] [] []) (λ _ → zero) []

programQuoteContext : Program → UQuoteContext
programQuoteContext p =
  mkUQuoteContext
    (forward p)
    (programParamCount p)
    (map rawDataSort (rawDatas (dependencies p)))

------------------------------------------------------------------------
-- 2. Context-aware, universe-correct type and term quotation

private
  qCheckVis : R.Visibility → Either String ⊤
  qCheckVis R.visible   = Right tt
  qCheckVis R.hidden    = Right tt
  qCheckVis R.instance′ = Left "UniverseQuotation: unsupported instance argument"

  qCheckRel : R.Relevance → Either String ⊤
  qCheckRel R.relevant   = Right tt
  qCheckRel R.irrelevant = Left "UniverseQuotation: unsupported irrelevant argument"

  qCheckVisRel : R.ArgInfo → Either String ⊤
  qCheckVisRel (R.arg-info R.visible (R.modality R.relevant _)) = Right tt
  qCheckVisRel (R.arg-info R.hidden _)                          = Left "UniverseQuotation: expected visible level operand"
  qCheckVisRel (R.arg-info R.instance′ _)                       = Left "UniverseQuotation: unsupported instance argument"
  qCheckVisRel (R.arg-info R.visible (R.modality R.irrelevant _)) = Left "UniverseQuotation: unsupported irrelevant argument"

foldApps : RawTerm → List RawTerm → RawTerm
foldApps f []       = f
foldApps f (a ∷ as) = foldApps (RApp f a) as

finishDataType : UQuoteContext → RawScope → Nat → RawTerm → Either String RawType
finishDataType uqc scope i rt@(RData _ ps _) with nthMaybe i (uqcDataSorts uqc)
... | Just dSort = do
        instS ← instantiateDataSort scope ps dSort
        Right (REl instS rt)
... | Nothing = Left "UniverseQuotation: missing result sort for datatype"
finishDataType _ _ _ _ = Left "UniverseQuotation: expected datatype application"

mutual
  quoteTypeInScope : UQuoteContext → RawScope → R.Term → Either String RawType
  quoteTypeInScope _ scope (R.agda-sort s) = do
    rs ← quoteRawSort scope s
    Right (REl (rawSucSort rs) (RSort rs))
  quoteTypeInScope _ scope (R.var i []) with lookupRawScope scope i
  ... | Just (rbType s) = Right (REl s (RVar i))
  ... | Just rbLevel    = Left "UniverseQuotation: level variable used in type position"
  ... | Just rbOther    = Left "UniverseQuotation: term variable used in type position"
  ... | Nothing         = Left "UniverseQuotation: out-of-scope type variable"
  quoteTypeInScope uqc scope t@(R.def f args) with R.primQNameEquality f (quote Level)
  ... | True with args
  ...   | [] = Right (REl (RSTyp RLZero) RLevel)
  ...   | _  = Left "UniverseQuotation: Level applied to arguments"
  quoteTypeInScope uqc scope (R.def d args) | False with lookupQName d (qeDatas (uqcEnv uqc))
  ... | Just i = do
        rargs ← quoteArgsInScope uqc scope args
        rt    ← splitData i (uqcParCount uqc i) rargs
        finishDataType uqc scope i rt
  ... | Nothing with lookupQName d (qeRecs (uqcEnv uqc))
  ...   | Just i = do
          rargs ← quoteArgsInScope uqc scope args
          Right (REl (RSTyp RLZero) (RRec i rargs))
  ...   | Nothing = Left "UniverseQuotation: unknown datatype or record in type"
  quoteTypeInScope uqc scope (R.pi (R.arg info dom) (R.abs _ cod)) = do
    (_ , q) ← checkArgInfo info
    qDom ← quoteTypeInScope uqc scope dom
    qCod ← quoteTypeInScope uqc (binderForRawType qDom ∷ scope) cod
    Right (REl (rawPiSort (rawTypeSort qDom) (rawTypeSort qCod)) (RPi q qDom qCod))
  quoteTypeInScope _ _ _ = Left "UniverseQuotation: unsupported type expression"

  quoteArgsInScope : UQuoteContext → RawScope → List (R.Arg R.Term) → Either String (List RawTerm)
  quoteArgsInScope _ _ [] = Right []
  quoteArgsInScope uqc scope (R.arg (R.arg-info v (R.modality rel _)) a ∷ as) = do
    _   ← qCheckVis v
    _   ← qCheckRel rel
    ra  ← quoteTermInScope uqc scope a
    ras ← quoteArgsInScope uqc scope as
    Right (ra ∷ ras)

  quoteFieldsInScope : UQuoteContext → RawScope → Nat → List (R.Arg R.Term) → Either String (List RawTerm)
  quoteFieldsInScope uqc scope zero args = quoteArgsInScope uqc scope args
  quoteFieldsInScope uqc scope (suc k) (R.arg (R.arg-info R.hidden (R.modality R.relevant R.quantity-0)) R.unknown ∷ rest) =
    quoteFieldsInScope uqc scope k rest
  quoteFieldsInScope _ _ (suc _) _ = Left "expected a hidden erased datatype parameter placeholder"

  quoteUniversePrimInScope : UQuoteContext → RawScope → R.Name → List (R.Arg R.Term) → Either String RawTerm
  quoteUniversePrimInScope _ _ f args with R.primQNameEquality f (quote Level)
  ... | True with args
  ...   | [] = Right RLevel
  ...   | _  = Left "UniverseQuotation: Level applied to arguments"
  quoteUniversePrimInScope _ _ f args | False with R.primQNameEquality f (quote lzero)
  ... | True with args
  ...   | [] = Right RLZero
  ...   | _  = Left "UniverseQuotation: lzero applied to arguments"
  quoteUniversePrimInScope uqc scope f args | False | False with R.primQNameEquality f (quote lsuc)
  ... | True with args
  ...   | R.arg info a ∷ [] = do
          _  ← qCheckVisRel info
          ra ← quoteTermInScope uqc scope a
          Right (RLSuc ra)
  ...   | _ = Left "UniverseQuotation: lsuc expects exactly one argument"
  quoteUniversePrimInScope uqc scope f args | False | False | False with R.primQNameEquality f (quote _⊔_)
  ... | True with args
  ...   | R.arg info1 a ∷ R.arg info2 b ∷ [] = do
          _  ← qCheckVisRel info1
          _  ← qCheckVisRel info2
          ra ← quoteTermInScope uqc scope a
          rb ← quoteTermInScope uqc scope b
          Right (RLMax ra rb)
  ...   | _ = Left "UniverseQuotation: _⊔_ expects exactly two arguments"
  quoteUniversePrimInScope _ _ f _ | False | False | False | False =
    Left ("UniverseQuotation: unknown definition " ++ primStringToList (R.primShowQName f))

  quoteConLookupInScope : UQuoteContext → RawScope → R.Name → List (R.Arg R.Term) → Maybe (Nat × Nat) → Either String RawTerm
  quoteConLookupInScope uqc scope _ args (Just (dIdx , cIdx)) = do
    rargs ← quoteFieldsInScope uqc scope (uqcParCount uqc dIdx) args
    Right (RDataCon dIdx cIdx rargs)
  quoteConLookupInScope uqc scope c args Nothing with lookupQName c (qeRecCons (uqcEnv uqc))
  ... | Just i  = RRecCon i <$> quoteArgsInScope uqc scope args
  ... | Nothing = Left ("UniverseQuotation: unknown constructor " ++ primStringToList (R.primShowQName c))

  quoteDefLookupInScope : UQuoteContext → RawScope → R.Name → List (R.Arg R.Term) → Maybe Nat → Either String RawTerm
  quoteDefLookupInScope uqc scope _ args (Just dIdx) = do
    rargs ← quoteArgsInScope uqc scope args
    Right (foldApps (RDef dIdx) rargs)
  quoteDefLookupInScope uqc scope f args Nothing with lookupQName f (qeDatas (uqcEnv uqc))
  ... | Just dtIdx = do
        rargs ← quoteArgsInScope uqc scope args
        splitData dtIdx (uqcParCount uqc dtIdx) rargs
  ... | Nothing with lookupQName f (qeRecs (uqcEnv uqc))
  ...   | Just rIdx = do
          rargs ← quoteArgsInScope uqc scope args
          Right (RRec rIdx rargs)
  ...   | Nothing with lookupQName f (qeProjs (uqcEnv uqc))
  ...     | Just (rIdx , fIdx) = do
            rargs ← quoteArgsInScope uqc scope args
            case rargs of λ where
              (scrut ∷ rest) → Right (foldApps (RProj rIdx (projectionInput scrut) fIdx) rest)
              []             → Left "UniverseQuotation: unapplied record projection"
  ...     | Nothing = quoteUniversePrimInScope uqc scope f args

  quoteSortInScope : UQuoteContext → RawScope → R.Sort → Either String RawSort
  quoteSortInScope _ _ (R.lit n)     = Right (RSTyp (quoteLevelLit n))
  quoteSortInScope _ _ (R.propLit n) = Right (RSProp (quoteLevelLit n))
  quoteSortInScope _ _ (R.inf n)     = Right (RSInf n)
  quoteSortInScope uqc scope (R.set t)  = RSTyp  <$> quoteTermInScope uqc scope t
  quoteSortInScope uqc scope (R.prop t) = RSProp <$> quoteTermInScope uqc scope t
  quoteSortInScope _ _ R.unknown     = Left "UniverseQuotation: unknown sort (refusing to default to Set₀)"

  quoteTermInScope : UQuoteContext → RawScope → R.Term → Either String RawTerm
  quoteTermInScope uqc scope (R.var x args) = do
    rargs ← quoteArgsInScope uqc scope args
    Right (foldApps (RVar x) rargs)
  quoteTermInScope uqc scope (R.con c args) =
    quoteConLookupInScope uqc scope c args (lookupQName c (qeCons (uqcEnv uqc)))
  quoteTermInScope uqc scope (R.def f args) =
    quoteDefLookupInScope uqc scope f args (lookupQName f (qeDefs (uqcEnv uqc)))
  quoteTermInScope uqc scope (R.lam v (R.abs _ body)) = do
    _ ← qCheckVis v
    RLam <$> quoteTermInScope uqc (rbOther ∷ scope) body
  quoteTermInScope uqc scope (R.pi (R.arg info dom) (R.abs _ cod)) = do
    (_ , q) ← checkArgInfo info
    qDom ← quoteTypeInScope uqc scope dom
    qCod ← quoteTypeInScope uqc (binderForRawType qDom ∷ scope) cod
    Right (RPi q qDom qCod)
  quoteTermInScope uqc scope (R.agda-sort s) = RSort <$> quoteSortInScope uqc scope s
  quoteTermInScope _ _ (R.lit l) = RLit <$> quoteLit l
  quoteTermInScope _ _ (R.pat-lam _ _) = Left "UniverseQuotation: pat-lam requires elaboration to RCase"
  quoteTermInScope _ _ (R.meta _ _)    = Left "UniverseQuotation: unsolved metavariable"
  quoteTermInScope _ _ R.unknown       = Left "UniverseQuotation: unknown term"

------------------------------------------------------------------------
-- 3. Resolution of R06's `rpi-sort-loss-counterexample`

-- The exact counterexample `(A : Set) → A` that failed round-trip under
-- `Quotation.reflectTerm` now round-trips with its `Set₁` domain sort preserved!
rpi-sort-loss-resolved :
  ∀ pc →
  let emptyU = MkUnquoteEnv [] [] []
      uqc    = mkUQuoteContext (MkQuoteEnv [] [] [] [] []) pc []
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis pc emptyU emptyVisEnv [] (vPi vis vAtom vAtom) rpiSortLossTerm ≡ Right r
        × quoteTermInScope uqc [] r ≡ Right rpiSortLossTerm)
rpi-sort-loss-resolved _ =
    R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω)) (R.agda-sort (R.lit zero)))
         (R.abs (primStringFromList "_") (R.var 0 []))
  , (refl , refl)

private
  checkArgInfo-mk : ∀ v' q' →
    checkArgInfo (R.arg-info (toRVis v') (R.modality R.relevant (unquoteQty q'))) ≡ Right (v' , q')
  checkArgInfo-mk vis Q0     = refl
  checkArgInfo-mk vis QOmega = refl
  checkArgInfo-mk hid Q0     = refl
  checkArgInfo-mk hid QOmega = refl

-- General `RPi` sort-preserving quotation theorem:
-- whenever domain and codomain types quote with their true sorts `k` and `l`,
-- `quoteTermInScope` recovers `RPi q (REl k dom) (REl l cod)` without sort loss.
quoteTermInScope-RPi-sound :
  ∀ uqc scope v q rDom rCod k dom l cod →
  quoteTypeInScope uqc scope rDom ≡ Right (REl k dom) →
  quoteTypeInScope uqc (binderForRawType (REl k dom) ∷ scope) rCod ≡ Right (REl l cod) →
  quoteTermInScope uqc scope
    (R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
          (R.abs (primStringFromList "_") rCod))
    ≡ Right (RPi q (REl k dom) (REl l cod))
quoteTermInScope-RPi-sound uqc scope v q rDom rCod k dom l cod eqDom eqCod
  rewrite checkArgInfo-mk v q
  with quoteTypeInScope uqc scope rDom
... | Right _ with eqDom
...   | refl with quoteTypeInScope uqc (binderForRawType (REl k dom) ∷ scope) rCod
...     | Right _ with eqCod
...       | refl = refl

------------------------------------------------------------------------
-- 4. Full compatibility with R05's `Universe.Reconstruction` & `Universe.Translation`

open import Agda.Core.Reflection.Universe.Reconstruction using (reconstructLevel; reconstructSort; reconstructType)

-- Level expression well-formedness predicate on `RawTerm` (only the 4 level constructors).
data IsRawLevel : RawTerm → Set where
  irlVar  : ∀ {i} → IsRawLevel (RVar i)
  irlZero : IsRawLevel RLZero
  irlSuc  : ∀ {l} → IsRawLevel l → IsRawLevel (RLSuc l)
  irlMax  : ∀ {a b} → IsRawLevel a → IsRawLevel b → IsRawLevel (RLMax a b)

levelToRaw-isRawLevel : ∀ {n} (l : ULevel n) → IsRawLevel (levelToRaw l)
levelToRaw-isRawLevel (uVar _)   = irlVar
levelToRaw-isRawLevel uZero      = irlZero
levelToRaw-isRawLevel (uSuc l)   = irlSuc (levelToRaw-isRawLevel l)
levelToRaw-isRawLevel (uMax a b) = irlMax (levelToRaw-isRawLevel a) (levelToRaw-isRawLevel b)

rawMaxLevel-isRawLevel : ∀ {a b} → IsRawLevel a → IsRawLevel b → IsRawLevel (rawMaxLevel a b)
rawMaxLevel-isRawLevel irlZero       hb            = hb
rawMaxLevel-isRawLevel irlVar        irlZero       = irlVar
rawMaxLevel-isRawLevel irlVar        irlVar        = irlMax irlVar irlVar
rawMaxLevel-isRawLevel irlVar        (irlSuc hb)   = irlMax irlVar (irlSuc hb)
rawMaxLevel-isRawLevel irlVar        (irlMax b1 b2) = irlMax irlVar (irlMax b1 b2)
rawMaxLevel-isRawLevel (irlSuc ha)   irlZero       = irlSuc ha
rawMaxLevel-isRawLevel (irlSuc ha)   irlVar        = irlMax (irlSuc ha) irlVar
rawMaxLevel-isRawLevel (irlSuc ha)   (irlSuc hb)   = irlSuc (rawMaxLevel-isRawLevel ha hb)
rawMaxLevel-isRawLevel (irlSuc ha)   (irlMax b1 b2) = irlMax (irlSuc ha) (irlMax b1 b2)
rawMaxLevel-isRawLevel (irlMax a1 a2) irlZero      = irlMax a1 a2
rawMaxLevel-isRawLevel (irlMax a1 a2) irlVar       = irlMax (irlMax a1 a2) irlVar
rawMaxLevel-isRawLevel (irlMax a1 a2) (irlSuc hb)  = irlMax (irlMax a1 a2) (irlSuc hb)
rawMaxLevel-isRawLevel (irlMax a1 a2) (irlMax b1 b2) = irlMax (irlMax a1 a2) (irlMax b1 b2)

-- Semantic sort/type equivalence up to `rawMaxLevel` normalization
-- (exact syntactic equality on all term structure; semantic `evalRawLevel`
-- agreement and `IsRawLevel` on `RSTyp`/`RSProp` levels).
SortSemEq : RawSort → RawSort → Set
SortSemEq (RSTyp l1)     (RSTyp l2)     = IsRawLevel l1 × (∀ ρ → evalRawLevel ρ l1 ≡ evalRawLevel ρ l2)
SortSemEq (RSProp l1)    (RSProp l2)    = IsRawLevel l1 × (∀ ρ → evalRawLevel ρ l1 ≡ evalRawLevel ρ l2)
SortSemEq (RSInf m)      (RSInf n)      = m ≡ n
SortSemEq (RSPropInf m)  (RSPropInf n)  = m ≡ n
SortSemEq _              _              = ⊥

data TypeSemEq : RawType → RawType → Set
data TermSemEq : RawTerm → RawTerm → Set

data TypeSemEq where
  tySemEq : ∀ {s1 s2 t1 t2} → SortSemEq s1 s2 → TermSemEq t1 t2 → TypeSemEq (REl s1 t1) (REl s2 t2)

data TermSemEq where
  tmRefl : ∀ {t} → TermSemEq t t
  tmPi   : ∀ {q a1 a2 b1 b2} → TypeSemEq a1 a2 → TypeSemEq b1 b2 → TermSemEq (RPi q a1 b1) (RPi q a2 b2)

sortSemEq-uSort : ∀ {n} (s : USort n) → SortSemEq (sortToRaw s) (sortToRaw s)
sortSemEq-uSort (uSet l)     = levelToRaw-isRawLevel l , (λ _ → refl)
sortSemEq-uSort (uProp l)    = levelToRaw-isRawLevel l , (λ _ → refl)
sortSemEq-uSort (uInf _)     = refl
sortSemEq-uSort (uPropInf _) = refl

sortSemEq-suc : ∀ {s1 s2} → SortSemEq s1 s2 → SortSemEq (rawSucSort s1) (rawSucSort s2)
sortSemEq-suc {RSTyp _}     {RSTyp _}     (hl , eq) = irlSuc hl , (λ ρ → cong suc (eq ρ))
sortSemEq-suc {RSProp _}    {RSProp _}    (hl , eq) = irlSuc hl , (λ ρ → cong suc (eq ρ))
sortSemEq-suc {RSInf _}     {RSInf _}     eq        = cong suc eq
sortSemEq-suc {RSPropInf _} {RSPropInf _} eq        = cong suc eq

-- `quoteRawLevel` on R05's `reconstructLevel` agrees identically with `levelToRaw`!
quoteRawLevel-reconstructLevel :
  ∀ {n} {Γ : UCtx n} {l : ULevel n} →
  LevelOk Γ l →
  quoteRawLevel (ctxToRaw Γ) (reconstructLevel l) ≡ Right (levelToRaw l)
quoteRawLevel-reconstructLevel {Γ = Γ} (lokVar {i} eq)
  rewrite lookupRawScope-ctxToRaw Γ i | eq = refl
quoteRawLevel-reconstructLevel lokZero = refl
quoteRawLevel-reconstructLevel (lokSuc p) rewrite quoteRawLevel-reconstructLevel p = refl
quoteRawLevel-reconstructLevel (lokMax pa pb)
  rewrite quoteRawLevel-reconstructLevel pa | quoteRawLevel-reconstructLevel pb = refl

-- `quoteRawSort` on R05's `reconstructSort` agrees identically with `sortToRaw`!
quoteRawSort-reconstructSort :
  ∀ {n} {Γ : UCtx n} {s : USort n} {rs} →
  SortOk Γ s →
  reconstructSort s ≡ Right rs →
  quoteRawSort (ctxToRaw Γ) rs ≡ Right (sortToRaw s)
quoteRawSort-reconstructSort (sokSet p)  refl rewrite quoteRawLevel-reconstructLevel p = refl
quoteRawSort-reconstructSort (sokProp p) refl rewrite quoteRawLevel-reconstructLevel p = refl
quoteRawSort-reconstructSort sokInf      refl = refl
quoteRawSort-reconstructSort sokPropInf  ()

private
  max-0-l : ∀ m → max zero m ≡ m
  max-0-l zero    = refl
  max-0-l (suc _) = refl

  max-0-r : ∀ m → max m zero ≡ m
  max-0-r zero    = refl
  max-0-r (suc _) = refl

  max-s : ∀ m n → max (suc m) (suc n) ≡ suc (max m n)
  max-s zero    zero    = refl
  max-s zero    (suc _) = refl
  max-s (suc _) zero    = refl
  max-s (suc m) (suc n) = cong suc (max-s m n)

  rawMaxLevel-eval :
    ∀ {a b} → IsRawLevel a → IsRawLevel b →
    ∀ ρ → evalRawLevel ρ (rawMaxLevel a b) ≡ max (evalRawLevel ρ a) (evalRawLevel ρ b)
  rawMaxLevel-eval irlZero         _              ρ = sym (max-0-l _)
  rawMaxLevel-eval irlVar          irlZero        ρ = sym (max-0-r _)
  rawMaxLevel-eval irlVar          irlVar         _ = refl
  rawMaxLevel-eval irlVar          (irlSuc _)     _ = refl
  rawMaxLevel-eval irlVar          (irlMax _ _)   _ = refl
  rawMaxLevel-eval (irlSuc _)      irlZero        ρ = sym (max-0-r _)
  rawMaxLevel-eval (irlSuc _)      irlVar         _ = refl
  rawMaxLevel-eval {RLSuc a} {RLSuc b} (irlSuc ha) (irlSuc hb) ρ =
    trans (cong suc (rawMaxLevel-eval ha hb ρ)) (sym (max-s (evalRawLevel ρ a) (evalRawLevel ρ b)))
  rawMaxLevel-eval (irlSuc _)      (irlMax _ _)   _ = refl
  rawMaxLevel-eval (irlMax _ _)    irlZero        ρ = sym (max-0-r _)
  rawMaxLevel-eval (irlMax _ _)    irlVar         _ = refl
  rawMaxLevel-eval (irlMax _ _)    (irlSuc _)     _ = refl
  rawMaxLevel-eval (irlMax _ _)    (irlMax _ _)   _ = refl

  rawMaxLevel-sem :
    ∀ {l1 l2 r1 r2} →
    IsRawLevel l1 × (∀ ρ → evalRawLevel ρ l1 ≡ evalRawLevel ρ r1) →
    IsRawLevel l2 × (∀ ρ → evalRawLevel ρ l2 ≡ evalRawLevel ρ r2) →
    IsRawLevel (rawMaxLevel l1 l2) × (∀ ρ → evalRawLevel ρ (rawMaxLevel l1 l2) ≡ max (evalRawLevel ρ r1) (evalRawLevel ρ r2))
  rawMaxLevel-sem (h1 , e1) (h2 , e2) =
    rawMaxLevel-isRawLevel h1 h2 ,
    (λ ρ → trans (rawMaxLevel-eval h1 h2 ρ) (cong₂ max (e1 ρ) (e2 ρ)))

-- Compatibility of `rawFunSort` with R05's `uFunSort` under `SortSemEq`.
rawFunSort-sem :
  ∀ {n} {k1 l1 : RawSort} (k2 l2 : USort n) →
  SortSemEq k1 (sortToRaw k2) →
  SortSemEq l1 (sortToRaw l2) →
  SortSemEq (rawFunSort k1 l1) (sortToRaw (uFunSort k2 l2))
rawFunSort-sem {k1 = RSTyp _}     {RSTyp _}     (uSet a)     (uSet b)     ek el = rawMaxLevel-sem {r1 = levelToRaw a} {r2 = levelToRaw b} ek el
rawFunSort-sem {k1 = RSProp _}    {RSTyp _}     (uProp a)    (uSet b)     ek el = rawMaxLevel-sem {r1 = levelToRaw a} {r2 = levelToRaw b} ek el
rawFunSort-sem {k1 = RSTyp _}     {RSProp _}    (uSet a)     (uProp b)    ek el = rawMaxLevel-sem {r1 = levelToRaw a} {r2 = levelToRaw b} ek el
rawFunSort-sem {k1 = RSProp _}    {RSProp _}    (uProp a)    (uProp b)    ek el = rawMaxLevel-sem {r1 = levelToRaw a} {r2 = levelToRaw b} ek el
rawFunSort-sem {k1 = RSInf _}     {RSInf _}     (uInf _)     (uInf _)     ek el = cong₂ max ek el
rawFunSort-sem {k1 = RSPropInf _} {RSInf _}     (uPropInf _) (uInf _)     ek el = cong₂ max ek el
rawFunSort-sem {k1 = RSInf _}     {RSPropInf _} (uInf _)     (uPropInf _) ek el = cong₂ max ek el
rawFunSort-sem {k1 = RSPropInf _} {RSPropInf _} (uPropInf _) (uPropInf _) ek el = cong₂ max ek el
rawFunSort-sem {k1 = RSInf _}     {RSTyp _}     (uInf _)     (uSet _)     ek _  = ek
rawFunSort-sem {k1 = RSInf _}     {RSProp _}    (uInf _)     (uProp _)    ek _  = ek
rawFunSort-sem {k1 = RSPropInf _} {RSTyp _}     (uPropInf _) (uSet _)     ek _  = ek
rawFunSort-sem {k1 = RSPropInf _} {RSProp _}    (uPropInf _) (uProp _)    ek _  = ek
rawFunSort-sem {k1 = RSTyp _}     {RSInf _}     (uSet _)     (uInf _)     _  el = el
rawFunSort-sem {k1 = RSProp _}    {RSInf _}     (uProp _)    (uInf _)     _  el = el
rawFunSort-sem {k1 = RSTyp _}     {RSPropInf _} (uSet _)     (uPropInf _) _  el = el
rawFunSort-sem {k1 = RSProp _}    {RSPropInf _} (uProp _)    (uPropInf _) _  el = el

private
  extEnv : (Nat → Nat) → Nat → Nat → Nat
  extEnv _ v zero    = v
  extEnv ρ _ (suc i) = ρ i

  strengthenRawLevel-eval :
    ∀ {l l'} → IsRawLevel l → strengthenRawLevel l ≡ Just l' →
    IsRawLevel l' × (∀ ρ v → evalRawLevel (extEnv ρ v) l ≡ evalRawLevel ρ l')
  strengthenRawLevel-eval {RVar zero}    irlVar ()
  strengthenRawLevel-eval {RVar (suc _)} irlVar refl = irlVar , (λ _ _ → refl)
  strengthenRawLevel-eval {RLZero}       irlZero refl = irlZero , (λ _ _ → refl)
  strengthenRawLevel-eval {RLSuc a} (irlSuc ha) eq with strengthenRawLevel a in eqA
  ... | Just a' with eq
  ...   | refl with strengthenRawLevel-eval ha eqA
  ...     | ha' , ev = irlSuc ha' , (λ ρ v → cong suc (ev ρ v))
  strengthenRawLevel-eval {RLMax a b} (irlMax ha hb) eq
    with strengthenRawLevel a in eqA | strengthenRawLevel b in eqB
  ... | Just a' | Just b' with eq
  ...   | refl with strengthenRawLevel-eval ha eqA | strengthenRawLevel-eval hb eqB
  ...     | (ha' , eva) | (hb' , evb) = irlMax ha' hb' , (λ ρ v → cong₂ max (eva ρ v) (evb ρ v))

  data _≤ℕ_ : Nat → Nat → Set where
    z≤n : ∀ {n} → zero ≤ℕ n
    s≤s : ∀ {m n} → m ≤ℕ n → suc m ≤ℕ suc n

  ≤-refl : ∀ {n} → n ≤ℕ n
  ≤-refl {zero}  = z≤n
  ≤-refl {suc n} = s≤s ≤-refl

  ≤-suc : ∀ {m n} → m ≤ℕ n → m ≤ℕ suc n
  ≤-suc z≤n     = z≤n
  ≤-suc (s≤s p) = s≤s (≤-suc p)

  ≤-max-l : ∀ {m n k} → k ≤ℕ m → k ≤ℕ max m n
  ≤-max-l {zero}  {_}     z≤n     = z≤n
  ≤-max-l {suc _} {zero}  p       = p
  ≤-max-l {suc _} {suc _} z≤n     = z≤n
  ≤-max-l {suc _} {suc _} (s≤s p) = s≤s (≤-max-l p)

  ≤-max-r : ∀ {m n k} → k ≤ℕ n → k ≤ℕ max m n
  ≤-max-r {zero}  {_}     p       = p
  ≤-max-r {suc _} {zero}  z≤n     = z≤n
  ≤-max-r {suc _} {suc _} z≤n     = z≤n
  ≤-max-r {suc _} {suc _} (s≤s p) = s≤s (≤-max-r p)

  ¬s≤self : ∀ {n} → suc n ≤ℕ n → ⊥
  ¬s≤self (s≤s p) = ¬s≤self p

  unstrengthenable-ge-v :
    ∀ {n} (l : ULevel (suc n)) → uStrengthenLevel l ≡ Nothing →
    ∀ ρ v → v ≤ℕ evalRawLevel (extEnv ρ v) (levelToRaw l)
  unstrengthenable-ge-v (uVar iz) _ _ _ = ≤-refl
  unstrengthenable-ge-v (uVar (is _)) ()
  unstrengthenable-ge-v uZero ()
  unstrengthenable-ge-v (uSuc l) eq ρ v with uStrengthenLevel l in eqL
  ... | Nothing = ≤-suc (unstrengthenable-ge-v l eqL ρ v)
  unstrengthenable-ge-v (uMax a b) eq ρ v
    with uStrengthenLevel a in eqA | uStrengthenLevel b in eqB
  ... | Nothing | _       = ≤-max-l (unstrengthenable-ge-v a eqA ρ v)
  ... | Just _  | Nothing = ≤-max-r (unstrengthenable-ge-v b eqB ρ v)

  raw-unstrengthenable-ge-v :
    ∀ {l} → IsRawLevel l → strengthenRawLevel l ≡ Nothing →
    ∀ ρ v → v ≤ℕ evalRawLevel (extEnv ρ v) l
  raw-unstrengthenable-ge-v {RVar zero}    irlVar _ _ _ = ≤-refl
  raw-unstrengthenable-ge-v {RVar (suc _)} irlVar ()
  raw-unstrengthenable-ge-v {RLZero}       irlZero ()
  raw-unstrengthenable-ge-v {RLSuc a} (irlSuc ha) eq ρ v with strengthenRawLevel a in eqA
  ... | Nothing = ≤-suc (raw-unstrengthenable-ge-v ha eqA ρ v)
  raw-unstrengthenable-ge-v {RLMax a b} (irlMax ha hb) eq ρ v
    with strengthenRawLevel a in eqA | strengthenRawLevel b in eqB
  ... | Nothing | _       = ≤-max-l (raw-unstrengthenable-ge-v ha eqA ρ v)
  ... | Just _  | Nothing = ≤-max-r (raw-unstrengthenable-ge-v hb eqB ρ v)

  uStrengthenLevel-eval :
    ∀ {n} (l : ULevel (suc n)) {l'} → uStrengthenLevel l ≡ Just l' →
    ∀ ρ v → evalRawLevel (extEnv ρ v) (levelToRaw l) ≡ evalRawLevel ρ (levelToRaw l')
  uStrengthenLevel-eval (uVar iz)     ()
  uStrengthenLevel-eval (uVar (is _)) refl _ _ = refl
  uStrengthenLevel-eval uZero         refl _ _ = refl
  uStrengthenLevel-eval (uSuc l) eq ρ v with uStrengthenLevel l in eqL
  ... | Just _ with eq
  ...   | refl = cong suc (uStrengthenLevel-eval l eqL ρ v)
  uStrengthenLevel-eval (uMax a b) eq ρ v
    with uStrengthenLevel a in eqA | uStrengthenLevel b in eqB
  ... | Just _ | Just _ with eq
  ...   | refl = cong₂ max (uStrengthenLevel-eval a eqA ρ v) (uStrengthenLevel-eval b eqB ρ v)

-- Compatibility of `rawPiSort` with R05's `uPiSort` under `SortSemEq`
-- (handles both non-dependent strengthening and dependent `Setω`/`Propω` promotion!).
rawPiSort-sem :
  ∀ {n} {k1 l1 : RawSort} (k2 : USort n) (l2 : USort (suc n)) →
  SortSemEq k1 (sortToRaw k2) →
  SortSemEq l1 (sortToRaw l2) →
  SortSemEq (rawPiSort k1 l1) (sortToRaw (uPiSort k2 l2))
rawPiSort-sem {k1 = k1} {l1 = RSTyp a} k2 (uSet b) ek (ha , eq)
  with strengthenRawLevel a in eqA | uStrengthenLevel b in eqB
... | Just a' | Just b' =
      let (ha' , eva) = strengthenRawLevel-eval ha eqA
      in rawFunSort-sem k2 (uSet b') ek
           (ha' , λ ρ → trans (sym (eva ρ zero)) (trans (eq (extEnv ρ zero)) (uStrengthenLevel-eval b eqB ρ zero)))
... | Nothing | Nothing = rawFunSort-sem k2 (uInf 0) ek refl
... | Just a' | Nothing =
      let (_ , eva) = strengthenRawLevel-eval ha eqA
          ρ₀ : Nat → Nat
          ρ₀ _ = zero
          v = suc (evalRawLevel ρ₀ a')
          h1 : v ≤ℕ evalRawLevel (extEnv ρ₀ v) (levelToRaw b)
          h1 = unstrengthenable-ge-v b eqB ρ₀ v
          h2 : evalRawLevel (extEnv ρ₀ v) (levelToRaw b) ≡ evalRawLevel ρ₀ a'
          h2 = trans (sym (eq (extEnv ρ₀ v))) (eva ρ₀ v)
      in case ¬s≤self (subst0 (v ≤ℕ_) h2 h1) of λ ()
... | Nothing | Just b' =
      let ρ₀ : Nat → Nat
          ρ₀ _ = zero
          v = suc (evalRawLevel ρ₀ (levelToRaw b'))
          h1 : v ≤ℕ evalRawLevel (extEnv ρ₀ v) a
          h1 = raw-unstrengthenable-ge-v ha eqA ρ₀ v
          h2 : evalRawLevel (extEnv ρ₀ v) a ≡ evalRawLevel ρ₀ (levelToRaw b')
          h2 = trans (eq (extEnv ρ₀ v)) (uStrengthenLevel-eval b eqB ρ₀ v)
      in case ¬s≤self (subst0 (v ≤ℕ_) h2 h1) of λ ()
rawPiSort-sem {k1 = k1} {l1 = RSProp a} k2 (uProp b) ek (ha , eq)
  with strengthenRawLevel a in eqA | uStrengthenLevel b in eqB
... | Just a' | Just b' =
      let (ha' , eva) = strengthenRawLevel-eval ha eqA
      in rawFunSort-sem k2 (uProp b') ek
           (ha' , λ ρ → trans (sym (eva ρ zero)) (trans (eq (extEnv ρ zero)) (uStrengthenLevel-eval b eqB ρ zero)))
... | Nothing | Nothing = rawFunSort-sem k2 (uPropInf 0) ek refl
... | Just a' | Nothing =
      let (_ , eva) = strengthenRawLevel-eval ha eqA
          ρ₀ : Nat → Nat
          ρ₀ _ = zero
          v = suc (evalRawLevel ρ₀ a')
          h1 : v ≤ℕ evalRawLevel (extEnv ρ₀ v) (levelToRaw b)
          h1 = unstrengthenable-ge-v b eqB ρ₀ v
          h2 : evalRawLevel (extEnv ρ₀ v) (levelToRaw b) ≡ evalRawLevel ρ₀ a'
          h2 = trans (sym (eq (extEnv ρ₀ v))) (eva ρ₀ v)
      in case ¬s≤self (subst0 (v ≤ℕ_) h2 h1) of λ ()
... | Nothing | Just b' =
      let ρ₀ : Nat → Nat
          ρ₀ _ = zero
          v = suc (evalRawLevel ρ₀ (levelToRaw b'))
          h1 : v ≤ℕ evalRawLevel (extEnv ρ₀ v) a
          h1 = raw-unstrengthenable-ge-v ha eqA ρ₀ v
          h2 : evalRawLevel (extEnv ρ₀ v) a ≡ evalRawLevel ρ₀ (levelToRaw b')
          h2 = trans (eq (extEnv ρ₀ v)) (uStrengthenLevel-eval b eqB ρ₀ v)
      in case ¬s≤self (subst0 (v ≤ℕ_) h2 h1) of λ ()
rawPiSort-sem {k1 = k1} {l1 = RSInf _}     k2 (uInf _)     ek el = rawFunSort-sem k2 (uInf _) ek el
rawPiSort-sem {k1 = k1} {l1 = RSPropInf _} k2 (uPropInf _) ek el = rawFunSort-sem k2 (uPropInf _) ek el

private
  visToVis : Agda.Core.Reflection.Universe.Syntax.Vis → Agda.Core.Reflection.Visibility.Vis
  visToVis uVis = vis
  visToVis uHid = hid

  checkArgInfo-u : ∀ v q →
    checkArgInfo (R.arg-info (Agda.Core.Reflection.Universe.Reconstruction.toRVis v)
                   (R.modality R.relevant (Agda.Core.Reflection.Universe.Reconstruction.toRQty q)))
      ≡ Right (visToVis v , q)
  checkArgInfo-u uVis Q0     = refl
  checkArgInfo-u uVis QOmega = refl
  checkArgInfo-u uHid Q0     = refl
  checkArgInfo-u uHid QOmega = refl

-- Main R05 type-translation compatibility theorem:
-- for every `d : TypeOk Γ A s` on the entire signature-independent fragment
-- (`tokLevel`, `tokSort`, `tokTVar`, `tokPi`), if `reconstructType renv A ≡ Right rA`,
-- then `quoteTypeInScope uqc (ctxToRaw Γ) rA` succeeds with a `RawType` that is
-- `TypeSemEq` to `typeOkToRaw d` and produces the exact same `binderForRawType`.
quoteTypeInScope-R05-compat :
  ∀ {n} {Γ : UCtx n} {A : UType n} {s : USort n}
  (uqc : UQuoteContext) (renv : Agda.Core.Reflection.Universe.Reconstruction.UReconEnv)
  (d : TypeOk Γ A s) {rA : R.Term} →
  reconstructType renv A ≡ Right rA →
  Σ[ qt ∈ RawType ]
    (quoteTypeInScope uqc (ctxToRaw Γ) rA ≡ Right qt
     × (TypeSemEq qt (typeOkToRaw d)
        × binderForRawType qt ≡ binderToRaw (binderFor A)))
quoteTypeInScope-R05-compat _ _ tokLevel refl =
  REl (RSTyp RLZero) RLevel , (refl , tySemEq (irlZero , λ _ → refl) tmRefl , refl)
quoteTypeInScope-R05-compat _ _ (tokSort {s} sOk) eq
  with reconstructSort s in eqS
... | Right rs with eq
...   | refl
      rewrite quoteRawSort-reconstructSort sOk eqS | rawSucSort-compat s =
        REl (sortToRaw (uSucSort s)) (RSort (sortToRaw s)) ,
        (refl , tySemEq (sortSemEq-uSort (uSucSort s)) tmRefl , refl)
quoteTypeInScope-R05-compat {Γ = Γ} _ _ (tokTVar {i} {s} eq) refl
  rewrite lookupRawScope-ctxToRaw Γ i | eq =
    REl (sortToRaw s) (RVar (ixToNat i)) ,
    (refl , (tySemEq (sortSemEq-uSort s) tmRefl , refl))
quoteTypeInScope-R05-compat uqc renv (tokPi {v} {q} {A} {B} {k} {l} _ _ dA dB) eq
  with reconstructType renv A in eqA | reconstructType renv B in eqB
... | Right rA | Right rB with eq
...   | refl with quoteTypeInScope-R05-compat uqc renv dA eqA
...     | (REl k1 t1 , eqQA , tySemEq ek et1 , bEq)
        with quoteTypeInScope-R05-compat uqc renv dB eqB
...       | (REl l1 t2 , eqQB , tySemEq el et2 , _)
          rewrite checkArgInfo-u v q | eqQA | bEq | eqQB =
            REl (rawPiSort k1 l1) (RPi q (REl k1 t1) (REl l1 t2)) ,
            (refl ,
             tySemEq (rawPiSort-sem k l ek el) (tmPi (tySemEq ek et1) (tySemEq el et2)) ,
             refl)
