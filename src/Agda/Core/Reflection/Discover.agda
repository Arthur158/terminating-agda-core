{-# OPTIONS --erasure #-}

-- Discover the closed fragment first, then assign indices and translate.
-- Reserve each name before following its references, including self calls.
import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (primStringFromList; primStringToList)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Checked using (extendWith)

module Agda.Core.Reflection.Discover where

record Program : Set where
  constructor program
  field
    dependencies : RawSignature
    entry : RawDefEntry
    forward : QuoteEnv
    backward : UnquoteEnv
open Program public

whole : Program → RawSignature
whole p = extendWith (dependencies p) (entry p)

label : R.Name → String
label n = primStringToList (R.primShowQName n)

private
  record Fun : Set where
    constructor fn
    field
      key : R.Name
      typ : R.Term
      clauses : List R.Clause
  open Fun

  Con = R.Name × R.Term
  DataDecl = R.Name × List Con

  record RecDecl : Set where
    constructor rec-decl
    field
      typeName constructorName : R.Name
      constructorType : R.Term
      projections : List R.Name
  open RecDecl

  record State : Set where
    constructor state
    field
      seen : List (R.Name × ⊤)
      functions : List Fun
      datatypes : List DataDecl
      records : List RecDecl
  open State

  refs : List R.Clause → List R.Name
  refs [] = []
  refs (R.clause _ _ t ∷ cs) = collectTermRefs t ++ refs cs
  refs (R.absurd-clause _ _ ∷ cs) = refs cs

  stop : ∀ {A : Set} → R.Name → String → R.TC A
  stop n msg = R.typeError (R.nameErr n ∷ R.strErr (primStringFromList (" : " ++ msg)) ∷ [])

  conTypes : List R.Name → R.TC (List Con)
  conTypes [] = R.returnTC []
  conTypes (c ∷ cs) = R.bindTC (R.getDefinition c) λ where
    (R.data-cons _ R.quantity-ω) → R.bindTC (R.getType c) λ t →
      R.bindTC (conTypes cs) λ ts → R.returnTC ((c , t) ∷ ts)
    _ → stop c "expected an ordinary, non-erased constructor"

  conRefs : List Con → List R.Name
  conRefs [] = []
  conRefs ((_ , t) ∷ ts) = collectTermRefs t ++ conRefs ts

  walk : Nat → State → List R.Name → R.TC State
  walk _ st [] = R.returnTC st
  walk zero _ (n ∷ _) = stop n "dependency traversal budget exhausted"
  walk (suc k) st@(state visited fs ds rs) (n ∷ rest) with lookupQName n visited
  ... | Just _ = walk k st rest
  ... | Nothing =
    let marked = (n , tt) ∷ visited
    in R.bindTC (R.getDefinition n) λ where
      (R.function cs) → R.bindTC (R.getType n) λ t →
        walk k (state marked (fn n t cs ∷ fs) ds rs) (collectTermRefs t ++ refs cs ++ rest)
      (R.data-cons d R.quantity-ω) → walk k (state marked fs ds rs) (d ∷ rest)
      (R.data-type zero cs) → R.bindTC (R.getType n) λ where
        (R.agda-sort (R.lit zero)) → R.bindTC (conTypes cs) λ ts →
          walk k (state marked fs ((n , ts) ∷ ds) rs) (conRefs ts ++ rest)
        _ → stop n "expected an unindexed datatype in Set"
      (R.data-type _ _) → stop n "datatype parameters are unsupported"
      (R.record-type c ps) → R.bindTC (R.getType n) λ where
        (R.agda-sort (R.lit zero)) → R.bindTC (R.getType c) λ t →
          walk k (state marked fs ds (rec-decl n c t (map unArg ps) ∷ rs))
            (collectTermRefs t ++ rest)
        _ → stop n "expected an unparameterized record in Set"
      R.axiom → stop n "cannot discover a body for a postulate"
      _ → stop n "expected a function or an ordinary datatype"

  number : Nat → List R.Name → List (R.Name × Nat)
  number _ [] = []
  number i (n ∷ ns) = (n , i) ∷ number (suc i) ns

  conSlots : Nat → List (List R.Name) → List (R.Name × (Nat × Nat))
  conSlots _ [] = []
  conSlots i (cs ∷ rest) = map (λ p → fst p , (i , snd p)) (number 0 cs) ++ conSlots (suc i) rest

  eachDecl : ∀ {A B : Set} → (A → Either String B) → List A → Either String (List B)
  eachDecl f [] = Right []
  eachDecl f (x ∷ xs) = _∷_ <$> f x <*> eachDecl f xs

  small : QuoteEnv → R.Term → Either String RawType
  small env (R.def d []) with lookupQName d (qeDatas env)
  ... | Just i = Right (REl (RSTyp RLZero) (RData i [] []))
  ... | Nothing with lookupQName d (qeRecs env)
  ...   | Just i = Right (REl (RSTyp RLZero) (RRec i []))
  ...   | Nothing = Left ("expected a datatype or record, found " ++ label d)
  small env (R.pi a@(R.arg (R.arg-info R.visible (R.modality R.relevant _)) t) (R.abs _ b)) = do
    dom ← small env t
    cod ← small env b
    Right (REl (RSTyp RLZero) (RPi (argQty a) dom cod))
  small _ _ = Left "expected a closed simple type over datatypes in Set"

  fields : QuoteEnv → R.Name → R.Term → Either String (List (Qty × RawType))
  fields env d (R.def h []) = if R.primQNameEquality h d then Right [] else Left "wrong constructor target"
  fields env d (R.pi a@(R.arg (R.arg-info R.visible (R.modality R.relevant _)) t) (R.abs _ b)) = do
    ty ← small env t
    rest ← fields env d b
    Right ((argQty a , ty) ∷ rest)
  fields _ _ _ = Left "expected a constructor ending in its unindexed datatype"

  datatype : QuoteEnv → DataDecl → Either String RawDataEntry
  datatype env (d , cs) = do
    cons ← eachDecl (λ c → (λ fs → MkRawConEntry (label (fst c)) fs []) <$> fields env d (snd c)) cs
    Right (MkRawDataEntry (label d) (RSTyp RLZero) [] [] cons)

  count : ∀ {A : Set} → List A → Nat
  count [] = zero
  count (_ ∷ xs) = suc (count xs)

  -- Reflection exposes neither eta nor the coinduction flag. Restrict
  -- the imported record graph to acyclic dependencies and disable eta.
  fieldRefs : R.Term → List R.Name
  fieldRefs (R.pi (R.arg _ t) (R.abs _ b)) = collectTermRefs t ++ fieldRefs b
  fieldRefs _ = []

  -- Follow edges backwards through both data and record fields. A
  -- recursive datatype by itself is fine. A path back to a record is not.
  Edges = List (R.Name × List R.Name)

  reaches : List R.Name → List R.Name → Bool
  reaches targets = any (λ n → any (R.primQNameEquality n) targets)

  predecessors : Nat → Edges → List R.Name → List R.Name
  predecessors zero _ ns = ns
  predecessors (suc k) es ns =
    let incoming = filter (λ e → reaches ns (snd e)) es
        fresh = filter (λ e → not (any (R.primQNameEquality (fst e)) ns)) incoming
    in case fresh of λ where
      [] → ns
      more → predecessors k es (map fst more ++ ns)

  acyclic : List DataDecl → List RecDecl → Bool
  acyclic _ [] = True
  acyclic ds rs =
    let es = map (λ r → typeName r , fieldRefs (constructorType r)) rs ++
             map (λ d → fst d , concatMap (λ c → fieldRefs (snd c)) (snd d)) ds
    in all (λ r → not (reaches (predecessors (count es) es (typeName r ∷ []))
                              (fieldRefs (constructorType r)))) rs

  rawRecord : QuoteEnv → RecDecl → Either String RawRecEntry
  rawRecord env r = do
    fs ← fields env (typeName r) (constructorType r)
    if count fs == count (projections r)
      then Right (MkRawRecEntry (label (typeName r)) (RSTyp RLZero) False False [] fs)
      else Left ("record field count mismatch at " ++ label (typeName r))

  -- A projection may be discovered as a function before its owner is
  -- visited. Classify it by the owner's actual field names before numbering.
  ordinary : List RecDecl → Fun → Bool
  ordinary rs f = not (any (λ r → any (R.primQNameEquality (key f)) (projections r)) rs)

  -- A flat pattern binds the fields in telescope order. Their de Bruijn
  -- indices are unchanged when Core adds the scrutinee outside them.
  flat : Nat → List (R.Arg R.Pattern) → Bool
  flat zero [] = True
  flat (suc n) (R.arg _ (R.var i) ∷ ps) = (i == n) && flat n ps
  flat _ _ = False

  -- Turn a flat record pattern into a single argument and projections.
  -- Field variables are numbered from the end of the pattern. Locals
  -- introduced by a lambda stay bound to the same de Bruijn indices.
  mutual
    project : Nat → List (Maybe R.Name) → R.Term → Either String R.Term
    project k slots (R.var i args) = do
      us ← projectArgs k slots args
      case nthMaybe i slots of λ where
        (Just (Just f)) → Right (R.def f (vArg (R.var k []) ∷ us))
        (Just Nothing) → Right (R.var i us)
        Nothing → Left "free variable in record pattern body"
    project k slots (R.con c args) = R.con c <$> projectArgs k slots args
    project k slots (R.def f args) = R.def f <$> projectArgs k slots args
    project k slots (R.lam v (R.abs x b)) =
      (λ u → R.lam v (R.abs x u)) <$> project (suc k) (Nothing ∷ slots) b
    project _ _ (R.lit l) = Right (R.lit l)
    project _ _ _ = Left "unsupported expression in record pattern body"

    projectArgs : Nat → List (Maybe R.Name) → List (R.Arg R.Term) →
      Either String (List (R.Arg R.Term))
    projectArgs _ _ [] = Right []
    projectArgs k slots (R.arg info t ∷ ts) =
      _∷_ <$> (R.arg info <$> project k slots t) <*> projectArgs k slots ts

  recordBody : QuoteEnv → RecDecl → List R.Clause → Either String RawTerm
  recordBody env r (R.clause tel (R.arg _ (R.con c ps) ∷ []) t ∷ []) =
    if R.primQNameEquality c (constructorName r) && flat (count tel) ps &&
       (count tel == count (projections r))
      then (do
        u ← project 0 (map Just (reverse (projections r))) t
        RLam <$> reflectTerm env u)
      else Left "expected a flat record pattern in field order"
  recordBody _ _ _ = Left "expected one record constructor clause"

  arm : QuoteEnv → R.Clause → Either String (R.Name × (Nat × RawTerm))
  arm env (R.clause tel (R.arg _ (R.con c ps) ∷ []) t) =
    if flat (count tel) ps then (λ b → c , (count tel , b)) <$> reflectTerm env t
    else Left ("expected distinct constructor fields in order at " ++ label c)
  arm _ _ = Left "expected one flat constructor pattern per clause"

  -- Look up by name, never by source clause position. Requiring exactly
  -- one clause per constructor also rules out duplicate or extra clauses.
  orderArms : Nat → List RawConEntry → List R.Name → List (R.Name × (Nat × RawTerm)) →
    Either String (List RawBranch)
  orderArms _ [] [] _ = Right []
  orderArms i (d ∷ ds) (c ∷ cs) arms with lookupQName c arms
  ... | Nothing = Left ("missing clause for " ++ label c)
  ... | Just (n , t) = if n == count (rawConFields d)
    then (RBBranch i t ∷_) <$> orderArms (suc i) ds cs arms
    else Left ("unexpected field count for " ++ label c)
  orderArms _ _ _ _ = Left "constructor table mismatch"

  body : QuoteEnv → List RecDecl → List RawDataEntry → List (List R.Name) → RawType → List R.Clause →
    Either String RawTerm
  body env _ _ _ _ (R.clause [] [] t ∷ []) = reflectTerm env t
  body env _ _ _ _ (R.clause (_ ∷ []) (R.arg _ (R.var zero) ∷ []) t ∷ []) =
    RLam <$> reflectTerm env t
  body env rs _ _ (REl _ (RPi _ (REl _ (RRec i [])) _)) cs with nthMaybe i rs
  ... | Just r = recordBody env r cs
  ... | Nothing = Left "unknown record pattern"
  body env _ ds names (REl _ (RPi _ (REl _ (RData d [] [])) cod)) clauses
    with nthMaybe d ds | nthMaybe d names
  ... | Just dat | Just cs = do
    arms ← eachDecl (arm env) clauses
    if count arms == count cs then
      (λ bs → RLam (RCase d (RVar 0) bs cod)) <$> orderArms 0 (rawDataCons dat) cs arms
      else Left "expected one clause per constructor"
  ... | _ | _ = Left "unknown case datatype"
  body _ _ _ _ _ _ = Left "unsupported function clauses"

  atName : ∀ {A : Set} → R.Name → Either String A → Either String A
  atName n (Left err) = Left (label n ++ " : " ++ err)
  atName _ (Right a) = Right a

  translate : QuoteEnv → List RecDecl → List RawDataEntry → List (List R.Name) → Fun → Either String RawDefEntry
  translate env rs ds cs (fn n t clauses) = do
    a ← atName n (small env t)
    b ← atName n (body env rs ds cs a clauses)
    Right (MkRawDefEntry (label n) QOmega a (RFunctionDef b))

  -- The root was visited first, so it is last in the accumulated list.
  -- Keeping it last allows recheck to replace it without shifting indices.
  assemble : List RawDataEntry → List RawRecEntry → QuoteEnv → UnquoteEnv → List RawDefEntry → Either String Program
  assemble ds rs env inv es with reverse es
  ... | [] = Left "expected a function as quotation root"
  ... | e ∷ rest = Right (program (MkRawSignature (reverse rest) ds rs) e env inv)

  build : R.Name → State → Either String Program
  build root (state _ found ds rs) = do
    if acyclic ds rs then Right tt else Left "recursive records are unsupported"
    let fs = filter (ordinary rs) found
        ns = map key fs
        recs = map typeName rs
        constructors = map constructorName rs
        projs = map projections rs
        types = map fst ds
        cs = map (λ d → map fst (snd d)) ds
        env = WithRecordConstructors (number 0 ns) (number 0 types) (conSlots 0 cs)
          (number 0 recs) (conSlots 0 projs) (number 0 constructors)
    if any (R.primQNameEquality root) ns then Right tt else Left "choose a function that applies the projection"
    dataEntries ← eachDecl (datatype env) ds
    recordEntries ← eachDecl (rawRecord env) rs
    definitions ← eachDecl (translate env rs dataEntries cs) fs
    assemble dataEntries recordEntries env (WithRecordNames ns types cs recs constructors projs) definitions

discover : Nat → R.Name → R.TC Program
discover budget root = R.bindTC (R.getDefinition root) λ where
  (R.function _) → R.bindTC (walk budget (state [] [] [] []) (root ∷ [])) λ st →
    case build root st of λ where
      (Left err) → stop root err
      (Right p) → R.returnTC p
  _ → stop root "expected a function as quotation root"

macro
  quoteProgram : Nat → R.Name → R.Term → R.TC ⊤
  quoteProgram budget root hole = R.bindTC (discover budget root) λ p →
    R.bindTC (R.quoteTC p) (R.unify hole)
