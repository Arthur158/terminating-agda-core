{-# OPTIONS --erasure #-}

-- Discover the closed fragment first, then assign indices and translate.
-- Reserve each name before following its references, including self calls.
open import Agda.Primitive using (Level)
import Agda.Builtin.Reflection as R
open import Agda.Builtin.Bool using () renaming (true to btrue)
open import Agda.Builtin.String using (primStringFromList; primStringToList)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.UniverseRaw
open import Agda.Core.Reflection.Checked using (extendWith)
import Agda.Core.Reflection.Patterns as Pat

module Agda.Core.Reflection.Discover where

record Program : Set where
  constructor program
  field
    dependencies : RawSignature
    entry : RawDefEntry
    forward : QuoteEnv
    backward : UnquoteEnv
    visibilities : VisEnv
open Program public

whole : Program → RawSignature
whole p = extendWith (dependencies p) (entry p)

label : R.Name → String
label n = primStringToList (R.primShowQName n)

-- Pure table-numbering helpers used by `build` (exposed for `DiscoverySoundness`).
number : Nat → List R.Name → List (R.Name × Nat)
number _ [] = []
number i (n ∷ ns) = (n , i) ∷ number (suc i) ns

conSlots : Nat → List (List R.Name) → List (R.Name × (Nat × Nat))
conSlots _ [] = []
conSlots i (cs ∷ rest) = map (λ p → fst p , (i , snd p)) (number 0 cs) ++ conSlots (suc i) rest

private
  record Fun : Set where
    constructor fn
    field
      key : R.Name
      typ : R.Term
      clauses : List R.Clause
  open Fun

  Con = R.Name × R.Term
  count : ∀ {A : Set} → List A → Nat
  count [] = zero
  count (_ ∷ xs) = suc (count xs)

  record DataDecl : Set where
    constructor data-decl
    field
      dataName : R.Name
      parameters : List (Qty × RawType)
      paramVis : List Vis
      paramScope : RawScope
      indexType : R.Term
      cons : List Con
  open DataDecl

  -- A datatype can have `Level` and `Set ℓ` / `Sort` parameters (visible or
  -- hidden, relevant). Each parameter extends the `RawScope` for later
  -- parameters, indices, result sorts, and constructor fields.
  parameterTel : Nat → RawScope → R.Term
               → Either String (List (Qty × RawType) × (List Vis × (RawScope × R.Term)))
  parameterTel zero scope t = Right ([] , [] , scope , t)
  parameterTel (suc k) scope (R.pi (R.arg info (R.def f [])) (R.abs _ b))
    with R.primQNameEquality f (quote Level)
  ... | True = do
        (v , q) ← checkArgInfo info
        (pars , pvs , sc , tail) ← parameterTel k (rbLevel ∷ scope) b
        Right (((q , REl (RSTyp RLZero) RLevel) ∷ pars) , (v ∷ pvs) , (sc , tail))
  ... | False = Left "expected visible or hidden Level or Sort parameters"
  parameterTel (suc k) scope (R.pi (R.arg info (R.agda-sort s)) (R.abs _ b)) = do
    (v , q) ← checkArgInfo info
    rs ← quoteRawSort scope s
    let ty = REl (rawSucSort rs) (RSort rs)
    (pars , pvs , sc , tail) ← parameterTel k (rbType rs ∷ scope) b
    Right (((q , ty) ∷ pars) , (v ∷ pvs) , (sc , tail))
  parameterTel _ _ _ = Left "expected visible or hidden Level or Sort parameters"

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

  mutual
    mergeTerm : R.Term → R.Term → R.Term
    mergeTerm R.unknown r = r
    mergeTerm (R.var i as) (R.var _ bs) = R.var i (mergeArgs as bs)
    mergeTerm (R.con c as) (R.con _ bs) = R.con c (mergeConArgs as bs)
    mergeTerm (R.def f as) (R.def _ bs) = R.def f (mergeArgs as bs)
    mergeTerm (R.lam v (R.abs x a)) (R.lam _ (R.abs _ b)) = R.lam v (R.abs x (mergeTerm a b))
    mergeTerm (R.pi (R.arg info a) (R.abs x b)) (R.pi (R.arg _ a′) (R.abs _ b′)) =
      R.pi (R.arg info (mergeTerm a a′)) (R.abs x (mergeTerm b b′))
    mergeTerm t _ = t

    mergeArgs : List (R.Arg R.Term) → List (R.Arg R.Term) → List (R.Arg R.Term)
    mergeArgs (R.arg info a ∷ as) (R.arg _ b ∷ bs) = R.arg info (mergeTerm a b) ∷ mergeArgs as bs
    mergeArgs as _ = as

    mergeConArgs : List (R.Arg R.Term) → List (R.Arg R.Term) → List (R.Arg R.Term)
    mergeConArgs (a@(R.arg (R.arg-info R.hidden (R.modality R.relevant R.quantity-0)) R.unknown) ∷ as) (_ ∷ bs) =
      a ∷ mergeConArgs as bs
    mergeConArgs (R.arg info a ∷ as) (R.arg _ b ∷ bs) =
      R.arg info (mergeTerm a b) ∷ mergeConArgs as bs
    mergeConArgs as _ = as

  mergeClauses : List R.Clause → List R.Clause → List R.Clause
  mergeClauses (R.clause tel ps a ∷ cs) (R.clause _ _ b ∷ ds) =
    R.clause tel ps (mergeTerm a b) ∷ mergeClauses cs ds
  mergeClauses cs _ = cs

  walk : Nat → State → List R.Name → R.TC State
  walk _ st [] = R.returnTC st
  walk zero _ (n ∷ _) = stop n "dependency traversal budget exhausted"
  walk (suc k) st@(state visited fs ds rs) (n ∷ rest) with isUniversePrim n
  ... | True = walk k st rest
  ... | False with lookupQName n visited
  ...   | Just _ = walk k st rest
  ...   | Nothing =
    let marked = (n , tt) ∷ visited
    in R.bindTC (R.getDefinition n) λ where
      (R.function cs) → R.bindTC (R.withReconstructed btrue (R.getDefinition n)) λ where
        (R.function csRecon) →
          let cs′ = mergeClauses cs csRecon
          in R.bindTC (R.getType n) λ t →
            walk k (state marked (fn n t cs′ ∷ fs) ds rs) (collectTermRefs t ++ refs cs′ ++ rest)
        _ → stop n "inconsistent reconstructed function definition"
      (R.data-cons d R.quantity-ω) → walk k (state marked fs ds rs) (d ∷ rest)
      (R.data-type npars cs) → R.bindTC (R.getType n) λ t →
        case parameterTel npars [] t of λ where
          (Left msg) → stop n msg
          (Right (pars , pvs , psc , ix)) → R.bindTC (conTypes cs) λ ts →
            walk k (state marked fs (data-decl n pars pvs psc ix ts ∷ ds) rs)
              (collectTermRefs ix ++ conRefs ts ++ rest)
      (R.record-type c ps) → R.bindTC (R.getType n) λ where
        (R.agda-sort (R.lit zero)) → R.bindTC (R.getType c) λ t →
          walk k (state marked fs ds (rec-decl n c t (map unArg ps) ∷ rs))
            (collectTermRefs t ++ rest)
        _ → stop n "expected an unparameterized record in Set"
      R.axiom → stop n "cannot discover a body for a postulate"
      _ → stop n "expected a function or an ordinary datatype"

  eachDecl : ∀ {A B : Set} → (A → Either String B) → List A → Either String (List B)
  eachDecl f [] = Right []
  eachDecl f (x ∷ xs) = _∷_ <$> f x <*> eachDecl f xs

  -- Extract a datatype's declared result sort from its index telescope.
  -- Indices do not appear in the datatype's Core `rawDataSort`, so we validate
  -- the final sort in `paramScope` (shifted across any index binders via
  -- `strengthenRawSort` if needed, or directly when no indices).
  extractDataSort : RawScope → R.Term → Either String RawSort
  extractDataSort scope (R.agda-sort s) = quoteRawSort scope s
  extractDataSort scope (R.pi (R.arg info _) (R.abs _ b)) = do
    _ ← checkArgInfo info
    s ← extractDataSort (rbOther ∷ scope) b
    case strengthenRawSort s of λ where
      (Just s′) → Right s′
      Nothing   → Left "datatype result sort cannot depend on an index"
  extractDataSort _ _ = Left "expected datatype telescope ending in a sort"

  -- Universe-aware type translation replacing the two-level `small` / `piSort`.
  translateType : QuoteEnv → (Nat → Nat) → List RawSort → RawScope → R.Term → Either String RawType
  translateType _ _ _ scope (R.agda-sort s) = do
    rs ← quoteRawSort scope s
    Right (REl (rawSucSort rs) (RSort rs))
  translateType _ _ _ scope (R.var i []) with lookupRawScope scope i
  ... | Just (rbType s) = Right (REl s (RVar i))
  ... | Just rbLevel    = Left "level variable used in type position"
  ... | Just rbOther    = Left "term variable used in type position"
  ... | Nothing         = Left "expected a type parameter"
  translateType env pc dataSorts scope t@(R.def f args) with R.primQNameEquality f (quote Level)
  ... | True with args
  ...   | [] = Right (REl (RSTyp RLZero) RLevel)
  ...   | _  = Left "Level applied to arguments"
  translateType env pc dataSorts scope t@(R.def d args) | False with lookupQName d (qeDatas env)
  ... | Just i = do
        rt ← Quotation.reflectTerm pc env t
        case rt of λ where
          (RData _ ps _) → case nthMaybe i dataSorts of λ where
            (Just dSort) → do
              instS ← instantiateDataSort scope ps dSort
              Right (REl instS rt)
            Nothing → Left ("missing result sort for datatype " ++ label d)
          _ → Left ("expected datatype application for " ++ label d)
  ... | Nothing with lookupQName d (qeRecs env) | args
  ...   | Just i | [] = Right (REl (RSTyp RLZero) (RRec i []))
  ...   | _ | _ = Left ("expected a datatype or plain record, found " ++ label d)
  translateType env pc dataSorts scope (R.pi (R.arg info t) (R.abs _ b)) = do
    (_ , q) ← checkArgInfo info
    dom ← translateType env pc dataSorts scope t
    cod ← translateType env pc dataSorts (binderForRawType dom ∷ scope) b
    Right (REl (rawPiSort (rawTypeSort dom) (rawTypeSort cod)) (RPi q dom cod))
  translateType _ _ _ _ _ = Left "expected a supported universe-polymorphic type"

  indices : QuoteEnv → (Nat → Nat) → List RawSort → RawScope → R.Term
          → Either String (List (Qty × RawType) × (List Vis × RawSort))
  indices _ _ _ scope (R.agda-sort s) = do
    rs ← quoteRawSort scope s
    Right ([] , [] , rs)
  indices env pc dataSorts scope (R.pi (R.arg info t) (R.abs _ b)) = do
    (v , q) ← checkArgInfo info
    dom ← translateType env pc dataSorts scope t
    (rest , ivs , rs) ← indices env pc dataSorts (binderForRawType dom ∷ scope) b
    case strengthenRawSort rs of λ where
      (Just rs′) → Right (((q , dom) ∷ rest) , (v ∷ ivs) , rs′)
      Nothing    → Left "datatype result sort cannot depend on an index"
  indices _ _ _ _ _ = Left "expected visible or hidden indices ending in a sort"

  uniform : Nat → Nat → List (R.Arg R.Term) → Either String (List (R.Arg R.Term))
  uniform zero _ args = Right args
  uniform (suc k) depth (R.arg _ (R.var i []) ∷ rest) =
    if i == (depth + k) then uniform k depth rest else Left "nonuniform datatype parameter"
  uniform _ _ _ = Left "invalid constructor parameter"

  fields : QuoteEnv → (Nat → Nat) → List RawSort → R.Name → Nat → Nat → RawScope → R.Term →
    Either String (List (Qty × RawType) × (List (Vis × VisType) × List RawTerm))
  fields env pc _ d n depth _ (R.def h args) = do
    if R.primQNameEquality h d then Right tt else Left ("wrong constructor target for " ++ label d)
    rest ← uniform n depth args
    ix ← Quotation.reflectArgs pc env rest
    Right ([] , [] , ix)
  fields env pc dataSorts d n depth scope (R.pi (R.arg info t) (R.abs _ b)) = do
    (v , q) ← checkArgInfo info
    ty ← translateType env pc dataSorts scope t
    vt ← extractVisType t
    (rest , fvs , ix) ← fields env pc dataSorts d n (suc depth) (binderForRawType ty ∷ scope) b
    Right (((q , ty) ∷ rest) , ((v , vt) ∷ fvs) , ix)
  fields _ _ _ _ _ _ _ _ = Left "expected a constructor ending in its datatype"

  stripPars : List (Qty × RawType) → R.Term → Either String R.Term
  stripPars [] t = Right t
  stripPars (_ ∷ ps)
    (R.pi (R.arg (R.arg-info R.hidden (R.modality R.relevant R.quantity-0)) _)
      (R.abs _ b)) = stripPars ps b
  stripPars _ _ = Left "invalid constructor parameter prefix"

  datatype : QuoteEnv → (Nat → Nat) → List RawSort → DataDecl →
    Either String (RawDataEntry × (List Vis × List (List (Vis × VisType))))
  datatype env pc dataSorts (data-decl d pars _ psc telescope cs) = do
    (ix , ivs , resultSort) ← indices env pc dataSorts psc telescope
    conPairs ← eachDecl constructorEntry cs
    Right (MkRawDataEntry (label d) resultSort pars ix (map fst conPairs) , ivs , map snd conPairs)
    where
      constructorEntry : Con → Either String (RawConEntry × List (Vis × VisType))
      constructorEntry (c , t) = do
        b ← stripPars pars t
        (fs , fvs , resultIx) ← fields env pc dataSorts d (count pars) 0 psc b
        Right (MkRawConEntry (label c) fs resultIx , fvs)

  paramCount : List RawDataEntry → Nat → Nat
  paramCount ds d with nthMaybe d ds
  ... | Just dat = count (rawDataPars dat)
  ... | Nothing = 0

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
             map (λ d → dataName d , (fieldRefs (indexType d) ++ concatMap (λ c → fieldRefs (snd c)) (cons d))) ds
    in all (λ r → not (reaches (predecessors (count es) es (typeName r ∷ []))
                              (fieldRefs (constructorType r)))) rs

  rawRecord : QuoteEnv → (Nat → Nat) → List RawSort → RecDecl → Either String (RawRecEntry × List (Vis × VisType))
  rawRecord env pc dataSorts r = do
    (fs , fvs , ix) ← fields env pc dataSorts (typeName r) 0 0 [] (constructorType r)
    if (count ix == 0) && (count fs == count (projections r))
      then Right (MkRawRecEntry (label (typeName r)) (RSTyp RLZero) False False [] fs , fvs)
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
    -- Leave hidden constructor placeholders for the arity-aware pass.
    -- Ordinary unknowns are still rejected by reflectTerm.
    projectArgs k slots (a@(R.arg (R.arg-info R.hidden (R.modality R.relevant R.quantity-0)) R.unknown) ∷ ts) =
      (a ∷_) <$> projectArgs k slots ts
    projectArgs k slots (R.arg info t ∷ ts) =
      _∷_ <$> (R.arg info <$> project k slots t) <*> projectArgs k slots ts

  recordBody : QuoteEnv → List RawDataEntry → RecDecl → List R.Clause → Either String RawTerm
  recordBody env ds r (R.clause tel (R.arg _ (R.con c ps) ∷ []) t ∷ []) =
    if R.primQNameEquality c (constructorName r) && flat (count tel) ps &&
       (count tel == count (projections r))
      then (do
        u ← project 0 (map Just (reverse (projections r))) t
        RLam <$> Quotation.reflectTerm (paramCount ds) env u)
      else Left "expected a flat record pattern in field order"
  recordBody _ _ _ _ = Left "expected one record constructor clause"

  body : QuoteEnv → List RecDecl → List RawDataEntry → RawType → List R.Clause →
    Either String RawTerm
  body env rs ds (REl _ (RPi _ (REl _ (RRec i [])) _))
    cs@(R.clause _ (R.arg _ (R.con _ _) ∷ []) _ ∷ _) with nthMaybe i rs
  ... | Just r = recordBody env ds r cs
  ... | Nothing = Left "unknown record pattern"
  body env _ ds a cs = Pat.Compiler.compile env ds (paramCount ds) a cs

  atName : ∀ {A : Set} → R.Name → Either String A → Either String A
  atName n (Left err) = Left (label n ++ " : " ++ err)
  atName _ (Right a) = Right a

  translate : QuoteEnv → List RecDecl → List RawDataEntry → List RawSort → Fun → Either String RawDefEntry
  translate env rs ds dataSorts (fn n t clauses) = do
    a ← atName n (translateType env (paramCount ds) dataSorts [] t)
    b ← atName n (body env rs ds a clauses)
    Right (MkRawDefEntry (label n) QOmega a (RFunctionDef b))

  -- The root was visited first, so it is last in the accumulated list.
  -- Keeping it last allows recheck to replace it without shifting indices.
  assemble : List RawDataEntry → List RawRecEntry → QuoteEnv → UnquoteEnv → VisEnv → List RawDefEntry → Either String Program
  assemble ds rs env inv vEnv es with reverse es
  ... | [] = Left "expected a function as quotation root"
  ... | e ∷ rest = Right (program (MkRawSignature (reverse rest) ds rs) e env inv vEnv)

  build : R.Name → State → Either String Program
  build root (state _ found ds rs) = do
    if acyclic ds rs then Right tt else Left "recursive records are unsupported"
    let fs = filter (ordinary rs) found
        ns = map key fs
        recs = map typeName rs
        constructors = map constructorName rs
        projs = map projections rs
        types = map dataName ds
        cs = map (λ d → map fst (cons d)) ds
        env = WithRecordConstructors (number 0 ns) (number 0 types) (conSlots 0 cs)
          (number 0 recs) (conSlots 0 projs) (number 0 constructors)
    if any (R.primQNameEquality root) ns then Right tt else Left "choose a function that applies the projection"
    let pc = λ i → case nthMaybe i ds of λ where
          Nothing → zero
          (Just decl) → count (parameters decl)
    dataSorts ← eachDecl (λ d → atName (dataName d) (extractDataSort (paramScope d) (indexType d))) ds
    dataTriples ← eachDecl (datatype env pc dataSorts) ds
    let dataEntries = map fst dataTriples
        dataIxsVis  = map (λ p → fst (snd p)) dataTriples
        consVis     = map (λ p → snd (snd p)) dataTriples
        dataParsVis = map paramVis ds
    recPairs ← eachDecl (rawRecord env pc dataSorts) rs
    let recordEntries = map fst recPairs
        recConsVis    = map snd recPairs
        recParsVis    = map (λ _ → []) rs
    defVis ← eachDecl (λ fnD → atName (key fnD) (extractVisType (typ fnD))) fs
    definitions ← eachDecl (translate env rs dataEntries dataSorts) fs
    let vEnv = MkVisEnv defVis dataParsVis dataIxsVis consVis recParsVis recConsVis
    assemble dataEntries recordEntries env (WithRecordNames ns types cs recs constructors projs) vEnv definitions

-- Use this entry point for additional terms in a discovered environment.
-- A standalone QuoteEnv does not encode constructor parameter counts.
reflectIn : Program → R.Term → Either String RawTerm
reflectIn p = Quotation.reflectTerm (paramCount (rawDatas (dependencies p))) (forward p)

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
