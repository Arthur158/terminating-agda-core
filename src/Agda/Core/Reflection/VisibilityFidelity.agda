{-# OPTIONS --erasure #-}

-- General structural correctness and round-trip fidelity theorems for
-- visibility-preserving reflection (`Visibility`, `Reflection`, `BatchLaws`,
-- and `CheckedPipeline`). Zero postulates, zero holes, zero unsafe pragmas.
import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (primStringToList; primStringFromList)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.Discover using (Program; whole; visibilities)
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws
open import Agda.Core.Reflection.CheckedPipeline using (CheckedPipeline; toBatch)

module Agda.Core.Reflection.VisibilityFidelity where

------------------------------------------------------------------------
-- 1. Visibility & relevance round-trip and sound rejection

fromRVis-toRVis : ∀ v → fromRVis (toRVis v) ≡ Right v
fromRVis-toRVis vis = refl
fromRVis-toRVis hid = refl

checkArgInfo-visArg : ∀ v →
  checkArgInfo (R.arg-info (toRVis v) (R.modality R.relevant R.quantity-ω)) ≡ Right (v , QOmega)
checkArgInfo-visArg vis = refl
checkArgInfo-visArg hid = refl

fromRVis-instance-rejected : fromRVis R.instance′ ≡ Left "unsupported instance argument"
fromRVis-instance-rejected = refl

checkRelevance-irrelevant-rejected : checkRelevance R.irrelevant ≡ Left "unsupported irrelevant argument"
checkRelevance-irrelevant-rejected = refl

------------------------------------------------------------------------
-- 2. Parameter accounting & constructor placeholder separation

reflectFields-strips-placeholders :
  ∀ pc app env k args →
  QuoteWith.reflectFields pc app k env (placeholders k ++ args)
    ≡ QuoteWith.reflectArgs pc app env args
reflectFields-strips-placeholders _ _ _ zero _ = refl
reflectFields-strips-placeholders pc app env (suc k) args =
  reflectFields-strips-placeholders pc app env k args

reflectFields-rejects-nil :
  ∀ pc app env k →
  QuoteWith.reflectFields pc app (suc k) env []
    ≡ Left "expected a hidden erased datatype parameter placeholder"
reflectFields-rejects-nil _ _ _ _ = refl

reflectFields-rejects-visible :
  ∀ pc app env k rel q t rest →
  QuoteWith.reflectFields pc app (suc k) env
    (R.arg (R.arg-info R.visible (R.modality rel q)) t ∷ rest)
    ≡ Left "expected a hidden erased datatype parameter placeholder"
reflectFields-rejects-visible _ _ _ _ _ _ _ _ = refl

reflectFields-rejects-omega :
  ∀ pc app env k rel t rest →
  QuoteWith.reflectFields pc app (suc k) env
    (R.arg (R.arg-info R.hidden (R.modality rel R.quantity-ω)) t ∷ rest)
    ≡ Left "expected a hidden erased datatype parameter placeholder"
reflectFields-rejects-omega _ _ _ _ R.relevant _ _ = refl
reflectFields-rejects-omega _ _ _ _ R.irrelevant _ _ = refl

-- Parameter/index split accounting matching `splitData`'s accumulator loop.
splitDataAcc : Nat → Nat → List RawTerm → List RawTerm → Either String RawTerm
splitDataAcc d zero ps is = Right (RData d (reverse ps) is)
splitDataAcc d (suc k) ps (a ∷ args) = splitDataAcc d k (a ∷ ps) args
splitDataAcc _ (suc _) _ [] = Left "missing datatype parameter"

splitDataAcc-short : ∀ d k acc → splitDataAcc d (suc k) acc [] ≡ Left "missing datatype parameter"
splitDataAcc-short _ _ _ = refl

splitData-zero : ∀ d is → splitData d zero is ≡ Right (RData d [] is)
splitData-zero _ _ = refl

splitData-one : ∀ d p is → splitData d 1 (p ∷ is) ≡ Right (RData d (p ∷ []) is)
splitData-one _ _ _ = refl

splitData-two : ∀ d p₁ p₂ is → splitData d 2 (p₁ ∷ p₂ ∷ is) ≡ Right (RData d (p₁ ∷ p₂ ∷ []) is)
splitData-two _ _ _ _ = refl

splitData-missing : ∀ d k → splitData d (suc k) [] ≡ Left "missing datatype parameter"
splitData-missing _ _ = refl

------------------------------------------------------------------------
-- 3. Preservation of argument order and visibility

argVisibility : ∀ {A : Set} → R.Arg A → R.Visibility
argVisibility (R.arg (R.arg-info v _) _) = v

unquoteArgsWithVis-vis :
  ∀ {uEnv vEnv ctx vs as ras} →
  unquoteArgsWithVis uEnv vEnv ctx vs as ≡ Right ras →
  map argVisibility ras ≡ map toRVis vs
unquoteArgsWithVis-vis {vs = []} {as = []} refl = refl
unquoteArgsWithVis-vis {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx} {vs = v ∷ vs} {as = a ∷ as} eq
  with unquoteWithVis uEnv vEnv ctx vAtom a
... | Left _ = case eq of λ ()
... | Right ra with unquoteArgsWithVis uEnv vEnv ctx vs as in eqRest
...   | Left _ = case eq of λ ()
...   | Right ras' with eq
...     | refl = cong (toRVis v ∷_) (unquoteArgsWithVis-vis eqRest)

unquoteArgsWithVis-len :
  ∀ {uEnv vEnv ctx vs as ras} →
  unquoteArgsWithVis uEnv vEnv ctx vs as ≡ Right ras →
  listLen ras ≡ listLen as
unquoteArgsWithVis-len {vs = []} {as = []} refl = refl
unquoteArgsWithVis-len {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx} {vs = v ∷ vs} {as = a ∷ as} eq
  with unquoteWithVis uEnv vEnv ctx vAtom a
... | Left _ = case eq of λ ()
... | Right ra with unquoteArgsWithVis uEnv vEnv ctx vs as in eqRest
...   | Left _ = case eq of λ ()
...   | Right ras' with eq
...     | refl = cong suc (unquoteArgsWithVis-len {vs = vs} {as = as} eqRest)

unquoteFieldArgsWithVis-vis :
  ∀ {uEnv vEnv ctx fvs as ras} →
  unquoteFieldArgsWithVis uEnv vEnv ctx fvs as ≡ Right ras →
  map argVisibility ras ≡ map (λ p → toRVis (fst p)) fvs
unquoteFieldArgsWithVis-vis {fvs = []} {as = []} refl = refl
unquoteFieldArgsWithVis-vis {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx} {fvs = (v , vt) ∷ fvs} {as = a ∷ as} eq
  with unquoteWithVis uEnv vEnv ctx vt a
... | Left _ = case eq of λ ()
... | Right ra with unquoteFieldArgsWithVis uEnv vEnv ctx fvs as in eqRest
...   | Left _ = case eq of λ ()
...   | Right ras' with eq
...     | refl = cong (toRVis v ∷_) (unquoteFieldArgsWithVis-vis eqRest)

unquoteFieldArgsWithVis-len :
  ∀ {uEnv vEnv ctx fvs as ras} →
  unquoteFieldArgsWithVis uEnv vEnv ctx fvs as ≡ Right ras →
  listLen ras ≡ listLen as
unquoteFieldArgsWithVis-len {fvs = []} {as = []} refl = refl
unquoteFieldArgsWithVis-len {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx} {fvs = (v , vt) ∷ fvs} {as = a ∷ as} eq
  with unquoteWithVis uEnv vEnv ctx vt a
... | Left _ = case eq of λ ()
... | Right ra with unquoteFieldArgsWithVis uEnv vEnv ctx fvs as in eqRest
...   | Left _ = case eq of λ ()
...   | Right ras' with eq
...     | refl = cong suc (unquoteFieldArgsWithVis-len {fvs = fvs} {as = as} eqRest)

------------------------------------------------------------------------
-- 4. Preservation of binder depth, visibility, and variable references

piChain : List (Vis × VisType) → VisType → VisType
piChain [] cod = cod
piChain ((v , dom) ∷ bs) cod = vPi v dom (piChain bs cod)

lamVisPrefix : R.Term → List R.Visibility
lamVisPrefix (R.lam v (R.abs _ b)) = v ∷ lamVisPrefix b
lamVisPrefix _ = []

pushVisCtx : List (Vis × VisType) → List VisType → List VisType
pushVisCtx [] ctx = ctx
pushVisCtx ((_ , dom) ∷ bs) ctx = pushVisCtx bs (dom ∷ ctx)

unquoteWithVis-lams :
  ∀ uEnv vEnv ctx (bs : List (Vis × VisType)) cod body {r} →
  unquoteWithVis uEnv vEnv (pushVisCtx bs ctx) cod body ≡ Right r →
  Σ[ r' ∈ R.Term ]
    (unquoteWithVis uEnv vEnv ctx (piChain bs cod) (wrapClauseLams (listLen bs) body) ≡ Right r'
     × lamVisPrefix r' ≡ map (λ p → toRVis (fst p)) bs ++ lamVisPrefix r)
unquoteWithVis-lams _ _ _ [] _ _ {r = r} eq = r , (eq , refl)
unquoteWithVis-lams uEnv vEnv ctx ((v , dom) ∷ bs) cod body eq =
  let (r' , eq' , visEq) = unquoteWithVis-lams uEnv vEnv (dom ∷ ctx) bs cod body eq
  in R.lam (toRVis v) (R.abs (primStringFromList "x") r')
   , (cong (_<$>_ {{iFunctorEither}} (λ b → R.lam (toRVis v) (R.abs (primStringFromList "x") b))) eq'
     , cong (toRVis v ∷_) visEq)

unquote-reflect-var :
  ∀ pc app qEnv uEnv vEnv ctx vt i →
  nthMaybe i ctx ≡ Just vt →
  unquoteWithVis uEnv vEnv ctx vAtom (RVar i) ≡ Right (R.var i [])
  × QuoteWith.reflectTerm pc app qEnv (R.var i []) ≡ Right (RVar i)
unquote-reflect-var _ _ _ _ _ ctx _ i eq with nthMaybe i ctx
unquote-reflect-var _ _ _ _ _ _ _ _ refl | Just _ = refl , refl

------------------------------------------------------------------------
-- 5. General round-trip fidelity on a precisely defined supported fragment

-- Alignment between `QuoteEnv` and `UnquoteEnv` (lookup after inverse lookup).
record EnvAligned (qEnv : QuoteEnv) (uEnv : UnquoteEnv) : Set where
  constructor envAligned
  field
    defAligned : ∀ i nm → nthMaybe i (ueDefs uEnv) ≡ Just nm
               → lookupQName nm (qeDefs qEnv) ≡ Just i
    dataAligned : ∀ d nm → nthMaybe d (ueDatas uEnv) ≡ Just nm
                → lookupQName nm (qeDefs qEnv) ≡ Nothing
                × lookupQName nm (qeDatas qEnv) ≡ Just d
    conAligned : ∀ d c nm → (nthMaybe d (ueCons uEnv) >>= nthMaybe c) ≡ Just nm
               → lookupQName nm (qeCons qEnv) ≡ Just (d , c)
    recAligned : ∀ r nm → nthMaybe r (ueRecs uEnv) ≡ Just nm
               → lookupQName nm (qeDefs qEnv) ≡ Nothing
               × (lookupQName nm (qeDatas qEnv) ≡ Nothing
               × lookupQName nm (qeRecs qEnv) ≡ Just r)
    recConAligned : ∀ r nm → nthMaybe r (ueRecCons uEnv) ≡ Just nm
                  → lookupQName nm (qeCons qEnv) ≡ Nothing
                  × lookupQName nm (qeRecCons qEnv) ≡ Just r
    projAligned : ∀ r j nm → (nthMaybe r (ueProjs uEnv) >>= nthMaybe j) ≡ Just nm
                → lookupQName nm (qeDefs qEnv) ≡ Nothing
                × (lookupQName nm (qeDatas qEnv) ≡ Nothing
                × (lookupQName nm (qeRecs qEnv) ≡ Nothing
                × lookupQName nm (qeProjs qEnv) ≡ Just (r , j)))

open EnvAligned public

-- Exact quotation round trip for neutral spines, lambdas, data constructors,
-- records, Set and Char literals. RData itself is outside this fragment.
mutual
  data SupportedSpine (uEnv : UnquoteEnv) (vEnv : VisEnv) (ctx : List VisType)
                      : VisType → RawTerm → Set where
    ssVar : ∀ {i vt} → nthMaybe i ctx ≡ Just vt → SupportedSpine uEnv vEnv ctx vt (RVar i)
    ssDef : ∀ {i nm vt} → nthMaybe i (ueDefs uEnv) ≡ Just nm → nthMaybe i (veDefs vEnv) ≡ Just vt
          → SupportedSpine uEnv vEnv ctx vt (RDef i)
    ssApp : ∀ {f a v dom cod}
          → SupportedSpine uEnv vEnv ctx (vPi v dom cod) f
          → SupportedTerm uEnv vEnv ctx dom a
          → SupportedSpine uEnv vEnv ctx cod (RApp f a)

  data SupportedArgs (uEnv : UnquoteEnv) (vEnv : VisEnv) (ctx : List VisType)
                     : List Vis → List RawTerm → Set where
    saNil  : SupportedArgs uEnv vEnv ctx [] []
    saCons : ∀ {v vs a as}
           → SupportedTerm uEnv vEnv ctx vAtom a
           → SupportedArgs uEnv vEnv ctx vs as
           → SupportedArgs uEnv vEnv ctx (v ∷ vs) (a ∷ as)

  data SupportedFieldArgs (uEnv : UnquoteEnv) (vEnv : VisEnv) (ctx : List VisType)
                          : List (Vis × VisType) → List RawTerm → Set where
    sfaNil  : SupportedFieldArgs uEnv vEnv ctx [] []
    sfaCons : ∀ {v vt fvs a as}
            → SupportedTerm uEnv vEnv ctx vt a
            → SupportedFieldArgs uEnv vEnv ctx fvs as
            → SupportedFieldArgs uEnv vEnv ctx ((v , vt) ∷ fvs) (a ∷ as)

  data SupportedTerm (uEnv : UnquoteEnv) (vEnv : VisEnv) (ctx : List VisType)
                     : VisType → RawTerm → Set where
    stSpine : ∀ {vt vt' t} → SupportedSpine uEnv vEnv ctx vt' t → SupportedTerm uEnv vEnv ctx vt t
    stLam   : ∀ {v dom cod b} → SupportedTerm uEnv vEnv (dom ∷ ctx) cod b
            → SupportedTerm uEnv vEnv ctx (vPi v dom cod) (RLam b)
    stDataCon : ∀ {vt d c nm fvs args}
              → (_>>=_ {{iMonadMaybe}} (nthMaybe d (ueCons uEnv)) (nthMaybe c)) ≡ Just nm
              → (_>>=_ {{iMonadMaybe}} (nthMaybe d (veCons vEnv)) (nthMaybe c)) ≡ Just fvs
              → SupportedFieldArgs uEnv vEnv ctx fvs args
              → SupportedTerm uEnv vEnv ctx vt (RDataCon d c args)
    stRec   : ∀ {vt r nm pvs ps}
            → nthMaybe r (ueRecs uEnv) ≡ Just nm
            → nthMaybe r (veRecPars vEnv) ≡ Just pvs
            → SupportedArgs uEnv vEnv ctx pvs ps
            → SupportedTerm uEnv vEnv ctx vt (RRec r ps)
    stRecCon : ∀ {vt r nm fvs args}
             → nthMaybe r (ueRecCons uEnv) ≡ Just nm
             → nthMaybe r (veRecCons vEnv) ≡ Just fvs
             → SupportedFieldArgs uEnv vEnv ctx fvs args
             → SupportedTerm uEnv vEnv ctx vt (RRecCon r args)
    stSet   : ∀ {vt} → SupportedTerm uEnv vEnv ctx vt (RSort (RSTyp RLZero))
    stChar  : ∀ {vt} (c : Char) → SupportedTerm uEnv vEnv ctx vt (RLit (LChar c))

private
  foldRawApps-++ : ∀ h xs ys →
    QuoteWith.foldRawApps (λ _ → zero) (λ i ts → Right (RData i ts [])) h (xs ++ ys)
      ≡ QuoteWith.foldRawApps (λ _ → zero) (λ i ts → Right (RData i ts []))
          (QuoteWith.foldRawApps (λ _ → zero) (λ i ts → Right (RData i ts [])) h xs) ys
  foldRawApps-++ _ [] _ = refl
  foldRawApps-++ h (x ∷ xs) ys = foldRawApps-++ (RApp h x) xs ys

  foldRawApps-gen-++ : ∀ pc app h xs ys →
    QuoteWith.foldRawApps pc app h (xs ++ ys)
      ≡ QuoteWith.foldRawApps pc app (QuoteWith.foldRawApps pc app h xs) ys
  foldRawApps-gen-++ _ _ _ [] _ = refl
  foldRawApps-gen-++ pc app h (x ∷ xs) ys = foldRawApps-gen-++ pc app (RApp h x) xs ys

  checkVis-toRVis : ∀ pc app v → QuoteWith.checkVis pc app (toRVis v) ≡ Right tt
  checkVis-toRVis _ _ vis = refl
  checkVis-toRVis _ _ hid = refl

  reflectArgs-one : ∀ pc app qEnv v ra {a} →
    QuoteWith.reflectTerm pc app qEnv ra ≡ Right a →
    QuoteWith.reflectArgs pc app qEnv (visArg v ra ∷ []) ≡ Right (a ∷ [])
  reflectArgs-one pc app qEnv v ra refA
    with QuoteWith.checkVis pc app (toRVis v) | checkVis-toRVis pc app v
  ... | Right tt | refl with QuoteWith.reflectTerm pc app qEnv ra | refA
  ...   | Right _ | refl = refl

  reflectArgs-app : ∀ pc app qEnv xs ys {rxs rys} →
    QuoteWith.reflectArgs pc app qEnv xs ≡ Right rxs →
    QuoteWith.reflectArgs pc app qEnv ys ≡ Right rys →
    QuoteWith.reflectArgs pc app qEnv (xs ++ ys) ≡ Right (rxs ++ rys)
  reflectArgs-app _ _ _ [] _ refl eqY = eqY
  reflectArgs-app pc app qEnv (R.arg (R.arg-info v (R.modality rel q)) a ∷ xs) ys eqX eqY
    with QuoteWith.checkVis pc app v
  ... | Left _ = case eqX of λ ()
  ... | Right tt with QuoteWith.checkRel pc app rel
  ...   | Left _ = case eqX of λ ()
  ...   | Right tt with QuoteWith.reflectTerm pc app qEnv a
  ...     | Left _ = case eqX of λ ()
  ...     | Right ra with QuoteWith.reflectArgs pc app qEnv xs in eqXs
  ...       | Left _ = case eqX of λ ()
  ...       | Right rxs' with eqX
  ...         | refl with QuoteWith.reflectArgs pc app qEnv (xs ++ ys) | reflectArgs-app pc app qEnv xs ys eqXs eqY
  ...           | Right _ | refl = refl

  data SpineHead (qEnv : QuoteEnv) (pc : Nat → Nat)
                 (app : Nat → List RawTerm → Either String RawTerm)
                 : R.Term → RawTerm → Set where
    shVar : ∀ {x args rargs}
          → QuoteWith.reflectArgs pc app qEnv args ≡ Right rargs
          → SpineHead qEnv pc app (R.var x args) (QuoteWith.foldRawApps pc app (RVar x) rargs)
    shDef : ∀ {n i args rargs}
          → lookupQName n (qeDefs qEnv) ≡ Just i
          → QuoteWith.reflectArgs pc app qEnv args ≡ Right rargs
          → SpineHead qEnv pc app (R.def n args) (QuoteWith.foldRawApps pc app (RDef i) rargs)

  eitherBind-right : ∀ {E A B : Set} {m : Either E A} {x : A} (f : A → Either E B)
                   → m ≡ Right x → (_>>=_ {{iMonadEither}} m f) ≡ f x
  eitherBind-right _ refl = refl

  reflectTerm-def-ok : ∀ qEnv pc app n i args rargs →
    lookupQName n (qeDefs qEnv) ≡ Just i →
    QuoteWith.reflectArgs pc app qEnv args ≡ Right rargs →
    QuoteWith.reflectTerm pc app qEnv (R.def n args) ≡ Right (QuoteWith.foldRawApps pc app (RDef i) rargs)
  reflectTerm-def-ok qEnv pc app n i args rargs eqLk eqArgs =
    trans (cong (QuoteWith.reflectDefLookup pc app qEnv n args) eqLk)
          (eitherBind-right (λ r → Right (QuoteWith.foldRawApps pc app (RDef i) r)) eqArgs)

  spineHead-reflect : ∀ {qEnv pc app r t} →
    SpineHead qEnv pc app r t →
    QuoteWith.reflectTerm pc app qEnv r ≡ Right t
  spineHead-reflect (shVar eqArgs) rewrite eqArgs = refl
  spineHead-reflect {qEnv = qEnv} {pc = pc} {app = app} (shDef {n = n} {i = i} {args = args} {rargs = rargs} eqLk eqArgs) =
    reflectTerm-def-ok qEnv pc app n i args rargs eqLk eqArgs

module _ (pc : Nat → Nat) where
  private
    unquoteDataCon-eq : ∀ uEnv vEnv ctx vt d c nm fvs args ras →
      (_>>=_ {{iMonadMaybe}} (nthMaybe d (ueCons uEnv)) (nthMaybe c)) ≡ Just nm →
      (_>>=_ {{iMonadMaybe}} (nthMaybe d (veCons vEnv)) (nthMaybe c)) ≡ Just fvs →
      Rebuild.unquoteFieldArgsWithVis pc uEnv vEnv ctx fvs args ≡ Right ras →
      Rebuild.unquoteWithVis pc uEnv vEnv ctx vt (RDataCon d c args) ≡ Right (R.con nm (placeholders (pc d) ++ ras))
    unquoteDataCon-eq uEnv vEnv ctx vt d c nm fvs args ras eN eV eqArgs
      with (_>>=_ {{iMonadMaybe}} (nthMaybe d (ueCons uEnv)) (nthMaybe c))
         | (_>>=_ {{iMonadMaybe}} (nthMaybe d (veCons vEnv)) (nthMaybe c))
    unquoteDataCon-eq _ _ _ _ d _ nm _ _ _ refl refl eqArgs | Just _ | Just _ =
      cong (_<$>_ {{iFunctorEither}} (λ fields → R.con nm (placeholders (pc d) ++ fields))) eqArgs
    unquoteDataCon-eq _ _ _ _ _ _ _ _ _ _ () _ _ | Nothing | _
    unquoteDataCon-eq _ _ _ _ _ _ _ _ _ _ _ () _ | Just _ | Nothing

    unquoteRec-eq : ∀ uEnv vEnv ctx vt r nm pvs ps ras →
      nthMaybe r (ueRecs uEnv) ≡ Just nm →
      nthMaybe r (veRecPars vEnv) ≡ Just pvs →
      Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx pvs ps ≡ Right ras →
      Rebuild.unquoteWithVis pc uEnv vEnv ctx vt (RRec r ps) ≡ Right (R.def nm ras)
    unquoteRec-eq uEnv vEnv ctx vt r nm pvs ps ras eN eV eqArgs
      with nthMaybe r (ueRecs uEnv) | nthMaybe r (veRecPars vEnv)
    unquoteRec-eq _ _ _ _ _ nm _ _ _ refl refl eqArgs | Just _ | Just _ =
      cong (_<$>_ {{iFunctorEither}} (R.def nm)) eqArgs
    unquoteRec-eq _ _ _ _ _ _ _ _ _ () _ _ | Nothing | _
    unquoteRec-eq _ _ _ _ _ _ _ _ _ _ () _ | Just _ | Nothing

    unquoteRecCon-eq : ∀ uEnv vEnv ctx vt r nm fvs args ras →
      nthMaybe r (ueRecCons uEnv) ≡ Just nm →
      nthMaybe r (veRecCons vEnv) ≡ Just fvs →
      Rebuild.unquoteFieldArgsWithVis pc uEnv vEnv ctx fvs args ≡ Right ras →
      Rebuild.unquoteWithVis pc uEnv vEnv ctx vt (RRecCon r args) ≡ Right (R.con nm ras)
    unquoteRecCon-eq uEnv vEnv ctx vt r nm fvs args ras eN eV eqArgs
      with nthMaybe r (ueRecCons uEnv) | nthMaybe r (veRecCons vEnv)
    unquoteRecCon-eq _ _ _ _ _ nm _ _ _ refl refl eqArgs | Just _ | Just _ =
      cong (_<$>_ {{iFunctorEither}} (R.con nm)) eqArgs
    unquoteRecCon-eq _ _ _ _ _ _ _ _ _ () _ _ | Nothing | _
    unquoteRecCon-eq _ _ _ _ _ _ _ _ _ _ () _ | Just _ | Nothing

  mutual
    unquoteSpine-roundtrip :
      ∀ {qEnv uEnv vEnv app ctx vt t} →
      EnvAligned qEnv uEnv →
      SupportedSpine uEnv vEnv ctx vt t →
      Σ[ r ∈ R.Term ]
        (Rebuild.unquoteSpine pc uEnv vEnv ctx t ≡ Right (r , vt)
         × SpineHead qEnv pc app r t)
    unquoteSpine-roundtrip {ctx = ctx} _ (ssVar {i = i} eq) with nthMaybe i ctx
    unquoteSpine-roundtrip _ (ssVar {i = i} refl) | Just _ = R.var i [] , (refl , shVar refl)
    unquoteSpine-roundtrip {uEnv = uEnv} {vEnv = vEnv} aligned (ssDef {i = i} {nm = nm} eqN eqV)
      with nthMaybe i (ueDefs uEnv) in eqN' | nthMaybe i (veDefs vEnv)
    unquoteSpine-roundtrip aligned (ssDef refl refl) | Just nm | Just _ =
      R.def nm [] , (refl , shDef (defAligned aligned _ nm eqN') refl)
    unquoteSpine-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {app = app} {ctx = ctx}
      aligned (ssApp {f = f} {a = a} {v = v} {dom = dom} {cod = cod} sf sa) =
      let (rf , eqF , shF) = unquoteSpine-roundtrip {app = app} aligned sf
          (ra , eqA , refA) = unquoteWithVis-roundtrip {app = app} aligned sa
      in step rf eqF shF ra eqA refA
      where
        step : ∀ rf → Rebuild.unquoteSpine pc uEnv vEnv ctx f ≡ Right (rf , vPi v dom cod)
             → SpineHead qEnv pc app rf f
             → ∀ ra → Rebuild.unquoteWithVis pc uEnv vEnv ctx dom a ≡ Right ra
             → QuoteWith.reflectTerm pc app qEnv ra ≡ Right a
             → Σ[ r ∈ R.Term ] (Rebuild.unquoteSpine pc uEnv vEnv ctx (RApp f a) ≡ Right (r , cod)
                                × SpineHead qEnv pc app r (RApp f a))
        step (R.var x args) eqF (shVar {rargs = rargs} eqArgs) ra eqA refA
          with Rebuild.unquoteSpine pc uEnv vEnv ctx f
        ... | Left _ = case eqF of λ ()
        ... | Right (rf' , vt') with eqF
        ...   | refl with Rebuild.unquoteWithVis pc uEnv vEnv ctx dom a
        ...     | Left _ = case eqA of λ ()
        ...     | Right ra' with eqA
        ...       | refl =
          let eqOne = reflectArgs-one pc app qEnv v ra refA
              eqAll = reflectArgs-app pc app qEnv args (visArg v ra ∷ []) eqArgs eqOne
              shNew = transport (SpineHead qEnv pc app (R.var x (args ++ (visArg v ra ∷ []))))
                                (foldRawApps-gen-++ pc app (RVar x) rargs (a ∷ []))
                                (shVar eqAll)
          in R.var x (args ++ (visArg v ra ∷ [])) , (refl , shNew)
        step (R.def n args) eqF (shDef {i = i} {rargs = rargs} eqLk eqArgs) ra eqA refA
          with Rebuild.unquoteSpine pc uEnv vEnv ctx f
        ... | Left _ = case eqF of λ ()
        ... | Right (rf' , vt') with eqF
        ...   | refl with Rebuild.unquoteWithVis pc uEnv vEnv ctx dom a
        ...     | Left _ = case eqA of λ ()
        ...     | Right ra' with eqA
        ...       | refl =
          let eqOne = reflectArgs-one pc app qEnv v ra refA
              eqAll = reflectArgs-app pc app qEnv args (visArg v ra ∷ []) eqArgs eqOne
              shNew = transport (SpineHead qEnv pc app (R.def n (args ++ (visArg v ra ∷ []))))
                                (foldRawApps-gen-++ pc app (RDef i) rargs (a ∷ []))
                                (shDef eqLk eqAll)
          in R.def n (args ++ (visArg v ra ∷ [])) , (refl , shNew)

    unquoteArgs-roundtrip :
      ∀ {qEnv uEnv vEnv app ctx vs as} →
      EnvAligned qEnv uEnv →
      SupportedArgs uEnv vEnv ctx vs as →
      Σ[ ras ∈ List (R.Arg R.Term) ]
        (Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx vs as ≡ Right ras
         × QuoteWith.reflectArgs pc app qEnv ras ≡ Right as)
    unquoteArgs-roundtrip _ saNil = [] , (refl , refl)
    unquoteArgs-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {app = app} {ctx = ctx}
      aligned (saCons {v = v} {vs = vs} {a = a} {as = as} sa sas) =
      let (ra , eqA , refA) = unquoteWithVis-roundtrip {app = app} aligned sa
          (ras , eqAs , refAs) = unquoteArgs-roundtrip {app = app} aligned sas
      in (visArg v ra ∷ ras) , (buildEq ra ras eqA eqAs , buildRef ra ras refA refAs)
      where
        buildEq : ∀ ra ras → Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom a ≡ Right ra
                → Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx vs as ≡ Right ras
                → Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx (v ∷ vs) (a ∷ as) ≡ Right (visArg v ra ∷ ras)
        buildEq ra ras eqA eqAs with Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom a
        buildEq _ ras refl eqAs | Right _ with Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx vs as
        buildEq _ _ refl refl | Right _ | Right _ = refl

        buildRef : ∀ ra ras → QuoteWith.reflectTerm pc app qEnv ra ≡ Right a
                 → QuoteWith.reflectArgs pc app qEnv ras ≡ Right as
                 → QuoteWith.reflectArgs pc app qEnv (visArg v ra ∷ ras) ≡ Right (a ∷ as)
        buildRef ra ras refA refAs with QuoteWith.checkVis pc app (toRVis v) | checkVis-toRVis pc app v
        ... | Right tt | refl with QuoteWith.reflectTerm pc app qEnv ra
        buildRef _ ras refl refAs | Right tt | refl | Right _ with QuoteWith.reflectArgs pc app qEnv ras
        buildRef _ _ refl refl | Right tt | refl | Right _ | Right _ = refl

    unquoteFieldArgs-roundtrip :
      ∀ {qEnv uEnv vEnv app ctx fvs as} →
      EnvAligned qEnv uEnv →
      SupportedFieldArgs uEnv vEnv ctx fvs as →
      Σ[ ras ∈ List (R.Arg R.Term) ]
        (Rebuild.unquoteFieldArgsWithVis pc uEnv vEnv ctx fvs as ≡ Right ras
         × QuoteWith.reflectArgs pc app qEnv ras ≡ Right as)
    unquoteFieldArgs-roundtrip _ sfaNil = [] , (refl , refl)
    unquoteFieldArgs-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {app = app} {ctx = ctx}
      aligned (sfaCons {v = v} {vt = vt} {fvs = fvs} {a = a} {as = as} sa sas) =
      let (ra , eqA , refA) = unquoteWithVis-roundtrip {app = app} aligned sa
          (ras , eqAs , refAs) = unquoteFieldArgs-roundtrip {app = app} aligned sas
      in (visArg v ra ∷ ras) , (buildEq ra ras eqA eqAs , buildRef ra ras refA refAs)
      where
        buildEq : ∀ ra ras → Rebuild.unquoteWithVis pc uEnv vEnv ctx vt a ≡ Right ra
                → Rebuild.unquoteFieldArgsWithVis pc uEnv vEnv ctx fvs as ≡ Right ras
                → Rebuild.unquoteFieldArgsWithVis pc uEnv vEnv ctx ((v , vt) ∷ fvs) (a ∷ as) ≡ Right (visArg v ra ∷ ras)
        buildEq ra ras eqA eqAs with Rebuild.unquoteWithVis pc uEnv vEnv ctx vt a
        buildEq _ ras refl eqAs | Right _ with Rebuild.unquoteFieldArgsWithVis pc uEnv vEnv ctx fvs as
        buildEq _ _ refl refl | Right _ | Right _ = refl

        buildRef : ∀ ra ras → QuoteWith.reflectTerm pc app qEnv ra ≡ Right a
                 → QuoteWith.reflectArgs pc app qEnv ras ≡ Right as
                 → QuoteWith.reflectArgs pc app qEnv (visArg v ra ∷ ras) ≡ Right (a ∷ as)
        buildRef ra ras refA refAs with QuoteWith.checkVis pc app (toRVis v) | checkVis-toRVis pc app v
        ... | Right tt | refl with QuoteWith.reflectTerm pc app qEnv ra
        buildRef _ ras refl refAs | Right tt | refl | Right _ with QuoteWith.reflectArgs pc app qEnv ras
        buildRef _ _ refl refl | Right tt | refl | Right _ | Right _ = refl

    unquoteWithVis-roundtrip :
      ∀ {qEnv uEnv vEnv app ctx vt t} →
      EnvAligned qEnv uEnv →
      SupportedTerm uEnv vEnv ctx vt t →
      Σ[ r ∈ R.Term ]
        (Rebuild.unquoteWithVis pc uEnv vEnv ctx vt t ≡ Right r
         × QuoteWith.reflectTerm pc app qEnv r ≡ Right t)
    unquoteWithVis-roundtrip {app = app} aligned (stSpine {t = RVar _} sp) =
      let (r , eq , sh) = unquoteSpine-roundtrip {app = app} aligned sp
      in r , (cong (_<$>_ {{iFunctorEither}} fst) eq , spineHead-reflect sh)
    unquoteWithVis-roundtrip {app = app} aligned (stSpine {t = RDef _} sp) =
      let (r , eq , sh) = unquoteSpine-roundtrip {app = app} aligned sp
      in r , (cong (_<$>_ {{iFunctorEither}} fst) eq , spineHead-reflect sh)
    unquoteWithVis-roundtrip {app = app} aligned (stSpine {t = RApp _ _} sp) =
      let (r , eq , sh) = unquoteSpine-roundtrip {app = app} aligned sp
      in r , (cong (_<$>_ {{iFunctorEither}} fst) eq , spineHead-reflect sh)
    unquoteWithVis-roundtrip {app = app} aligned (stLam {v = v} sb) =
      let (rb , eqB , refB) = unquoteWithVis-roundtrip {app = app} aligned sb
      in R.lam (toRVis v) (R.abs (primStringFromList "x") rb)
       , (cong (_<$>_ {{iFunctorEither}} (λ b → R.lam (toRVis v) (R.abs (primStringFromList "x") b))) eqB
         , buildRef rb refB)
      where
        buildRef : ∀ rb → QuoteWith.reflectTerm pc app _ rb ≡ Right _
                 → QuoteWith.reflectTerm pc app _ (R.lam (toRVis v) (R.abs (primStringFromList "x") rb))
                   ≡ Right (RLam _)
        buildRef rb refB with QuoteWith.checkVis pc app (toRVis v) | checkVis-toRVis pc app v
        ... | Right tt | refl = cong (_<$>_ {{iFunctorEither}} RLam) refB
    unquoteWithVis-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {app = app} {ctx = ctx} {vt = vt}
      aligned (stDataCon {d = d} {c = c} {nm = nm} {fvs = fvs} {args = args} eqN eqV sargs) =
      let (ras , eqArgs , refArgs) = unquoteFieldArgs-roundtrip {app = app} aligned sargs
          eqLk = conAligned aligned d c nm eqN
      in R.con nm (placeholders (pc d) ++ ras) , (unquoteDataCon-eq uEnv vEnv ctx vt d c nm fvs args ras eqN eqV eqArgs , buildRef ras eqLk refArgs)
      where
        buildRef : ∀ ras → lookupQName nm (qeCons qEnv) ≡ Just (d , c)
                 → QuoteWith.reflectArgs pc app qEnv ras ≡ Right args
                 → QuoteWith.reflectTerm pc app qEnv (R.con nm (placeholders (pc d) ++ ras)) ≡ Right (RDataCon d c args)
        buildRef ras eqLk refArgs =
          trans (cong (QuoteWith.reflectConLookup pc app qEnv nm (placeholders (pc d) ++ ras)) eqLk)
                (trans (cong (λ m → _>>=_ {{iMonadEither}} m (λ r → Right (RDataCon d c r)))
                             (reflectFields-strips-placeholders pc app qEnv (pc d) ras))
                       (eitherBind-right (λ r → Right (RDataCon d c r)) refArgs))
    unquoteWithVis-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {app = app} {ctx = ctx} {vt = vt}
      aligned (stRec {r = r} {nm = nm} {pvs = pvs} {ps = ps} eqN eqV sargs) =
      let (ras , eqArgs , refArgs) = unquoteArgs-roundtrip {app = app} aligned sargs
          (eqDef , eqData , eqRec) = recAligned aligned r nm eqN
      in R.def nm ras , (unquoteRec-eq uEnv vEnv ctx vt r nm pvs ps ras eqN eqV eqArgs , buildRef ras eqDef eqData eqRec refArgs)
      where
        buildRef : ∀ ras → lookupQName nm (qeDefs qEnv) ≡ Nothing
                 → lookupQName nm (qeDatas qEnv) ≡ Nothing
                 → lookupQName nm (qeRecs qEnv) ≡ Just r
                 → QuoteWith.reflectArgs pc app qEnv ras ≡ Right ps
                 → QuoteWith.reflectTerm pc app qEnv (R.def nm ras) ≡ Right (RRec r ps)
        buildRef ras eqDef eqData eqRec refArgs =
          trans (cong (QuoteWith.reflectDefLookup pc app qEnv nm ras) eqDef)
                (go eqData eqRec refArgs)
          where
            go : lookupQName nm (qeDatas qEnv) ≡ Nothing
               → lookupQName nm (qeRecs qEnv) ≡ Just r
               → QuoteWith.reflectArgs pc app qEnv ras ≡ Right ps
               → QuoteWith.reflectDefLookup pc app qEnv nm ras Nothing ≡ Right (RRec r ps)
            go eD eR eA with lookupQName nm (qeDatas qEnv)
            go refl eR eA | Nothing with lookupQName nm (qeRecs qEnv)
            go refl refl eA | Nothing | Just _ = eitherBind-right (λ r' → Right (RRec r r')) eA
    unquoteWithVis-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {app = app} {ctx = ctx} {vt = vt}
      aligned (stRecCon {r = r} {nm = nm} {fvs = fvs} {args = args} eqN eqV sargs) =
      let (ras , eqArgs , refArgs) = unquoteFieldArgs-roundtrip {app = app} aligned sargs
          (eqCon , eqRecCon) = recConAligned aligned r nm eqN
      in R.con nm ras , (unquoteRecCon-eq uEnv vEnv ctx vt r nm fvs args ras eqN eqV eqArgs , buildRef ras eqCon eqRecCon refArgs)
      where
        buildRef : ∀ ras → lookupQName nm (qeCons qEnv) ≡ Nothing
                 → lookupQName nm (qeRecCons qEnv) ≡ Just r
                 → QuoteWith.reflectArgs pc app qEnv ras ≡ Right args
                 → QuoteWith.reflectTerm pc app qEnv (R.con nm ras) ≡ Right (RRecCon r args)
        buildRef ras eqCon eqRecCon refArgs =
          trans (cong (QuoteWith.reflectConLookup pc app qEnv nm ras) eqCon)
                (go eqRecCon refArgs)
          where
            go : lookupQName nm (qeRecCons qEnv) ≡ Just r
               → QuoteWith.reflectArgs pc app qEnv ras ≡ Right args
               → QuoteWith.reflectConLookup pc app qEnv nm ras Nothing ≡ Right (RRecCon r args)
            go eR eA with lookupQName nm (qeRecCons qEnv)
            go refl eA | Just _ = cong (_<$>_ {{iFunctorEither}} (RRecCon r)) eA
    unquoteWithVis-roundtrip _ stSet = R.agda-sort (R.lit zero) , (refl , refl)
    unquoteWithVis-roundtrip _ (stChar c) = R.lit (R.char c) , (refl , refl)

------------------------------------------------------------------------
-- 6. Compatibility with checked transformation pipelines

sameInterface-len : ∀ {ds es} → SameInterface ds es → listLen es ≡ listLen ds
sameInterface-len done = refl
sameInterface-len (fixed si) = cong suc (sameInterface-len si)
sameInterface-len (edited si) = cong suc (sameInterface-len si)

transform-preserves-defCount : ∀ f s → listLen (rawDefs (transform f s)) ≡ listLen (rawDefs s)
transform-preserves-defCount f s = sameInterface-len (preserves-transform f s)

runPipeline-preserves-defCount : ∀ fs s → listLen (rawDefs (runPipeline fs s)) ≡ listLen (rawDefs s)
runPipeline-preserves-defCount fs s = sameInterface-len (preserves-pipeline fs s)

pipeline-visEnv-count-preserved :
  ∀ p fs →
  listLen (veDefs (visibilities p)) ≡ listLen (rawDefs (whole p)) →
  listLen (veDefs (visibilities p)) ≡ listLen (rawDefs (runPipeline fs (whole p)))
pipeline-visEnv-count-preserved p fs eq =
  trans eq (sym (runPipeline-preserves-defCount fs (whole p)))

checkedPipeline-batch-interface :
  ∀ {p fl fs} →
  CheckedPipeline (whole p) fl fs →
  SameInterface (rawDefs (whole p)) (rawDefs (transform (fuse fs) (whole p)))
checkedPipeline-batch-interface {p = p} {fs = fs} _ =
  preserves-transform (fuse fs) (whole p)
