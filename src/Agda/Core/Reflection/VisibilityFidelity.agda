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
import Agda.Core.Reflection.MetadataConsistency as MC
open import Agda.Core.Reflection.Discover using (Program; whole; visibilities)
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws
open import Agda.Core.Reflection.CheckedPipeline using (CheckedPipeline; toBatch)

module Agda.Core.Reflection.VisibilityFidelity where
open MC public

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

------------------------------------------------------------------------
-- 2b. General datatype parameter/index splitting theorems

data _<ℕ_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero <ℕ suc n
  s<s : ∀ {m n} → m <ℕ n → suc m <ℕ suc n

private
  app-nil-r : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
  app-nil-r []       = refl
  app-nil-r (x ∷ xs) = cong (x ∷_) (app-nil-r xs)

  app-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  app-assoc []       _  _  = refl
  app-assoc (x ∷ xs) ys zs = cong (x ∷_) (app-assoc xs ys zs)

  rev-acc : ∀ {A : Set} (xs acc : List A) → foldl (flip _∷_) acc xs ≡ reverse xs ++ acc
  rev-acc []       _   = refl
  rev-acc (x ∷ xs) acc =
    trans (rev-acc xs (x ∷ acc))
          (trans (sym (app-assoc (reverse xs) (x ∷ []) acc))
                 (cong (_++ acc) (sym (rev-acc xs (x ∷ [])))))

  rev-cons : ∀ {A : Set} (x : A) (xs : List A) → reverse (x ∷ xs) ≡ reverse xs ++ (x ∷ [])
  rev-cons x xs = rev-acc xs (x ∷ [])

  rev-len : ∀ {A : Set} (xs : List A) → listLen (reverse xs) ≡ listLen xs
  rev-len []       = refl
  rev-len (x ∷ xs) =
    trans (cong listLen (rev-cons x xs))
          (trans (len-app (reverse xs) (x ∷ []))
                 (trans (add-one (listLen (reverse xs))) (cong suc (rev-len xs))))
    where
      len-app : ∀ {A : Set} (ys zs : List A) → listLen (ys ++ zs) ≡ listLen ys + listLen zs
      len-app []       _  = refl
      len-app (_ ∷ ys) zs = cong suc (len-app ys zs)

      add-one : ∀ m → m + 1 ≡ suc m
      add-one zero    = refl
      add-one (suc m) = cong suc (add-one m)

  add-zero-r : ∀ m → m + zero ≡ m
  add-zero-r zero    = refl
  add-zero-r (suc m) = cong suc (add-zero-r m)

  add-suc-r : ∀ m n → m + suc n ≡ suc m + n
  add-suc-r zero    _ = refl
  add-suc-r (suc m) n = cong suc (add-suc-r m n)

  splitDataAcc-append :
    ∀ d acc ps is →
    splitDataAcc d (listLen ps) acc (ps ++ is) ≡ Right (RData d (reverse acc ++ ps) is)
  splitDataAcc-append d acc [] is rewrite app-nil-r (reverse acc) = refl
  splitDataAcc-append d acc (p ∷ ps) is =
    trans (splitDataAcc-append d (p ∷ acc) ps is)
          (cong (λ xs → Right (RData d xs is))
                (trans (cong (_++ ps) (rev-cons p acc))
                       (app-assoc (reverse acc) (p ∷ []) ps)))

  splitDataAcc-short-gen :
    ∀ d n acc args →
    listLen args <ℕ n →
    splitDataAcc d n acc args ≡ Left "missing datatype parameter"
  splitDataAcc-short-gen _ (suc _) _ [] z<s = refl
  splitDataAcc-short-gen d (suc n) acc (a ∷ args) (s<s lt) =
    splitDataAcc-short-gen d n (a ∷ acc) args lt

  splitDataAcc-reconstruct :
    ∀ d n acc args d′ ps is →
    splitDataAcc d n acc args ≡ Right (RData d′ ps is) →
    d′ ≡ d × (listLen ps ≡ listLen acc + n × ps ++ is ≡ reverse acc ++ args)
  splitDataAcc-reconstruct d zero acc args _ _ _ refl =
    refl , (trans (rev-len acc) (sym (add-zero-r (listLen acc))) , refl)
  splitDataAcc-reconstruct d (suc n) acc (a ∷ args) d′ ps is eq =
    let (eqD , eqLen , eqApp) = splitDataAcc-reconstruct d n (a ∷ acc) args d′ ps is eq
    in eqD
     , (trans eqLen (sym (add-suc-r (listLen acc) n))
     , trans eqApp (trans (cong (_++ args) (rev-cons a acc))
                          (app-assoc (reverse acc) (a ∷ []) args)))

-- General parameter/index splitting theorem for arbitrary parameter and index lists.
splitData-append : ∀ d ps is → splitData d (listLen ps) (ps ++ is) ≡ Right (RData d ps is)
splitData-append d ps is = splitDataAcc-append d [] ps is

-- Rejection of insufficient arguments for arbitrary parameter counts.
splitData-short : ∀ d n args → listLen args <ℕ n → splitData d n args ≡ Left "missing datatype parameter"
splitData-short d n args lt = splitDataAcc-short-gen d n [] args lt

-- Reconstruction of the original argument list (and argument order preservation).
splitData-reconstruct :
  ∀ d n args d′ ps is →
  splitData d n args ≡ Right (RData d′ ps is) →
  d′ ≡ d × (listLen ps ≡ n × ps ++ is ≡ args)
splitData-reconstruct d n args d′ ps is eq =
  splitDataAcc-reconstruct d n [] args d′ ps is eq

-- Uniqueness of list decomposition for fixed prefix length.
append-split-unique :
  ∀ {A : Set} (ps₁ is₁ ps₂ is₂ : List A) →
  ps₁ ++ is₁ ≡ ps₂ ++ is₂ →
  listLen ps₁ ≡ listLen ps₂ →
  ps₁ ≡ ps₂ × is₁ ≡ is₂
append-split-unique [] [] [] [] refl refl = refl , refl
append-split-unique [] is₁ [] is₂ eq refl = refl , eq
append-split-unique (p₁ ∷ ps₁) is₁ (p₂ ∷ ps₂) is₂ eq eqLen =
  let (eqHead , eqTail) = cons-inj eq
      (eqPs , eqIs) = append-split-unique ps₁ is₁ ps₂ is₂ eqTail (suc-inj eqLen)
  in cong₂ _∷_ eqHead eqPs , eqIs
  where
    cons-inj : ∀ {A : Set} {x y : A} {xs ys : List A} → x ∷ xs ≡ y ∷ ys → x ≡ y × xs ≡ ys
    cons-inj refl = refl , refl

    suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
    suc-inj refl = refl

-- Uniqueness of the parameter/index decomposition returned by `splitData`.
splitData-unique :
  ∀ d n args ps₁ is₁ ps₂ is₂ →
  splitData d n args ≡ Right (RData d ps₁ is₁) →
  splitData d n args ≡ Right (RData d ps₂ is₂) →
  ps₁ ≡ ps₂ × is₁ ≡ is₂
splitData-unique d n args ps₁ is₁ ps₂ is₂ eq₁ eq₂ =
  let (_ , len₁ , app₁) = splitData-reconstruct d n args d ps₁ is₁ eq₁
      (_ , len₂ , app₂) = splitData-reconstruct d n args d ps₂ is₂ eq₂
  in append-split-unique ps₁ is₁ ps₂ is₂ (trans app₁ (sym app₂)) (trans len₁ (sym len₂))

splitDataAcc-short : ∀ d k acc → splitDataAcc d (suc k) acc [] ≡ Left "missing datatype parameter"
splitDataAcc-short _ _ _ = refl

splitData-zero : ∀ d is → splitData d zero is ≡ Right (RData d [] is)
splitData-zero d is = splitData-append d [] is

splitData-one : ∀ d p is → splitData d 1 (p ∷ is) ≡ Right (RData d (p ∷ []) is)
splitData-one d p is = splitData-append d (p ∷ []) is

splitData-two : ∀ d p₁ p₂ is → splitData d 2 (p₁ ∷ p₂ ∷ is) ≡ Right (RData d (p₁ ∷ p₂ ∷ []) is)
splitData-two d p₁ p₂ is = splitData-append d (p₁ ∷ p₂ ∷ []) is

splitData-missing : ∀ d k → splitData d (suc k) [] ≡ Left "missing datatype parameter"
splitData-missing d k = splitData-short d (suc k) [] z<s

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
-- 5. General round-trip fidelity on the extended supported fragment
--    (neutral spines, lambdas, arbitrary parameterized/indexed `RData`,
--    `RDataCon`, records, dependent `RPi` in `Set₀`, `Set₀`, and `Char` literals)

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
    stSpine   : ∀ {vt vt' t} → SupportedSpine uEnv vEnv ctx vt' t → SupportedTerm uEnv vEnv ctx vt t
    stLam     : ∀ {v dom cod b} → SupportedTerm uEnv vEnv (dom ∷ ctx) cod b
              → SupportedTerm uEnv vEnv ctx (vPi v dom cod) (RLam b)
    stData    : ∀ {vt d nm pvs ivs ps is}
              → nthMaybe d (ueDatas uEnv) ≡ Just nm
              → nthMaybe d (veDataPars vEnv) ≡ Just pvs
              → nthMaybe d (veDataIxs vEnv) ≡ Just ivs
              → SupportedArgs uEnv vEnv ctx pvs ps
              → SupportedArgs uEnv vEnv ctx ivs is
              → SupportedTerm uEnv vEnv ctx vt (RData d ps is)
    stDataCon : ∀ {vt d c nm fvs args}
              → (_>>=_ {{iMonadMaybe}} (nthMaybe d (ueCons uEnv)) (nthMaybe c)) ≡ Just nm
              → (_>>=_ {{iMonadMaybe}} (nthMaybe d (veCons vEnv)) (nthMaybe c)) ≡ Just fvs
              → SupportedFieldArgs uEnv vEnv ctx fvs args
              → SupportedTerm uEnv vEnv ctx vt (RDataCon d c args)
    stRec     : ∀ {vt r nm pvs ps}
              → nthMaybe r (ueRecs uEnv) ≡ Just nm
              → nthMaybe r (veRecPars vEnv) ≡ Just pvs
              → SupportedArgs uEnv vEnv ctx pvs ps
              → SupportedTerm uEnv vEnv ctx vt (RRec r ps)
    stRecCon  : ∀ {vt r nm fvs args}
              → nthMaybe r (ueRecCons uEnv) ≡ Just nm
              → nthMaybe r (veRecCons vEnv) ≡ Just fvs
              → SupportedFieldArgs uEnv vEnv ctx fvs args
              → SupportedTerm uEnv vEnv ctx vt (RRecCon r args)
    stPiVis   : ∀ {v domVt codVt q dom cod}
              → SupportedTerm uEnv vEnv ctx vAtom dom
              → SupportedTerm uEnv vEnv (domVt ∷ ctx) codVt cod
              → SupportedTerm uEnv vEnv ctx (vPi v domVt codVt)
                  (RPi q (REl (RSTyp RLZero) dom) (REl (RSTyp RLZero) cod))
    stPiAtom  : ∀ {q dom cod}
              → SupportedTerm uEnv vEnv ctx vAtom dom
              → SupportedTerm uEnv vEnv (vAtom ∷ ctx) vAtom cod
              → SupportedTerm uEnv vEnv ctx vAtom
                  (RPi q (REl (RSTyp RLZero) dom) (REl (RSTyp RLZero) cod))
    stSet     : ∀ {vt} → SupportedTerm uEnv vEnv ctx vt (RSort (RSTyp RLZero))
    stChar    : ∀ {vt} (c : Char) → SupportedTerm uEnv vEnv ctx vt (RLit (LChar c))

supportedArgs-len :
  ∀ {uEnv vEnv ctx vs as} →
  SupportedArgs uEnv vEnv ctx vs as →
  listLen as ≡ listLen vs
supportedArgs-len saNil = refl
supportedArgs-len (saCons _ sas) = cong suc (supportedArgs-len sas)

quoteQty-unquoteQty : ∀ q → quoteQty (unquoteQty q) ≡ q
quoteQty-unquoteQty Q0     = refl
quoteQty-unquoteQty QOmega = refl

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
    appData : Nat → List RawTerm → Either String RawTerm
    appData i = splitData i (pc i)

    unquoteData-eq : ∀ uEnv vEnv ctx vt d nm pvs ivs ps is rps ris →
      nthMaybe d (ueDatas uEnv) ≡ Just nm →
      nthMaybe d (veDataPars vEnv) ≡ Just pvs →
      nthMaybe d (veDataIxs vEnv) ≡ Just ivs →
      Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx pvs ps ≡ Right rps →
      Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx ivs is ≡ Right ris →
      Rebuild.unquoteWithVis pc uEnv vEnv ctx vt (RData d ps is) ≡ Right (R.def nm (rps ++ ris))
    unquoteData-eq uEnv vEnv ctx vt d nm pvs ivs ps is rps ris eN eP eI eqP eqI
      with nthMaybe d (ueDatas uEnv) | nthMaybe d (veDataPars vEnv) | nthMaybe d (veDataIxs vEnv)
    unquoteData-eq uEnv vEnv ctx _ _ nm pvs ivs ps is rps ris refl refl refl eqP eqI | Just _ | Just _ | Just _
      with Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx pvs ps
    unquoteData-eq uEnv vEnv ctx _ _ nm pvs ivs ps is rps ris refl refl refl refl eqI | Just _ | Just _ | Just _ | Right _
      with Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx ivs is
    unquoteData-eq _ _ _ _ _ _ _ _ _ _ _ _ refl refl refl refl refl | Just _ | Just _ | Just _ | Right _ | Right _ = refl
    unquoteData-eq _ _ _ _ _ _ _ _ _ _ _ _ () _ _ _ _ | Nothing | _ | _
    unquoteData-eq _ _ _ _ _ _ _ _ _ _ _ _ _ () _ _ _ | Just _ | Nothing | _
    unquoteData-eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ () _ _ | Just _ | Just _ | Nothing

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
      ∀ {qEnv uEnv vEnv ctx vt t} →
      EnvAligned qEnv uEnv →
      VisAligned pc uEnv vEnv →
      SupportedSpine uEnv vEnv ctx vt t →
      Σ[ r ∈ R.Term ]
        (Rebuild.unquoteSpine pc uEnv vEnv ctx t ≡ Right (r , vt)
         × SpineHead qEnv pc appData r t)
    unquoteSpine-roundtrip {ctx = ctx} _ _ (ssVar {i = i} eq) with nthMaybe i ctx
    unquoteSpine-roundtrip _ _ (ssVar {i = i} refl) | Just _ = R.var i [] , (refl , shVar refl)
    unquoteSpine-roundtrip {uEnv = uEnv} {vEnv = vEnv} aligned _ (ssDef {i = i} {nm = nm} eqN eqV)
      with nthMaybe i (ueDefs uEnv) in eqN' | nthMaybe i (veDefs vEnv)
    unquoteSpine-roundtrip aligned _ (ssDef refl refl) | Just nm | Just _ =
      R.def nm [] , (refl , shDef (defAligned aligned _ nm eqN') refl)
    unquoteSpine-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx}
      aligned vAligned (ssApp {f = f} {a = a} {v = v} {dom = dom} {cod = cod} sf sa) =
      let (rf , eqF , shF) = unquoteSpine-roundtrip aligned vAligned sf
          (ra , eqA , refA) = unquoteWithVis-roundtrip aligned vAligned sa
      in step rf eqF shF ra eqA refA
      where
        step : ∀ rf → Rebuild.unquoteSpine pc uEnv vEnv ctx f ≡ Right (rf , vPi v dom cod)
             → SpineHead qEnv pc appData rf f
             → ∀ ra → Rebuild.unquoteWithVis pc uEnv vEnv ctx dom a ≡ Right ra
             → Quotation.reflectTerm pc qEnv ra ≡ Right a
             → Σ[ r ∈ R.Term ] (Rebuild.unquoteSpine pc uEnv vEnv ctx (RApp f a) ≡ Right (r , cod)
                                × SpineHead qEnv pc appData r (RApp f a))
        step (R.var x args) eqF (shVar {rargs = rargs} eqArgs) ra eqA refA
          with Rebuild.unquoteSpine pc uEnv vEnv ctx f
        ... | Left _ = case eqF of λ ()
        ... | Right (rf' , vt') with eqF
        ...   | refl with Rebuild.unquoteWithVis pc uEnv vEnv ctx dom a
        ...     | Left _ = case eqA of λ ()
        ...     | Right ra' with eqA
        ...       | refl =
          let eqOne = reflectArgs-one pc appData qEnv v ra refA
              eqAll = reflectArgs-app pc appData qEnv args (visArg v ra ∷ []) eqArgs eqOne
              shNew = transport (SpineHead qEnv pc appData (R.var x (args ++ (visArg v ra ∷ []))))
                                (foldRawApps-gen-++ pc appData (RVar x) rargs (a ∷ []))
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
          let eqOne = reflectArgs-one pc appData qEnv v ra refA
              eqAll = reflectArgs-app pc appData qEnv args (visArg v ra ∷ []) eqArgs eqOne
              shNew = transport (SpineHead qEnv pc appData (R.def n (args ++ (visArg v ra ∷ []))))
                                (foldRawApps-gen-++ pc appData (RDef i) rargs (a ∷ []))
                                (shDef eqLk eqAll)
          in R.def n (args ++ (visArg v ra ∷ [])) , (refl , shNew)

    unquoteArgs-roundtrip :
      ∀ {qEnv uEnv vEnv ctx vs as} →
      EnvAligned qEnv uEnv →
      VisAligned pc uEnv vEnv →
      SupportedArgs uEnv vEnv ctx vs as →
      Σ[ ras ∈ List (R.Arg R.Term) ]
        (Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx vs as ≡ Right ras
         × Quotation.reflectArgs pc qEnv ras ≡ Right as)
    unquoteArgs-roundtrip _ _ saNil = [] , (refl , refl)
    unquoteArgs-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx}
      aligned vAligned (saCons {v = v} {vs = vs} {a = a} {as = as} sa sas) =
      let (ra , eqA , refA) = unquoteWithVis-roundtrip aligned vAligned sa
          (ras , eqAs , refAs) = unquoteArgs-roundtrip aligned vAligned sas
      in (visArg v ra ∷ ras) , (buildEq ra ras eqA eqAs , buildRef ra ras refA refAs)
      where
        buildEq : ∀ ra ras → Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom a ≡ Right ra
                → Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx vs as ≡ Right ras
                → Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx (v ∷ vs) (a ∷ as) ≡ Right (visArg v ra ∷ ras)
        buildEq ra ras eqA eqAs with Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom a
        buildEq _ ras refl eqAs | Right _ with Rebuild.unquoteArgsWithVis pc uEnv vEnv ctx vs as
        buildEq _ _ refl refl | Right _ | Right _ = refl

        buildRef : ∀ ra ras → Quotation.reflectTerm pc qEnv ra ≡ Right a
                 → Quotation.reflectArgs pc qEnv ras ≡ Right as
                 → Quotation.reflectArgs pc qEnv (visArg v ra ∷ ras) ≡ Right (a ∷ as)
        buildRef ra ras refA refAs with QuoteWith.checkVis pc appData (toRVis v) | checkVis-toRVis pc appData v
        ... | Right tt | refl with Quotation.reflectTerm pc qEnv ra
        buildRef _ ras refl refAs | Right tt | refl | Right _ with Quotation.reflectArgs pc qEnv ras
        buildRef _ _ refl refl | Right tt | refl | Right _ | Right _ = refl

    unquoteFieldArgs-roundtrip :
      ∀ {qEnv uEnv vEnv ctx fvs as} →
      EnvAligned qEnv uEnv →
      VisAligned pc uEnv vEnv →
      SupportedFieldArgs uEnv vEnv ctx fvs as →
      Σ[ ras ∈ List (R.Arg R.Term) ]
        (Rebuild.unquoteFieldArgsWithVis pc uEnv vEnv ctx fvs as ≡ Right ras
         × Quotation.reflectArgs pc qEnv ras ≡ Right as)
    unquoteFieldArgs-roundtrip _ _ sfaNil = [] , (refl , refl)
    unquoteFieldArgs-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx}
      aligned vAligned (sfaCons {v = v} {vt = vt} {fvs = fvs} {a = a} {as = as} sa sas) =
      let (ra , eqA , refA) = unquoteWithVis-roundtrip aligned vAligned sa
          (ras , eqAs , refAs) = unquoteFieldArgs-roundtrip aligned vAligned sas
      in (visArg v ra ∷ ras) , (buildEq ra ras eqA eqAs , buildRef ra ras refA refAs)
      where
        buildEq : ∀ ra ras → Rebuild.unquoteWithVis pc uEnv vEnv ctx vt a ≡ Right ra
                → Rebuild.unquoteFieldArgsWithVis pc uEnv vEnv ctx fvs as ≡ Right ras
                → Rebuild.unquoteFieldArgsWithVis pc uEnv vEnv ctx ((v , vt) ∷ fvs) (a ∷ as) ≡ Right (visArg v ra ∷ ras)
        buildEq ra ras eqA eqAs with Rebuild.unquoteWithVis pc uEnv vEnv ctx vt a
        buildEq _ ras refl eqAs | Right _ with Rebuild.unquoteFieldArgsWithVis pc uEnv vEnv ctx fvs as
        buildEq _ _ refl refl | Right _ | Right _ = refl

        buildRef : ∀ ra ras → Quotation.reflectTerm pc qEnv ra ≡ Right a
                 → Quotation.reflectArgs pc qEnv ras ≡ Right as
                 → Quotation.reflectArgs pc qEnv (visArg v ra ∷ ras) ≡ Right (a ∷ as)
        buildRef ra ras refA refAs with QuoteWith.checkVis pc appData (toRVis v) | checkVis-toRVis pc appData v
        ... | Right tt | refl with Quotation.reflectTerm pc qEnv ra
        buildRef _ ras refl refAs | Right tt | refl | Right _ with Quotation.reflectArgs pc qEnv ras
        buildRef _ _ refl refl | Right tt | refl | Right _ | Right _ = refl

    unquoteWithVis-roundtrip :
      ∀ {qEnv uEnv vEnv ctx vt t} →
      EnvAligned qEnv uEnv →
      VisAligned pc uEnv vEnv →
      SupportedTerm uEnv vEnv ctx vt t →
      Σ[ r ∈ R.Term ]
        (Rebuild.unquoteWithVis pc uEnv vEnv ctx vt t ≡ Right r
         × Quotation.reflectTerm pc qEnv r ≡ Right t)
    unquoteWithVis-roundtrip aligned vAligned (stSpine {t = RVar _} sp) =
      let (r , eq , sh) = unquoteSpine-roundtrip aligned vAligned sp
      in r , (cong (_<$>_ {{iFunctorEither}} fst) eq , spineHead-reflect sh)
    unquoteWithVis-roundtrip aligned vAligned (stSpine {t = RDef _} sp) =
      let (r , eq , sh) = unquoteSpine-roundtrip aligned vAligned sp
      in r , (cong (_<$>_ {{iFunctorEither}} fst) eq , spineHead-reflect sh)
    unquoteWithVis-roundtrip aligned vAligned (stSpine {t = RApp _ _} sp) =
      let (r , eq , sh) = unquoteSpine-roundtrip aligned vAligned sp
      in r , (cong (_<$>_ {{iFunctorEither}} fst) eq , spineHead-reflect sh)
    unquoteWithVis-roundtrip aligned vAligned (stLam {v = v} sb) =
      let (rb , eqB , refB) = unquoteWithVis-roundtrip aligned vAligned sb
      in R.lam (toRVis v) (R.abs (primStringFromList "x") rb)
       , (cong (_<$>_ {{iFunctorEither}} (λ b → R.lam (toRVis v) (R.abs (primStringFromList "x") b))) eqB
         , buildRef rb refB)
      where
        buildRef : ∀ rb → Quotation.reflectTerm pc _ rb ≡ Right _
                 → Quotation.reflectTerm pc _ (R.lam (toRVis v) (R.abs (primStringFromList "x") rb))
                   ≡ Right (RLam _)
        buildRef rb refB with QuoteWith.checkVis pc appData (toRVis v) | checkVis-toRVis pc appData v
        ... | Right tt | refl = cong (_<$>_ {{iFunctorEither}} RLam) refB
    unquoteWithVis-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx} {vt = vt}
      aligned vAligned (stData {d = d} {nm = nm} {pvs = pvs} {ivs = ivs} {ps = ps} {is = is} eqN eqP eqI sps sis) =
      let (rps , eqPs , refPs) = unquoteArgs-roundtrip aligned vAligned sps
          (ris , eqIs , refIs) = unquoteArgs-roundtrip aligned vAligned sis
          (eqDef , eqData) = dataAligned aligned d nm eqN
          eqLen = trans (supportedArgs-len sps) (dataParCounts vAligned d pvs eqP)
          eqArgs = reflectArgs-app pc appData qEnv rps ris refPs refIs
      in R.def nm (rps ++ ris)
       , (unquoteData-eq uEnv vEnv ctx vt d nm pvs ivs ps is rps ris eqN eqP eqI eqPs eqIs
         , buildRef (rps ++ ris) eqDef eqData eqArgs eqLen)
      where
        buildRef : ∀ rargs → lookupQName nm (qeDefs qEnv) ≡ Nothing
                 → lookupQName nm (qeDatas qEnv) ≡ Just d
                 → Quotation.reflectArgs pc qEnv rargs ≡ Right (ps ++ is)
                 → listLen ps ≡ pc d
                 → Quotation.reflectTerm pc qEnv (R.def nm rargs) ≡ Right (RData d ps is)
        buildRef rargs eqDef eqData eqArgs eqLen =
          trans (cong (QuoteWith.reflectDefLookup pc appData qEnv nm rargs) eqDef)
                (go eqData eqArgs eqLen)
          where
            go : lookupQName nm (qeDatas qEnv) ≡ Just d
               → Quotation.reflectArgs pc qEnv rargs ≡ Right (ps ++ is)
               → listLen ps ≡ pc d
               → QuoteWith.reflectDefLookup pc appData qEnv nm rargs Nothing ≡ Right (RData d ps is)
            go eD eA eL with lookupQName nm (qeDatas qEnv)
            go refl eA eL | Just _ =
              trans (eitherBind-right (splitData d (pc d)) eA)
                    (trans (cong (λ k → splitData d k (ps ++ is)) (sym eL))
                           (splitData-append d ps is))
    unquoteWithVis-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx} {vt = vt}
      aligned vAligned (stDataCon {d = d} {c = c} {nm = nm} {fvs = fvs} {args = args} eqN eqV sargs) =
      let (ras , eqArgs , refArgs) = unquoteFieldArgs-roundtrip aligned vAligned sargs
          eqLk = conAligned aligned d c nm eqN
      in R.con nm (placeholders (pc d) ++ ras) , (unquoteDataCon-eq uEnv vEnv ctx vt d c nm fvs args ras eqN eqV eqArgs , buildRef ras eqLk refArgs)
      where
        buildRef : ∀ ras → lookupQName nm (qeCons qEnv) ≡ Just (d , c)
                 → Quotation.reflectArgs pc qEnv ras ≡ Right args
                 → Quotation.reflectTerm pc qEnv (R.con nm (placeholders (pc d) ++ ras)) ≡ Right (RDataCon d c args)
        buildRef ras eqLk refArgs =
          trans (cong (QuoteWith.reflectConLookup pc appData qEnv nm (placeholders (pc d) ++ ras)) eqLk)
                (trans (cong (λ m → _>>=_ {{iMonadEither}} m (λ r → Right (RDataCon d c r)))
                             (reflectFields-strips-placeholders pc appData qEnv (pc d) ras))
                       (eitherBind-right (λ r → Right (RDataCon d c r)) refArgs))
    unquoteWithVis-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx} {vt = vt}
      aligned vAligned (stRec {r = r} {nm = nm} {pvs = pvs} {ps = ps} eqN eqV sargs) =
      let (ras , eqArgs , refArgs) = unquoteArgs-roundtrip aligned vAligned sargs
          (eqDef , eqData , eqRec) = recAligned aligned r nm eqN
      in R.def nm ras , (unquoteRec-eq uEnv vEnv ctx vt r nm pvs ps ras eqN eqV eqArgs , buildRef ras eqDef eqData eqRec refArgs)
      where
        buildRef : ∀ ras → lookupQName nm (qeDefs qEnv) ≡ Nothing
                 → lookupQName nm (qeDatas qEnv) ≡ Nothing
                 → lookupQName nm (qeRecs qEnv) ≡ Just r
                 → Quotation.reflectArgs pc qEnv ras ≡ Right ps
                 → Quotation.reflectTerm pc qEnv (R.def nm ras) ≡ Right (RRec r ps)
        buildRef ras eqDef eqData eqRec refArgs =
          trans (cong (QuoteWith.reflectDefLookup pc appData qEnv nm ras) eqDef)
                (go eqData eqRec refArgs)
          where
            go : lookupQName nm (qeDatas qEnv) ≡ Nothing
               → lookupQName nm (qeRecs qEnv) ≡ Just r
               → Quotation.reflectArgs pc qEnv ras ≡ Right ps
               → QuoteWith.reflectDefLookup pc appData qEnv nm ras Nothing ≡ Right (RRec r ps)
            go eD eR eA with lookupQName nm (qeDatas qEnv)
            go refl eR eA | Nothing with lookupQName nm (qeRecs qEnv)
            go refl refl eA | Nothing | Just _ = eitherBind-right (λ r' → Right (RRec r r')) eA
    unquoteWithVis-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx} {vt = vt}
      aligned vAligned (stRecCon {r = r} {nm = nm} {fvs = fvs} {args = args} eqN eqV sargs) =
      let (ras , eqArgs , refArgs) = unquoteFieldArgs-roundtrip aligned vAligned sargs
          (eqCon , eqRecCon) = recConAligned aligned r nm eqN
      in R.con nm ras , (unquoteRecCon-eq uEnv vEnv ctx vt r nm fvs args ras eqN eqV eqArgs , buildRef ras eqCon eqRecCon refArgs)
      where
        buildRef : ∀ ras → lookupQName nm (qeCons qEnv) ≡ Nothing
                 → lookupQName nm (qeRecCons qEnv) ≡ Just r
                 → Quotation.reflectArgs pc qEnv ras ≡ Right args
                 → Quotation.reflectTerm pc qEnv (R.con nm ras) ≡ Right (RRecCon r args)
        buildRef ras eqCon eqRecCon refArgs =
          trans (cong (QuoteWith.reflectConLookup pc appData qEnv nm ras) eqCon)
                (go eqRecCon refArgs)
          where
            go : lookupQName nm (qeRecCons qEnv) ≡ Just r
               → Quotation.reflectArgs pc qEnv ras ≡ Right args
               → QuoteWith.reflectConLookup pc appData qEnv nm ras Nothing ≡ Right (RRecCon r args)
            go eR eA with lookupQName nm (qeRecCons qEnv)
            go refl eA | Just _ = cong (_<$>_ {{iFunctorEither}} (RRecCon r)) eA
    unquoteWithVis-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx}
      aligned vAligned (stPiVis {v = v} {domVt = domVt} {codVt = codVt} {q = q} {dom = dom} {cod = cod} sdom scod) =
      let (rDom , eqDom , refDom) = unquoteWithVis-roundtrip aligned vAligned sdom
          (rCod , eqCod , refCod) = unquoteWithVis-roundtrip aligned vAligned scod
      in R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
              (R.abs (primStringFromList "_") rCod)
       , (buildEq rDom rCod eqDom eqCod , buildRef rDom rCod refDom refCod)
      where
        buildEq : ∀ rDom rCod
                → Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom dom ≡ Right rDom
                → Rebuild.unquoteWithVis pc uEnv vEnv (domVt ∷ ctx) codVt cod ≡ Right rCod
                → Rebuild.unquoteWithVis pc uEnv vEnv ctx (vPi v domVt codVt)
                    (RPi q (REl (RSTyp RLZero) dom) (REl (RSTyp RLZero) cod))
                  ≡ Right (R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
                                (R.abs (primStringFromList "_") rCod))
        buildEq rDom rCod eqDom eqCod with Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom dom
        buildEq _ rCod refl eqCod | Right _ with Rebuild.unquoteWithVis pc uEnv vEnv (domVt ∷ ctx) codVt cod
        buildEq _ _ refl refl | Right _ | Right _ = refl

        buildRef : ∀ rDom rCod
                 → Quotation.reflectTerm pc qEnv rDom ≡ Right dom
                 → Quotation.reflectTerm pc qEnv rCod ≡ Right cod
                 → Quotation.reflectTerm pc qEnv
                     (R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
                           (R.abs (primStringFromList "_") rCod))
                   ≡ Right (RPi q (REl (RSTyp RLZero) dom) (REl (RSTyp RLZero) cod))
        buildRef rDom rCod refDom refCod with QuoteWith.checkVis pc appData (toRVis v) | checkVis-toRVis pc appData v
        ... | Right tt | refl with Quotation.reflectTerm pc qEnv rDom
        buildRef _ rCod refl refCod | Right tt | refl | Right _ with Quotation.reflectTerm pc qEnv rCod
        buildRef _ _ refl refl | Right tt | refl | Right _ | Right _
          rewrite quoteQty-unquoteQty q = refl
    unquoteWithVis-roundtrip {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} {ctx = ctx}
      aligned vAligned (stPiAtom {q = q} {dom = dom} {cod = cod} sdom scod) =
      let (rDom , eqDom , refDom) = unquoteWithVis-roundtrip aligned vAligned sdom
          (rCod , eqCod , refCod) = unquoteWithVis-roundtrip aligned vAligned scod
      in R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant (unquoteQty q))) rDom)
              (R.abs (primStringFromList "_") rCod)
       , (buildEq rDom rCod eqDom eqCod , buildRef rDom rCod refDom refCod)
      where
        buildEq : ∀ rDom rCod
                → Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom dom ≡ Right rDom
                → Rebuild.unquoteWithVis pc uEnv vEnv (vAtom ∷ ctx) vAtom cod ≡ Right rCod
                → Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom
                    (RPi q (REl (RSTyp RLZero) dom) (REl (RSTyp RLZero) cod))
                  ≡ Right (R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant (unquoteQty q))) rDom)
                                (R.abs (primStringFromList "_") rCod))
        buildEq rDom rCod eqDom eqCod with Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom dom
        buildEq _ rCod refl eqCod | Right _ with Rebuild.unquoteWithVis pc uEnv vEnv (vAtom ∷ ctx) vAtom cod
        buildEq _ _ refl refl | Right _ | Right _ = refl

        buildRef : ∀ rDom rCod
                 → Quotation.reflectTerm pc qEnv rDom ≡ Right dom
                 → Quotation.reflectTerm pc qEnv rCod ≡ Right cod
                 → Quotation.reflectTerm pc qEnv
                     (R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant (unquoteQty q))) rDom)
                           (R.abs (primStringFromList "_") rCod))
                   ≡ Right (RPi q (REl (RSTyp RLZero) dom) (REl (RSTyp RLZero) cod))
        buildRef rDom rCod refDom refCod with Quotation.reflectTerm pc qEnv rDom
        buildRef _ rCod refl refCod | Right _ with Quotation.reflectTerm pc qEnv rCod
        buildRef _ _ refl refl | Right _ | Right _
          rewrite quoteQty-unquoteQty q = refl
    unquoteWithVis-roundtrip _ _ stSet = R.agda-sort (R.lit zero) , (refl , refl)
    unquoteWithVis-roundtrip _ _ (stChar c) = R.lit (R.char c) , (refl , refl)

  -- Convenience corollary: discharge `EnvAligned` and `VisAligned` automatically
  -- via the decidable `checkMetadataConsistent` checker.
  unquoteWithVis-roundtrip-checked :
    ∀ {qEnv uEnv vEnv ctx vt t} →
    checkMetadataConsistent pc qEnv uEnv vEnv ≡ True →
    SupportedTerm uEnv vEnv ctx vt t →
    Σ[ r ∈ R.Term ]
      (Rebuild.unquoteWithVis pc uEnv vEnv ctx vt t ≡ Right r
       × Quotation.reflectTerm pc qEnv r ≡ Right t)
  unquoteWithVis-roundtrip-checked {qEnv = qEnv} {uEnv = uEnv} {vEnv = vEnv} chk st =
    let (eAl , vAl) = checkMetadataConsistent-sound pc qEnv uEnv vEnv chk
    in unquoteWithVis-roundtrip eAl vAl st

------------------------------------------------------------------------
-- 5b. Dependent `RPi` visibility preservation & sort-loss counterexample

-- Reconstructing `RPi` against `vPi v domVt codVt` preserves exact binder visibility.
unquoteWithVis-pi-vis :
  ∀ pc uEnv vEnv ctx v domVt codVt q s1 dom s2 cod {rDom rCod} →
  Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom dom ≡ Right rDom →
  Rebuild.unquoteWithVis pc uEnv vEnv (domVt ∷ ctx) codVt cod ≡ Right rCod →
  Rebuild.unquoteWithVis pc uEnv vEnv ctx (vPi v domVt codVt) (RPi q (REl s1 dom) (REl s2 cod))
    ≡ Right (R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
                  (R.abs (primStringFromList "_") rCod))
unquoteWithVis-pi-vis pc uEnv vEnv ctx _ domVt codVt _ _ dom _ cod eqDom eqCod
  with Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom dom
unquoteWithVis-pi-vis pc uEnv vEnv ctx _ domVt codVt _ _ _ _ cod refl eqCod | Right _
  with Rebuild.unquoteWithVis pc uEnv vEnv (domVt ∷ ctx) codVt cod
unquoteWithVis-pi-vis _ _ _ _ _ _ _ _ _ _ _ _ refl refl | Right _ | Right _ = refl

-- Mechanized counterexample showing why `RPi` round-trip fidelity is restricted
-- to `REl (RSTyp RLZero)` in the current `QuoteWith.reflectTerm` representation:
-- For `(A : Set) → A`, the domain has sort `Set₁ = RSTyp (RLSuc RLZero)`, which
-- `unquoteWithVis` drops and `Quotation.reflectTerm` always reconstructs as `RSTyp RLZero`.
rpiSortLossTerm : RawTerm
rpiSortLossTerm =
  RPi QOmega (REl (RSTyp (RLSuc RLZero)) (RSort (RSTyp RLZero)))
             (REl (RSTyp RLZero) (RVar 0))

rpi-sort-loss-counterexample :
  ∀ pc →
  let emptyQ = MkQuoteEnv [] [] [] [] []
      emptyU = MkUnquoteEnv [] [] []
      res = Rebuild.unquoteWithVis pc emptyU emptyVisEnv [] (vPi vis vAtom vAtom) rpiSortLossTerm
  in Σ[ r ∈ R.Term ] Σ[ t' ∈ RawTerm ]
       (res ≡ Right r × (Quotation.reflectTerm pc emptyQ r ≡ Right t' × (t' ≡ rpiSortLossTerm → ⊥)))
rpi-sort-loss-counterexample _ =
    R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω)) (R.agda-sort (R.lit zero)))
         (R.abs (primStringFromList "_") (R.var 0 []))
  , RPi QOmega (REl (RSTyp RLZero) (RSort (RSTyp RLZero))) (REl (RSTyp RLZero) (RVar 0))
  , (refl , (refl , λ ()))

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
