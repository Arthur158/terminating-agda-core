{-# OPTIONS --erasure #-}

-- Mechanized correctness theorems for R07 (end-to-end universe-polymorphic
-- reflection integration):
--   A. Translation compatibility with R05 (`Universe.Syntax` / `Universe.Translation`).
--   B. Universe round-trip fidelity (`RLevel`, `RLZero`, `RLSuc`, `RLMax`, `RSort`,
--      and nested universe expressions under binders).
--   C. Context alignment (`ctxToRaw` / `lookupRawScope`).
--   D. Datatype result-sort instantiation agreement (`substRawLevel` / `substRawSort`).
--   E. Metadata preservation across checked transformation pipelines.
--   F. Connection to R05's Core `TyTerm` formation theorems.
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (primStringFromList)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.UniverseRaw
open import Agda.Core.Reflection.Discover using (Program; whole; visibilities)
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws
open import Agda.Core.Reflection.CheckedPipeline using (CheckedPipeline)
open import Agda.Core.Reflection.Universe.Syntax
open import Agda.Core.Reflection.Universe.Quotation using (quoteCheckedType; MkQuotedChecked)
open import Agda.Core.Reflection.Universe.Translation
open import Agda.Core.Reflection.Universe.Correctness

module Agda.Core.Reflection.UniverseFidelity where

------------------------------------------------------------------------
-- A & C. Translation compatibility and context alignment with R05

binderToRaw : ∀ {n} → BinderInfo n → RawBinder
binderToRaw bLevel    = rbLevel
binderToRaw (bType s) = rbType (sortToRaw s)
binderToRaw bOther    = rbOther

ctxToRaw : ∀ {n} → UCtx n → RawScope
ctxToRaw uEmpty     = []
ctxToRaw (uExt Γ b) = binderToRaw b ∷ ctxToRaw Γ

shiftRawLevel-wkLevel : ∀ {n} (l : ULevel n) → shiftRawLevel 1 (levelToRaw l) ≡ levelToRaw (wkLevel l)
shiftRawLevel-wkLevel (uVar _)   = refl
shiftRawLevel-wkLevel uZero      = refl
shiftRawLevel-wkLevel (uSuc l)   = cong RLSuc (shiftRawLevel-wkLevel l)
shiftRawLevel-wkLevel (uMax a b) = cong₂ RLMax (shiftRawLevel-wkLevel a) (shiftRawLevel-wkLevel b)

shiftRawSort-wkSort : ∀ {n} (s : USort n) → shiftRawSort 1 (sortToRaw s) ≡ sortToRaw (wkSort s)
shiftRawSort-wkSort (uSet l)     = cong RSTyp (shiftRawLevel-wkLevel l)
shiftRawSort-wkSort (uProp l)    = cong RSProp (shiftRawLevel-wkLevel l)
shiftRawSort-wkSort (uInf _)     = refl
shiftRawSort-wkSort (uPropInf _) = refl

wkRawBinder-compat : ∀ {n} (b : BinderInfo n) → wkRawBinder (binderToRaw b) ≡ binderToRaw (wkBinderInfo b)
wkRawBinder-compat bLevel    = refl
wkRawBinder-compat (bType s) = cong rbType (shiftRawSort-wkSort s)
wkRawBinder-compat bOther    = refl

-- Context alignment: `lookupRawScope` on `ctxToRaw Γ` agrees identically
-- with R05's `lookupUCtx Γ` at every in-scope de Bruijn index `i : Ix n`.
lookupRawScope-ctxToRaw :
  ∀ {n} (Γ : UCtx n) (i : Ix n) →
  lookupRawScope (ctxToRaw Γ) (ixToNat i) ≡ Just (binderToRaw (lookupUCtx Γ i))
lookupRawScope-ctxToRaw (uExt _ b) iz = cong Just (wkRawBinder-compat b)
lookupRawScope-ctxToRaw (uExt Γ _) (is i)
  rewrite lookupRawScope-ctxToRaw Γ i = cong Just (wkRawBinder-compat (lookupUCtx Γ i))

-- Strengthening and successor sort compatibility with R05.
strengthenRawLevel-compat :
  ∀ {n} (l : ULevel (suc n)) →
  strengthenRawLevel (levelToRaw l) ≡ fmap {{iFunctorMaybe}} levelToRaw (uStrengthenLevel l)
strengthenRawLevel-compat (uVar iz)     = refl
strengthenRawLevel-compat (uVar (is _)) = refl
strengthenRawLevel-compat uZero         = refl
strengthenRawLevel-compat (uSuc l)
  rewrite strengthenRawLevel-compat l with uStrengthenLevel l
... | Nothing = refl
... | Just _  = refl
strengthenRawLevel-compat (uMax a b)
  rewrite strengthenRawLevel-compat a | strengthenRawLevel-compat b
  with uStrengthenLevel a | uStrengthenLevel b
... | Just _  | Just _  = refl
... | Just _  | Nothing = refl
... | Nothing | _       = refl

strengthenRawSort-compat :
  ∀ {n} (s : USort (suc n)) →
  strengthenRawSort (sortToRaw s) ≡ fmap {{iFunctorMaybe}} sortToRaw (uStrengthenSort s)
strengthenRawSort-compat (uSet l)
  rewrite strengthenRawLevel-compat l with uStrengthenLevel l
... | Nothing = refl
... | Just _  = refl
strengthenRawSort-compat (uProp l)
  rewrite strengthenRawLevel-compat l with uStrengthenLevel l
... | Nothing = refl
... | Just _  = refl
strengthenRawSort-compat (uInf _)     = refl
strengthenRawSort-compat (uPropInf _) = refl

rawSucSort-compat : ∀ {n} (s : USort n) → rawSucSort (sortToRaw s) ≡ sortToRaw (uSucSort s)
rawSucSort-compat (uSet _)     = refl
rawSucSort-compat (uProp _)    = refl
rawSucSort-compat (uInf _)     = refl
rawSucSort-compat (uPropInf _) = refl

-- Level and sort validation compatibility: any R05 `LevelOk`/`SortOk` passes
-- `UniverseRaw.checkRawLevel`/`checkRawSort` identically in `ctxToRaw Γ`.
checkRawLevel-compat :
  ∀ {n} {Γ : UCtx n} {l : ULevel n} →
  LevelOk Γ l →
  checkRawLevel (ctxToRaw Γ) (levelToRaw l) ≡ Right (levelToRaw l)
checkRawLevel-compat {Γ = Γ} (lokVar {i} eq)
  rewrite lookupRawScope-ctxToRaw Γ i | eq = refl
checkRawLevel-compat lokZero = refl
checkRawLevel-compat (lokSuc p) rewrite checkRawLevel-compat p = refl
checkRawLevel-compat (lokMax pa pb)
  rewrite checkRawLevel-compat pa | checkRawLevel-compat pb = refl

checkRawSort-compat :
  ∀ {n} {Γ : UCtx n} {s : USort n} →
  SortOk Γ s →
  checkRawSort (ctxToRaw Γ) (sortToRaw s) ≡ Right (sortToRaw s)
checkRawSort-compat (sokSet p)  rewrite checkRawLevel-compat p = refl
checkRawSort-compat (sokProp p) rewrite checkRawLevel-compat p = refl
checkRawSort-compat sokInf      = refl
checkRawSort-compat sokPropInf  = refl

-- Semantic evaluation of raw levels proving `rawMaxLevel` preserves `max`
-- on all R05 `ULevel` expressions.
evalRawLevel : (Nat → Nat) → RawTerm → Nat
evalRawLevel ρ (RVar i)    = ρ i
evalRawLevel _ RLZero      = zero
evalRawLevel ρ (RLSuc l)   = suc (evalRawLevel ρ l)
evalRawLevel ρ (RLMax a b) = max (evalRawLevel ρ a) (evalRawLevel ρ b)
evalRawLevel _ _           = zero

private
  max-zero-l : ∀ n → max zero n ≡ n
  max-zero-l zero    = refl
  max-zero-l (suc _) = refl

  max-zero-r : ∀ n → max n zero ≡ n
  max-zero-r zero    = refl
  max-zero-r (suc _) = refl

  max-suc : ∀ m n → max (suc m) (suc n) ≡ suc (max m n)
  max-suc zero    zero    = refl
  max-suc zero    (suc _) = refl
  max-suc (suc _) zero    = refl
  max-suc (suc m) (suc n) = cong suc (max-suc m n)

rawMaxLevel-sound-ulevel :
  ∀ {n} (ρ : Nat → Nat) (a b : ULevel n) →
  evalRawLevel ρ (rawMaxLevel (levelToRaw a) (levelToRaw b))
    ≡ max (evalRawLevel ρ (levelToRaw a)) (evalRawLevel ρ (levelToRaw b))
rawMaxLevel-sound-ulevel ρ uZero b = sym (max-zero-l (evalRawLevel ρ (levelToRaw b)))
rawMaxLevel-sound-ulevel ρ (uVar i) uZero = sym (max-zero-r (ρ (ixToNat i)))
rawMaxLevel-sound-ulevel _ (uVar _) (uVar _) = refl
rawMaxLevel-sound-ulevel _ (uVar _) (uSuc _) = refl
rawMaxLevel-sound-ulevel _ (uVar _) (uMax _ _) = refl
rawMaxLevel-sound-ulevel ρ (uSuc a) uZero = sym (max-zero-r (suc (evalRawLevel ρ (levelToRaw a))))
rawMaxLevel-sound-ulevel _ (uSuc _) (uVar _) = refl
rawMaxLevel-sound-ulevel ρ (uSuc a) (uSuc b) =
  trans (cong suc (rawMaxLevel-sound-ulevel ρ a b))
        (sym (max-suc (evalRawLevel ρ (levelToRaw a)) (evalRawLevel ρ (levelToRaw b))))
rawMaxLevel-sound-ulevel _ (uSuc _) (uMax _ _) = refl
rawMaxLevel-sound-ulevel ρ (uMax a b) uZero =
  sym (max-zero-r (max (evalRawLevel ρ (levelToRaw a)) (evalRawLevel ρ (levelToRaw b))))
rawMaxLevel-sound-ulevel _ (uMax _ _) (uVar _) = refl
rawMaxLevel-sound-ulevel _ (uMax _ _) (uSuc _) = refl
rawMaxLevel-sound-ulevel _ (uMax _ _) (uMax _ _) = refl

------------------------------------------------------------------------
-- B. Universe round-trip fidelity (`RLevel`, `RLZero`, `RLSuc`, `RLMax`,
--    `RSort`, and nested universe expressions under lambdas)

-- Inductive predicate characterizing universe-level, sort, and lambda-wrapped
-- universe terms that round-trip through `Rebuild.unquoteWithVis` and
-- `QuoteWith.reflectTerm` for any `pc`, `app`, `qEnv`, `uEnv`, `vEnv`.
data UniverseTerm (ctx : List VisType) : VisType → RawTerm → Set where
  utVar   : ∀ {vt vt' i} → nthMaybe i ctx ≡ Just vt' → UniverseTerm ctx vt (RVar i)
  utLevel : ∀ {vt} → UniverseTerm ctx vt RLevel
  utZero  : ∀ {vt} → UniverseTerm ctx vt RLZero
  utSuc   : ∀ {vt l} → UniverseTerm ctx vAtom l → UniverseTerm ctx vt (RLSuc l)
  utMax   : ∀ {vt a b} → UniverseTerm ctx vAtom a → UniverseTerm ctx vAtom b
          → UniverseTerm ctx vt (RLMax a b)
  utTyp   : ∀ {vt l} → UniverseTerm ctx vAtom l → UniverseTerm ctx vt (RSort (RSTyp l))
  utProp  : ∀ {vt l} → UniverseTerm ctx vAtom l → UniverseTerm ctx vt (RSort (RSProp l))
  utInf   : ∀ {vt} (k : Nat) → UniverseTerm ctx vt (RSort (RSInf k))
  utLam   : ∀ {v dom cod b} → UniverseTerm (dom ∷ ctx) cod b
          → UniverseTerm ctx (vPi v dom cod) (RLam b)

-- Non-shadowing condition: universe primitives are not registered as user
-- declarations in `qEnv` (automatically satisfied by `Discover.walk`).
NotInEnv : R.Name → QuoteEnv → Set
NotInEnv n qEnv =
  lookupQName n (qeDefs qEnv) ≡ Nothing
  × (lookupQName n (qeDatas qEnv) ≡ Nothing
  × (lookupQName n (qeRecs qEnv) ≡ Nothing
  × lookupQName n (qeProjs qEnv) ≡ Nothing))

record PrimsUnshadowed (qEnv : QuoteEnv) : Set where
  constructor primsUnshadowed
  field
    noLevel : NotInEnv (quote Level) qEnv
    noLZero : NotInEnv (quote lzero) qEnv
    noLSuc  : NotInEnv (quote lsuc)  qEnv
    noLMax  : NotInEnv (quote _⊔_)   qEnv
open PrimsUnshadowed public

primsUnshadowed-empty : PrimsUnshadowed (MkQuoteEnv [] [] [] [] [])
primsUnshadowed-empty = primsUnshadowed
  (refl , refl , refl , refl)
  (refl , refl , refl , refl)
  (refl , refl , refl , refl)
  (refl , refl , refl , refl)

private
  qCheckVis-toRVis : ∀ pc app v → QuoteWith.checkVis pc app (toRVis v) ≡ Right tt
  qCheckVis-toRVis _ _ vis = refl
  qCheckVis-toRVis _ _ hid = refl

  reflectDef-notInEnv :
    ∀ pc app qEnv n args →
    NotInEnv n qEnv →
    QuoteWith.reflectTerm pc app qEnv (R.def n args)
      ≡ QuoteWith.reflectUniversePrim pc app qEnv n args
  reflectDef-notInEnv pc app qEnv n args (eDef , eData , eRec , eProj)
    rewrite eDef = go eData eRec eProj
    where
      go : lookupQName n (qeDatas qEnv) ≡ Nothing
         → lookupQName n (qeRecs qEnv) ≡ Nothing
         → lookupQName n (qeProjs qEnv) ≡ Nothing
         → QuoteWith.reflectDefLookup pc app qEnv n args Nothing
           ≡ QuoteWith.reflectUniversePrim pc app qEnv n args
      go eD eR eP with lookupQName n (qeDatas qEnv)
      go refl eR eP | Nothing with lookupQName n (qeRecs qEnv)
      go refl refl eP | Nothing | Nothing with lookupQName n (qeProjs qEnv)
      go refl refl refl | Nothing | Nothing | Nothing = refl

unquoteWithVis-universe-roundtrip :
  ∀ pc app qEnv uEnv vEnv {ctx vt t} →
  PrimsUnshadowed qEnv →
  UniverseTerm ctx vt t →
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis pc uEnv vEnv ctx vt t ≡ Right r
     × QuoteWith.reflectTerm pc app qEnv r ≡ Right t)
unquoteWithVis-universe-roundtrip _ _ _ _ _ {ctx = ctx} _ (utVar {i = i} eq)
  with nthMaybe i ctx
unquoteWithVis-universe-roundtrip _ _ _ _ _ _ (utVar {i = i} refl) | Just _ =
  R.var i [] , (refl , refl)
unquoteWithVis-universe-roundtrip pc app qEnv _ _ pu utLevel =
  R.def (quote Level) [] , (refl , reflectDef-notInEnv pc app qEnv (quote Level) [] (noLevel pu))
unquoteWithVis-universe-roundtrip pc app qEnv _ _ pu utZero =
  R.def (quote lzero) [] , (refl , reflectDef-notInEnv pc app qEnv (quote lzero) [] (noLZero pu))
unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu (utSuc sl) =
  let (rl , eqL , refL) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sl
  in R.def (quote lsuc) (visArg vis rl ∷ [])
   , (cong (_<$>_ {{iFunctorEither}} (λ x → R.def (quote lsuc) (visArg vis x ∷ []))) eqL
     , trans (reflectDef-notInEnv pc app qEnv (quote lsuc) (visArg vis rl ∷ []) (noLSuc pu))
             (buildRef rl refL))
  where
    buildRef : ∀ rl → QuoteWith.reflectTerm pc app qEnv rl ≡ Right _
             → QuoteWith.reflectUniversePrim pc app qEnv (quote lsuc) (visArg vis rl ∷ []) ≡ Right (RLSuc _)
    buildRef rl refL with QuoteWith.reflectTerm pc app qEnv rl
    buildRef _ refl | Right _ = refl
unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv {ctx = ctx} {vt = vt} pu (utMax {a = a} {b = b} sa sb) =
  let (ra , eqA , refA) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sa
      (rb , eqB , refB) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sb
  in R.def (quote _⊔_) (visArg vis ra ∷ visArg vis rb ∷ [])
   , (buildEq ra rb eqA eqB
     , trans (reflectDef-notInEnv pc app qEnv (quote _⊔_) (visArg vis ra ∷ visArg vis rb ∷ []) (noLMax pu))
             (buildRef ra rb refA refB))
  where
    buildEq : ∀ ra rb → Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom a ≡ Right ra
            → Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom b ≡ Right rb
            → Rebuild.unquoteWithVis pc uEnv vEnv ctx vt (RLMax a b)
              ≡ Right (R.def (quote _⊔_) (visArg vis ra ∷ visArg vis rb ∷ []))
    buildEq ra rb eqA eqB with Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom a
    buildEq _ rb refl eqB | Right _ with Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom b
    buildEq _ _ refl refl | Right _ | Right _ = refl

    buildRef : ∀ ra rb → QuoteWith.reflectTerm pc app qEnv ra ≡ Right a
             → QuoteWith.reflectTerm pc app qEnv rb ≡ Right b
             → QuoteWith.reflectUniversePrim pc app qEnv (quote _⊔_) (visArg vis ra ∷ visArg vis rb ∷ [])
               ≡ Right (RLMax a b)
    buildRef ra rb refA refB with QuoteWith.reflectTerm pc app qEnv ra
    buildRef _ rb refl refB | Right _ with QuoteWith.reflectTerm pc app qEnv rb
    buildRef _ _ refl refl | Right _ | Right _ = refl
unquoteWithVis-universe-roundtrip _ _ _ _ _ _ (utTyp utZero) =
  R.agda-sort (R.lit zero) , (refl , refl)
unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu (utTyp sl@(utVar _)) =
  let (rl , eqL , refL) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sl
  in R.agda-sort (R.set rl)
   , (cong (_<$>_ {{iFunctorEither}} (λ x → R.agda-sort (R.set x))) eqL
     , cong (λ m → _<$>_ {{iFunctorEither}} RSort (_<$>_ {{iFunctorEither}} RSTyp m)) refL)
unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu (utTyp sl@(utSuc _)) =
  let (rl , eqL , refL) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sl
  in R.agda-sort (R.set rl)
   , (cong (_<$>_ {{iFunctorEither}} (λ x → R.agda-sort (R.set x))) eqL
     , cong (λ m → _<$>_ {{iFunctorEither}} RSort (_<$>_ {{iFunctorEither}} RSTyp m)) refL)
unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu (utTyp sl@(utMax _ _)) =
  let (rl , eqL , refL) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sl
  in R.agda-sort (R.set rl)
   , (cong (_<$>_ {{iFunctorEither}} (λ x → R.agda-sort (R.set x))) eqL
     , cong (λ m → _<$>_ {{iFunctorEither}} RSort (_<$>_ {{iFunctorEither}} RSTyp m)) refL)
unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu (utTyp sl@utLevel) =
  let (rl , eqL , refL) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sl
  in R.agda-sort (R.set rl)
   , (cong (_<$>_ {{iFunctorEither}} (λ x → R.agda-sort (R.set x))) eqL
     , cong (λ m → _<$>_ {{iFunctorEither}} RSort (_<$>_ {{iFunctorEither}} RSTyp m)) refL)
unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu (utTyp sl@(utTyp _)) =
  let (rl , eqL , refL) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sl
  in R.agda-sort (R.set rl)
   , (cong (_<$>_ {{iFunctorEither}} (λ x → R.agda-sort (R.set x))) eqL
     , cong (λ m → _<$>_ {{iFunctorEither}} RSort (_<$>_ {{iFunctorEither}} RSTyp m)) refL)
unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu (utTyp sl@(utProp _)) =
  let (rl , eqL , refL) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sl
  in R.agda-sort (R.set rl)
   , (cong (_<$>_ {{iFunctorEither}} (λ x → R.agda-sort (R.set x))) eqL
     , cong (λ m → _<$>_ {{iFunctorEither}} RSort (_<$>_ {{iFunctorEither}} RSTyp m)) refL)
unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu (utTyp sl@(utInf _)) =
  let (rl , eqL , refL) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sl
  in R.agda-sort (R.set rl)
   , (cong (_<$>_ {{iFunctorEither}} (λ x → R.agda-sort (R.set x))) eqL
     , cong (λ m → _<$>_ {{iFunctorEither}} RSort (_<$>_ {{iFunctorEither}} RSTyp m)) refL)
unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu (utProp sl) =
  let (rl , eqL , refL) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sl
  in R.agda-sort (R.prop rl)
   , (cong (_<$>_ {{iFunctorEither}} (λ x → R.agda-sort (R.prop x))) eqL
     , cong (λ m → _<$>_ {{iFunctorEither}} RSort (_<$>_ {{iFunctorEither}} RSProp m)) refL)
unquoteWithVis-universe-roundtrip _ _ _ _ _ _ (utInf k) =
  R.agda-sort (R.inf k) , (refl , refl)
unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu (utLam {v = v} sb) =
  let (rb , eqB , refB) = unquoteWithVis-universe-roundtrip pc app qEnv uEnv vEnv pu sb
  in R.lam (toRVis v) (R.abs (primStringFromList "x") rb)
   , (cong (_<$>_ {{iFunctorEither}} (λ b → R.lam (toRVis v) (R.abs (primStringFromList "x") b))) eqB
     , buildRef rb refB)
  where
    buildRef : ∀ rb → QuoteWith.reflectTerm pc app qEnv rb ≡ Right _
             → QuoteWith.reflectTerm pc app qEnv (R.lam (toRVis v) (R.abs (primStringFromList "x") rb))
               ≡ Right (RLam _)
    buildRef rb refB with QuoteWith.checkVis pc app (toRVis v) | qCheckVis-toRVis pc app v
    ... | Right tt | refl = cong (_<$>_ {{iFunctorEither}} RLam) refB

-- `unquoteRawTerm` round-trip for arbitrary `ULevel` expressions.
unquoteRawTerm-level-roundtrip :
  ∀ pc app qEnv uEnv {n} →
  PrimsUnshadowed qEnv →
  (l : ULevel n) →
  Σ[ r ∈ R.Term ]
    (unquoteRawTerm uEnv (levelToRaw l) ≡ Right r
     × QuoteWith.reflectTerm pc app qEnv r ≡ Right (levelToRaw l))
unquoteRawTerm-level-roundtrip _ _ _ _ _ (uVar i) = R.var (ixToNat i) [] , (refl , refl)
unquoteRawTerm-level-roundtrip pc app qEnv _ pu uZero =
  R.def (quote lzero) [] , (refl , reflectDef-notInEnv pc app qEnv (quote lzero) [] (noLZero pu))
unquoteRawTerm-level-roundtrip pc app qEnv uEnv pu (uSuc l) =
  let (rl , eqL , refL) = unquoteRawTerm-level-roundtrip pc app qEnv uEnv pu l
  in R.def (quote lsuc) (vArg rl ∷ [])
   , (cong (_<$>_ {{iFunctorEither}} (λ x → R.def (quote lsuc) (vArg x ∷ []))) eqL
     , trans (reflectDef-notInEnv pc app qEnv (quote lsuc) (vArg rl ∷ []) (noLSuc pu))
             (buildRef rl refL))
  where
    buildRef : ∀ rl → QuoteWith.reflectTerm pc app qEnv rl ≡ Right (levelToRaw l)
             → QuoteWith.reflectUniversePrim pc app qEnv (quote lsuc) (vArg rl ∷ []) ≡ Right (RLSuc (levelToRaw l))
    buildRef rl refL with QuoteWith.reflectTerm pc app qEnv rl
    buildRef _ refl | Right _ = refl
unquoteRawTerm-level-roundtrip pc app qEnv uEnv pu (uMax a b) =
  let (ra , eqA , refA) = unquoteRawTerm-level-roundtrip pc app qEnv uEnv pu a
      (rb , eqB , refB) = unquoteRawTerm-level-roundtrip pc app qEnv uEnv pu b
  in R.def (quote _⊔_) (vArg ra ∷ vArg rb ∷ [])
   , (buildEq ra rb eqA eqB
     , trans (reflectDef-notInEnv pc app qEnv (quote _⊔_) (vArg ra ∷ vArg rb ∷ []) (noLMax pu))
             (buildRef ra rb refA refB))
  where
    buildEq : ∀ ra rb → unquoteRawTerm uEnv (levelToRaw a) ≡ Right ra
            → unquoteRawTerm uEnv (levelToRaw b) ≡ Right rb
            → unquoteRawTerm uEnv (RLMax (levelToRaw a) (levelToRaw b))
              ≡ Right (R.def (quote _⊔_) (vArg ra ∷ vArg rb ∷ []))
    buildEq ra rb eqA eqB with unquoteRawTerm uEnv (levelToRaw a)
    buildEq _ rb refl eqB | Right _ with unquoteRawTerm uEnv (levelToRaw b)
    buildEq _ _ refl refl | Right _ | Right _ = refl

    buildRef : ∀ ra rb → QuoteWith.reflectTerm pc app qEnv ra ≡ Right (levelToRaw a)
             → QuoteWith.reflectTerm pc app qEnv rb ≡ Right (levelToRaw b)
             → QuoteWith.reflectUniversePrim pc app qEnv (quote _⊔_) (vArg ra ∷ vArg rb ∷ [])
               ≡ Right (RLMax (levelToRaw a) (levelToRaw b))
    buildRef ra rb refA refB with QuoteWith.reflectTerm pc app qEnv ra
    buildRef _ rb refl refB | Right _ with QuoteWith.reflectTerm pc app qEnv rb
    buildRef _ _ refl refl | Right _ | Right _ = refl

------------------------------------------------------------------------
-- D. Datatype result-sort instantiation agreement

-- If actual parameter arguments `ps` agree with a `ULSub m n` substitution `σ`
-- (i.e. `nthMaybe (ixToNat i) (reverse ps) ≡ Just (levelToRaw (σ i))`), then
-- `substRawLevelRev (reverse ps) (levelToRaw l)` computes the exact substituted
-- `levelToRaw (substLevel σ l)`.
open import Agda.Core.Reflection.Universe.Substitution using (ULSub; substLevel; substSort)

substRawLevel-agrees :
  ∀ {m n} (ps : List RawTerm) (σ : ULSub m n) →
  (∀ i → nthMaybe (ixToNat i) (reverse ps) ≡ Just (levelToRaw (σ i))) →
  (l : ULevel m) →
  substRawLevelRev (reverse ps) (levelToRaw l) ≡ Right (levelToRaw (substLevel σ l))
substRawLevel-agrees ps σ h (uVar i) rewrite h i = refl
substRawLevel-agrees _ _ _ uZero = refl
substRawLevel-agrees ps σ h (uSuc l) rewrite substRawLevel-agrees ps σ h l = refl
substRawLevel-agrees ps σ h (uMax a b)
  rewrite substRawLevel-agrees ps σ h a | substRawLevel-agrees ps σ h b = refl

substRawSort-agrees :
  ∀ {m n} (ps : List RawTerm) (σ : ULSub m n) →
  (∀ i → nthMaybe (ixToNat i) (reverse ps) ≡ Just (levelToRaw (σ i))) →
  (s : USort m) →
  substRawSort ps (sortToRaw s) ≡ Right (sortToRaw (substSort σ s))
substRawSort-agrees ps σ h (uSet l)     rewrite substRawLevel-agrees ps σ h l = refl
substRawSort-agrees ps σ h (uProp l)    rewrite substRawLevel-agrees ps σ h l = refl
substRawSort-agrees _  _ _ (uInf _)     = refl
substRawSort-agrees _  _ _ (uPropInf _) = refl

instantiateDataSort-agrees :
  ∀ {m n} (Γ : UCtx n) (ps : List RawTerm) (σ : ULSub m n) (s : USort m) →
  (∀ i → nthMaybe (ixToNat i) (reverse ps) ≡ Just (levelToRaw (σ i))) →
  SortOk Γ (substSort σ s) →
  instantiateDataSort (ctxToRaw Γ) ps (sortToRaw s) ≡ Right (sortToRaw (substSort σ s))
instantiateDataSort-agrees Γ ps σ s h ok
  rewrite substRawSort-agrees ps σ h s | checkRawSort-compat ok = refl

------------------------------------------------------------------------
-- E. Metadata preservation across checked transformation pipelines

transform-preserves-datas : ∀ f s → rawDatas (transform f s) ≡ rawDatas s
transform-preserves-datas _ (MkRawSignature _ _ _) = refl

transform-preserves-recs : ∀ f s → rawRecs (transform f s) ≡ rawRecs s
transform-preserves-recs _ (MkRawSignature _ _ _) = refl

runPipeline-preserves-datas : ∀ ps s → rawDatas (runPipeline ps s) ≡ rawDatas s
runPipeline-preserves-datas []       _ = refl
runPipeline-preserves-datas (p ∷ ps) s =
  trans (runPipeline-preserves-datas ps (transform p s)) (transform-preserves-datas p s)

checkedPipeline-preserves-datas :
  ∀ {p fl ps} →
  CheckedPipeline (whole p) fl ps →
  rawDatas (transform (fuse ps) (whole p)) ≡ rawDatas (whole p)
checkedPipeline-preserves-datas {p = p} {ps = ps} _ =
  transform-preserves-datas (fuse ps) (whole p)

checkedPipeline-preserves-recs :
  ∀ {p fl ps} →
  CheckedPipeline (whole p) fl ps →
  rawRecs (transform (fuse ps) (whole p)) ≡ rawRecs (whole p)
checkedPipeline-preserves-recs {p = p} {ps = ps} _ =
  transform-preserves-recs (fuse ps) (whole p)

------------------------------------------------------------------------
-- F. Connection to R05's Core `TyTerm` formation theorems

module CoreFormationBridge {{@0 globals : Globals}} where
  open import Agda.Core.Syntax.Term
  open import Agda.Core.Syntax.Context
  open import Agda.Core.Syntax.Signature
  open import Agda.Core.Rules.Typing
  open Scoped
  open ScopedCorrectness

  module InAnySig {{@0 sig : Signature}} where
    open Formation

    -- Any closed universe-polymorphic native type accepted by R05's
    -- `quoteCheckedType` translates to a well-formed Core `Term` in `CtxEmpty`
    -- for every Core `Signature`.
    @0 closed-universe-type-formation :
      ∀ {env t A s d} →
      quoteCheckedType env uEmpty t ≡ Right (MkQuotedChecked A s d) →
      CtxEmpty ⊢ typeToCore emptyScopeEnv d ∶ sortType (sortToCore emptyScopeEnv s)
    closed-universe-type-formation {env = env} {t = t} = quoted-closed-type-ty {env = env} {t = t}
