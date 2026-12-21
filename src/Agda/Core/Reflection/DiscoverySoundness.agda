{-# OPTIONS --erasure #-}

-- Mechanized discovery soundness, primitive non-shadowing, and strengthened
-- visibility metadata correctness (R08 Sections 3, 4, 5).
--
-- Proves directly on `Discover.build`'s pure table constructors (`number`,
-- `conSlots`, `WithRecordConstructors`, `WithRecordNames`, `MkVisEnv`) that
-- independent source-level invariants (`DiscoveryNamesValid` — no duplicates,
-- namespace disjointness, primitive exclusion, without assuming output
-- alignment) imply `EnvAligned` and `PrimsUnshadowed`.
--
-- Also provides:
--   - Decidable `checkPrimsUnshadowed` with BOTH soundness and completeness.
--   - Preservation of `PrimsUnshadowed` under all 6 environment extensions.
--   - Strengthened `StrongVisAligned` (parameter, index, constructor field,
--     and record field arity alignment against `RawSignature`) with a decidable
--     checker `checkStrongVisAligned` and soundness proof.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.MetadataConsistency
open import Agda.Core.Reflection.UniverseFidelity using (NotInEnv; PrimsUnshadowed; primsUnshadowed)
open import Agda.Core.Reflection.Discover using (number; conSlots)

module Agda.Core.Reflection.DiscoverySoundness where

------------------------------------------------------------------------
-- 1. Independent source-level name invariants (no circular assumptions)

-- Witness that `x` occurs in `xs`.
data InList (x : R.Name) : List R.Name → Set where
  inHere  : ∀ {xs} → InList x (x ∷ xs)
  inThere : ∀ {y xs} → InList x xs → InList x (y ∷ xs)

-- Witness that `nm` does not compare equal to any element of `xs`
-- (in the exact argument order `R.primQNameEquality nm k` used by `lookupQName`).
data NotInFrom (nm : R.Name) : List R.Name → Set where
  nifNil  : NotInFrom nm []
  nifCons : ∀ {k ks} → R.primQNameEquality nm k ≡ False → NotInFrom nm ks → NotInFrom nm (k ∷ ks)

-- Every element of `xs` is reflexive under `primQNameEquality` and does not
-- compare equal to any earlier element (independent source-level uniqueness).
data NoDups : List R.Name → Set where
  ndNil  : NoDups []
  ndCons : ∀ {x xs}
         → R.primQNameEquality x x ≡ True
         → (∀ {y} → InList y xs → R.primQNameEquality y x ≡ False)
         → NoDups xs
         → NoDups (x ∷ xs)

-- Every element of `xs` is absent from `ys`.
data Disjoint : List R.Name → List R.Name → Set where
  disjNil  : ∀ {ys} → Disjoint [] ys
  disjCons : ∀ {x xs ys} → NotInFrom x ys → Disjoint xs ys → Disjoint (x ∷ xs) ys

-- Flatten a nested name list (matching `conSlots` order).
concatNames : List (List R.Name) → List R.Name
concatNames []         = []
concatNames (xs ∷ xss) = xs ++ concatNames xss

-- Every element in a nested name list has a unique `(row, col)` address.
data NoDupsNested : List (List R.Name) → Set where
  ndnNil  : NoDupsNested []
  ndnCons : ∀ {xs xss}
          → NoDups xs
          → Disjoint (concatNames xss) xs
          → NoDupsNested xss
          → NoDupsNested (xs ∷ xss)

-- A name list contains none of the 4 Agda universe primitives.
NoPrimNames : List R.Name → Set
NoPrimNames xs =
  NotInFrom (quote Level) xs
  × (NotInFrom (quote lzero) xs
  × (NotInFrom (quote lsuc) xs
  × NotInFrom (quote _⊔_) xs))

-- Source-level validity invariant for the 6 name lists passed to `Discover.build`'s
-- `WithRecordConstructors` / `WithRecordNames`.
-- Notice: this states ONLY properties of the input name lists (uniqueness,
-- cross-namespace disjointness, and primitive exclusion) — never `EnvAligned`
-- or `PrimsUnshadowed`!
record DiscoveryNamesValid
    (ns types : List R.Name)
    (cs : List (List R.Name))
    (recs constructors : List R.Name)
    (projs : List (List R.Name)) : Set where
  constructor discoveryNamesValid
  field
    ndDefs       : NoDups ns
    ndDatas      : NoDups types
    ndDataCons   : NoDupsNested cs
    ndRecs       : NoDups recs
    ndRecCons    : NoDups constructors
    ndProjs      : NoDupsNested projs
    disjDataDef  : Disjoint types ns
    disjRecDef   : Disjoint recs ns
    disjRecData  : Disjoint recs types
    disjRecCon   : Disjoint constructors (concatNames cs)
    disjProjDef  : Disjoint (concatNames projs) ns
    disjProjData : Disjoint (concatNames projs) types
    disjProjRec  : Disjoint (concatNames projs) recs
    noPrimDefs   : NoPrimNames ns
    noPrimDatas  : NoPrimNames types
    noPrimRecs   : NoPrimNames recs
    noPrimProjs  : NoPrimNames (concatNames projs)

open DiscoveryNamesValid public

------------------------------------------------------------------------
-- 2. Pure lookup lemmas for `Discover.number` and `Discover.conSlots`

private
  add-zero-r : ∀ m → m + zero ≡ m
  add-zero-r zero    = refl
  add-zero-r (suc m) = cong suc (add-zero-r m)

  add-suc-r : ∀ m n → m + suc n ≡ suc m + n
  add-suc-r zero    _ = refl
  add-suc-r (suc m) n = cong suc (add-suc-r m n)

  nthMaybe-inList : ∀ {i nm xs} → nthMaybe i xs ≡ Just nm → InList nm xs
  nthMaybe-inList {zero}  {xs = x ∷ _}  refl = inHere
  nthMaybe-inList {suc i} {xs = _ ∷ xs} eq   = inThere (nthMaybe-inList eq)

  inList-app-l : ∀ {x xs ys} → InList x xs → InList x (xs ++ ys)
  inList-app-l inHere      = inHere
  inList-app-l (inThere p) = inThere (inList-app-l p)

  inList-app-r : ∀ {x xs ys} → InList x ys → InList x (xs ++ ys)
  inList-app-r {xs = []}     p = p
  inList-app-r {xs = _ ∷ xs} p = inThere (inList-app-r p)

  nthMaybe2-inConcat : ∀ (d c : Nat) (nm : R.Name) (xss : List (List R.Name)) →
    (_>>=_ {{iMonadMaybe}} (nthMaybe d xss) (nthMaybe c)) ≡ Just nm →
    InList nm (concatNames xss)
  nthMaybe2-inConcat zero    c nm (xs ∷ _)  eq = inList-app-l (nthMaybe-inList {c} {nm} {xs} eq)
  nthMaybe2-inConcat (suc d) c nm (_ ∷ xss) eq = inList-app-r (nthMaybe2-inConcat d c nm xss eq)

  disjoint-notIn : ∀ {x xs ys} → Disjoint xs ys → InList x xs → NotInFrom x ys
  disjoint-notIn (disjCons p _)  inHere      = p
  disjoint-notIn (disjCons _ ds) (inThere q) = disjoint-notIn ds q

  notInFrom-app-l : ∀ {nm xs ys} → NotInFrom nm (xs ++ ys) → NotInFrom nm xs
  notInFrom-app-l {xs = []}     _             = nifNil
  notInFrom-app-l {xs = _ ∷ xs} (nifCons h p) = nifCons h (notInFrom-app-l p)

  notInFrom-app-r : ∀ {nm xs ys} → NotInFrom nm (xs ++ ys) → NotInFrom nm ys
  notInFrom-app-r {xs = []}     p             = p
  notInFrom-app-r {xs = _ ∷ xs} (nifCons _ p) = notInFrom-app-r p

  lookupQName-app-none : ∀ {A : Set} nm (xs ys : List (R.Name × A)) →
    lookupQName nm xs ≡ Nothing →
    lookupQName nm (xs ++ ys) ≡ lookupQName nm ys
  lookupQName-app-none _ [] _ refl = refl
  lookupQName-app-none nm ((k , _) ∷ xs) ys eq with R.primQNameEquality nm k
  ... | False = lookupQName-app-none nm xs ys eq

  lookupQName-app-some : ∀ {A : Set} nm (xs ys : List (R.Name × A)) {v} →
    lookupQName nm xs ≡ Just v →
    lookupQName nm (xs ++ ys) ≡ Just v
  lookupQName-app-some _ [] _ ()
  lookupQName-app-some nm ((k , _) ∷ xs) ys eq with R.primQNameEquality nm k
  ... | True  = eq
  ... | False = lookupQName-app-some nm xs ys eq

-- `lookupQName` returns `Nothing` on `number k xs` whenever `NotInFrom nm xs`.
lookupQName-number-notin : ∀ k nm xs → NotInFrom nm xs → lookupQName nm (number k xs) ≡ Nothing
lookupQName-number-notin _ _ [] nifNil = refl
lookupQName-number-notin k nm (x ∷ xs) (nifCons eq rest)
  rewrite eq = lookupQName-number-notin (suc k) nm xs rest

-- `lookupQName` recovers `Just (k + i)` on `number k xs` whenever `NoDups xs`.
lookupQName-number :
  ∀ k i nm xs → NoDups xs → nthMaybe i xs ≡ Just nm →
  lookupQName nm (number k xs) ≡ Just (k + i)
lookupQName-number k zero nm (x ∷ xs) (ndCons eqRefl _ _) refl
  rewrite eqRefl | add-zero-r k = refl
lookupQName-number k (suc i) nm (x ∷ xs) (ndCons _ neq nd) eqNth
  rewrite neq (nthMaybe-inList eqNth) | add-suc-r k i =
    lookupQName-number (suc k) i nm xs nd eqNth

-- Helper: `lookupQName` on `map (λ p → fst p , (d , snd p)) (number 0 xs)`.
private
  mapRow : Nat → List (R.Name × Nat) → List (R.Name × (Nat × Nat))
  mapRow d = map (λ p → fst p , (d , snd p))

  lookupQName-mapRow-notin : ∀ d k nm xs →
    NotInFrom nm xs →
    lookupQName nm (mapRow d (number k xs)) ≡ Nothing
  lookupQName-mapRow-notin _ _ _ [] nifNil = refl
  lookupQName-mapRow-notin d k nm (x ∷ xs) (nifCons eq rest)
    rewrite eq = lookupQName-mapRow-notin d (suc k) nm xs rest

  lookupQName-mapRow : ∀ d k c nm xs →
    NoDups xs → nthMaybe c xs ≡ Just nm →
    lookupQName nm (mapRow d (number k xs)) ≡ Just (d , k + c)
  lookupQName-mapRow d k zero nm (x ∷ xs) (ndCons eqRefl _ _) refl
    rewrite eqRefl | add-zero-r k = refl
  lookupQName-mapRow d k (suc c) nm (x ∷ xs) (ndCons _ neq nd) eqNth
    rewrite neq (nthMaybe-inList eqNth) | add-suc-r k c =
      lookupQName-mapRow d (suc k) c nm xs nd eqNth

-- `lookupQName` returns `Nothing` on `conSlots d xss` whenever `NotInFrom nm (concatNames xss)`.
lookupQName-conSlots-notin :
  ∀ d nm xss → NotInFrom nm (concatNames xss) →
  lookupQName nm (conSlots d xss) ≡ Nothing
lookupQName-conSlots-notin _ _ [] nifNil = refl
lookupQName-conSlots-notin d nm (xs ∷ xss) nif =
  trans (lookupQName-app-none nm (mapRow d (number 0 xs)) (conSlots (suc d) xss)
           (lookupQName-mapRow-notin d 0 nm xs (notInFrom-app-l nif)))
        (lookupQName-conSlots-notin (suc d) nm xss (notInFrom-app-r nif))

-- `lookupQName` recovers `Just (offset + d , c)` on `conSlots offset xss` whenever `NoDupsNested xss`.
lookupQName-conSlots :
  ∀ offset d c nm xss → NoDupsNested xss →
  (_>>=_ {{iMonadMaybe}} (nthMaybe d xss) (nthMaybe c)) ≡ Just nm →
  lookupQName nm (conSlots offset xss) ≡ Just (offset + d , c)
lookupQName-conSlots offset zero c nm (xs ∷ xss) (ndnCons nd _ _) eq
  rewrite add-zero-r offset =
    lookupQName-app-some nm (mapRow offset (number 0 xs)) (conSlots (suc offset) xss)
      (lookupQName-mapRow offset 0 c nm xs nd eq)
lookupQName-conSlots offset (suc d) c nm (xs ∷ xss) (ndnCons _ disj ndn) eq
  rewrite add-suc-r offset d =
    trans (lookupQName-app-none nm (mapRow offset (number 0 xs)) (conSlots (suc offset) xss)
             (lookupQName-mapRow-notin offset 0 nm xs (disjoint-notIn disj (nthMaybe2-inConcat d c nm xss eq))))
          (lookupQName-conSlots (suc offset) d c nm xss ndn eq)

------------------------------------------------------------------------
-- 3. General metadata construction soundness (`buildEnv-EnvAligned`)

-- The exact `QuoteEnv` and `UnquoteEnv` built by `Discover.build` (lines 419–420 & 438).
buildQuoteEnv :
  List R.Name → List R.Name → List (List R.Name) →
  List R.Name → List R.Name → List (List R.Name) → QuoteEnv
buildQuoteEnv ns types cs recs constructors projs =
  WithRecordConstructors
    (number 0 ns)
    (number 0 types)
    (conSlots 0 cs)
    (number 0 recs)
    (conSlots 0 projs)
    (number 0 constructors)

buildUnquoteEnv :
  List R.Name → List R.Name → List (List R.Name) →
  List R.Name → List R.Name → List (List R.Name) → UnquoteEnv
buildUnquoteEnv = WithRecordNames

-- Main Section 3 theorem: independent source-level name validity implies
-- full `EnvAligned` for `Discover.build`'s forward and backward tables!
buildEnv-EnvAligned :
  ∀ ns types cs recs constructors projs →
  DiscoveryNamesValid ns types cs recs constructors projs →
  EnvAligned
    (buildQuoteEnv ns types cs recs constructors projs)
    (buildUnquoteEnv ns types cs recs constructors projs)
buildEnv-EnvAligned ns types cs recs constructors projs valid =
  envAligned
    (λ i nm eq → lookupQName-number 0 i nm ns (ndDefs valid) eq)
    (λ d nm eq →
      lookupQName-number-notin 0 nm ns (disjoint-notIn (disjDataDef valid) (nthMaybe-inList eq))
      , lookupQName-number 0 d nm types (ndDatas valid) eq)
    (λ d c nm eq → lookupQName-conSlots 0 d c nm cs (ndDataCons valid) eq)
    (λ r nm eq →
      lookupQName-number-notin 0 nm ns (disjoint-notIn (disjRecDef valid) (nthMaybe-inList eq))
      , (lookupQName-number-notin 0 nm types (disjoint-notIn (disjRecData valid) (nthMaybe-inList eq))
      , lookupQName-number 0 r nm recs (ndRecs valid) eq))
    (λ r nm eq →
      lookupQName-conSlots-notin 0 nm cs (disjoint-notIn (disjRecCon valid) (nthMaybe-inList eq))
      , lookupQName-number 0 r nm constructors (ndRecCons valid) eq)
    (λ r j nm eq →
      lookupQName-number-notin 0 nm ns (disjoint-notIn (disjProjDef valid) (nthMaybe2-inConcat r j nm projs eq))
      , (lookupQName-number-notin 0 nm types (disjoint-notIn (disjProjData valid) (nthMaybe2-inConcat r j nm projs eq))
      , (lookupQName-number-notin 0 nm recs (disjoint-notIn (disjProjRec valid) (nthMaybe2-inConcat r j nm projs eq))
      , lookupQName-conSlots 0 r j nm projs (ndProjs valid) eq)))

------------------------------------------------------------------------
-- 4. Primitive non-shadowing: construction, extension, and decidable checker

-- Main Section 5 construction theorem: `DiscoveryNamesValid` implies `PrimsUnshadowed`.
buildEnv-PrimsUnshadowed :
  ∀ ns types cs recs constructors projs →
  DiscoveryNamesValid ns types cs recs constructors projs →
  PrimsUnshadowed (buildQuoteEnv ns types cs recs constructors projs)
buildEnv-PrimsUnshadowed ns types _ recs _ projs valid =
  let (dL , dZ , dS , dM) = noPrimDefs valid
      (tL , tZ , tS , tM) = noPrimDatas valid
      (rL , rZ , rS , rM) = noPrimRecs valid
      (pL , pZ , pS , pM) = noPrimProjs valid
  in primsUnshadowed
       (lookupQName-number-notin 0 (quote Level) ns dL
        , (lookupQName-number-notin 0 (quote Level) types tL
        , (lookupQName-number-notin 0 (quote Level) recs rL
        , lookupQName-conSlots-notin 0 (quote Level) projs pL)))
       (lookupQName-number-notin 0 (quote lzero) ns dZ
        , (lookupQName-number-notin 0 (quote lzero) types tZ
        , (lookupQName-number-notin 0 (quote lzero) recs rZ
        , lookupQName-conSlots-notin 0 (quote lzero) projs pZ)))
       (lookupQName-number-notin 0 (quote lsuc) ns dS
        , (lookupQName-number-notin 0 (quote lsuc) types tS
        , (lookupQName-number-notin 0 (quote lsuc) recs rS
        , lookupQName-conSlots-notin 0 (quote lsuc) projs pS)))
       (lookupQName-number-notin 0 (quote _⊔_) ns dM
        , (lookupQName-number-notin 0 (quote _⊔_) types tM
        , (lookupQName-number-notin 0 (quote _⊔_) recs rM
        , lookupQName-conSlots-notin 0 (quote _⊔_) projs pM)))

-- Predicate that a single name is not any of the 4 universe primitives.
NotPrimName : R.Name → Set
NotPrimName nm =
  R.primQNameEquality (quote Level) nm ≡ False
  × (R.primQNameEquality (quote lzero) nm ≡ False
  × (R.primQNameEquality (quote lsuc) nm ≡ False
  × R.primQNameEquality (quote _⊔_) nm ≡ False))

private
  lookupQName-cons-neq : ∀ {A : Set} (nm k : R.Name) (v : A) (xs : List (R.Name × A)) →
    R.primQNameEquality nm k ≡ False →
    lookupQName nm xs ≡ Nothing →
    lookupQName nm ((k , v) ∷ xs) ≡ Nothing
  lookupQName-cons-neq _ _ _ _ eq h rewrite eq = h

-- Preservation of `PrimsUnshadowed` under every `QuoteEnv` extension.
primsUnshadowed-extDef :
  ∀ nm i qEnv → NotPrimName nm → PrimsUnshadowed qEnv →
  PrimsUnshadowed
    (WithRecordConstructors ((nm , i) ∷ qeDefs qEnv) (qeDatas qEnv) (qeCons qEnv)
       (qeRecs qEnv) (qeProjs qEnv) (qeRecCons qEnv))
primsUnshadowed-extDef nm i qEnv (nL , nZ , nS , nM)
  (primsUnshadowed (pL1 , pL2 , pL3 , pL4) (pZ1 , pZ2 , pZ3 , pZ4) (pS1 , pS2 , pS3 , pS4) (pM1 , pM2 , pM3 , pM4)) =
  primsUnshadowed
    (lookupQName-cons-neq (quote Level) nm i (qeDefs qEnv) nL pL1 , pL2 , pL3 , pL4)
    (lookupQName-cons-neq (quote lzero) nm i (qeDefs qEnv) nZ pZ1 , pZ2 , pZ3 , pZ4)
    (lookupQName-cons-neq (quote lsuc)  nm i (qeDefs qEnv) nS pS1 , pS2 , pS3 , pS4)
    (lookupQName-cons-neq (quote _⊔_)   nm i (qeDefs qEnv) nM pM1 , pM2 , pM3 , pM4)

primsUnshadowed-extData :
  ∀ nm i qEnv → NotPrimName nm → PrimsUnshadowed qEnv →
  PrimsUnshadowed
    (WithRecordConstructors (qeDefs qEnv) ((nm , i) ∷ qeDatas qEnv) (qeCons qEnv)
       (qeRecs qEnv) (qeProjs qEnv) (qeRecCons qEnv))
primsUnshadowed-extData nm i qEnv (nL , nZ , nS , nM)
  (primsUnshadowed (pL1 , pL2 , pL3 , pL4) (pZ1 , pZ2 , pZ3 , pZ4) (pS1 , pS2 , pS3 , pS4) (pM1 , pM2 , pM3 , pM4)) =
  primsUnshadowed
    (pL1 , lookupQName-cons-neq (quote Level) nm i (qeDatas qEnv) nL pL2 , pL3 , pL4)
    (pZ1 , lookupQName-cons-neq (quote lzero) nm i (qeDatas qEnv) nZ pZ2 , pZ3 , pZ4)
    (pS1 , lookupQName-cons-neq (quote lsuc)  nm i (qeDatas qEnv) nS pS2 , pS3 , pS4)
    (pM1 , lookupQName-cons-neq (quote _⊔_)   nm i (qeDatas qEnv) nM pM2 , pM3 , pM4)

primsUnshadowed-extRec :
  ∀ nm i qEnv → NotPrimName nm → PrimsUnshadowed qEnv →
  PrimsUnshadowed
    (WithRecordConstructors (qeDefs qEnv) (qeDatas qEnv) (qeCons qEnv)
       ((nm , i) ∷ qeRecs qEnv) (qeProjs qEnv) (qeRecCons qEnv))
primsUnshadowed-extRec nm i qEnv (nL , nZ , nS , nM)
  (primsUnshadowed (pL1 , pL2 , pL3 , pL4) (pZ1 , pZ2 , pZ3 , pZ4) (pS1 , pS2 , pS3 , pS4) (pM1 , pM2 , pM3 , pM4)) =
  primsUnshadowed
    (pL1 , pL2 , lookupQName-cons-neq (quote Level) nm i (qeRecs qEnv) nL pL3 , pL4)
    (pZ1 , pZ2 , lookupQName-cons-neq (quote lzero) nm i (qeRecs qEnv) nZ pZ3 , pZ4)
    (pS1 , pS2 , lookupQName-cons-neq (quote lsuc)  nm i (qeRecs qEnv) nS pS3 , pS4)
    (pM1 , pM2 , lookupQName-cons-neq (quote _⊔_)   nm i (qeRecs qEnv) nM pM3 , pM4)

primsUnshadowed-extProj :
  ∀ nm slot qEnv → NotPrimName nm → PrimsUnshadowed qEnv →
  PrimsUnshadowed
    (WithRecordConstructors (qeDefs qEnv) (qeDatas qEnv) (qeCons qEnv)
       (qeRecs qEnv) ((nm , slot) ∷ qeProjs qEnv) (qeRecCons qEnv))
primsUnshadowed-extProj nm slot qEnv (nL , nZ , nS , nM)
  (primsUnshadowed (pL1 , pL2 , pL3 , pL4) (pZ1 , pZ2 , pZ3 , pZ4) (pS1 , pS2 , pS3 , pS4) (pM1 , pM2 , pM3 , pM4)) =
  primsUnshadowed
    (pL1 , pL2 , pL3 , lookupQName-cons-neq (quote Level) nm slot (qeProjs qEnv) nL pL4)
    (pZ1 , pZ2 , pZ3 , lookupQName-cons-neq (quote lzero) nm slot (qeProjs qEnv) nZ pZ4)
    (pS1 , pS2 , pS3 , lookupQName-cons-neq (quote lsuc)  nm slot (qeProjs qEnv) nS pS4)
    (pM1 , pM2 , pM3 , lookupQName-cons-neq (quote _⊔_)   nm slot (qeProjs qEnv) nM pM4)

primsUnshadowed-extCon :
  ∀ nm slot qEnv → PrimsUnshadowed qEnv →
  PrimsUnshadowed
    (WithRecordConstructors (qeDefs qEnv) (qeDatas qEnv) ((nm , slot) ∷ qeCons qEnv)
       (qeRecs qEnv) (qeProjs qEnv) (qeRecCons qEnv))
primsUnshadowed-extCon _ _ _ (primsUnshadowed a b c d) = primsUnshadowed a b c d

primsUnshadowed-extRecCon :
  ∀ nm r qEnv → PrimsUnshadowed qEnv →
  PrimsUnshadowed
    (WithRecordConstructors (qeDefs qEnv) (qeDatas qEnv) (qeCons qEnv)
       (qeRecs qEnv) (qeProjs qEnv) ((nm , r) ∷ qeRecCons qEnv))
primsUnshadowed-extRecCon _ _ _ (primsUnshadowed a b c d) = primsUnshadowed a b c d

-- Decidable checker for `PrimsUnshadowed` with BOTH soundness AND completeness!
private
  isNothingB : ∀ {A : Set} → Maybe A → Bool
  isNothingB Nothing  = True
  isNothingB (Just _) = False

  isNothingB-sound : ∀ {A : Set} {m : Maybe A} → isNothingB m ≡ True → m ≡ Nothing
  isNothingB-sound {m = Nothing} refl = refl

  andSplit : ∀ {a b} → (a && b) ≡ True → a ≡ True × b ≡ True
  andSplit {True} eq = refl , eq

checkNotInEnv : R.Name → QuoteEnv → Bool
checkNotInEnv nm qEnv =
  isNothingB (lookupQName nm (qeDefs qEnv))
  && (isNothingB (lookupQName nm (qeDatas qEnv))
  && (isNothingB (lookupQName nm (qeRecs qEnv))
  && isNothingB (lookupQName nm (qeProjs qEnv))))

checkNotInEnv-sound : ∀ nm qEnv → checkNotInEnv nm qEnv ≡ True → NotInEnv nm qEnv
checkNotInEnv-sound nm qEnv eq =
  let (e1 , r1) = andSplit eq
      (e2 , r2) = andSplit r1
      (e3 , e4) = andSplit r2
  in isNothingB-sound e1 , (isNothingB-sound e2 , (isNothingB-sound e3 , isNothingB-sound e4))

checkNotInEnv-complete : ∀ nm qEnv → NotInEnv nm qEnv → checkNotInEnv nm qEnv ≡ True
checkNotInEnv-complete nm qEnv (e1 , e2 , e3 , e4)
  rewrite e1 | e2 | e3 | e4 = refl

checkPrimsUnshadowed : QuoteEnv → Bool
checkPrimsUnshadowed qEnv =
  checkNotInEnv (quote Level) qEnv
  && (checkNotInEnv (quote lzero) qEnv
  && (checkNotInEnv (quote lsuc) qEnv
  && checkNotInEnv (quote _⊔_) qEnv))

checkPrimsUnshadowed-sound : ∀ qEnv → checkPrimsUnshadowed qEnv ≡ True → PrimsUnshadowed qEnv
checkPrimsUnshadowed-sound qEnv eq =
  let (e1 , r1) = andSplit eq
      (e2 , r2) = andSplit r1
      (e3 , e4) = andSplit r2
  in primsUnshadowed
       (checkNotInEnv-sound (quote Level) qEnv e1)
       (checkNotInEnv-sound (quote lzero) qEnv e2)
       (checkNotInEnv-sound (quote lsuc) qEnv e3)
       (checkNotInEnv-sound (quote _⊔_) qEnv e4)

checkPrimsUnshadowed-complete : ∀ qEnv → PrimsUnshadowed qEnv → checkPrimsUnshadowed qEnv ≡ True
checkPrimsUnshadowed-complete qEnv (primsUnshadowed pL pZ pS pM)
  rewrite checkNotInEnv-complete (quote Level) qEnv pL
        | checkNotInEnv-complete (quote lzero) qEnv pZ
        | checkNotInEnv-complete (quote lsuc) qEnv pS
        | checkNotInEnv-complete (quote _⊔_) qEnv pM = refl

------------------------------------------------------------------------
-- 5. Decidable checker for `DiscoveryNamesValid` with soundness proof

private
  notB : Bool → Bool
  notB True  = False
  notB False = True

  notB-sound : ∀ {b} → notB b ≡ True → b ≡ False
  notB-sound {False} refl = refl

  checkNotInFrom : R.Name → List R.Name → Bool
  checkNotInFrom _  []       = True
  checkNotInFrom nm (k ∷ ks) = notB (R.primQNameEquality nm k) && checkNotInFrom nm ks

  checkNotInFrom-sound : ∀ nm xs → checkNotInFrom nm xs ≡ True → NotInFrom nm xs
  checkNotInFrom-sound _ [] _ = nifNil
  checkNotInFrom-sound nm (k ∷ ks) eq =
    let (e1 , e2) = andSplit eq
    in nifCons (notB-sound e1) (checkNotInFrom-sound nm ks e2)

  checkAllNotEq : R.Name → List R.Name → Bool
  checkAllNotEq _ []       = True
  checkAllNotEq x (y ∷ ys) = notB (R.primQNameEquality y x) && checkAllNotEq x ys

  checkAllNotEq-sound : ∀ x xs → checkAllNotEq x xs ≡ True → ∀ {y} → InList y xs → R.primQNameEquality y x ≡ False
  checkAllNotEq-sound x (y ∷ ys) eq inHere      = notB-sound (fst (andSplit eq))
  checkAllNotEq-sound x (y ∷ ys) eq (inThere p) = checkAllNotEq-sound x ys (snd (andSplit eq)) p

  checkNoDups : List R.Name → Bool
  checkNoDups []       = True
  checkNoDups (x ∷ xs) = R.primQNameEquality x x && (checkAllNotEq x xs && checkNoDups xs)

  checkNoDups-sound : ∀ xs → checkNoDups xs ≡ True → NoDups xs
  checkNoDups-sound [] _ = ndNil
  checkNoDups-sound (x ∷ xs) eq =
    let (e1 , r1) = andSplit eq
        (e2 , e3) = andSplit r1
    in ndCons e1 (checkAllNotEq-sound x xs e2) (checkNoDups-sound xs e3)

  checkDisjoint : List R.Name → List R.Name → Bool
  checkDisjoint []       _  = True
  checkDisjoint (x ∷ xs) ys = checkNotInFrom x ys && checkDisjoint xs ys

  checkDisjoint-sound : ∀ xs ys → checkDisjoint xs ys ≡ True → Disjoint xs ys
  checkDisjoint-sound [] _ _ = disjNil
  checkDisjoint-sound (x ∷ xs) ys eq =
    let (e1 , e2) = andSplit eq
    in disjCons (checkNotInFrom-sound x ys e1) (checkDisjoint-sound xs ys e2)

  checkNoDupsNested : List (List R.Name) → Bool
  checkNoDupsNested []         = True
  checkNoDupsNested (xs ∷ xss) =
    checkNoDups xs && (checkDisjoint (concatNames xss) xs && checkNoDupsNested xss)

  checkNoDupsNested-sound : ∀ xss → checkNoDupsNested xss ≡ True → NoDupsNested xss
  checkNoDupsNested-sound [] _ = ndnNil
  checkNoDupsNested-sound (xs ∷ xss) eq =
    let (e1 , r1) = andSplit eq
        (e2 , e3) = andSplit r1
    in ndnCons (checkNoDups-sound xs e1) (checkDisjoint-sound (concatNames xss) xs e2) (checkNoDupsNested-sound xss e3)

  checkNoPrimNames : List R.Name → Bool
  checkNoPrimNames xs =
    checkNotInFrom (quote Level) xs
    && (checkNotInFrom (quote lzero) xs
    && (checkNotInFrom (quote lsuc) xs
    && checkNotInFrom (quote _⊔_) xs))

  checkNoPrimNames-sound : ∀ xs → checkNoPrimNames xs ≡ True → NoPrimNames xs
  checkNoPrimNames-sound xs eq =
    let (e1 , r1) = andSplit eq
        (e2 , r2) = andSplit r1
        (e3 , e4) = andSplit r2
    in checkNotInFrom-sound (quote Level) xs e1
     , (checkNotInFrom-sound (quote lzero) xs e2
     , (checkNotInFrom-sound (quote lsuc) xs e3
     , checkNotInFrom-sound (quote _⊔_) xs e4))

checkDiscoveryNamesValid :
  List R.Name → List R.Name → List (List R.Name) →
  List R.Name → List R.Name → List (List R.Name) → Bool
checkDiscoveryNamesValid ns types cs recs constructors projs =
  checkNoDups ns
  && (checkNoDups types
  && (checkNoDupsNested cs
  && (checkNoDups recs
  && (checkNoDups constructors
  && (checkNoDupsNested projs
  && (checkDisjoint types ns
  && (checkDisjoint recs ns
  && (checkDisjoint recs types
  && (checkDisjoint constructors (concatNames cs)
  && (checkDisjoint (concatNames projs) ns
  && (checkDisjoint (concatNames projs) types
  && (checkDisjoint (concatNames projs) recs
  && (checkNoPrimNames ns
  && (checkNoPrimNames types
  && (checkNoPrimNames recs
  && checkNoPrimNames (concatNames projs))))))))))))))))

checkDiscoveryNamesValid-sound :
  ∀ ns types cs recs constructors projs →
  checkDiscoveryNamesValid ns types cs recs constructors projs ≡ True →
  DiscoveryNamesValid ns types cs recs constructors projs
checkDiscoveryNamesValid-sound ns types cs recs constructors projs eq =
  let (e1  , r1)  = andSplit eq
      (e2  , r2)  = andSplit r1
      (e3  , r3)  = andSplit r2
      (e4  , r4)  = andSplit r3
      (e5  , r5)  = andSplit r4
      (e6  , r6)  = andSplit r5
      (e7  , r7)  = andSplit r6
      (e8  , r8)  = andSplit r7
      (e9  , r9)  = andSplit r8
      (e10 , r10) = andSplit r9
      (e11 , r11) = andSplit r10
      (e12 , r12) = andSplit r11
      (e13 , r13) = andSplit r12
      (e14 , r14) = andSplit r13
      (e15 , r15) = andSplit r14
      (e16 , e17) = andSplit r15
  in discoveryNamesValid
       (checkNoDups-sound ns e1)
       (checkNoDups-sound types e2)
       (checkNoDupsNested-sound cs e3)
       (checkNoDups-sound recs e4)
       (checkNoDups-sound constructors e5)
       (checkNoDupsNested-sound projs e6)
       (checkDisjoint-sound types ns e7)
       (checkDisjoint-sound recs ns e8)
       (checkDisjoint-sound recs types e9)
       (checkDisjoint-sound constructors (concatNames cs) e10)
       (checkDisjoint-sound (concatNames projs) ns e11)
       (checkDisjoint-sound (concatNames projs) types e12)
       (checkDisjoint-sound (concatNames projs) recs e13)
       (checkNoPrimNames-sound ns e14)
       (checkNoPrimNames-sound types e15)
       (checkNoPrimNames-sound recs e16)
       (checkNoPrimNames-sound (concatNames projs) e17)

------------------------------------------------------------------------
-- 6. Strengthened visibility metadata correctness (`StrongVisAligned`)

-- Extends R06's `VisAligned` with full signature-level arity agreement:
--   - datatype count matches `rawDatas sig`
--   - record count matches `rawRecs sig`
--   - datatype parameter visibility lengths match `rawDataPars`
--   - datatype index visibility lengths match `rawDataIxs`
--   - constructor field visibility lengths match `rawConFields`
--   - record parameter visibility lengths match `rawRecPars`
--   - record field visibility lengths match `rawRecFields`
--   - every datatype slot in `rawDatas sig` has a `veDataPars` entry
-- Datatype parameter count lookup on a `List RawDataEntry`
-- (definitionally equal to `MetadataConsistency.programParamCount` on `dependencies p`).
sigParamCount : List RawDataEntry → Nat → Nat
sigParamCount ds d with nthMaybe d ds
... | Nothing    = zero
... | Just entry = listLen (rawDataPars entry)

record StrongVisAligned (sig : RawSignature) (uEnv : UnquoteEnv) (vEnv : VisEnv) : Set where
  constructor strongVisAligned
  field
    baseVisAligned  : VisAligned (sigParamCount (rawDatas sig)) uEnv vEnv
    sigDefsLen      : listLen (rawDefs sig) ≡ listLen (ueDefs uEnv)
    sigDatasLen     : listLen (rawDatas sig) ≡ listLen (ueDatas uEnv)
    sigRecsLen      : listLen (rawRecs sig) ≡ listLen (ueRecs uEnv)
    dataParAligned  : ∀ d dEntry pvs →
                      nthMaybe d (rawDatas sig) ≡ Just dEntry →
                      nthMaybe d (veDataPars vEnv) ≡ Just pvs →
                      listLen pvs ≡ listLen (rawDataPars dEntry)
    dataIxAligned   : ∀ d dEntry ivs →
                      nthMaybe d (rawDatas sig) ≡ Just dEntry →
                      nthMaybe d (veDataIxs vEnv) ≡ Just ivs →
                      listLen ivs ≡ listLen (rawDataIxs dEntry)
    conFieldAligned : ∀ d c dEntry cEntry fcs fvs →
                      nthMaybe d (rawDatas sig) ≡ Just dEntry →
                      nthMaybe c (rawDataCons dEntry) ≡ Just cEntry →
                      nthMaybe d (veCons vEnv) ≡ Just fcs →
                      nthMaybe c fcs ≡ Just fvs →
                      listLen fvs ≡ listLen (rawConFields cEntry)
    recParAligned   : ∀ r rEntry pvs →
                      nthMaybe r (rawRecs sig) ≡ Just rEntry →
                      nthMaybe r (veRecPars vEnv) ≡ Just pvs →
                      listLen pvs ≡ listLen (rawRecPars rEntry)
    recFieldAligned : ∀ r rEntry fvs →
                      nthMaybe r (rawRecs sig) ≡ Just rEntry →
                      nthMaybe r (veRecCons vEnv) ≡ Just fvs →
                      listLen fvs ≡ listLen (rawRecFields rEntry)

open StrongVisAligned public

-- Decidable checker for `StrongVisAligned` with mechanized soundness proof.
private
  eqNat-sound : (m n : Nat) → (m == n) ≡ True → m ≡ n
  eqNat-sound zero    zero    refl = refl
  eqNat-sound (suc m) (suc n) eq   = cong suc (eqNat-sound m n eq)

  allZipB : ∀ {A B : Set} → (A → B → Bool) → List A → List B → Bool
  allZipB _ []       []       = True
  allZipB P (x ∷ xs) (y ∷ ys) = P x y && allZipB P xs ys
  allZipB _ _        _        = False

  allZipB-nth : ∀ {A B : Set} (P : A → B → Bool) xs ys →
    allZipB P xs ys ≡ True →
    ∀ i x y → nthMaybe i xs ≡ Just x → nthMaybe i ys ≡ Just y → P x y ≡ True
  allZipB-nth P (x ∷ xs) (y ∷ ys) eq zero _ _ refl refl = fst (andSplit eq)
  allZipB-nth P (_ ∷ xs) (_ ∷ ys) eq (suc i) x y ex ey =
    allZipB-nth P xs ys (snd (andSplit eq)) i x y ex ey

checkStrongVisAligned : RawSignature → UnquoteEnv → VisEnv → Bool
checkStrongVisAligned sig uEnv vEnv =
  (listLen (rawDefs sig) == listLen (ueDefs uEnv))
  && (checkVisAligned (sigParamCount (rawDatas sig)) uEnv vEnv
  && ((listLen (rawDatas sig) == listLen (ueDatas uEnv))
  && ((listLen (rawRecs sig) == listLen (ueRecs uEnv))
  && (allZipB (λ d pvs → listLen pvs == listLen (rawDataPars d)) (rawDatas sig) (veDataPars vEnv)
  && (allZipB (λ d ivs → listLen ivs == listLen (rawDataIxs d)) (rawDatas sig) (veDataIxs vEnv)
  && (allZipB (λ d fcs → allZipB (λ c fvs → listLen fvs == listLen (rawConFields c)) (rawDataCons d) fcs)
              (rawDatas sig) (veCons vEnv)
  && (allZipB (λ r pvs → listLen pvs == listLen (rawRecPars r)) (rawRecs sig) (veRecPars vEnv)
  && allZipB (λ r fvs → listLen fvs == listLen (rawRecFields r)) (rawRecs sig) (veRecCons vEnv))))))))

checkStrongVisAligned-sound :
  ∀ sig uEnv vEnv →
  checkStrongVisAligned sig uEnv vEnv ≡ True →
  StrongVisAligned sig uEnv vEnv
checkStrongVisAligned-sound sig uEnv vEnv eq =
  let (eDefs , rest) = andSplit eq
      (eBase , r1) = andSplit rest
      (eDLen , r2) = andSplit r1
      (eRLen , r3) = andSplit r2
      (eDPar , r4) = andSplit r3
      (eDIx  , r5) = andSplit r4
      (eCon  , r6) = andSplit r5
      (eRPar , eRFld) = andSplit r6
  in strongVisAligned
       (checkVisAligned-sound (sigParamCount (rawDatas sig)) uEnv vEnv eBase)
       (eqNat-sound (listLen (rawDefs sig)) (listLen (ueDefs uEnv)) eDefs)
       (eqNat-sound (listLen (rawDatas sig)) (listLen (ueDatas uEnv)) eDLen)
       (eqNat-sound (listLen (rawRecs sig)) (listLen (ueRecs uEnv)) eRLen)
       (λ d dEntry pvs ed ep →
          eqNat-sound (listLen pvs) (listLen (rawDataPars dEntry))
            (allZipB-nth (λ d' pvs' → listLen pvs' == listLen (rawDataPars d'))
                         (rawDatas sig) (veDataPars vEnv) eDPar d dEntry pvs ed ep))
       (λ d dEntry ivs ed ei →
          eqNat-sound (listLen ivs) (listLen (rawDataIxs dEntry))
            (allZipB-nth (λ d' ivs' → listLen ivs' == listLen (rawDataIxs d'))
                         (rawDatas sig) (veDataIxs vEnv) eDIx d dEntry ivs ed ei))
       (λ d c dEntry cEntry fcs fvs ed ec efcs efvs →
          let rowOk = allZipB-nth
                        (λ d' fcs' → allZipB (λ c' fvs' → listLen fvs' == listLen (rawConFields c')) (rawDataCons d') fcs')
                        (rawDatas sig) (veCons vEnv) eCon d dEntry fcs ed efcs
          in eqNat-sound (listLen fvs) (listLen (rawConFields cEntry))
               (allZipB-nth (λ c' fvs' → listLen fvs' == listLen (rawConFields c'))
                            (rawDataCons dEntry) fcs rowOk c cEntry fvs ec efvs))
       (λ r rEntry pvs er ep →
          eqNat-sound (listLen pvs) (listLen (rawRecPars rEntry))
            (allZipB-nth (λ r' pvs' → listLen pvs' == listLen (rawRecPars r'))
                         (rawRecs sig) (veRecPars vEnv) eRPar r rEntry pvs er ep))
       (λ r rEntry fvs er ef →
          eqNat-sound (listLen fvs) (listLen (rawRecFields rEntry))
            (allZipB-nth (λ r' fvs' → listLen fvs' == listLen (rawRecFields r'))
                         (rawRecs sig) (veRecCons vEnv) eRFld r rEntry fvs er ef))

-- Preservation of `StrongVisAligned` when definition count, datatypes and records agree
-- (used directly for checked transformation pipelines that only modify function bodies!).
strongVisAligned-sameTypes :
  ∀ {sig1 sig2 uEnv vEnv} →
  listLen (rawDefs sig1) ≡ listLen (rawDefs sig2) →
  rawDatas sig1 ≡ rawDatas sig2 →
  rawRecs sig1 ≡ rawRecs sig2 →
  StrongVisAligned sig1 uEnv vEnv →
  StrongVisAligned sig2 uEnv vEnv
strongVisAligned-sameTypes {sig1} {sig2} eqF eqD eqR (strongVisAligned bv fl dl rl dp di cf rp rf) =
  strongVisAligned
    (subst0 (λ ds → VisAligned (sigParamCount ds) _ _) eqD bv)
    (trans (sym eqF) fl)
    (trans (sym (cong listLen eqD)) dl)
    (trans (sym (cong listLen eqR)) rl)
    (λ d dE pvs ed ep → dp d dE pvs (trans (cong (nthMaybe d) eqD) ed) ep)
    (λ d dE ivs ed ei → di d dE ivs (trans (cong (nthMaybe d) eqD) ed) ei)
    (λ d c dE cE fcs fvs ed ec efcs efvs → cf d c dE cE fcs fvs (trans (cong (nthMaybe d) eqD) ed) ec efcs efvs)
    (λ r rE pvs er ep → rp r rE pvs (trans (cong (nthMaybe r) eqR) er) ep)
    (λ r rE fvs er ef → rf r rE fvs (trans (cong (nthMaybe r) eqR) er) ef)

------------------------------------------------------------------------
-- 7. Pure length-preservation theorem for `Discover.build`'s `VisEnv`

private
  listLen-map : ∀ {A B : Set} (f : A → B) (xs : List A) → listLen (map f xs) ≡ listLen xs
  listLen-map _ []       = refl
  listLen-map f (_ ∷ xs) = cong suc (listLen-map f xs)

  nthMaybe-map : ∀ {A B : Set} (f : A → B) i (xs : List A) {x} →
    nthMaybe i xs ≡ Just x → nthMaybe i (map f xs) ≡ Just (f x)
  nthMaybe-map _ zero    (_ ∷ _)  refl = refl
  nthMaybe-map f (suc i) (_ ∷ xs) eq   = nthMaybe-map f i xs eq

-- Non-circular length-preservation theorem for `Discover.build`'s `VisEnv`:
-- proves directly from the `map` structure of `Discover.build` (lines 413–437)
-- that mapping visibility extraction over `fs`, `ds`, `rs` produces a `VisEnv`
-- satisfying `VisAligned` (the only per-element obligations are parameter count
-- agreement per datatype and constructor count agreement per datatype).
buildVis-map-VisAligned :
  ∀ {F D R' : Set}
  (fs : List F) (ds : List D) (rs : List R')
  (keyF : F → R.Name) (dataNameF : D → R.Name) (dataConsF : D → List R.Name)
  (recNameF recConNameF : R' → R.Name) (recProjsF : R' → List R.Name)
  (defVisF : F → VisType)
  (dataParVisF dataIxVisF : D → List Vis)
  (conVisF : D → List (List (Vis × VisType)))
  (recParVisF : R' → List Vis) (recConVisF : R' → List (Vis × VisType))
  (pc : Nat → Nat) →
  (∀ d decl → nthMaybe d ds ≡ Just decl → listLen (dataParVisF decl) ≡ pc d) →
  (∀ decl → listLen (conVisF decl) ≡ listLen (dataConsF decl)) →
  VisAligned pc
    (buildUnquoteEnv (map keyF fs) (map dataNameF ds) (map dataConsF ds)
                     (map recNameF rs) (map recConNameF rs) (map recProjsF rs))
    (MkVisEnv (map defVisF fs) (map dataParVisF ds) (map dataIxVisF ds)
              (map conVisF ds) (map recParVisF rs) (map recConVisF rs))
buildVis-map-VisAligned {D = D} fs ds rs keyF dataNameF dataConsF recNameF recConNameF recProjsF
                        defVisF dataParVisF dataIxVisF conVisF recParVisF recConVisF pc hPar hCon =
  visAligned
    (trans (listLen-map defVisF fs) (sym (listLen-map keyF fs)))
    (trans (listLen-map dataParVisF ds) (sym (listLen-map dataNameF ds)))
    (trans (listLen-map dataIxVisF ds) (sym (listLen-map dataNameF ds)))
    (λ d pvs eqP → parHelper pc ds d pvs eqP hPar)
    (trans (listLen-map conVisF ds) (sym (listLen-map dataConsF ds)))
    (λ d row fcs eqR eqF → conHelper ds d row fcs eqR eqF hCon)
    (trans (listLen-map recParVisF rs) (sym (listLen-map recNameF rs)))
    (trans (listLen-map recConVisF rs) (sym (listLen-map recConNameF rs)))
  where
    parHelper : ∀ (pc' : Nat → Nat) (xs : List D) d pvs →
      nthMaybe d (map dataParVisF xs) ≡ Just pvs →
      (∀ d' decl → nthMaybe d' xs ≡ Just decl → listLen (dataParVisF decl) ≡ pc' d') →
      listLen pvs ≡ pc' d
    parHelper _ (decl ∷ _) zero    _ refl h = h zero decl refl
    parHelper pc' (_ ∷ xs) (suc d) pvs eq h =
      parHelper (λ k → pc' (suc k)) xs d pvs eq (λ d' decl' eq' → h (suc d') decl' eq')

    conHelper : ∀ (xs : List D) d row fcs →
      nthMaybe d (map dataConsF xs) ≡ Just row →
      nthMaybe d (map conVisF xs) ≡ Just fcs →
      (∀ decl → listLen (conVisF decl) ≡ listLen (dataConsF decl)) →
      listLen fcs ≡ listLen row
    conHelper (decl ∷ _) zero    _ _ refl refl h = h decl
    conHelper (_ ∷ xs)   (suc d) row fcs eqR eqF h = conHelper xs d row fcs eqR eqF h
