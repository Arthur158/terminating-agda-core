{-# OPTIONS --erasure #-}

-- | Positivity dependency graph extraction & fuel-stability (C02 Section 6).
--
-- Proves:
--   1. Scope index bounds (`posIdxToNat-lt-scopeZeros`): every `NameData`,
--      `NameRec`, and `NameIn defScope` has `InBoundsNode initPosRanks` automatically.
--   2. Syntactic edge collection (`collectAllDefPosEdges`,
--      `collectAllDataSynPosEdges`, `collectAllRecSynPosEdges`):
--      - Completely fuel-independent and succeeds at `None` fuel for ANY
--        abstract signature; all definition edges are non-strict and in-bounds.
--   3. Reduction-aware SP edge collection (`collectNoOccEdges`, `collectSPEdges`,
--      `collectSPTelEdges`, `collectAllDataPosEdges`, `collectAllRecPosEdges`):
--      - On an independent syntactic fragment (`AtomicNoOccTerm`, `SynSPTerm`,
--        `SynSPTel`) covering variables, sorts, levels, primitives, literals,
--        datatypes, records, and dependent products, edge collection is
--        eventually constant (`EventuallyValue`) with an exact deterministic
--        edge list whose sources are all in bounds of `initPosRanks`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Positivity
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.Positivity
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.PositivityRelaxation

module Agda.Core.Metatheory.PositivityGraph
    (rs  : RawSignature)
    (sig : Signature {{SC.buildGlobals rs}})
  where

open SC.Scoped rs
private open module @0 G = Globals (SC.buildGlobals rs)
private
  instance
    @0 iGlob : Globals
    iGlob = SC.buildGlobals rs
    iSig : Signature
    iSig = sig

private variable
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. EventuallyValue monadic bind & decoupled-env TCM value constancy

@0 evVal-bind :
  ∀ {A B : Set} {m : Fuel → Either String A} {f : Fuel → A → Either String B} {a : A} {b : B} →
  EventuallyValue m a →
  EventuallyValue (λ fl → f fl a) b →
  EventuallyValue (λ fl → m fl >>= f fl) b
evVal-bind {A = A} {B = B} {f = f} (fl₁ , eq₁) (fl₂ , eq₂) =
  maxF fl₁ fl₂ , λ fl le →
    let e1 = eq₁ fl (fl-trans (fl-maxL fl₁ fl₂) le)
        e2 = eq₂ fl (fl-trans (fl-maxR fl₁ fl₂) le)
    in go (f fl) e1 e2
  where
    @0 go : ∀ {e : Either String A} (g : A → Either String B) {a' b'} →
      e ≡ Right a' → g a' ≡ Right b' → (e >>= g) ≡ Right b'
    go _ refl eqB = eqB

@0 evVal-static-bind :
  ∀ {A B : Set} {m : Fuel → Either String A} {g : A → Either String B} {a : A} {b : B} →
  EventuallyValue m a →
  g a ≡ Right b →
  EventuallyValue (λ fl → m fl >>= g) b
evVal-static-bind {g = g} hma hgb =
  evVal-bind {f = λ _ → g} hma (None , λ _ _ → hgb)

-- Decoupled-env value constancy: `m {{fl}}` returns `Right v` for all `fl ≥ fl₀`
-- regardless of the `envFl` stored in `MkTCEnv (sing sig) envFl`.
@0 EvTCMValIndep : ∀ {A : Set} → (∀ {{fl : Fuel}} → TCM A) → A → Set
EvTCMValIndep m v =
  Σ[ fl₀ ∈ Fuel ] (∀ fl envFl → fl₀ ≤Fuel fl → fl₀ ≤Fuel envFl → runTCM (m {{fl}}) (MkTCEnv (sing sig) envFl) ≡ Right v)

@0 evTCMValIndep-return : ∀ {A : Set} (v : A) → EvTCMValIndep (return v) v
evTCMValIndep-return v = None , λ _ _ _ _ → refl

@0 evTCMValIndep-bind :
  ∀ {A B : Set}
    {m : ∀ {{fl : Fuel}} → TCM A} {f : A → ∀ {{fl : Fuel}} → TCM B} {a : A} {b : B} →
  EvTCMValIndep m a →
  EvTCMValIndep (f a) b →
  EvTCMValIndep (λ {{fl}} → m {{fl}} >>= λ x → f x {{fl}}) b
evTCMValIndep-bind {A = A} {B = B} {m = m} {f = f} {a = a} {b = b} (fl₁ , eq₁) (fl₂ , eq₂) =
  maxF fl₁ fl₂ , λ fl envFl le1 le2 →
    let e1 = eq₁ fl envFl (fl-trans (fl-maxL fl₁ fl₂) le1) (fl-trans (fl-maxL fl₁ fl₂) le2)
        e2 = eq₂ fl envFl (fl-trans (fl-maxR fl₁ fl₂) le1) (fl-trans (fl-maxR fl₁ fl₂) le2)
    in go (λ x → runTCM (f x {{fl}}) (MkTCEnv (sing sig) envFl)) e1 e2
  where
    @0 go : ∀ {e : Either String A} (g : A → Either String B) {a' b'} →
      e ≡ Right a' → g a' ≡ Right b' → (e >>= g) ≡ Right b'
    go _ refl eqB = eqB

------------------------------------------------------------------------
-- 2. Scope index bounds (`posIdxToNat < listLen (scopeZeros s)`)

initPosRanks : PosRanks
initPosRanks = MkPosRanks (scopeZeros singDataScope) (scopeZeros singRecScope) (scopeZeros singDefScope)

opaque
  unfolding ScopeThings RScope inSplitCase scopeZeros

  @0 posIdxToNat-lt-scopeZeros :
    ∀ {@0 β : Scope Name} (s : Singleton β) (x : NameIn β) →
    (posIdxToNat (value (proj₂ x)) < listLen (scopeZeros s)) ≡ True
  posIdxToNat-lt-scopeZeros ([] ⟨ refl ⟩)             x = ⊥-elim (nameInEmptyCase x)
  posIdxToNat-lt-scopeZeros ((Erased _ ∷ _) ⟨ refl ⟩) (⟨ _ ⟩ (Zero  ⟨ IsZero refl ⟩)) = refl
  posIdxToNat-lt-scopeZeros ((Erased _ ∷ s) ⟨ refl ⟩) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))     =
    posIdxToNat-lt-scopeZeros (s ⟨ refl ⟩) (⟨ _ ⟩ (n ⟨ p ⟩))

@0 dataNode-inBounds : ∀ (d : NameData) → InBoundsNode initPosRanks (PNData (posIdxToNat (value (proj₂ d))))
dataNode-inBounds d = posIdxToNat-lt-scopeZeros singDataScope d

@0 recNode-inBounds : ∀ (rn : NameRec) → InBoundsNode initPosRanks (PNRec (posIdxToNat (value (proj₂ rn))))
recNode-inBounds rn = posIdxToNat-lt-scopeZeros singRecScope rn

@0 defNode-inBounds : ∀ (f : NameIn defScope) → InBoundsNode initPosRanks (PNDef (posIdxToNat (value (proj₂ f))))
defNode-inBounds f = posIdxToNat-lt-scopeZeros singDefScope f

------------------------------------------------------------------------
-- 3. Syntactic edge collection preserves `AllSrcInBounds` and non-strictness

@0 AllNonStrict : List PosEdge → Set
AllNonStrict edges = AllList (λ e → peStrict e ≡ False) edges

@0 collectDefSynTerm-bounds     : ∀ {pr src} (t : Term α) {acc} → InBoundsNode pr src → AllSrcInBounds pr acc → AllSrcInBounds pr (collectDefSynTerm src t acc)
@0 collectDefSynSort-bounds     : ∀ {pr src} (s : Sort α) {acc} → InBoundsNode pr src → AllSrcInBounds pr acc → AllSrcInBounds pr (collectDefSynSort src s acc)
@0 collectDefSynType-bounds     : ∀ {pr src} (a : Type α) {acc} → InBoundsNode pr src → AllSrcInBounds pr acc → AllSrcInBounds pr (collectDefSynType src a acc)
@0 collectDefSynTermS-bounds    : ∀ {pr src} (us : TermS α rβ) {acc} → InBoundsNode pr src → AllSrcInBounds pr acc → AllSrcInBounds pr (collectDefSynTermS src us acc)
@0 collectDefSynBranch-bounds   : ∀ {pr src} {@0 d : NameData} {@0 c : NameDataCon d} (b : Branch α c) {acc} → InBoundsNode pr src → AllSrcInBounds pr acc → AllSrcInBounds pr (collectDefSynBranch src b acc)
@0 collectDefSynBranches-bounds : ∀ {pr src} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} (bs : Branches α d cs) {acc} → InBoundsNode pr src → AllSrcInBounds pr acc → AllSrcInBounds pr (collectDefSynBranches src bs acc)

collectDefSynSort-bounds (STyp l)     hs ha = collectDefSynTerm-bounds l hs ha
collectDefSynSort-bounds (SProp l)    hs ha = collectDefSynTerm-bounds l hs ha
collectDefSynSort-bounds (SSSet l)    hs ha = collectDefSynTerm-bounds l hs ha
collectDefSynSort-bounds (SInf _)     _  ha = ha
collectDefSynSort-bounds (SPropInf _) _  ha = ha
collectDefSynSort-bounds (SSSetInf _) _  ha = ha

collectDefSynType-bounds (El s u) hs ha = collectDefSynTerm-bounds u hs (collectDefSynSort-bounds s hs ha)

collectDefSynTermS-bounds TSNil         _  ha = ha
collectDefSynTermS-bounds (TSCons u us) hs ha = collectDefSynTermS-bounds us hs (collectDefSynTerm-bounds u hs ha)

collectDefSynBranch-bounds (BBranch _ _ rhs) hs ha = collectDefSynTerm-bounds rhs hs ha
collectDefSynBranch-bounds (BAbsurd _ _)     _  ha = ha

collectDefSynBranches-bounds BsNil         _  ha = ha
collectDefSynBranches-bounds (BsCons b bs) hs ha = collectDefSynBranches-bounds bs hs (collectDefSynBranch-bounds b hs ha)

collectDefSynTerm-bounds (TVar _)           _  ha = ha
collectDefSynTerm-bounds (TDef _)           hs ha = allCons hs ha
collectDefSynTerm-bounds (TData _ ps is)    hs ha =
  collectDefSynTermS-bounds is hs (collectDefSynTermS-bounds ps hs (allCons hs ha))
collectDefSynTerm-bounds (TRec _ ps)        hs ha = collectDefSynTermS-bounds ps hs (allCons hs ha)
collectDefSynTerm-bounds (TDataCon _ us)    hs ha = collectDefSynTermS-bounds us hs (allCons hs ha)
collectDefSynTerm-bounds (TRecCon _ us)     hs ha = collectDefSynTermS-bounds us hs (allCons hs ha)
collectDefSynTerm-bounds (TLam _ b)         hs ha = collectDefSynTerm-bounds b hs ha
collectDefSynTerm-bounds (TApp u v)         hs ha = collectDefSynTerm-bounds v hs (collectDefSynTerm-bounds u hs ha)
collectDefSynTerm-bounds (TProj u _)        hs ha = collectDefSynTerm-bounds u hs (allCons hs ha)
collectDefSynTerm-bounds (TCase _ _ u bs m) hs ha =
  collectDefSynBranches-bounds bs hs (collectDefSynType-bounds m hs (collectDefSynTerm-bounds u hs (allCons hs ha)))
collectDefSynTerm-bounds (TPi _ _ a b)      hs ha = collectDefSynType-bounds b hs (collectDefSynType-bounds a hs ha)
collectDefSynTerm-bounds (TSort s)          hs ha = collectDefSynSort-bounds s hs ha
collectDefSynTerm-bounds TLevel             _  ha = ha
collectDefSynTerm-bounds TLZero             _  ha = ha
collectDefSynTerm-bounds (TLSuc u)          hs ha = collectDefSynTerm-bounds u hs ha
collectDefSynTerm-bounds (TLMax u v)        hs ha = collectDefSynTerm-bounds v hs (collectDefSynTerm-bounds u hs ha)
collectDefSynTerm-bounds (TPrimTy _)        _  ha = ha
collectDefSynTerm-bounds (TLit _)           _  ha = ha
collectDefSynTerm-bounds (TLet _ u v)       hs ha = collectDefSynTerm-bounds v hs (collectDefSynTerm-bounds u hs ha)
collectDefSynTerm-bounds (TAnn u a)         hs ha = collectDefSynType-bounds a hs (collectDefSynTerm-bounds u hs ha)

@0 collectDefSynTerm-nonStrict     : ∀ {src} (t : Term α) {acc} → AllNonStrict acc → AllNonStrict (collectDefSynTerm src t acc)
@0 collectDefSynSort-nonStrict     : ∀ {src} (s : Sort α) {acc} → AllNonStrict acc → AllNonStrict (collectDefSynSort src s acc)
@0 collectDefSynType-nonStrict     : ∀ {src} (a : Type α) {acc} → AllNonStrict acc → AllNonStrict (collectDefSynType src a acc)
@0 collectDefSynTermS-nonStrict    : ∀ {src} (us : TermS α rβ) {acc} → AllNonStrict acc → AllNonStrict (collectDefSynTermS src us acc)
@0 collectDefSynBranch-nonStrict   : ∀ {src} {@0 d : NameData} {@0 c : NameDataCon d} (b : Branch α c) {acc} → AllNonStrict acc → AllNonStrict (collectDefSynBranch src b acc)
@0 collectDefSynBranches-nonStrict : ∀ {src} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} (bs : Branches α d cs) {acc} → AllNonStrict acc → AllNonStrict (collectDefSynBranches src bs acc)

collectDefSynSort-nonStrict (STyp l)     ha = collectDefSynTerm-nonStrict l ha
collectDefSynSort-nonStrict (SProp l)    ha = collectDefSynTerm-nonStrict l ha
collectDefSynSort-nonStrict (SSSet l)    ha = collectDefSynTerm-nonStrict l ha
collectDefSynSort-nonStrict (SInf _)     ha = ha
collectDefSynSort-nonStrict (SPropInf _) ha = ha
collectDefSynSort-nonStrict (SSSetInf _) ha = ha

collectDefSynType-nonStrict (El s u) ha = collectDefSynTerm-nonStrict u (collectDefSynSort-nonStrict s ha)

collectDefSynTermS-nonStrict TSNil         ha = ha
collectDefSynTermS-nonStrict (TSCons u us) ha = collectDefSynTermS-nonStrict us (collectDefSynTerm-nonStrict u ha)

collectDefSynBranch-nonStrict (BBranch _ _ rhs) ha = collectDefSynTerm-nonStrict rhs ha
collectDefSynBranch-nonStrict (BAbsurd _ _)     ha = ha

collectDefSynBranches-nonStrict BsNil         ha = ha
collectDefSynBranches-nonStrict (BsCons b bs) ha = collectDefSynBranches-nonStrict bs (collectDefSynBranch-nonStrict b ha)

collectDefSynTerm-nonStrict (TVar _)           ha = ha
collectDefSynTerm-nonStrict (TDef _)           ha = allCons refl ha
collectDefSynTerm-nonStrict (TData _ ps is)    ha =
  collectDefSynTermS-nonStrict is (collectDefSynTermS-nonStrict ps (allCons refl ha))
collectDefSynTerm-nonStrict (TRec _ ps)        ha = collectDefSynTermS-nonStrict ps (allCons refl ha)
collectDefSynTerm-nonStrict (TDataCon _ us)    ha = collectDefSynTermS-nonStrict us (allCons refl ha)
collectDefSynTerm-nonStrict (TRecCon _ us)     ha = collectDefSynTermS-nonStrict us (allCons refl ha)
collectDefSynTerm-nonStrict (TLam _ b)         ha = collectDefSynTerm-nonStrict b ha
collectDefSynTerm-nonStrict (TApp u v)         ha = collectDefSynTerm-nonStrict v (collectDefSynTerm-nonStrict u ha)
collectDefSynTerm-nonStrict (TProj u _)        ha = collectDefSynTerm-nonStrict u (allCons refl ha)
collectDefSynTerm-nonStrict (TCase _ _ u bs m) ha =
  collectDefSynBranches-nonStrict bs (collectDefSynType-nonStrict m (collectDefSynTerm-nonStrict u (allCons refl ha)))
collectDefSynTerm-nonStrict (TPi _ _ a b)      ha = collectDefSynType-nonStrict b (collectDefSynType-nonStrict a ha)
collectDefSynTerm-nonStrict (TSort s)          ha = collectDefSynSort-nonStrict s ha
collectDefSynTerm-nonStrict TLevel             ha = ha
collectDefSynTerm-nonStrict TLZero             ha = ha
collectDefSynTerm-nonStrict (TLSuc u)          ha = collectDefSynTerm-nonStrict u ha
collectDefSynTerm-nonStrict (TLMax u v)        ha = collectDefSynTerm-nonStrict v (collectDefSynTerm-nonStrict u ha)
collectDefSynTerm-nonStrict (TPrimTy _)        ha = ha
collectDefSynTerm-nonStrict (TLit _)           ha = ha
collectDefSynTerm-nonStrict (TLet _ u v)       ha = collectDefSynTerm-nonStrict v (collectDefSynTerm-nonStrict u ha)
collectDefSynTerm-nonStrict (TAnn u a)         ha = collectDefSynType-nonStrict a (collectDefSynTerm-nonStrict u ha)

------------------------------------------------------------------------
-- 4. Fuel-independent table edge collection (`collectAllDefPosEdges`,
--    `collectAllDataSynPosEdges`, `collectAllRecSynPosEdges`)

@0 collectDefPosEdges-fuel-indep :
  ∀ (f : NameIn defScope) acc fl₁ fl₂ →
  runTCM (collectDefPosEdges f acc) (MkTCEnv (sing sig) fl₁)
  ≡ runTCM (collectDefPosEdges f acc) (MkTCEnv (sing sig) fl₂)
collectDefPosEdges-fuel-indep f acc fl₁ fl₂ with getBody sig f
... | Nothing = refl
... | Just _  = refl

@0 collectDefPosEdges-val :
  ∀ (f : NameIn defScope) acc →
  AllSrcInBounds initPosRanks acc →
  AllNonStrict acc →
  Σ[ es ∈ List PosEdge ]
    ((∀ fl → runTCM (collectDefPosEdges f acc) (MkTCEnv (sing sig) fl) ≡ Right es)
     × (AllSrcInBounds initPosRanks es × AllNonStrict es))
collectDefPosEdges-val f acc hb hns with getBody sig f
... | Nothing   = acc , ((λ _ → refl) , (hb , hns))
... | Just body =
      let es = collectDefSynTerm (PNDef (posIdxToNat (value (proj₂ f)))) body acc
      in es , ((λ _ → refl)
               , (collectDefSynTerm-bounds body (defNode-inBounds f) hb
                  , collectDefSynTerm-nonStrict body hns))

opaque
  unfolding ScopeThings RScope inSplitCase
            collectAllDefPosEdges collectDataSynPosEdges
            collectAllDataSynPosEdges collectAllRecSynPosEdges

  @0 collectAllDefPosEdges-val :
    ∀ {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameIn defScope) acc →
    AllSrcInBounds initPosRanks acc →
    AllNonStrict acc →
    Σ[ es ∈ List PosEdge ]
      (EventuallyValue (λ fl → collectAllDefPosEdges sig fl s f acc) es
       × (AllSrcInBounds initPosRanks es × AllNonStrict es))
  collectAllDefPosEdges-val ([] ⟨ refl ⟩) _ acc hb hns =
    acc , (ev-val-const acc , (hb , hns))
  collectAllDefPosEdges-val ((Erased x ∷ s) ⟨ refl ⟩) f acc hb hns =
    let (es1 , eq1 , hb1 , hns1) = collectDefPosEdges-val (f (⟨ x ⟩ inHere)) acc hb hns
        (es2 , ev2 , hb2 , hns2) = collectAllDefPosEdges-val (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) es1 hb1 hns1
    in es2 , (evVal-bind {m = λ fl → runTCM (collectDefPosEdges (f (⟨ x ⟩ inHere)) acc) (MkTCEnv (sing sig) fl)}
                         {f = λ fl acc1 → collectAllDefPosEdges sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) acc1}
                         (None , λ fl _ → eq1 fl) ev2
              , (hb2 , hns2))

  @0 collectDataSynPosEdges-val :
    ∀ (d : NameData) {@0 rα : RScope Name} (s : Singleton rα)
      (f : NameInR rα → NameDataCon d) acc →
    Σ[ es ∈ List PosEdge ] EventuallyValue (λ fl → collectDataSynPosEdges sig fl d s f acc) es
  collectDataSynPosEdges-val _ ([] ⟨ refl ⟩) _ acc = acc , ev-val-const acc
  collectDataSynPosEdges-val d ((Erased x ∷ s) ⟨ refl ⟩) f acc =
    let acc1 = collectDefSynTel (PNData (posIdxToNat (value (proj₂ d))))
                                (conIndTel (sigCons sig d (f (⟨ x ⟩ inRHere)))) acc
        (es2 , ev2) = collectDataSynPosEdges-val d (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y))) acc1
    in es2 , evVal-bind {m = λ fl → runTCM (collectDataConSynPosEdges d (f (⟨ x ⟩ inRHere)) acc) (MkTCEnv (sing sig) fl)}
                        {f = λ fl a → collectDataSynPosEdges sig fl d (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y))) a}
                        (None , λ _ _ → refl) ev2

  @0 collectAllDataSynPosEdges-val :
    ∀ {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameData) acc →
    Σ[ es ∈ List PosEdge ] EventuallyValue (λ fl → collectAllDataSynPosEdges sig fl s f acc) es
  collectAllDataSynPosEdges-val ([] ⟨ refl ⟩) _ acc = acc , ev-val-const acc
  collectAllDataSynPosEdges-val ((Erased x ∷ s) ⟨ refl ⟩) f acc =
    let d = f (⟨ x ⟩ inHere)
        (es1 , ev1) = collectDataSynPosEdges-val d (singDataCons d) id acc
        (es2 , ev2) = collectAllDataSynPosEdges-val (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) es1
    in es2 , evVal-bind {m = λ fl → collectDataSynPosEdges sig fl d (singDataCons d) id acc}
                        {f = λ fl a → collectAllDataSynPosEdges sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) a}
                        ev1 ev2

  @0 collectAllRecSynPosEdges-val :
    ∀ {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameRec) acc →
    Σ[ es ∈ List PosEdge ] EventuallyValue (λ fl → collectAllRecSynPosEdges sig fl s f acc) es
  collectAllRecSynPosEdges-val ([] ⟨ refl ⟩) _ acc = acc , ev-val-const acc
  collectAllRecSynPosEdges-val ((Erased x ∷ s) ⟨ refl ⟩) f acc =
    let rn = f (⟨ x ⟩ inHere)
        acc1 = collectDefSynTel (PNRec (posIdxToNat (value (proj₂ rn)))) (recConArgTel (sigRecs sig rn)) acc
        (es2 , ev2) = collectAllRecSynPosEdges-val (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) acc1
    in es2 , evVal-bind {m = λ fl → runTCM (collectRecSynPosEdges rn acc) (MkTCEnv (sing sig) fl)}
                        {f = λ fl a → collectAllRecSynPosEdges sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) a}
                        (None , λ _ _ → refl) ev2

------------------------------------------------------------------------
-- 5. Syntactic SP edge collection (`AtomicNoOccTerm`, `SynSPTerm`, `SynSPTel`)

data NoLetCtx : {@0 α : Scope Name} → Context α → Set where
  nlcEmpty : NoLetCtx CtxEmpty
  nlcArg   : ∀ {@0 α} {Γ : Context α} {x a} → NoLetCtx Γ → NoLetCtx (Γ , x ∶ a)

opaque
  unfolding ScopeThings RScope inSplitCase

  @0 noLetCtx-addTel :
    ∀ {@0 α} {@0 rβ} {Γ : Context α} (tel : Telescope α rβ) →
    NoLetCtx Γ → NoLetCtx (addContextTel Γ tel)
  noLetCtx-addTel EmptyTel              h = h
  noLetCtx-addTel (ExtendTel _ _ _ tel) h = noLetCtx-addTel tel (nlcArg h)

  @0 inBindCase-there :
    ∀ {A : Set} {@0 α' : Scope Name} {@0 y w : Name} (j : w ∈ α')
      (f : w ∈ α' → A) (g : @0 w ≡ y → A) →
    inBindCase (inThere j) f g ≡ f j
  inBindCase-there (Zero  ⟨ IsZero refl ⟩) _ _ = refl
  inBindCase-there (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

  @0 noLetCtx-lookup :
    ∀ {@0 α} {Γ : Context α} {@0 x} (p : x ∈ α) →
    NoLetCtx Γ → lookupLet Γ p ≡ Nothing
  noLetCtx-lookup p nlcEmpty = ⊥-elim (nameInEmptyCase (⟨ _ ⟩ p))
  noLetCtx-lookup (Zero  ⟨ IsZero refl ⟩) (nlcArg _) = refl
  noLetCtx-lookup (Suc n ⟨ IsSuc q ⟩)     (nlcArg {Γ = Γ} h) =
    trans (inBindCase-there (n ⟨ q ⟩) (λ q' → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ q') (λ _ → Nothing))
          (cong (weakenTerm (subBindDrop subRefl) <$>_) (noLetCtx-lookup (n ⟨ q ⟩) h))

data AtomicNoOccTerm : {@0 α : Scope Name} → Term α → Set where
  anoVar     : ∀ {@0 α} {y : NameIn α} → AtomicNoOccTerm (TVar y)
  anoLevel   : ∀ {@0 α} → AtomicNoOccTerm {α = α} TLevel
  anoLZero   : ∀ {@0 α} → AtomicNoOccTerm {α = α} TLZero
  anoPrimTy  : ∀ {@0 α} {pt} → AtomicNoOccTerm {α = α} (TPrimTy pt)
  anoLit     : ∀ {@0 α} {lit} → AtomicNoOccTerm {α = α} (TLit lit)
  anoSort0   : ∀ {@0 α} → AtomicNoOccTerm {α = α} (TSort (STyp TLZero))
  anoSortVar : ∀ {@0 α} {y : NameIn α} → AtomicNoOccTerm (TSort (STyp (TVar y)))
  anoProp0   : ∀ {@0 α} → AtomicNoOccTerm {α = α} (TSort (SProp TLZero))
  anoPropVar : ∀ {@0 α} {y : NameIn α} → AtomicNoOccTerm (TSort (SProp (TVar y)))
  anoSSet0   : ∀ {@0 α} → AtomicNoOccTerm {α = α} (TSort (SSSet TLZero))
  anoSInf    : ∀ {@0 α} {n} → AtomicNoOccTerm {α = α} (TSort (SInf n))
  anoPropInf : ∀ {@0 α} {n} → AtomicNoOccTerm {α = α} (TSort (SPropInf n))
  anoSSetInf : ∀ {@0 α} {n} → AtomicNoOccTerm {α = α} (TSort (SSSetInf n))
  anoLSuc0   : ∀ {@0 α} → AtomicNoOccTerm {α = α} (TLSuc TLZero)
  anoLSucVar : ∀ {@0 α} {y : NameIn α} → AtomicNoOccTerm (TLSuc (TVar y))

data AtomicNoOccTermS : {@0 α : Scope Name} {@0 rβ : RScope Name} → TermS α rβ → Set where
  anosNil  : ∀ {@0 α} → AtomicNoOccTermS {α = α} TSNil
  anosCons : ∀ {@0 α} {@0 rβ} {x} {u : Term α} {us : TermS α rβ} →
             AtomicNoOccTerm u → AtomicNoOccTermS us →
             AtomicNoOccTermS (TSCons {x = x} u us)

data SynSPTerm : {@0 α : Scope Name} → Term α → Set where
  sspAtom : ∀ {@0 α} {u : Term α} → AtomicNoOccTerm u → SynSPTerm u
  sspData : ∀ {@0 α} {d : NameData} {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)} →
            AtomicNoOccTermS ps → AtomicNoOccTermS is →
            SynSPTerm (TData d ps is)
  sspRec  : ∀ {@0 α} {rn : NameRec} {ps : TermS α (recParScope rn)} →
            AtomicNoOccTermS ps →
            SynSPTerm (TRec rn ps)
  sspPi   : ∀ {@0 α} {q x} {a : Type α} {b : Type (α ▸ x)} →
            AtomicNoOccTerm (unType a) → SynSPTerm (unType b) →
            SynSPTerm (TPi q x a b)

data SynSPTel : {@0 α : Scope Name} {@0 rβ : RScope Name} → Telescope α rβ → Set where
  ssptEmpty  : ∀ {@0 α} → SynSPTel {α = α} EmptyTel
  ssptExtend : ∀ {@0 α} {@0 rβ} {q x} {a : Type α} {rest : Telescope (α ▸ x) rβ} →
               SynSPTerm (unType a) → SynSPTel rest →
               SynSPTel (ExtendTel q x a rest)

private
  @0 bool-dec : ∀ (b : Bool) → Either (b ≡ False) (b ≡ True)
  bool-dec False = Left refl
  bool-dec True  = Right refl

  @0 either-bind-eq : ∀ {A B : Set} {e : Either String A} {g : A → Either String B} {a b} →
    e ≡ Right a → g a ≡ Right b → (e >>= g) ≡ Right b
  either-bind-eq refl h = h

@0 collectNoOccEdges-atomic :
  ∀ env src {ctx : Context α} {u : Term α} acc →
  AtomicNoOccTerm u →
  EvTCMValIndep (λ {{fl}} → collectNoOccEdges {{fl = fl}} env src ctx u acc) acc
collectNoOccEdges-atomic _ _ _ anoVar     = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoLevel   = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoLZero   = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoPrimTy  = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoLit     = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoSort0   = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoSortVar = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoProp0   = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoPropVar = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoSSet0   = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoSInf    = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoPropInf = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoSSetInf = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoLSuc0   = More {{None}} , λ { (More {{_}}) _ _ _ → refl }
collectNoOccEdges-atomic _ _ _ anoLSucVar = More {{None}} , λ { (More {{_}}) _ _ _ → refl }

@0 collectNoOccTermSEdges-atomic :
  ∀ env src {ctx : Context α} {us : TermS α rβ} acc →
  AtomicNoOccTermS us →
  EvTCMValIndep (λ {{fl}} → collectNoOccTermSEdges {{fl = fl}} env src ctx us acc) acc
collectNoOccTermSEdges-atomic _ _ acc anosNil = evTCMValIndep-return acc
collectNoOccTermSEdges-atomic env src {ctx = ctx} acc (anosCons {u = u} {us = us} hu hus) =
  evTCMValIndep-bind
    {m = λ {{fl}} → collectNoOccEdges {{fl = fl}} env src ctx u acc}
    {f = λ acc1 {{fl}} → collectNoOccTermSEdges {{fl = fl}} env src ctx us acc1}
    (collectNoOccEdges-atomic env src acc hu)
    (collectNoOccTermSEdges-atomic env src acc hus)

@0 reduceTo-eq :
  ∀ {ctx : Context α} {v u : Term α} {fl : Fuel} →
  reduce ctx (sing sig) v {{fl}} ≡ Just u →
  Σ[ h ∈ ReducesTo ctx v u ]
    (runTCM (reduceTo ctx v) (MkTCEnv (sing sig) fl) ≡ Right (u ⟨ h ⟩))
reduceTo-eq {α = α} {ctx = ctx} {v = v} {u = u} {fl = fl} eq = go (reduce ctx (sing sig) v {{fl}}) refl eq
  where
    @0 go : ∀ (r : Maybe (Term α)) (@0 p : reduce ctx (sing sig) v {{fl}} ≡ r) → r ≡ Just u →
            Σ[ h ∈ ReducesTo ctx v u ]
              (runTCM (reductionResult ctx v (sing sig) fl r p) (MkTCEnv (sing sig) fl) ≡ Right (u ⟨ h ⟩))
    go (Just .u) p refl = (⟨ sing sig ⟩ (fl ⟨ p ⟩)) , refl

@0 reduceTo-whnf-id :
  ∀ {ctx : Context α} {u : Term α} (fl : Fuel) →
  reduce ctx (sing sig) u {{fl}} ≡ Just (substTerm (subToSubst (singScope ctx) subRefl) u) →
  reduce ctx (sing sig) u {{fl}} ≡ Just u
reduceTo-whnf-id {ctx = ctx} {u = u} _ eq =
  trans eq (cong Just (substTerm-id (singScope ctx) u))

@0 collectSPEdges-via-whnf :
  ∀ env src {ctx : Context α} {u : Term α} acc fl envFl {res} →
  reduce ctx (sing sig) u {{envFl}} ≡ Just u →
  runTCM (collectSPEdgesWhnf {{fl = fl}} env src ctx u acc) (MkTCEnv (sing sig) envFl) ≡ Right res →
  runTCM (reduceTo ctx u >>= λ { (u' ⟨ _ ⟩) → collectSPEdgesWhnf {{fl = fl}} env src ctx u' acc })
         (MkTCEnv (sing sig) envFl) ≡ Right res
collectSPEdges-via-whnf env src {ctx = ctx} {u = u} acc fl envFl eqRed eqWhnf =
  let (_ , eqT) = reduceTo-eq {ctx = ctx} {v = u} {u = u} {fl = envFl} eqRed
  in either-bind-eq {g = λ v → runTCM (collectSPEdgesWhnf {{fl = fl}} env src ctx (value v) acc) (MkTCEnv (sing sig) envFl)} eqT eqWhnf

@0 collectSPEdges-atomic :
  ∀ env src {ctx : Context α} {u : Term α} acc →
  NoLetCtx ctx →
  AtomicNoOccTerm u →
  EvTCMValIndep (λ {{fl}} → collectSPEdges {{fl = fl}} env src ctx u acc) acc
collectSPEdges-atomic env src {ctx = ctx} acc hnl (anoVar {y = ⟨ x ⟩ p}) =
  More {{None}} , λ { (More {{fl}}) (More {{envFl}}) (flMore _) (flMore _) →
    let eqRed1 : reduce ctx (sing sig) (TVar (⟨ x ⟩ p)) {{More {{envFl}}}}
                 ≡ Just (substTerm (subToSubst (singScope ctx) subRefl) (TVar (⟨ x ⟩ p)))
        eqRed1 = cong (λ m → reduceStep ctx (sing sig) (MkState EnvNil (TVar (⟨ x ⟩ p)) [])
                                        (stepVarLet EnvNil [] m) {{envFl}})
                      (noLetCtx-lookup p hnl)
    in collectSPEdges-via-whnf env src {ctx = ctx} acc fl (More {{envFl}})
         (reduceTo-whnf-id {ctx = ctx} (More {{envFl}}) eqRed1) refl }
collectSPEdges-atomic _ _ acc _ anoLevel   = More {{None}} , λ { (More {{_}}) (More {{_}}) (flMore _) (flMore _) → refl }
collectSPEdges-atomic _ _ acc _ anoLZero   = More {{None}} , λ { (More {{_}}) (More {{_}}) (flMore _) (flMore _) → refl }
collectSPEdges-atomic _ _ acc _ anoPrimTy  = More {{None}} , λ { (More {{_}}) (More {{_}}) (flMore _) (flMore _) → refl }
collectSPEdges-atomic _ _ acc _ anoLit     = More {{None}} , λ { (More {{_}}) (More {{_}}) (flMore _) (flMore _) → refl }
collectSPEdges-atomic _ _ acc _ anoSort0   = More {{More {{None}}}} , λ { (More {{More {{_}}}}) (More {{More {{_}}}}) (flMore (flMore _)) (flMore (flMore _)) → refl }
collectSPEdges-atomic env src {ctx = ctx} acc _ (anoSortVar {y = y}) =
  More {{More {{None}}}} , λ { (More {{More {{fl}}}}) (More {{More {{envFl}}}}) (flMore (flMore _)) (flMore (flMore _)) →
    collectSPEdges-via-whnf env src acc (More {{fl}}) (More {{More {{envFl}}}})
      (reduceTo-whnf-id {ctx = ctx} {u = TSort (STyp (TVar y))} (More {{More {{envFl}}}}) refl) refl }
collectSPEdges-atomic _ _ acc _ anoProp0   = More {{More {{None}}}} , λ { (More {{More {{_}}}}) (More {{More {{_}}}}) (flMore (flMore _)) (flMore (flMore _)) → refl }
collectSPEdges-atomic env src {ctx = ctx} acc _ (anoPropVar {y = y}) =
  More {{More {{None}}}} , λ { (More {{More {{fl}}}}) (More {{More {{envFl}}}}) (flMore (flMore _)) (flMore (flMore _)) →
    collectSPEdges-via-whnf env src acc (More {{fl}}) (More {{More {{envFl}}}})
      (reduceTo-whnf-id {ctx = ctx} {u = TSort (SProp (TVar y))} (More {{More {{envFl}}}}) refl) refl }
collectSPEdges-atomic _ _ acc _ anoSSet0   = More {{More {{None}}}} , λ { (More {{More {{_}}}}) (More {{More {{_}}}}) (flMore (flMore _)) (flMore (flMore _)) → refl }
collectSPEdges-atomic _ _ acc _ anoSInf    = More {{None}} , λ { (More {{_}}) (More {{_}}) (flMore _) (flMore _) → refl }
collectSPEdges-atomic _ _ acc _ anoPropInf = More {{None}} , λ { (More {{_}}) (More {{_}}) (flMore _) (flMore _) → refl }
collectSPEdges-atomic _ _ acc _ anoSSetInf = More {{None}} , λ { (More {{_}}) (More {{_}}) (flMore _) (flMore _) → refl }
collectSPEdges-atomic _ _ acc _ anoLSuc0   = More {{More {{None}}}} , λ { (More {{More {{_}}}}) (More {{More {{_}}}}) (flMore (flMore _)) (flMore (flMore _)) → refl }
collectSPEdges-atomic env src {ctx = ctx} acc _ (anoLSucVar {y = y}) =
  More {{More {{None}}}} , λ { (More {{More {{fl}}}}) (More {{More {{envFl}}}}) (flMore (flMore _)) (flMore (flMore _)) →
    collectSPEdges-via-whnf env src acc (More {{fl}}) (More {{More {{envFl}}}})
      (reduceTo-whnf-id {ctx = ctx} {u = TLSuc (TVar y)} (More {{More {{envFl}}}}) refl) refl }

@0 collectSPParEdges-atomic :
  ∀ env src {ctx : Context α} mask {us : TermS α rβ} acc →
  NoLetCtx ctx →
  AtomicNoOccTermS us →
  EvTCMValIndep (λ {{fl}} → collectSPParEdges {{fl = fl}} env src ctx mask us acc) acc
collectSPParEdges-atomic _ _ _ acc _ anosNil = evTCMValIndep-return acc
collectSPParEdges-atomic env src {ctx = ctx} [] acc hnl (anosCons {u = u} {us = us} hu hus) =
  evTCMValIndep-bind
    {m = λ {{fl}} → collectNoOccEdges {{fl = fl}} env src ctx u acc}
    {f = λ acc1 {{fl}} → collectSPParEdges {{fl = fl}} env src ctx [] us acc1}
    (collectNoOccEdges-atomic env src acc hu)
    (collectSPParEdges-atomic env src [] acc hnl hus)
collectSPParEdges-atomic env src {ctx = ctx} (False ∷ ms) acc hnl (anosCons {u = u} {us = us} hu hus) =
  evTCMValIndep-bind
    {m = λ {{fl}} → collectNoOccEdges {{fl = fl}} env src ctx u acc}
    {f = λ acc1 {{fl}} → collectSPParEdges {{fl = fl}} env src ctx ms us acc1}
    (collectNoOccEdges-atomic env src acc hu)
    (collectSPParEdges-atomic env src ms acc hnl hus)
collectSPParEdges-atomic env src {ctx = ctx} (True ∷ ms) acc hnl (anosCons {u = u} {us = us} hu hus) =
  evTCMValIndep-bind
    {m = λ {{fl}} → collectSPEdges {{fl = fl}} env src ctx u acc}
    {f = λ acc1 {{fl}} → collectSPParEdges {{fl = fl}} env src ctx ms us acc1}
    (collectSPEdges-atomic env src acc hnl hu)
    (collectSPParEdges-atomic env src ms acc hnl hus)

@0 collectSPEdges-syn :
  ∀ env src {ctx : Context α} {u : Term α} acc →
  InBoundsNode initPosRanks src →
  AllSrcInBounds initPosRanks acc →
  NoLetCtx ctx →
  SynSPTerm u →
  Σ[ es ∈ List PosEdge ]
    (EvTCMValIndep (λ {{fl}} → collectSPEdges {{fl = fl}} env src ctx u acc) es
     × AllSrcInBounds initPosRanks es)
collectSPEdges-syn env src acc _ hb hnl (sspAtom h) =
  acc , (collectSPEdges-atomic env src acc hnl h , hb)
collectSPEdges-syn env src {ctx = ctx} acc hs hb hnl (sspData {d = d} {ps = ps} {is = is} hps his) =
  let dst    = PNData (posIdxToNat (value (proj₂ d)))
      mask   = dataParamStrictPos sig d
      strict = hasAnyTrue mask && not (eqPosNode src dst)
      acc0   = MkPosEdge src dst strict ∷ acc
  in acc0 , (go strict refl , allCons hs hb)
  where
    dst = PNData (posIdxToNat (value (proj₂ d)))
    mask = dataParamStrictPos sig d
    @0 go : ∀ (b : Bool) →
            (hasAnyTrue mask && not (eqPosNode src dst)) ≡ b →
            EvTCMValIndep (λ {{fl}} → collectSPEdges {{fl = fl}} env src ctx (TData d ps is) acc)
                          (MkPosEdge src dst b ∷ acc)
    go True eq =
      let acc0        = MkPosEdge src dst True ∷ acc
          (fl1 , ok1) = collectSPParEdges-atomic env src {ctx = ctx} mask acc0 hnl hps
          (fl2 , ok2) = collectNoOccTermSEdges-atomic env src {ctx = ctx} acc0 his
      in More {{More {{maxF fl1 fl2}}}} , λ { (More {{More {{fl}}}}) (More {{More {{envFl}}}}) (flMore (flMore le1)) (flMore (flMore le2)) →
           goT fl (More {{envFl}}) eq
             (ok1 (More {{fl}}) (More {{More {{envFl}}}}) (fl-trans (fl-maxL fl1 fl2) (fl-trans le1 (fl-step fl))) (fl-trans (fl-maxL fl1 fl2) (fl-trans le2 (fl-trans (fl-step envFl) (fl-step (More {{envFl}}))))))
             (ok2 (More {{fl}}) (More {{More {{envFl}}}}) (fl-trans (fl-maxR fl1 fl2) (fl-trans le1 (fl-step fl))) (fl-trans (fl-maxR fl1 fl2) (fl-trans le2 (fl-trans (fl-step envFl) (fl-step (More {{envFl}})))))) }
      where
        @0 goT : ∀ fl envFl → (hasAnyTrue mask && not (eqPosNode src dst)) ≡ True →
                 runTCM (collectSPParEdges {{fl = More {{fl}}}} env src ctx mask ps (MkPosEdge src dst True ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst True ∷ acc) →
                 runTCM (collectNoOccTermSEdges {{fl = More {{fl}}}} env src ctx is (MkPosEdge src dst True ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst True ∷ acc) →
                 runTCM (collectSPEdges {{fl = More {{More {{fl}}}}}} env src ctx (TData d ps is) acc) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst True ∷ acc)
        goT fl envFl eqB h1 h2 =
          collectSPEdges-via-whnf env src acc (More {{fl}}) (More {{envFl}})
            (reduceTo-whnf-id {ctx = ctx} {u = TData d ps is} (More {{envFl}}) refl)
            (goWhnf eqB h1 h2)
          where
            @0 goWhnf : (hasAnyTrue mask && not (eqPosNode src dst)) ≡ True →
                        runTCM (collectSPParEdges {{fl = More {{fl}}}} env src ctx mask ps (MkPosEdge src dst True ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst True ∷ acc) →
                        runTCM (collectNoOccTermSEdges {{fl = More {{fl}}}} env src ctx is (MkPosEdge src dst True ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst True ∷ acc) →
                        runTCM (collectSPEdgesWhnf {{fl = More {{fl}}}} env src ctx (TData d ps is) acc) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst True ∷ acc)
            goWhnf e h1' h2' rewrite e =
              either-bind-eq {g = λ a → runTCM (collectNoOccTermSEdges {{fl = More {{fl}}}} env src ctx is a) (MkTCEnv (sing sig) (More {{envFl}}))} h1' h2'
    go False eq =
      let acc0        = MkPosEdge src dst False ∷ acc
          (fl1 , ok1) = collectNoOccTermSEdges-atomic env src {ctx = ctx} acc0 hps
          (fl2 , ok2) = collectNoOccTermSEdges-atomic env src {ctx = ctx} acc0 his
      in More {{More {{maxF fl1 fl2}}}} , λ { (More {{More {{fl}}}}) (More {{More {{envFl}}}}) (flMore (flMore le1)) (flMore (flMore le2)) →
           goF fl (More {{envFl}}) eq
             (ok1 (More {{fl}}) (More {{More {{envFl}}}}) (fl-trans (fl-maxL fl1 fl2) (fl-trans le1 (fl-step fl))) (fl-trans (fl-maxL fl1 fl2) (fl-trans le2 (fl-trans (fl-step envFl) (fl-step (More {{envFl}}))))))
             (ok2 (More {{fl}}) (More {{More {{envFl}}}}) (fl-trans (fl-maxR fl1 fl2) (fl-trans le1 (fl-step fl))) (fl-trans (fl-maxR fl1 fl2) (fl-trans le2 (fl-trans (fl-step envFl) (fl-step (More {{envFl}})))))) }
      where
        @0 goF : ∀ fl envFl → (hasAnyTrue mask && not (eqPosNode src dst)) ≡ False →
                 runTCM (collectNoOccTermSEdges {{fl = More {{fl}}}} env src ctx ps (MkPosEdge src dst False ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst False ∷ acc) →
                 runTCM (collectNoOccTermSEdges {{fl = More {{fl}}}} env src ctx is (MkPosEdge src dst False ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst False ∷ acc) →
                 runTCM (collectSPEdges {{fl = More {{More {{fl}}}}}} env src ctx (TData d ps is) acc) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst False ∷ acc)
        goF fl envFl eqB h1 h2 =
          collectSPEdges-via-whnf env src acc (More {{fl}}) (More {{envFl}})
            (reduceTo-whnf-id {ctx = ctx} {u = TData d ps is} (More {{envFl}}) refl)
            (goWhnf eqB h1 h2)
          where
            @0 goWhnf : (hasAnyTrue mask && not (eqPosNode src dst)) ≡ False →
                        runTCM (collectNoOccTermSEdges {{fl = More {{fl}}}} env src ctx ps (MkPosEdge src dst False ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst False ∷ acc) →
                        runTCM (collectNoOccTermSEdges {{fl = More {{fl}}}} env src ctx is (MkPosEdge src dst False ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst False ∷ acc) →
                        runTCM (collectSPEdgesWhnf {{fl = More {{fl}}}} env src ctx (TData d ps is) acc) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst False ∷ acc)
            goWhnf e h1' h2' rewrite e =
              either-bind-eq {g = λ a → runTCM (collectNoOccTermSEdges {{fl = More {{fl}}}} env src ctx is a) (MkTCEnv (sing sig) (More {{envFl}}))} h1' h2'
collectSPEdges-syn env src {ctx = ctx} acc hs hb hnl (sspRec {rn = rn} {ps = ps} hps) =
  let dst    = PNRec (posIdxToNat (value (proj₂ rn)))
      mask   = recParamStrictPos sig rn
      strict = hasAnyTrue mask && not (eqPosNode src dst)
      acc0   = MkPosEdge src dst strict ∷ acc
  in acc0 , (go strict refl , allCons hs hb)
  where
    dst = PNRec (posIdxToNat (value (proj₂ rn)))
    mask = recParamStrictPos sig rn
    @0 go : ∀ (b : Bool) →
            (hasAnyTrue mask && not (eqPosNode src dst)) ≡ b →
            EvTCMValIndep (λ {{fl}} → collectSPEdges {{fl = fl}} env src ctx (TRec rn ps) acc)
                          (MkPosEdge src dst b ∷ acc)
    go True eq =
      let acc0       = MkPosEdge src dst True ∷ acc
          (fl1 , ok1) = collectSPParEdges-atomic env src {ctx = ctx} mask acc0 hnl hps
      in More {{More {{fl1}}}} , λ { (More {{More {{fl}}}}) (More {{More {{envFl}}}}) (flMore (flMore le1)) (flMore (flMore le2)) →
           goT fl (More {{envFl}}) eq (ok1 (More {{fl}}) (More {{More {{envFl}}}}) (fl-trans le1 (fl-step fl)) (fl-trans le2 (fl-trans (fl-step envFl) (fl-step (More {{envFl}}))))) }
      where
        @0 goT : ∀ fl envFl → (hasAnyTrue mask && not (eqPosNode src dst)) ≡ True →
                 runTCM (collectSPParEdges {{fl = More {{fl}}}} env src ctx mask ps (MkPosEdge src dst True ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst True ∷ acc) →
                 runTCM (collectSPEdges {{fl = More {{More {{fl}}}}}} env src ctx (TRec rn ps) acc) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst True ∷ acc)
        goT fl envFl eqB h1 =
          collectSPEdges-via-whnf env src acc (More {{fl}}) (More {{envFl}})
            (reduceTo-whnf-id {ctx = ctx} {u = TRec rn ps} (More {{envFl}}) refl)
            (goWhnf eqB h1)
          where
            @0 goWhnf : (hasAnyTrue mask && not (eqPosNode src dst)) ≡ True →
                        runTCM (collectSPParEdges {{fl = More {{fl}}}} env src ctx mask ps (MkPosEdge src dst True ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst True ∷ acc) →
                        runTCM (collectSPEdgesWhnf {{fl = More {{fl}}}} env src ctx (TRec rn ps) acc) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst True ∷ acc)
            goWhnf e h1' rewrite e = h1'
    go False eq =
      let acc0       = MkPosEdge src dst False ∷ acc
          (fl1 , ok1) = collectNoOccTermSEdges-atomic env src {ctx = ctx} acc0 hps
      in More {{More {{fl1}}}} , λ { (More {{More {{fl}}}}) (More {{More {{envFl}}}}) (flMore (flMore le1)) (flMore (flMore le2)) →
           goF fl (More {{envFl}}) eq (ok1 (More {{fl}}) (More {{More {{envFl}}}}) (fl-trans le1 (fl-step fl)) (fl-trans le2 (fl-trans (fl-step envFl) (fl-step (More {{envFl}}))))) }
      where
        @0 goF : ∀ fl envFl → (hasAnyTrue mask && not (eqPosNode src dst)) ≡ False →
                 runTCM (collectNoOccTermSEdges {{fl = More {{fl}}}} env src ctx ps (MkPosEdge src dst False ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst False ∷ acc) →
                 runTCM (collectSPEdges {{fl = More {{More {{fl}}}}}} env src ctx (TRec rn ps) acc) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst False ∷ acc)
        goF fl envFl eqB h1 =
          collectSPEdges-via-whnf env src acc (More {{fl}}) (More {{envFl}})
            (reduceTo-whnf-id {ctx = ctx} {u = TRec rn ps} (More {{envFl}}) refl)
            (goWhnf eqB h1)
          where
            @0 goWhnf : (hasAnyTrue mask && not (eqPosNode src dst)) ≡ False →
                        runTCM (collectNoOccTermSEdges {{fl = More {{fl}}}} env src ctx ps (MkPosEdge src dst False ∷ acc)) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst False ∷ acc) →
                        runTCM (collectSPEdgesWhnf {{fl = More {{fl}}}} env src ctx (TRec rn ps) acc) (MkTCEnv (sing sig) (More {{envFl}})) ≡ Right (MkPosEdge src dst False ∷ acc)
            goWhnf e h1' rewrite e = h1'
collectSPEdges-syn env src {ctx = ctx} acc hs hb hnl (sspPi {q = q} {x = x} {a = a} {b = b} ha hb') =
  let (fl1 , ok1)        = collectNoOccEdges-atomic env src {ctx = ctx} acc ha
      (es2 , (fl2 , ok2) , hbs2) = collectSPEdges-syn env src {ctx = ctx , x ∶ a} acc hs hb (nlcArg hnl) hb'
  in es2 , ((More {{More {{maxF fl1 fl2}}}} , λ { (More {{More {{fl}}}}) (More {{More {{envFl}}}}) (flMore (flMore le1)) (flMore (flMore le2)) →
       collectSPEdges-via-whnf env src acc (More {{fl}}) (More {{More {{envFl}}}})
         (reduceTo-whnf-id {ctx = ctx} {u = TPi q x a b} (More {{More {{envFl}}}}) refl)
         (either-bind-eq
            {g = λ a' → runTCM (collectSPEdges {{fl = More {{fl}}}} env src (ctx , x ∶ a) (unType b) a') (MkTCEnv (sing sig) (More {{More {{envFl}}}}))}
            (ok1 (More {{fl}}) (More {{More {{envFl}}}}) (fl-trans (fl-maxL fl1 fl2) (fl-trans le1 (fl-step fl))) (fl-trans (fl-maxL fl1 fl2) (fl-trans le2 (fl-trans (fl-step envFl) (fl-step (More {{envFl}}))))))
            (ok2 (More {{fl}}) (More {{More {{envFl}}}}) (fl-trans (fl-maxR fl1 fl2) (fl-trans le1 (fl-step fl))) (fl-trans (fl-maxR fl1 fl2) (fl-trans le2 (fl-trans (fl-step envFl) (fl-step (More {{envFl}}))))))) })
       , hbs2)

@0 collectSPTelEdges-syn :
  ∀ env src {ctx : Context α} {tel : Telescope α rβ} acc →
  InBoundsNode initPosRanks src →
  AllSrcInBounds initPosRanks acc →
  NoLetCtx ctx →
  SynSPTel tel →
  Σ[ es ∈ List PosEdge ]
    (EventuallyValue (λ fl → runTCM (collectSPTelEdges env src ctx tel acc) (MkTCEnv (sing sig) fl)) es
     × AllSrcInBounds initPosRanks es)
collectSPTelEdges-syn _ _ acc _ hb _ ssptEmpty =
  acc , (ev-val-const acc , hb)
collectSPTelEdges-syn env src {ctx = ctx} acc hs hb hnl (ssptExtend {x = x} {a = a} {rest = rest} ha hrest) =
  let (es1 , (fl1 , ok1) , hb1) = collectSPEdges-syn env src {ctx = ctx} acc hs hb hnl ha
      (es2 , ev2 , hb2)         = collectSPTelEdges-syn env src {ctx = ctx , x ∶ a} es1 hs hb1 (nlcArg hnl) hrest
  in es2 , (evVal-bind
              {m = λ fl → runTCM (collectSPEdges {{fl = fl}} env src ctx (unType a) acc) (MkTCEnv (sing sig) fl)}
              {f = λ fl acc1 → runTCM (collectSPTelEdges env src (ctx , x ∶ a) rest acc1) (MkTCEnv (sing sig) fl)}
              (fl1 , λ fl le → ok1 fl fl le le) ev2
            , hb2)

------------------------------------------------------------------------
-- 6. Whole-table syntactic SP edge collection

opaque
  unfolding ScopeThings RScope inSplitCase
            collectDataPosEdges collectAllDataPosEdges collectAllRecPosEdges

  @0 collectDataPosEdges-syn :
    ∀ penv (d : NameData) {@0 rα : RScope Name} (s : Singleton rα)
      (f : NameInR rα → NameDataCon d) acc →
    AllSrcInBounds initPosRanks acc →
    (∀ c → SynSPTel (conIndTel (sigCons sig d (f c)))) →
    Σ[ es ∈ List PosEdge ]
      (EventuallyValue (λ fl → collectDataPosEdges sig fl penv d s f acc) es
       × AllSrcInBounds initPosRanks es)
  collectDataPosEdges-syn _ _ ([] ⟨ refl ⟩) _ acc hb _ =
    acc , (ev-val-const acc , hb)
  collectDataPosEdges-syn penv d ((Erased x ∷ s) ⟨ refl ⟩) f acc hb hsyn =
    let c0 = f (⟨ x ⟩ inRHere)
        (es1 , ev1 , hb1) =
          collectSPTelEdges-syn penv (PNData (posIdxToNat (value (proj₂ d))))
            {ctx = addContextTel CtxEmpty (dataParTel (sigData sig d))}
            acc (dataNode-inBounds d) hb
            (noLetCtx-addTel (dataParTel (sigData sig d)) nlcEmpty)
            (hsyn (⟨ x ⟩ inRHere))
        (es2 , ev2 , hb2) =
          collectDataPosEdges-syn penv d (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y))) es1 hb1
            (λ y → hsyn (⟨ proj₁ y ⟩ inRThere (proj₂ y)))
    in es2 , (evVal-bind
                {m = λ fl → runTCM (collectDataConPosEdges penv d c0 acc) (MkTCEnv (sing sig) fl)}
                {f = λ fl a → collectDataPosEdges sig fl penv d (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y))) a}
                ev1 ev2
              , hb2)

  @0 collectAllDataPosEdges-syn :
    ∀ penv {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameData) acc →
    AllSrcInBounds initPosRanks acc →
    (∀ d c → SynSPTel (conIndTel (sigCons sig (f d) c))) →
    Σ[ es ∈ List PosEdge ]
      (EventuallyValue (λ fl → collectAllDataPosEdges sig fl penv s f acc) es
       × AllSrcInBounds initPosRanks es)
  collectAllDataPosEdges-syn _ ([] ⟨ refl ⟩) _ acc hb _ =
    acc , (ev-val-const acc , hb)
  collectAllDataPosEdges-syn penv ((Erased x ∷ s) ⟨ refl ⟩) f acc hb hsyn =
    let d = f (⟨ x ⟩ inHere)
        (es1 , ev1 , hb1) =
          collectDataPosEdges-syn penv d (singDataCons d) id acc hb (hsyn (⟨ x ⟩ inHere))
        (es2 , ev2 , hb2) =
          collectAllDataPosEdges-syn penv (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) es1 hb1
            (λ y c → hsyn (⟨ proj₁ y ⟩ inThere (proj₂ y)) c)
    in es2 , (evVal-bind
                {m = λ fl → collectDataPosEdges sig fl penv d (singDataCons d) id acc}
                {f = λ fl a → collectAllDataPosEdges sig fl penv (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) a}
                ev1 ev2
              , hb2)

  @0 collectAllRecPosEdges-syn :
    ∀ penv {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameRec) acc →
    AllSrcInBounds initPosRanks acc →
    (∀ rn → SynSPTel (recConArgTel (sigRecs sig (f rn)))) →
    Σ[ es ∈ List PosEdge ]
      (EventuallyValue (λ fl → collectAllRecPosEdges sig fl penv s f acc) es
       × AllSrcInBounds initPosRanks es)
  collectAllRecPosEdges-syn _ ([] ⟨ refl ⟩) _ acc hb _ =
    acc , (ev-val-const acc , hb)
  collectAllRecPosEdges-syn penv ((Erased x ∷ s) ⟨ refl ⟩) f acc hb hsyn =
    let rn = f (⟨ x ⟩ inHere)
        (es1 , ev1 , hb1) =
          collectSPTelEdges-syn penv (PNRec (posIdxToNat (value (proj₂ rn))))
            {ctx = addContextTel CtxEmpty (recParTel (sigRecs sig rn))}
            acc (recNode-inBounds rn) hb
            (noLetCtx-addTel (recParTel (sigRecs sig rn)) nlcEmpty)
            (hsyn (⟨ x ⟩ inHere))
        (es2 , ev2 , hb2) =
          collectAllRecPosEdges-syn penv (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) es1 hb1
            (λ y → hsyn (⟨ proj₁ y ⟩ inThere (proj₂ y)))
    in es2 , (evVal-bind
                {m = λ fl → runTCM (collectRecPosEdges penv rn acc) (MkTCEnv (sing sig) fl)}
                {f = λ fl a → collectAllRecPosEdges sig fl penv (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) a}
                ev1 ev2
              , hb2)
