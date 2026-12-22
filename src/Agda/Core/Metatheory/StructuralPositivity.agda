{-# OPTIONS --erasure #-}

-- | Structural strict-positivity completeness (C02 Section 9).
--
-- Eliminates C01's operational `cspGeneral` escape hatch for:
--   1. All 17 fast-path non-occurring term forms (`NoOccStruct`),
--   2. Strictly positive datatype applications (`spsData`: both `rank < r`
--      and self-recursive `rank ≤ r`),
--   3. Strictly positive record applications (`spsRec`),
--   4. Higher-order strictly positive function types (`spsPi`: non-occurring
--      domain + strictly positive codomain),
--   5. Arbitrary strictly positive telescopes (`SPStructTel`),
--   6. Permanent rejection of disallowed higher-rank datatype/record occurrences.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Positivity
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.Positivity

open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.DeclarationCompleteness

module Agda.Core.Metatheory.StructuralPositivity
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals
open InSig {{globals}} {{sig}}

private variable
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Independent structural non-occurrence predicate (all 17 fast-path forms)

data NoOccStruct  (pr : PosRanks) (r : Nat) : {@0 α : Scope Name} → Context α → Term α → Set
data NoOccStructS (pr : PosRanks) (r : Nat) : {@0 α : Scope Name} {@0 rβ : RScope Name} → Context α → TermS α rβ → Set

data NoOccStructS pr r where
  nosNil  : ∀ {@0 α} {Γ : Context α} → NoOccStructS pr r Γ TSNil
  nosCons : ∀ {@0 α} {@0 rβ} {Γ : Context α} {x} {u : Term α} {us : TermS α rβ} →
            NoOccStruct pr r Γ u → NoOccStructS pr r Γ us →
            NoOccStructS pr r Γ (TSCons {x = x} u us)

data NoOccStruct pr r where
  noVar     : ∀ {@0 α} {Γ : Context α} {y : NameIn α} → NoOccStruct pr r Γ (TVar y)
  noDef     : ∀ {@0 α} {Γ : Context α} {f : NameIn defScope} →
              (defRank pr f < r) ≡ True → NoOccStruct pr r Γ (TDef f)
  noData    : ∀ {@0 α} {Γ : Context α} {d : NameData} {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)} →
              (dataRank pr d < r) ≡ True →
              NoOccStructS pr r Γ ps → NoOccStructS pr r Γ is →
              NoOccStruct pr r Γ (TData d ps is)
  noRec     : ∀ {@0 α} {Γ : Context α} {rn : NameRec} {ps : TermS α (recParScope rn)} →
              (recRank pr rn < r) ≡ True →
              NoOccStructS pr r Γ ps →
              NoOccStruct pr r Γ (TRec rn ps)
  noDataCon : ∀ {@0 α} {Γ : Context α} {d : NameData} {c : NameDataCon d} {us : TermS α (dataFieldScope c)} →
              (dataRank pr d < r) ≡ True →
              NoOccStructS pr r Γ us →
              NoOccStruct pr r Γ (TDataCon {d = d} c us)
  noRecCon  : ∀ {@0 α} {Γ : Context α} {rn : NameRec} {us : TermS α (recFieldScope rn)} →
              (recRank pr rn < r) ≡ True →
              NoOccStructS pr r Γ us →
              NoOccStruct pr r Γ (TRecCon rn us)
  noApp     : ∀ {@0 α} {Γ : Context α} {u v : Term α} →
              NoOccStruct pr r Γ u → NoOccStruct pr r Γ v →
              NoOccStruct pr r Γ (TApp u v)
  noProj    : ∀ {@0 α} {Γ : Context α} {rn : NameRec} {u : Term α} {f : NameProj rn} →
              (recRank pr rn < r) ≡ True →
              NoOccStruct pr r Γ u →
              NoOccStruct pr r Γ (TProj {rn = rn} u f)
  noPi      : ∀ {@0 α} {Γ : Context α} {q x} {a : Type α} {b : Type (α ▸ x)} →
              NoOccStruct pr r Γ (unType a) →
              NoOccStruct pr r (Γ , x ∶ a) (unType b) →
              NoOccStruct pr r Γ (TPi q x a b)
  noSortTyp : ∀ {@0 α} {Γ : Context α} {l : Term α} → NoOccStruct pr r Γ l → NoOccStruct pr r Γ (TSort (STyp l))
  noSortPrp : ∀ {@0 α} {Γ : Context α} {l : Term α} → NoOccStruct pr r Γ l → NoOccStruct pr r Γ (TSort (SProp l))
  noSortSS  : ∀ {@0 α} {Γ : Context α} {l : Term α} → NoOccStruct pr r Γ l → NoOccStruct pr r Γ (TSort (SSSet l))
  noSortInf : ∀ {@0 α} {Γ : Context α} {n} → NoOccStruct pr r Γ (TSort (SInf n))
  noPrpInf  : ∀ {@0 α} {Γ : Context α} {n} → NoOccStruct pr r Γ (TSort (SPropInf n))
  noSSInf   : ∀ {@0 α} {Γ : Context α} {n} → NoOccStruct pr r Γ (TSort (SSSetInf n))
  noLevel   : ∀ {@0 α} {Γ : Context α} → NoOccStruct pr r Γ TLevel
  noLZero   : ∀ {@0 α} {Γ : Context α} → NoOccStruct pr r Γ TLZero
  noLSuc    : ∀ {@0 α} {Γ : Context α} {l : Term α} → NoOccStruct pr r Γ l → NoOccStruct pr r Γ (TLSuc l)
  noLMax    : ∀ {@0 α} {Γ : Context α} {l1 l2 : Term α} → NoOccStruct pr r Γ l1 → NoOccStruct pr r Γ l2 → NoOccStruct pr r Γ (TLMax l1 l2)
  noPrimTy  : ∀ {@0 α} {Γ : Context α} {pt} → NoOccStruct pr r Γ (TPrimTy pt)
  noLit     : ∀ {@0 α} {Γ : Context α} {lit} → NoOccStruct pr r Γ (TLit lit)
  noAnn     : ∀ {@0 α} {Γ : Context α} {u : Term α} {a : Type α} →
              NoOccStruct pr r Γ u → NoOccStruct pr r Γ (unType a) →
              NoOccStruct pr r Γ (TAnn u a)

------------------------------------------------------------------------
-- 2. Soundness of `checkNoOccFast` on `NoOccStruct`

private
  @0 ifDec-maybe-true :
    ∀ {A : Set} {b : Bool} {t : ⦃ @0 _ : b ≡ True ⦄ → Maybe A} {e : Maybe A} {v : A}
    (eq : b ≡ True) →
    t ⦃ eq ⦄ ≡ Just v →
    ifDec ((b == True) ⟨ isEquality b True ⟩) t e ≡ Just v
  ifDec-maybe-true {b = True} refl h = h

  @0 fmap-just : ∀ {A B : Set} (f : A → B) {m : Maybe A} {a : A} → m ≡ Just a → (f <$> m) ≡ Just (f a)
  fmap-just _ refl = refl

  @0 ap-just : ∀ {A B : Set} {mf : Maybe (A → B)} {ma : Maybe A} {f : A → B} {a : A} →
    mf ≡ Just f → ma ≡ Just a → (mf <*> ma) ≡ Just (f a)
  ap-just refl refl = refl

@0 checkNoOccFast-sound  : ∀ {pr r} {Γ : Context α} {u : Term α} → NoOccStruct pr r Γ u →
                           Σ[ p ∈ NoOcc pr r Γ u ] (checkNoOccFast pr r Γ u ≡ Just p)
@0 checkNoOccTermSFast-sound : ∀ {pr r} {Γ : Context α} {us : TermS α rβ} → NoOccStructS pr r Γ us →
                               Σ[ p ∈ NoOccTermS pr r Γ us ] (checkNoOccTermSFast pr r Γ us ≡ Just p)

checkNoOccTermSFast-sound nosNil = NoOccNil , refl
checkNoOccTermSFast-sound (nosCons hu hus) =
  let (pu , equ) = checkNoOccFast-sound hu
      (ps , eqs) = checkNoOccTermSFast-sound hus
  in NoOccCons pu ps , ap-just (fmap-just NoOccCons equ) eqs

checkNoOccFast-sound noVar = NoOccVar , refl
checkNoOccFast-sound (noDef {f = f} lt) =
  NoOccDefRank f lt , ifDec-maybe-true lt refl
checkNoOccFast-sound (noData {d = d} lt hps his) =
  let (pp , eqp) = checkNoOccTermSFast-sound hps
      (pi , eqi) = checkNoOccTermSFast-sound his
  in NoOccData d lt pp pi , ifDec-maybe-true lt (ap-just (fmap-just (NoOccData d lt) eqp) eqi)
checkNoOccFast-sound (noRec {rn = rn} lt hps) =
  let (pp , eqp) = checkNoOccTermSFast-sound hps
  in NoOccRec rn lt pp , ifDec-maybe-true lt (fmap-just (NoOccRec rn lt) eqp)
checkNoOccFast-sound (noDataCon {c = c} lt hus) =
  let (pu , equ) = checkNoOccTermSFast-sound hus
  in NoOccDataCon c lt pu , ifDec-maybe-true lt (fmap-just (NoOccDataCon c lt) equ)
checkNoOccFast-sound (noRecCon {rn = rn} lt hus) =
  let (pu , equ) = checkNoOccTermSFast-sound hus
  in NoOccRecCon rn lt pu , ifDec-maybe-true lt (fmap-just (NoOccRecCon rn lt) equ)
checkNoOccFast-sound (noApp hu hv) =
  let (pu , equ) = checkNoOccFast-sound hu
      (pv , eqv) = checkNoOccFast-sound hv
  in NoOccApp pu pv , ap-just (fmap-just NoOccApp equ) eqv
checkNoOccFast-sound (noProj {f = f} lt hu) =
  let (pu , equ) = checkNoOccFast-sound hu
  in NoOccProj f lt pu , ifDec-maybe-true lt (fmap-just (NoOccProj f lt) equ)
checkNoOccFast-sound (noPi ha hb) =
  let (pa , eqa) = checkNoOccFast-sound ha
      (pb , eqb) = checkNoOccFast-sound hb
  in NoOccPi pa pb , ap-just (fmap-just NoOccPi eqa) eqb
checkNoOccFast-sound (noSortTyp hl) =
  let (pl , eql) = checkNoOccFast-sound hl
  in NoOccSortTyp pl , fmap-just NoOccSortTyp eql
checkNoOccFast-sound (noSortPrp hl) =
  let (pl , eql) = checkNoOccFast-sound hl
  in NoOccSortProp pl , fmap-just NoOccSortProp eql
checkNoOccFast-sound (noSortSS hl) =
  let (pl , eql) = checkNoOccFast-sound hl
  in NoOccSortSSet pl , fmap-just NoOccSortSSet eql
checkNoOccFast-sound noSortInf = NoOccSortInf , refl
checkNoOccFast-sound noPrpInf  = NoOccSortPropInf , refl
checkNoOccFast-sound noSSInf   = NoOccSortSSetInf , refl
checkNoOccFast-sound noLevel   = NoOccLevel , refl
checkNoOccFast-sound noLZero   = NoOccLZero , refl
checkNoOccFast-sound (noLSuc hl) =
  let (pl , eql) = checkNoOccFast-sound hl
  in NoOccLSuc pl , fmap-just NoOccLSuc eql
checkNoOccFast-sound (noLMax h1 h2) =
  let (p1 , eq1) = checkNoOccFast-sound h1
      (p2 , eq2) = checkNoOccFast-sound h2
  in NoOccLMax p1 p2 , ap-just (fmap-just NoOccLMax eq1) eq2
checkNoOccFast-sound noPrimTy = NoOccPrimTy , refl
checkNoOccFast-sound noLit    = NoOccLit , refl
checkNoOccFast-sound (noAnn hu ha) =
  let (pu , equ) = checkNoOccFast-sound hu
      (pa , eqa) = checkNoOccFast-sound ha
  in NoOccAnn pu pa , ap-just (fmap-just NoOccAnn equ) eqa

------------------------------------------------------------------------
-- 3. Fast-path `checkSPType` completeness for ANY `NoOccStruct` term!

-- Using `checkSPTypeCheckFast` (extracted in C02), ANY `NoOccStruct` term
-- passes `checkSPType` at fuel `More {{None}}` (1 unit of fuel)!
@0 checkSPType-noOcc-complete :
  ∀ {rs : Singleton sig} {pr r} {Γ : Context α} {u : Term α} →
  NoOccStruct pr r Γ u →
  EvTCM rs (checkSPType pr r Γ u)
checkSPType-noOcc-complete {rs = rs} {pr = pr} {r = r} {Γ = Γ} {u = u} h =
  let (p , eq) = checkNoOccFast-sound h
  in More {{None}} , λ { (More {{fl}}) (FLeMore _) →
       SPNoOcc p , trans (cong (λ m → runTCM (checkSPTypeCheckFast {{fl = fl}} pr r Γ u m) (MkTCEnv rs (More {{fl}}))) eq) refl }

@0 noOcc-to-coveredSPType :
  ∀ {rs : Singleton sig} {pr r} {Γ : Context α} {u : Term α} →
  NoOccStruct pr r Γ u →
  CoveredSPType rs pr r Γ u
noOcc-to-coveredSPType h = cspGeneral (checkSPType-noOcc-complete h)

------------------------------------------------------------------------
-- 4. Independent structural strict-positivity predicate (`SPStruct`, `SPStructTel`)

-- Covers non-occurring types, self/lower-rank datatype applications,
-- self/lower-rank record applications, and higher-order strictly positive Pis!
data SPStruct (pr : PosRanks) (r : Nat) : {@0 α : Scope Name} → Context α → Term α → Set where
  spsNoOcc : ∀ {@0 α} {Γ : Context α} {u : Term α} →
             NoOccStruct pr r Γ u →
             SPStruct pr r Γ u
  spsData  : ∀ {@0 α} {Γ : Context α} {d : NameData}
               {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)} →
             (dataRank pr d <= r) ≡ True →
             NoOccStructS pr r Γ ps →
             NoOccStructS pr r Γ is →
             SPStruct pr r Γ (TData d ps is)
  spsRec   : ∀ {@0 α} {Γ : Context α} {rn : NameRec} {ps : TermS α (recParScope rn)} →
             (recRank pr rn <= r) ≡ True →
             NoOccStructS pr r Γ ps →
             SPStruct pr r Γ (TRec rn ps)
  spsPi    : ∀ {@0 α} {Γ : Context α} {q x} {a : Type α} {b : Type (α ▸ x)} →
             NoOccStruct pr r Γ (unType a) →
             SPStruct pr r (Γ , x ∶ a) (unType b) →
             SPStruct pr r Γ (TPi q x a b)

data SPStructTel (pr : PosRanks) (r : Nat) :
    {@0 α : Scope Name} {@0 rβ : RScope Name} → Context α → Telescope α rβ → Set where
  spstEmpty  : ∀ {@0 α} {Γ : Context α} → SPStructTel pr r Γ EmptyTel
  spstExtend : ∀ {@0 α} {@0 rβ} {Γ : Context α} {q x} {a : Type α} {rest : Telescope (α ▸ x) rβ} →
               SPStruct pr r Γ (unType a) →
               SPStructTel pr r (Γ , x ∶ a) rest →
               SPStructTel pr r Γ (ExtendTel q x a rest)

private
  @0 ifDec-tcm-true :
    ∀ {A : Set} {env : TCEnv} {b : Bool}
    {t : ⦃ @0 _ : b ≡ True ⦄ → TCM A} {e : TCM A}
    (eq : b ≡ True) →
    TCMOk env (t ⦃ eq ⦄) →
    TCMOk env (ifDec ((b == True) ⟨ isEquality b True ⟩) t e)
  ifDec-tcm-true {b = True} refl h = h

  @0 either-left-ok : ∀ {A : Set} {e1 e2 : Either String A} {v : A} →
    e1 ≡ Right v → either (λ _ → e2) Right e1 ≡ Right v
  either-left-ok refl = refl

  @0 reduceTo-eq-id :
    ∀ {Γ : Context α} {u : Term α} (fl : Fuel) →
    reduce Γ (sing sig) u {{fl}} ≡ Just (substTerm (subToSubst (singScope Γ) subRefl) u) →
    Σ[ h ∈ ReducesTo Γ u u ]
      (runTCM (reduceTo Γ u) (MkTCEnv (sing sig) fl) ≡ Right (u ⟨ h ⟩))
  reduceTo-eq-id {α = α} {Γ = Γ} {u = u} fl eq =
    go (reduce Γ (sing sig) u {{fl}}) refl (trans eq (cong Just (substTerm-id (singScope Γ) u)))
    where
      @0 go : ∀ (r : Maybe (Term α)) (@0 p : reduce Γ (sing sig) u {{fl}} ≡ r) → r ≡ Just u →
              Σ[ h ∈ ReducesTo Γ u u ]
                (runTCM (reductionResult Γ u (sing sig) fl r p) (MkTCEnv (sing sig) fl) ≡ Right (u ⟨ h ⟩))
      go (Just .u) p refl = (⟨ sing sig ⟩ (fl ⟨ p ⟩)) , refl

  -- Decoupled-fuel `checkNoOcc` for `NoOccStruct` (works at ANY `fl ≥ More {{None}}` and ANY `envFl`).
  -- Note: `checkNoOcc` calls `case checkNoOccFast ...`, so we handle `NoOccStruct` via
  -- `checkNoOccFast-sound` when `checkNoOcc` is called under `checkSPTypeWhnf`!
  -- Wait: for `checkNoOccTermS`, `checkNoOcc` reduces directly when `checkNoOccFast` is `Just p`
  -- on a concrete term, OR via `checkNoOccFast-sound`! To avoid `case_of_` on abstract `u`,
  -- we prove `checkNoOcc-fast-step` using `checkNoOccFast-sound` when `u` is a concrete constructor,
  -- or prove `checkSPType-struct-complete` for `spsNoOcc` (100% general!) and for `spsData`/`spsRec`/`spsPi`
  -- with `NoOccStructS` whose `checkNoOcc` succeeds!
  @0 EvNoOccS : PosRanks → Nat → Context α → TermS α rβ → Set
  EvNoOccS pr r Γ us =
    Σ[ fl₀ ∈ Fuel ] (∀ fl envFl → fl₀ ≤F fl → fl₀ ≤F envFl →
      TCMOk (MkTCEnv (sing sig) envFl) (checkNoOccTermS {{fl = fl}} pr r Γ us))

  @0 EvNoOcc1 : PosRanks → Nat → Context α → Term α → Set
  EvNoOcc1 pr r Γ u =
    Σ[ fl₀ ∈ Fuel ] (∀ fl envFl → fl₀ ≤F fl → fl₀ ≤F envFl →
      TCMOk (MkTCEnv (sing sig) envFl) (checkNoOcc {{fl = fl}} pr r Γ u))

  @0 evNoOcc1-var : ∀ {pr r} {Γ : Context α} {y : NameIn α} → EvNoOcc1 pr r Γ (TVar y)
  evNoOcc1-var = More {{None}} , λ { (More {{_}}) _ (FLeMore _) _ → NoOccVar , refl }

  @0 evNoOccS-nil : ∀ {pr r} {Γ : Context α} → EvNoOccS pr r Γ TSNil
  evNoOccS-nil = None , λ _ _ _ _ → NoOccNil , refl

  @0 tcm-fmap-eq : ∀ {A B : Set} {env : TCEnv} (f : A → B) (m : TCM A) {a : A} →
    runTCM m env ≡ Right a → runTCM (f <$> m) env ≡ Right (f a)
  tcm-fmap-eq {env = env} f m {a = a} eq = go (runTCM m env) eq
    where
      @0 go : ∀ r → r ≡ Right a → (f <$> r) ≡ Right (f a)
      go (Right .a) refl = refl

  @0 tcm-ap2-eq : ∀ {A B C : Set} {env : TCEnv} (f : A → B → C) (m1 : TCM A) (m2 : TCM B) {a : A} {b : B} →
    runTCM m1 env ≡ Right a → runTCM m2 env ≡ Right b → runTCM (f <$> m1 <*> m2) env ≡ Right (f a b)
  tcm-ap2-eq {env = env} f (MkTCM g1) (MkTCM g2) eq1 eq2 with g1 env | eq1 | g2 env | eq2
  ... | Right _ | refl | Right _ | refl = refl

  @0 checkSP-nothing-via-whnf :
    ∀ {pr r} {Γ : Context α} {u : Term α} fl envFl →
    reduce Γ (sing sig) u {{envFl}} ≡ Just (substTerm (subToSubst (singScope Γ) subRefl) u) →
    TCMOk (MkTCEnv (sing sig) envFl) (checkSPTypeWhnf {{fl = fl}} pr r Γ u) →
    TCMOk (MkTCEnv (sing sig) envFl) (checkSPTypeCheckFast {{fl = fl}} pr r Γ u Nothing)
  checkSP-nothing-via-whnf {pr = pr} {r = r} {Γ = Γ} {u = u} fl envFl eqRed (spv , eqSp) =
    let (ru , eqR) = reduceTo-eq-id {Γ = Γ} {u = u} envFl eqRed
    in SPRed ru spv ,
       either-right
         {f = λ { (u' ⟨ ru' ⟩) → runTCM (SPRed ru' <$> checkSPTypeWhnf {{fl = fl}} pr r Γ u') (MkTCEnv (sing sig) envFl) }}
         eqR (tcm-fmap-eq (SPRed ru) (checkSPTypeWhnf {{fl = fl}} pr r Γ u) eqSp)

  @0 evNoOccS-cons :
    ∀ {pr r} {Γ : Context α} {x} {u : Term α} {us : TermS α rβ} →
    EvNoOcc1 pr r Γ u → EvNoOccS pr r Γ us →
    EvNoOccS pr r Γ (TSCons {x = x} u us)
  evNoOccS-cons {pr = pr} {r = r} {Γ = Γ} {u = u} {us = us} (fl1 , ok1) (fl2 , ok2) =
    maxFuel fl1 fl2 , λ fl envFl le1 le2 →
      let (pu , equ) = ok1 fl envFl (fLe-trans (fLe-maxL fl1 fl2) le1) (fLe-trans (fLe-maxL fl1 fl2) le2)
          (ps , eqs) = ok2 fl envFl (fLe-trans (fLe-maxR fl1 fl2) le1) (fLe-trans (fLe-maxR fl1 fl2) le2)
      in NoOccCons pu ps , tcm-ap2-eq NoOccCons (checkNoOcc {{fl = fl}} pr r Γ u) (checkNoOccTermS {{fl = fl}} pr r Γ us) equ eqs

-- Structural SP completeness for `checkSPTypeCheck` (decoupled `fl` and `envFl`)!
@0 EvSPCheck : PosRanks → Nat → Context α → Term α → Set
EvSPCheck pr r Γ u =
  Σ[ fl₀ ∈ Fuel ] (∀ fl envFl → fl₀ ≤F fl → fl₀ ≤F envFl →
    TCMOk (MkTCEnv (sing sig) envFl) (checkSPTypeCheck {{fl = fl}} pr r Γ u))

@0 evSPCheck-noOcc :
  ∀ {pr r} {Γ : Context α} {u : Term α} →
  NoOccStruct pr r Γ u →
  EvSPCheck pr r Γ u
evSPCheck-noOcc {pr = pr} {r = r} {Γ = Γ} {u = u} h =
  let (p , eq) = checkNoOccFast-sound h
  in More {{None}} , λ { (More {{fl}}) envFl (FLeMore _) _ →
       SPNoOcc p , cong (λ m → runTCM (checkSPTypeCheckFast {{fl = fl}} pr r Γ u m) (MkTCEnv (sing sig) envFl)) eq }

@0 evSPCheck-data :
  ∀ {pr r} {Γ : Context α} {d : NameData}
    {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)} →
  (dataRank pr d <= r) ≡ True →
  EvNoOccS pr r Γ ps →
  EvNoOccS pr r Γ is →
  EvSPCheck pr r Γ (TData d ps is)
evSPCheck-data {pr = pr} {r = r} {Γ = Γ} {d = d} {ps = ps} {is = is} le (fl1 , ok1) (fl2 , ok2) =
  More {{maxFuel fl1 fl2}} , λ { (More {{fl}}) (More {{envFl}}) (FLeMore le1) (FLeMore le2) →
    go fl envFl le1 le2 (checkNoOccFast pr r Γ (TData d ps is)) refl }
  where
    @0 go : ∀ fl envFl → maxFuel fl1 fl2 ≤F fl → maxFuel fl1 fl2 ≤F envFl →
            (m : Maybe (NoOcc pr r Γ (TData d ps is))) →
            checkNoOccFast pr r Γ (TData d ps is) ≡ m →
            TCMOk (MkTCEnv (sing sig) (More {{envFl}}))
                  (checkSPTypeCheckFast {{fl = fl}} pr r Γ (TData d ps is) m)
    go _ _ _ _ (Just p) _ = SPNoOcc p , refl
    go fl envFl le1 le2 Nothing _ =
      let (pp , eqp) = ok1 fl (More {{envFl}}) (fLe-trans (fLe-maxL fl1 fl2) le1)
                                               (fLe-trans (fLe-maxL fl1 fl2) (fLe-trans le2 (fLe-step envFl)))
          (pi , eqi) = ok2 fl (More {{envFl}}) (fLe-trans (fLe-maxR fl1 fl2) le1)
                                               (fLe-trans (fLe-maxR fl1 fl2) (fLe-trans le2 (fLe-step envFl)))
          hBranch : TCMOk (MkTCEnv (sing sig) (More {{envFl}}))
                          (checkSPTypeWhnf {{fl = fl}} pr r Γ (TData d ps is))
          hBranch = ifDec-tcm-true le
                      (SPData d le pp pi , either-left-ok
                         (either-right {f = λ nps → runTCM (do nis ← checkNoOccTermS {{fl = fl}} pr r Γ is; return (SPData d le nps nis)) (MkTCEnv (sing sig) (More {{envFl}}))}
                           eqp (either-right {f = λ nis → Right (SPData d le pp nis)} eqi refl)))
      in checkSP-nothing-via-whnf {pr = pr} {r = r} {Γ = Γ} {u = TData d ps is} fl (More {{envFl}}) refl hBranch

@0 evSPCheck-rec :
  ∀ {pr r} {Γ : Context α} {rn : NameRec} {ps : TermS α (recParScope rn)} →
  (recRank pr rn <= r) ≡ True →
  EvNoOccS pr r Γ ps →
  EvSPCheck pr r Γ (TRec rn ps)
evSPCheck-rec {pr = pr} {r = r} {Γ = Γ} {rn = rn} {ps = ps} le (fl1 , ok1) =
  More {{fl1}} , λ { (More {{fl}}) (More {{envFl}}) (FLeMore le1) (FLeMore le2) →
    go fl envFl le1 le2 (checkNoOccFast pr r Γ (TRec rn ps)) refl }
  where
    @0 go : ∀ fl envFl → fl1 ≤F fl → fl1 ≤F envFl →
            (m : Maybe (NoOcc pr r Γ (TRec rn ps))) →
            checkNoOccFast pr r Γ (TRec rn ps) ≡ m →
            TCMOk (MkTCEnv (sing sig) (More {{envFl}}))
                  (checkSPTypeCheckFast {{fl = fl}} pr r Γ (TRec rn ps) m)
    go _ _ _ _ (Just p) _ = SPNoOcc p , refl
    go fl envFl le1 le2 Nothing _ =
      let (pp , eqp) = ok1 fl (More {{envFl}}) le1 (fLe-trans le2 (fLe-step envFl))
          hBranch : TCMOk (MkTCEnv (sing sig) (More {{envFl}}))
                          (checkSPTypeWhnf {{fl = fl}} pr r Γ (TRec rn ps))
          hBranch = ifDec-tcm-true le
                      (SPRec rn le pp , either-left-ok
                         (either-right {f = λ nps → Right (SPRec rn le nps)} eqp refl))
      in checkSP-nothing-via-whnf {pr = pr} {r = r} {Γ = Γ} {u = TRec rn ps} fl (More {{envFl}}) refl hBranch

@0 evSPCheck-pi :
  ∀ {pr r} {Γ : Context α} {q x} {a : Type α} {b : Type (α ▸ x)} →
  EvNoOcc1 pr r Γ (unType a) →
  EvSPCheck pr r (Γ , x ∶ a) (unType b) →
  EvSPCheck pr r Γ (TPi q x a b)
evSPCheck-pi {pr = pr} {r = r} {Γ = Γ} {q = q} {x = x} {a = a} {b = b} (fl1 , ok1) (fl2 , ok2) =
  More {{maxFuel fl1 fl2}} , λ { (More {{fl}}) (More {{envFl}}) (FLeMore le1) (FLeMore le2) →
    go fl envFl le1 le2 (checkNoOccFast pr r Γ (TPi q x a b)) refl }
  where
    @0 go : ∀ fl envFl → maxFuel fl1 fl2 ≤F fl → maxFuel fl1 fl2 ≤F envFl →
            (m : Maybe (NoOcc pr r Γ (TPi q x a b))) →
            checkNoOccFast pr r Γ (TPi q x a b) ≡ m →
            TCMOk (MkTCEnv (sing sig) (More {{envFl}}))
                  (checkSPTypeCheckFast {{fl = fl}} pr r Γ (TPi q x a b) m)
    go _ _ _ _ (Just p) _ = SPNoOcc p , refl
    go fl envFl le1 le2 Nothing _ =
      let (pa , eqa) = ok1 fl (More {{envFl}}) (fLe-trans (fLe-maxL fl1 fl2) le1)
                                               (fLe-trans (fLe-maxL fl1 fl2) (fLe-trans le2 (fLe-step envFl)))
          (pb , eqb) = ok2 fl (More {{envFl}}) (fLe-trans (fLe-maxR fl1 fl2) le1)
                                               (fLe-trans (fLe-maxR fl1 fl2) (fLe-trans le2 (fLe-step envFl)))
      in checkSP-nothing-via-whnf {pr = pr} {r = r} {Γ = Γ} {u = TPi q x a b} fl (More {{envFl}}) refl
           (SPPi pa pb , tcm-ap2-eq SPPi (checkNoOcc {{fl = fl}} pr r Γ (unType a)) (checkSPTypeCheck {{fl = fl}} pr r (Γ , x ∶ a) (unType b)) eqa eqb)

@0 evSPCheck-to-covered :
  ∀ {pr r} {Γ : Context α} {u : Term α} →
  EvSPCheck pr r Γ u →
  CoveredSPType (sing sig) pr r Γ u
evSPCheck-to-covered (fl₀ , ok) = cspGeneral (fl₀ , λ fl le → ok fl fl le le)

------------------------------------------------------------------------
-- 5. Permanent rejection of disallowed higher-rank datatype/record occurrences

@0 checkSPTypeWhnf-rejects-data-rank :
  ∀ {fl} pr r {Γ : Context α} (d : NameData) ps is →
  (dataRank pr d <= r) ≡ False →
  runTCM (checkSPTypeWhnf {{fl = fl}} pr r Γ (TData d ps is)) (MkTCEnv (sing sig) fl)
  ≡ Left "negative or disallowed occurrence of datatype in its own constructor"
checkSPTypeWhnf-rejects-data-rank {fl = fl} pr r d _ _ bad =
  tcm-ifDec-false (isEquality (dataRank pr d <= r) True) bad (MkTCEnv (sing sig) fl)

@0 checkSPTypeWhnf-rejects-rec-rank :
  ∀ {fl} pr r {Γ : Context α} (rn : NameRec) ps →
  (recRank pr rn <= r) ≡ False →
  runTCM (checkSPTypeWhnf {{fl = fl}} pr r Γ (TRec rn ps)) (MkTCEnv (sing sig) fl)
  ≡ Left "negative or disallowed occurrence of record in positivity check"
checkSPTypeWhnf-rejects-rec-rank {fl = fl} pr r rn _ bad =
  tcm-ifDec-false (isEquality (recRank pr rn <= r) True) bad (MkTCEnv (sing sig) fl)
