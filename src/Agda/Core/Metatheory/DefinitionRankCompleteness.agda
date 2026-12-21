{-# OPTIONS --erasure #-}

-- | Structural definition-rank completeness and fuel independence (C02 Section 5).
--
-- Eliminates C01's operational `CoveredDefRank` assumption by introducing an
-- independent structural inductive predicate `RankBoundedTerm pr r t` covering
-- all 20 Core term constructors (plus sorts, types, spines, and branches),
-- proving full soundness and completeness against `termRankBounded`, and
-- proving `checkWfDefRank-structural-complete`, `checkWfDefRank-fuel-independent`,
-- and `checkWfDefRank-rejects-unbounded` for ABSTRACT signatures and arbitrary
-- definition names `f`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.TCM.TCM
open import Agda.Core.Checkers.Positivity

open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.DeclarationCompleteness

module Agda.Core.Metatheory.DefinitionRankCompleteness
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals
open InSig {{globals}} {{sig}}

private variable
  @0 α      : Scope Name
  @0 rβ     : RScope Name
  @0 d'     : NameData
  @0 c'     : NameDataCon d'
  @0 cs     : RScope (NameDataCon d')

------------------------------------------------------------------------
-- 1. Boolean conjunction helpers

private
  @0 and-true : ∀ {a b : Bool} → a ≡ True → b ≡ True → (a && b) ≡ True
  and-true refl refl = refl

  @0 and-split : ∀ {a b : Bool} → (a && b) ≡ True → a ≡ True × b ≡ True
  and-split {True}  refl = refl , refl
  and-split {False} ()

  @0 bool-dec : ∀ (b : Bool) → Either (b ≡ False) (b ≡ True)
  bool-dec False = Left refl
  bool-dec True  = Right refl

  @0 and-falseL : ∀ {a b : Bool} → a ≡ False → (a && b) ≡ False
  and-falseL refl = refl

  @0 and-falseR : ∀ {a b : Bool} → a ≡ True → b ≡ False → (a && b) ≡ False
  and-falseR refl refl = refl

------------------------------------------------------------------------
-- 2. Independent structural rank-boundedness predicates (all 20 Term forms)

data RankBoundedTerm     (pr : PosRanks) (r : Nat) : {@0 α : Scope Name} → Term α → Set
data RankBoundedSort     (pr : PosRanks) (r : Nat) : {@0 α : Scope Name} → Sort α → Set
data RankBoundedType     (pr : PosRanks) (r : Nat) : {@0 α : Scope Name} → Type α → Set
data RankBoundedTermS    (pr : PosRanks) (r : Nat) : {@0 α : Scope Name} {@0 rβ : RScope Name} → TermS α rβ → Set
data RankBoundedBranch   (pr : PosRanks) (r : Nat) : {@0 α : Scope Name} {@0 d : NameData} {@0 c : NameDataCon d} → Branch α c → Set
data RankBoundedBranches (pr : PosRanks) (r : Nat) : {@0 α : Scope Name} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Set

data RankBoundedSort pr r where
  rbsTyp     : ∀ {@0 α} {l : Term α} → RankBoundedTerm pr r l → RankBoundedSort pr r (STyp l)
  rbsProp    : ∀ {@0 α} {l : Term α} → RankBoundedTerm pr r l → RankBoundedSort pr r (SProp l)
  rbsSSet    : ∀ {@0 α} {l : Term α} → RankBoundedTerm pr r l → RankBoundedSort pr r (SSSet l)
  rbsInf     : ∀ {@0 α} {n} → RankBoundedSort pr r {α = α} (SInf n)
  rbsPropInf : ∀ {@0 α} {n} → RankBoundedSort pr r {α = α} (SPropInf n)
  rbsSSetInf : ∀ {@0 α} {n} → RankBoundedSort pr r {α = α} (SSSetInf n)

data RankBoundedType pr r where
  rbyEl : ∀ {@0 α} {s : Sort α} {u : Term α} →
          RankBoundedSort pr r s → RankBoundedTerm pr r u →
          RankBoundedType pr r (El s u)

data RankBoundedTermS pr r where
  rbtsNil  : ∀ {@0 α} → RankBoundedTermS pr r {α = α} TSNil
  rbtsCons : ∀ {@0 α} {@0 rβ} {x} {u : Term α} {us : TermS α rβ} →
             RankBoundedTerm pr r u → RankBoundedTermS pr r us →
             RankBoundedTermS pr r (TSCons {x = x} u us)

data RankBoundedBranch pr r where
  rbbBranch : ∀ {@0 α} {@0 d : NameData} {@0 c : NameDataCon d}
                {sc : Singleton c} {rF : Singleton (dataFieldScope c)}
                {rhs : Term (extScope α (dataFieldScope c))} →
              RankBoundedTerm pr r rhs →
              RankBoundedBranch pr r (BBranch sc rF rhs)
  rbbAbsurd : ∀ {@0 α} {@0 d : NameData} {@0 c : NameDataCon d}
                {sc : Singleton c} {rF : Singleton (dataFieldScope c)} →
              RankBoundedBranch pr r {α = α} (BAbsurd sc rF)

data RankBoundedBranches pr r where
  rbbsNil  : ∀ {@0 α} {@0 d : NameData} → RankBoundedBranches pr r {α = α} {d = d} BsNil
  rbbsCons : ∀ {@0 α} {@0 d : NameData} {c : NameDataCon d} {cs' : RScope (NameDataCon d)}
               {b : Branch α c} {bs : Branches α d cs'} →
             RankBoundedBranch pr r b → RankBoundedBranches pr r bs →
             RankBoundedBranches pr r (BsCons b bs)

data RankBoundedTerm pr r where
  rbtVar     : ∀ {@0 α} {y : NameIn α} → RankBoundedTerm pr r (TVar y)
  rbtDef     : ∀ {@0 α} {g : NameIn defScope} → (defRank pr g <= r) ≡ True →
               RankBoundedTerm pr r {α = α} (TDef g)
  rbtData    : ∀ {@0 α} {d : NameData} {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)} →
               (dataRank pr d <= r) ≡ True →
               RankBoundedTermS pr r ps → RankBoundedTermS pr r is →
               RankBoundedTerm pr r (TData d ps is)
  rbtRec     : ∀ {@0 α} {rn : NameRec} {ps : TermS α (recParScope rn)} →
               (recRank pr rn <= r) ≡ True →
               RankBoundedTermS pr r ps →
               RankBoundedTerm pr r (TRec rn ps)
  rbtDataCon : ∀ {@0 α} {d : NameData} {c : NameDataCon d} {us : TermS α (dataFieldScope c)} →
               (dataRank pr d <= r) ≡ True →
               RankBoundedTermS pr r us →
               RankBoundedTerm pr r (TDataCon {d = d} c us)
  rbtRecCon  : ∀ {@0 α} {rn : NameRec} {us : TermS α (recFieldScope rn)} →
               (recRank pr rn <= r) ≡ True →
               RankBoundedTermS pr r us →
               RankBoundedTerm pr r (TRecCon rn us)
  rbtLam     : ∀ {@0 α} {x} {b : Term (α ▸ x)} →
               RankBoundedTerm pr r b → RankBoundedTerm pr r (TLam x b)
  rbtApp     : ∀ {@0 α} {u v : Term α} →
               RankBoundedTerm pr r u → RankBoundedTerm pr r v →
               RankBoundedTerm pr r (TApp u v)
  rbtProj    : ∀ {@0 α} {rn : NameRec} {u : Term α} {f : NameProj rn} →
               (recRank pr rn <= r) ≡ True →
               RankBoundedTerm pr r u →
               RankBoundedTerm pr r (TProj {rn = rn} u f)
  rbtCase    : ∀ {@0 α} {x} {d : NameData} {rIx : Singleton (dataIxScope d)} {u : Term α}
                 {bs : Branches α d (AllNameCon d)} {m : Type (extScope α (dataIxScope d) ▸ x)} →
               (dataRank pr d <= r) ≡ True →
               RankBoundedTerm pr r u →
               RankBoundedBranches pr r bs →
               RankBoundedType pr r m →
               RankBoundedTerm pr r (TCase {x = x} d rIx u bs m)
  rbtPi      : ∀ {@0 α} {q x} {a : Type α} {b : Type (α ▸ x)} →
               RankBoundedType pr r a → RankBoundedType pr r b →
               RankBoundedTerm pr r (TPi q x a b)
  rbtSort    : ∀ {@0 α} {s : Sort α} → RankBoundedSort pr r s → RankBoundedTerm pr r (TSort s)
  rbtLevel   : ∀ {@0 α} → RankBoundedTerm pr r {α = α} TLevel
  rbtLZero   : ∀ {@0 α} → RankBoundedTerm pr r {α = α} TLZero
  rbtLSuc    : ∀ {@0 α} {u : Term α} → RankBoundedTerm pr r u → RankBoundedTerm pr r (TLSuc u)
  rbtLMax    : ∀ {@0 α} {u v : Term α} →
               RankBoundedTerm pr r u → RankBoundedTerm pr r v →
               RankBoundedTerm pr r (TLMax u v)
  rbtPrimTy  : ∀ {@0 α} {pt} → RankBoundedTerm pr r {α = α} (TPrimTy pt)
  rbtLit     : ∀ {@0 α} {lit} → RankBoundedTerm pr r {α = α} (TLit lit)
  rbtLet     : ∀ {@0 α} {x} {u : Term α} {v : Term (α ▸ x)} →
               RankBoundedTerm pr r u → RankBoundedTerm pr r v →
               RankBoundedTerm pr r (TLet x u v)
  rbtAnn     : ∀ {@0 α} {u : Term α} {a : Type α} →
               RankBoundedTerm pr r u → RankBoundedType pr r a →
               RankBoundedTerm pr r (TAnn u a)

------------------------------------------------------------------------
-- 3. Soundness (`RankBounded* → *RankBounded ≡ True`)

@0 rankBoundedTerm-sound     : ∀ {pr r} {t : Term α} → RankBoundedTerm pr r t → termRankBounded pr r t ≡ True
@0 rankBoundedSort-sound     : ∀ {pr r} {s : Sort α} → RankBoundedSort pr r s → sortRankBounded pr r s ≡ True
@0 rankBoundedType-sound     : ∀ {pr r} {a : Type α} → RankBoundedType pr r a → typeRankBounded pr r a ≡ True
@0 rankBoundedTermS-sound    : ∀ {pr r} {us : TermS α rβ} → RankBoundedTermS pr r us → termSRankBounded pr r us ≡ True
@0 rankBoundedBranch-sound   : ∀ {pr r} {b : Branch α c'} → RankBoundedBranch pr r b → branchRankBounded pr r b ≡ True
@0 rankBoundedBranches-sound : ∀ {pr r} {bs : Branches α d' cs} → RankBoundedBranches pr r bs → branchesRankBounded pr r bs ≡ True

rankBoundedSort-sound (rbsTyp hl)  = rankBoundedTerm-sound hl
rankBoundedSort-sound (rbsProp hl) = rankBoundedTerm-sound hl
rankBoundedSort-sound (rbsSSet hl) = rankBoundedTerm-sound hl
rankBoundedSort-sound rbsInf       = refl
rankBoundedSort-sound rbsPropInf   = refl
rankBoundedSort-sound rbsSSetInf   = refl

rankBoundedType-sound (rbyEl hs hu) = and-true (rankBoundedSort-sound hs) (rankBoundedTerm-sound hu)

rankBoundedTermS-sound rbtsNil          = refl
rankBoundedTermS-sound (rbtsCons hu hs) = and-true (rankBoundedTerm-sound hu) (rankBoundedTermS-sound hs)

rankBoundedBranch-sound (rbbBranch hr) = rankBoundedTerm-sound hr
rankBoundedBranch-sound rbbAbsurd      = refl

rankBoundedBranches-sound rbbsNil          = refl
rankBoundedBranches-sound (rbbsCons hb hs) = and-true (rankBoundedBranch-sound hb) (rankBoundedBranches-sound hs)

rankBoundedTerm-sound rbtVar                     = refl
rankBoundedTerm-sound (rbtDef le)                = le
rankBoundedTerm-sound (rbtData le hps his)       = and-true le (and-true (rankBoundedTermS-sound hps) (rankBoundedTermS-sound his))
rankBoundedTerm-sound (rbtRec le hps)            = and-true le (rankBoundedTermS-sound hps)
rankBoundedTerm-sound (rbtDataCon le hus)        = and-true le (rankBoundedTermS-sound hus)
rankBoundedTerm-sound (rbtRecCon le hus)         = and-true le (rankBoundedTermS-sound hus)
rankBoundedTerm-sound (rbtLam hb)                = rankBoundedTerm-sound hb
rankBoundedTerm-sound (rbtApp hu hv)             = and-true (rankBoundedTerm-sound hu) (rankBoundedTerm-sound hv)
rankBoundedTerm-sound (rbtProj le hu)            = and-true le (rankBoundedTerm-sound hu)
rankBoundedTerm-sound (rbtCase le hu hbs hm)     =
  and-true le (and-true (rankBoundedTerm-sound hu)
               (and-true (rankBoundedBranches-sound hbs) (rankBoundedType-sound hm)))
rankBoundedTerm-sound (rbtPi ha hb)              = and-true (rankBoundedType-sound ha) (rankBoundedType-sound hb)
rankBoundedTerm-sound (rbtSort hs)               = rankBoundedSort-sound hs
rankBoundedTerm-sound rbtLevel                   = refl
rankBoundedTerm-sound rbtLZero                   = refl
rankBoundedTerm-sound (rbtLSuc hu)               = rankBoundedTerm-sound hu
rankBoundedTerm-sound (rbtLMax hu hv)            = and-true (rankBoundedTerm-sound hu) (rankBoundedTerm-sound hv)
rankBoundedTerm-sound rbtPrimTy                  = refl
rankBoundedTerm-sound rbtLit                     = refl
rankBoundedTerm-sound (rbtLet hu hv)             = and-true (rankBoundedTerm-sound hu) (rankBoundedTerm-sound hv)
rankBoundedTerm-sound (rbtAnn hu ha)             = and-true (rankBoundedTerm-sound hu) (rankBoundedType-sound ha)

------------------------------------------------------------------------
-- 4. Completeness (`*RankBounded ≡ True → RankBounded*`)

@0 rankBoundedTerm-complete     : ∀ {pr r} (t : Term α) → termRankBounded pr r t ≡ True → RankBoundedTerm pr r t
@0 rankBoundedSort-complete     : ∀ {pr r} (s : Sort α) → sortRankBounded pr r s ≡ True → RankBoundedSort pr r s
@0 rankBoundedType-complete     : ∀ {pr r} (a : Type α) → typeRankBounded pr r a ≡ True → RankBoundedType pr r a
@0 rankBoundedTermS-complete    : ∀ {pr r} (us : TermS α rβ) → termSRankBounded pr r us ≡ True → RankBoundedTermS pr r us
@0 rankBoundedBranch-complete   : ∀ {pr r} (b : Branch α c') → branchRankBounded pr r b ≡ True → RankBoundedBranch pr r b
@0 rankBoundedBranches-complete : ∀ {pr r} (bs : Branches α d' cs) → branchesRankBounded pr r bs ≡ True → RankBoundedBranches pr r bs

rankBoundedSort-complete (STyp l)     h = rbsTyp (rankBoundedTerm-complete l h)
rankBoundedSort-complete (SProp l)    h = rbsProp (rankBoundedTerm-complete l h)
rankBoundedSort-complete (SSSet l)    h = rbsSSet (rankBoundedTerm-complete l h)
rankBoundedSort-complete (SInf _)     _ = rbsInf
rankBoundedSort-complete (SPropInf _) _ = rbsPropInf
rankBoundedSort-complete (SSSetInf _) _ = rbsSSetInf

rankBoundedType-complete (El s u) h =
  let (h1 , h2) = and-split h
  in rbyEl (rankBoundedSort-complete s h1) (rankBoundedTerm-complete u h2)

rankBoundedTermS-complete TSNil         _ = rbtsNil
rankBoundedTermS-complete (TSCons u us) h =
  let (h1 , h2) = and-split h
  in rbtsCons (rankBoundedTerm-complete u h1) (rankBoundedTermS-complete us h2)

rankBoundedBranch-complete (BBranch _ _ rhs) h = rbbBranch (rankBoundedTerm-complete rhs h)
rankBoundedBranch-complete (BAbsurd _ _)     _ = rbbAbsurd

rankBoundedBranches-complete BsNil         _ = rbbsNil
rankBoundedBranches-complete (BsCons b bs) h =
  let (h1 , h2) = and-split h
  in rbbsCons (rankBoundedBranch-complete b h1) (rankBoundedBranches-complete bs h2)

rankBoundedTerm-complete (TVar _)          _ = rbtVar
rankBoundedTerm-complete (TDef _)          h = rbtDef h
rankBoundedTerm-complete (TData _ ps is)   h =
  let (h1 , h23) = and-split h
      (h2 , h3)  = and-split h23
  in rbtData h1 (rankBoundedTermS-complete ps h2) (rankBoundedTermS-complete is h3)
rankBoundedTerm-complete (TRec _ ps)       h =
  let (h1 , h2) = and-split h
  in rbtRec h1 (rankBoundedTermS-complete ps h2)
rankBoundedTerm-complete (TDataCon _ us)   h =
  let (h1 , h2) = and-split h
  in rbtDataCon h1 (rankBoundedTermS-complete us h2)
rankBoundedTerm-complete (TRecCon _ us)    h =
  let (h1 , h2) = and-split h
  in rbtRecCon h1 (rankBoundedTermS-complete us h2)
rankBoundedTerm-complete (TLam _ b)        h = rbtLam (rankBoundedTerm-complete b h)
rankBoundedTerm-complete (TApp u v)        h =
  let (h1 , h2) = and-split h
  in rbtApp (rankBoundedTerm-complete u h1) (rankBoundedTerm-complete v h2)
rankBoundedTerm-complete (TProj u _)       h =
  let (h1 , h2) = and-split h
  in rbtProj h1 (rankBoundedTerm-complete u h2)
rankBoundedTerm-complete (TCase _ _ u bs m) h =
  let (h1 , h234) = and-split h
      (h2 , h34)  = and-split h234
      (h3 , h4)   = and-split h34
  in rbtCase h1 (rankBoundedTerm-complete u h2)
             (rankBoundedBranches-complete bs h3)
             (rankBoundedType-complete m h4)
rankBoundedTerm-complete (TPi _ _ a b)     h =
  let (h1 , h2) = and-split h
  in rbtPi (rankBoundedType-complete a h1) (rankBoundedType-complete b h2)
rankBoundedTerm-complete (TSort s)         h = rbtSort (rankBoundedSort-complete s h)
rankBoundedTerm-complete TLevel            _ = rbtLevel
rankBoundedTerm-complete TLZero            _ = rbtLZero
rankBoundedTerm-complete (TLSuc u)         h = rbtLSuc (rankBoundedTerm-complete u h)
rankBoundedTerm-complete (TLMax u v)       h =
  let (h1 , h2) = and-split h
  in rbtLMax (rankBoundedTerm-complete u h1) (rankBoundedTerm-complete v h2)
rankBoundedTerm-complete (TPrimTy _)       _ = rbtPrimTy
rankBoundedTerm-complete (TLit _)          _ = rbtLit
rankBoundedTerm-complete (TLet _ u v)      h =
  let (h1 , h2) = and-split h
  in rbtLet (rankBoundedTerm-complete u h1) (rankBoundedTerm-complete v h2)
rankBoundedTerm-complete (TAnn u a)        h =
  let (h1 , h2) = and-split h
  in rbtAnn (rankBoundedTerm-complete u h1) (rankBoundedType-complete a h2)

-- Decidability of `RankBoundedTerm`!
@0 recognizeRankBounded :
  ∀ (pr : PosRanks) (r : Nat) (t : Term α) →
  Either (termRankBounded pr r t ≡ False) (RankBoundedTerm pr r t)
recognizeRankBounded pr r t with bool-dec (termRankBounded pr r t)
... | Left eqF  = Left eqF
... | Right eqT = Right (rankBoundedTerm-complete t eqT)

------------------------------------------------------------------------
-- 5. Eliminating `CoveredDefRank` for ABSTRACT `sig` & ARBITRARY `f`!

-- Pure structural rank-boundedness of a top-level definition `f`:
-- axioms hold vacuously; function bodies must satisfy `RankBoundedTerm`.
@0 StructurallyBoundedDef : PosRanks → NameIn defScope → Set
StructurallyBoundedDef pr f =
  ∀ (body : Term mempty) → getBody sig f ≡ Just body → RankBoundedTerm pr (defRank pr f) body

private
  @0 ifDec-true-eq :
    ∀ {A : Set} {env : TCEnv} {b : Bool} {v : A}
    {t : ⦃ @0 _ : b ≡ True ⦄ → TCM A} {e : TCM A}
    (eq : b ≡ True) →
    runTCM (t ⦃ eq ⦄) env ≡ Right v →
    runTCM (ifDec ((b == True) ⟨ isEquality b True ⟩) t e) env ≡ Right v
  ifDec-true-eq {b = True} refl h = h

  @0 ifDec-true-tcm :
    ∀ {A : Set} {env : TCEnv} {b : Bool}
    {t : ⦃ @0 _ : b ≡ True ⦄ → TCM A} {e : TCM A}
    (eq : b ≡ True) →
    TCMOk env (t ⦃ eq ⦄) →
    TCMOk env (ifDec ((b == True) ⟨ isEquality b True ⟩) t e)
  ifDec-true-tcm {b = True} refl h = h

  @0 checkWfDefRankBody-complete :
    ∀ {rs} (pr : PosRanks) (f : NameIn defScope) (mb : Maybe (Term mempty))
      (@0 eq : getBody sig f ≡ mb) →
    StructurallyBoundedDef pr f →
    ∀ fl → TCMOk (MkTCEnv rs fl) (checkWfDefRankBody pr f mb eq)
  checkWfDefRankBody-complete _ _ Nothing eq _ _ =
    wdrAxiom' Nothing eq refl , refl
  checkWfDefRankBody-complete {rs = rs} pr f (Just body) eq cov fl =
    let ok : termRankBounded pr (defRank pr f) body ≡ True
        ok = rankBoundedTerm-sound (cov body eq)
    in ifDec-true-tcm ok (wdrFun' (Just body) eq body refl ok , refl)

  @0 checkWfDefRankBody-fuel-indep :
    ∀ {rs} (pr : PosRanks) (f : NameIn defScope) (mb : Maybe (Term mempty))
      (@0 eq : getBody sig f ≡ mb) (fl₁ fl₂ : Fuel) →
    runTCM (checkWfDefRankBody pr f mb eq) (MkTCEnv rs fl₁)
    ≡ runTCM (checkWfDefRankBody pr f mb eq) (MkTCEnv rs fl₂)
  checkWfDefRankBody-fuel-indep _ _ Nothing _ _ _ = refl
  checkWfDefRankBody-fuel-indep {rs = rs} pr f (Just body) eq fl₁ fl₂
    with bool-dec (termRankBounded pr (defRank pr f) body)
  ... | Right ok =
        trans (ifDec-true-eq {env = MkTCEnv rs fl₁} {v = wdrFun' (Just body) eq body refl ok} ok refl)
              (sym (ifDec-true-eq {env = MkTCEnv rs fl₂} {v = wdrFun' (Just body) eq body refl ok} ok refl))
  ... | Left bad =
        trans (tcm-ifDec-false (isEquality (termRankBounded pr (defRank pr f) body) True) bad (MkTCEnv rs fl₁))
              (sym (tcm-ifDec-false (isEquality (termRankBounded pr (defRank pr f) body) True) bad (MkTCEnv rs fl₂)))

  @0 checkWfDefRankBody-rejects :
    ∀ {rs} (pr : PosRanks) (f : NameIn defScope) (mb : Maybe (Term mempty))
      (@0 eq : getBody sig f ≡ mb) (body : Term mempty) →
    mb ≡ Just body →
    termRankBounded pr (defRank pr f) body ≡ False →
    ∀ fl → runTCM (checkWfDefRankBody pr f mb eq) (MkTCEnv rs fl)
      ≡ Left "positivity rank check failed: function definition exceeds its assigned rank"
  checkWfDefRankBody-rejects {rs = rs} pr f (Just .body) _ body refl bad fl =
    tcm-ifDec-false (isEquality (termRankBounded pr (defRank pr f) body) True) bad (MkTCEnv rs fl)

-- MAIN THEOREM 1: Structural definition-rank completeness for ABSTRACT `sig` & ARBITRARY `f`!
@0 checkWfDefRank-structural-complete :
  ∀ {rs : Singleton sig} (pr : PosRanks) (f : NameIn defScope) →
  StructurallyBoundedDef pr f →
  EvTCM rs (checkWfDefRank pr f)
checkWfDefRank-structural-complete {rs = sig' ⟨ eqS ⟩} pr f cov =
  None , λ fl _ →
    checkWfDefRankBody-complete {rs = sig' ⟨ eqS ⟩} pr f (getBody sig' f) (cong (λ s → getBody s f) eqS) cov fl

-- Bridge directly into C01's `CoveredDefRank`!
@0 structurallyBounded-to-coveredDefRank :
  ∀ {rs : Singleton sig} (pr : PosRanks) (f : NameIn defScope) →
  StructurallyBoundedDef pr f →
  CoveredDefRank rs pr f
structurallyBounded-to-coveredDefRank {rs = rs} pr f cov =
  checkWfDefRank-structural-complete {rs = rs} pr f cov

-- MAIN THEOREM 2: `checkWfDefRank` is completely fuel-independent!
@0 checkWfDefRank-fuel-independent :
  ∀ {rs : Singleton sig} (pr : PosRanks) (f : NameIn defScope) (fl₁ fl₂ : Fuel) →
  runTCM (checkWfDefRank pr f) (MkTCEnv rs fl₁)
  ≡ runTCM (checkWfDefRank pr f) (MkTCEnv rs fl₂)
checkWfDefRank-fuel-independent {rs = sig' ⟨ eqS ⟩} pr f fl₁ fl₂ =
  checkWfDefRankBody-fuel-indep {rs = sig' ⟨ eqS ⟩} pr f (getBody sig' f) (cong (λ s → getBody s f) eqS) fl₁ fl₂

-- MAIN THEOREM 3: Permanent rejection for ANY unbounded definition in an ABSTRACT `sig`!
@0 checkWfDefRank-rejects-unbounded :
  ∀ {rs : Singleton sig} (pr : PosRanks) (f : NameIn defScope) (body : Term mempty) →
  getBody sig f ≡ Just body →
  termRankBounded pr (defRank pr f) body ≡ False →
  ∀ fl → runTCM (checkWfDefRank pr f) (MkTCEnv rs fl)
    ≡ Left "positivity rank check failed: function definition exceeds its assigned rank"
checkWfDefRank-rejects-unbounded {rs = sig' ⟨ eqS ⟩} pr f body eqB bad fl =
  checkWfDefRankBody-rejects {rs = sig' ⟨ eqS ⟩} pr f (getBody sig' f)
    (cong (λ s → getBody s f) eqS) body
    (trans (sym (cong (λ s → getBody s f) eqS)) eqB) bad fl
