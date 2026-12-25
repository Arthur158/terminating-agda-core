{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.Checkers.TypeCheck using (isEmptyTermS)
open import Agda.Core.Metatheory.CheckerCompleteness
  using (BidirComplete; BidirCompleteS; synthesis; Sites; Subsites; SpineSites)
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.LevelComparison using (SortPath)
open import Agda.Core.Rules.Unification using (branchIndexEq)
import Agda.Core.Metatheory.EliminationCompleteness as E
import Agda.Core.Metatheory.IndexOutcome as I
import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.DependentFragment as DF
open import Agda.Core.Metatheory.GeneralBidirectionalCoverage

-- | Part IV: Complete 26-constructor independent bidirectional specification
-- (GenSynth / GenCheck / GenArgs / GenArms / GenForm) and declarative-to-
-- bidirectional bridges.
--
-- Key properties:
--   1. GenSynth covers all 22 synthesizable TyTerm constructors directly;
--      GenCheck covers all 26 (adding lam, construct, build-record, let-at,
--      and via). ZERO `certified` escape hatches, ZERO operational checker
--      calls, ZERO fuel budgets.
--   2. Every `BidirComplete d` derivation with `Subsites Fragment d` embeds
--      directly into `GenSynth` WITHOUT requiring `Valid Γ` or `Certified d`.
--   3. Every `DependentFragment.Synth` / `Check` derivation (including its
--      `certified` constructor) embeds into `GenSynth` / `GenCheck`.
--   4. Outer `TyConv` chains in declarative derivations are tracked explicitly
--      via `ConvChain` without assuming unrestricted conversion transitivity.
module Agda.Core.Metatheory.DeclarativeBidirectionalBridge
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Complete 26-constructor independent bidirectional judgments
-- =========================================================================

data GenSynth : ∀ {@0 α} → Context α → Term α → Type α → Set
data GenCheck : ∀ {@0 α} → Context α → Term α → Type α → Set
data GenArgs  : ∀ {@0 α r} → Context α → TermS α r → Telescope α r → Set
data GenArms {α : Scope Name} (Γ : Context α) {d : NameData}
  (ps : TermS α (dataParScope d))
  (ix : TermS α (dataIxScope d))
  (u : Term α) {x : Name} (rt : Type (α ◂▸ dataIxScope d ▸ x))
  : ∀ {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Set

@0 GenForm : Context α → Type α → Set
GenForm Γ a = GenCheck Γ (unType a) (sortType (typeSort a))

data GenSynth where
  var         : ∀ {Γ : Context α} {x} → GenSynth Γ (TVar x) (lookupVar Γ x)
  def         : ∀ {Γ : Context α} {f : NameIn defScope} → GenSynth Γ (TDef f) (getType sig f)
  level       : GenSynth Γ TLevel (sortType levelSort)
  lzero       : GenSynth Γ TLZero levelType
  lsuc        : GenCheck Γ u levelType → GenSynth Γ (TLSuc u) levelType
  lmax        : GenCheck Γ u levelType → GenCheck Γ v levelType → GenSynth Γ (TLMax u v) levelType
  prim-ty     : ∀ {Γ : Context α} (pt : PrimType) → GenSynth Γ (TPrimTy pt) (sortType levelSort)
  lit         : ∀ {Γ : Context α} (l : Literal) → GenSynth Γ (TLit l) (El levelSort (TPrimTy (litType l)))
  universe    : GenCheck Γ u levelType → GenSynth Γ (TSort (STyp u)) (sortType (STyp (TLSuc u)))
  prop        : GenCheck Γ u levelType → GenSynth Γ (TSort (SProp u)) (sortType (STyp (TLSuc u)))
  sset        : GenCheck Γ u levelType → GenSynth Γ (TSort (SSSet u)) (sortType (SSSet (TLSuc u)))
  inf         : ∀ {Γ : Context α} {n : Nat} → GenSynth Γ (TSort (SInf n)) (sortType (SInf (1 + n)))
  prop-inf    : ∀ {Γ : Context α} {n : Nat} → GenSynth Γ (TSort (SPropInf n)) (sortType (SInf (1 + n)))
  sset-inf    : ∀ {Γ : Context α} {n : Nat} → GenSynth Γ (TSort (SSSetInf n)) (sortType (SSSetInf (1 + n)))
  pi          : ∀ {Γ : Context α} {q x a} {b : Type (α ▸ x)} →
    GenCheck Γ (annotationLevel (typeSort a)) levelType →
    GenCheck (Γ , x ∶ a) (annotationLevel (typeSort b)) levelType →
    GenForm Γ a → GenForm (Γ , x ∶ a) b →
    GenSynth Γ (TPi q x a b) (sortType (piSort (typeSort a) (typeSort b)))
  ann         : GenCheck Γ (annotationLevel (typeSort a)) levelType →
    GenForm Γ a → GenCheck Γ u a → GenSynth Γ (TAnn u a) a
  app         : ∀ {Γ : Context α} {u v s t q x a b} →
    GenSynth Γ u (El s t) → ReducesTo Γ t (TPi q x a b) →
    GenCheck Γ (TPi q x a b) (sortType s) → GenCheck Γ v a →
    GenSynth Γ (TApp u v) (substTop (singScope Γ) v b)
  let-infer   : ∀ {Γ : Context α} {x : Name} {u a} {v : Term (α ▸ x)} {b} →
    GenSynth Γ u a → GenForm Γ a → GenSynth (CtxLet Γ x u a) v b → GenForm (CtxLet Γ x u a) b →
    GenSynth Γ (TLet x u v) (substTop (singScope Γ) u b)
  family      : ∀ {Γ : Context α} {d : NameData} {ps ix} →
    (let dt = sigData sig d) →
    GenArgs Γ ps (instDataParTel dt) → GenArgs Γ ix (instDataIxTel dt ps) →
    GenSynth Γ (TData d ps ix) (sortType (instDataSort dt ps))
  record-type : ∀ {Γ : Context α} {r : NameRec} {ps} →
    GenArgs Γ ps (instRecParTel (sigRecs sig r)) →
    GenSynth Γ (TRec r ps) (sortType (instRecSort (sigRecs sig r) ps))
  project     : ∀ {Γ : Context α} {r : NameRec} {u s t ps} {f : NameProj r} →
    GenSynth Γ u (El s t) → ReducesTo Γ t (TRec r ps) →
    GenCheck Γ (TRec r ps) (sortType s) →
    propProjOk s (typeSort (E.field-type Γ u ps f)) ≡ True →
    GenSynth Γ (TProj u f) (E.field-type Γ u ps f)
  split       : ∀ {Γ : Context α} {x : Name} {d : NameData} {u s t ps ix}
    {bs : Branches α d (AllNameCon d)} {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
    (let dt = sigData sig d
         ds = instDataSort dt ps) →
    GenSynth Γ u (El s t) → ReducesTo Γ t (TData d ps ix) →
    propElimOk ds (typeSort rt) bs ≡ True →
    GenCheck Γ (TData d ps ix) (sortType ds) → SortPath Γ s ds →
    GenForm (caseMotiveCtx Γ d dt (sing (dataIxScope d)) ps x) rt →
    GenArms Γ ps ix u rt bs →
    GenSynth Γ (TCase d (sing (dataIxScope d)) u bs rt) (caseReturnType Γ u ix rt)

data GenCheck where
  via : Ordinary u → GenSynth Γ u a → Fragment Γ a b → GenCheck Γ u b
  lam : ∀ {Γ : Context α} {x y : Name} {s t q a} {b : Type (α ▸ y)}
    {u : Term (α ▸ x)} → ReducesTo Γ t (TPi q y a b) → GenForm Γ a →
    (let c = renameTopType {x = y} {y = x} (singScope Γ) b) →
    GenForm (Γ , x ∶ a) c → GenCheck (Γ , x ∶ a) u c →
    SortPath Γ (piSort (typeSort a) (typeSort c)) s →
    GenCheck Γ (TLam x u) (El s t)
  let-at : ∀ {Γ : Context α} {x : Name} {u a b} {v : Term (α ▸ x)} →
    GenSynth Γ u a → GenForm Γ a →
    GenCheck (CtxLet Γ x u a) v (weakenType (subBindDrop subRefl) b) →
    Fragment Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) b)) b →
    GenCheck Γ (TLet x u v) b
  construct : ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d} {us s t ps ix} →
    (let dt = sigData sig d
         con = sigCons sig d c) →
    ReducesTo Γ t (TData d ps ix) →
    GenArgs Γ ps (instDataParTel dt) → GenArgs Γ us (instConIndTel con ps) →
    Fragment Γ (dataConstructorType dt con ps us) (El s t) →
    GenCheck Γ (TDataCon c us) (El s t)
  build-record : ∀ {Γ : Context α} {d : NameRec} {us s t ps} →
    (let dt = sigRecs sig d) →
    ReducesTo Γ t (TRec d ps) →
    GenArgs Γ ps (instRecParTel dt) → GenArgs Γ us (instRecConArgTel dt ps) →
    Fragment Γ (recordConstructorType dt ps) (El s t) →
    GenCheck Γ (TRecCon d us) (El s t)

data GenArgs where
  nil  : GenArgs Γ TSNil EmptyTel
  cons : ∀ {@0 r} {Γ : Context α} {x q a u} {us : TermS α r} {tel : Telescope (α ▸ x) r} →
    GenCheck Γ u a → GenArgs Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel) →
    GenArgs Γ (TSCons {x = x} u us) (ExtendTel q x a tel)

data GenArms {α} Γ {d} ps ix u {x} rt where
  done : GenArms Γ ps ix u rt BsNil
  unindexed : ∀ {cs y} {c : NameDataCon d} {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
    (let con = sigCons sig d c) →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ True →
    GenCheck (branchCtx Γ con ps) rhs (branchReturnType Γ c con (sing (dataFieldScope c)) ps rt) →
    GenArms Γ ps ix u rt bs →
    GenArms Γ ps ix u rt (BsCons (BBranch (sing c) (sing (dataFieldScope c)) rhs) bs)
  index-stuck : ∀ {cs y β} {c : NameDataCon d}
    {Θ : Context β} {σ : (α ◂▸ dataFieldScope c) ⇒ β} {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
    (let con = sigCons sig d c
         r = sing (dataFieldScope {d = d} c)) →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False →
    V.Plan (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) Θ σ I.stalled →
    GenCheck (branchCtx Γ con ps) rhs (branchReturnType Γ c con r ps rt) →
    GenArms Γ ps ix u rt bs →
    GenArms Γ ps ix u rt (BsCons (BBranch (sing c) r rhs) bs)
  index-match : ∀ {cs y} {c : NameDataCon d} {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
    (let con = sigCons sig d c
         r = sing (dataFieldScope {d = d} c)) →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False →
    I.Match (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) →
    GenCheck (branchCtx Γ con ps) rhs (branchReturnType Γ c con r ps rt) →
    GenArms Γ ps ix u rt bs →
    GenArms Γ ps ix u rt (BsCons (BBranch (sing c) r rhs) bs)
  index-refine : ∀ {cs y β} {c : NameDataCon d}
    {Θ : Context β} {σ : (α ◂▸ dataFieldScope c) ⇒ β} {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
    (let con = sigCons sig d c
         r = sing (dataFieldScope {d = d} c)) →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False →
    V.Refine (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) Θ σ →
    GenCheck Θ (subst σ rhs) (subst σ (branchReturnType Γ c con r ps rt)) →
    GenArms Γ ps ix u rt bs →
    GenArms Γ ps ix u rt (BsCons (BBranch (sing c) r rhs) bs)
  index-clash : ∀ {cs y β} {Θ : Context β} {c : NameDataCon d} {σ : (α ◂▸ dataFieldScope c) ⇒ β} {bs : Branches α d cs} →
    (let con = sigCons sig d c
         r = sing (dataFieldScope {d = d} c)) →
    ReducesTo Γ u (TVar y) →
    V.Plan (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) Θ σ I.clashing →
    GenArms Γ ps ix u rt bs → GenArms Γ ps ix u rt (BsCons (BAbsurd (sing c) r) bs)
  selected : ∀ {cs} {c : NameDataCon d} {args} {rhs : Term (α ◂▸ dataFieldScope c)}
    {bs : Branches α d cs} →
    ReducesTo Γ u (TDataCon c args) →
    GenCheck Γ (subst (extSubst (idSubst (singScope Γ)) args) rhs) (caseReturnType Γ u ix rt) →
    GenArms Γ ps ix u rt bs →
    GenArms Γ ps ix u rt (BsCons (BBranch (sing c) (sing (dataFieldScope c)) rhs) bs)
  excluded : ∀ {cs} {c k : NameDataCon d} {args} {bs : Branches α d cs} →
    ReducesTo Γ u (TDataCon k args) → (k ≡ c → ⊥) → GenArms Γ ps ix u rt bs →
    GenArms Γ ps ix u rt (BsCons (BAbsurd (sing c) (sing (dataFieldScope c))) bs)

-- =========================================================================
-- 2. Direct embedding of old BidirComplete WITHOUT Valid or Certified!
-- =========================================================================

@0 bidir-ordinary : (d : Γ ⊢ u ∶ a) → BidirComplete d → Ordinary u
bidir-ordinary TyTVar _ = tt
bidir-ordinary TyDef _ = tt
bidir-ordinary (TyData _ _) _ = tt
bidir-ordinary (TyRec _) _ = tt
bidir-ordinary (TyDataCon _) ()
bidir-ordinary (TyRecCon _) ()
bidir-ordinary (TyLam _) ()
bidir-ordinary (TyApp _ _) ()
bidir-ordinary (TyCase _ _ _ _) ()
bidir-ordinary (TyProj _ _ _) ()
bidir-ordinary (TyPi _ _ _ _) _ = tt
bidir-ordinary (TyType _) _ = tt
bidir-ordinary (TyProp _) _ = tt
bidir-ordinary (TySSet _) _ = tt
bidir-ordinary TyInf _ = tt
bidir-ordinary TyPropInf _ = tt
bidir-ordinary TySSetInf _ = tt
bidir-ordinary TyLevel _ = tt
bidir-ordinary TyLZero _ = tt
bidir-ordinary (TyLSuc _) _ = tt
bidir-ordinary (TyLMax _ _) _ = tt
bidir-ordinary (TyPrimTy _) _ = tt
bidir-ordinary (TyLit _) _ = tt
bidir-ordinary (TyLet _ _) ()
bidir-ordinary (TyAnn _ _ _) _ = tt
bidir-ordinary (TyConv du _) h = bidir-ordinary du h

@0 bidir-to-genSynth : (d : Γ ⊢ u ∶ a) → BidirComplete d → Subsites Fragment d →
  GenSynth Γ u (synthesis d)
@0 bidir-to-genCheck : (d : Γ ⊢ u ∶ a) → BidirComplete d → Sites Fragment d →
  GenCheck Γ u a
@0 bidirS-to-genArgs : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel : Telescope α r}
  (ds : Γ ⊢ˢ us ∶ tel) → BidirCompleteS ds → SpineSites Fragment ds → GenArgs Γ us tel

bidir-to-genSynth TyTVar _ _ = GenSynth.var
bidir-to-genSynth TyDef _ _ = GenSynth.def
bidir-to-genSynth (TyData dp di) (bp , bi) (sp , si) =
  GenSynth.family (bidirS-to-genArgs dp bp sp) (bidirS-to-genArgs di bi si)
bidir-to-genSynth (TyRec dp) bp sp =
  GenSynth.record-type (bidirS-to-genArgs dp bp sp)
bidir-to-genSynth (TyDataCon _) () _
bidir-to-genSynth (TyRecCon _) () _
bidir-to-genSynth (TyLam _) () _
bidir-to-genSynth (TyApp _ _) () _
bidir-to-genSynth (TyCase _ _ _ _) () _
bidir-to-genSynth (TyProj _ _ _) () _
bidir-to-genSynth (TyPi dl dk du dv) (bl , bk , bu , bv) (sl , sk , su , sv) =
  GenSynth.pi (bidir-to-genCheck dl bl sl) (bidir-to-genCheck dk bk sk)
              (bidir-to-genCheck du bu su) (bidir-to-genCheck dv bv sv)
bidir-to-genSynth (TyType dl) bl sl = GenSynth.universe (bidir-to-genCheck dl bl sl)
bidir-to-genSynth (TyProp dl) bl sl = GenSynth.prop (bidir-to-genCheck dl bl sl)
bidir-to-genSynth (TySSet dl) bl sl = GenSynth.sset (bidir-to-genCheck dl bl sl)
bidir-to-genSynth TyInf _ _ = GenSynth.inf
bidir-to-genSynth TyPropInf _ _ = GenSynth.prop-inf
bidir-to-genSynth TySSetInf _ _ = GenSynth.sset-inf
bidir-to-genSynth TyLevel _ _ = GenSynth.level
bidir-to-genSynth TyLZero _ _ = GenSynth.lzero
bidir-to-genSynth (TyLSuc du) bu su = GenSynth.lsuc (bidir-to-genCheck du bu su)
bidir-to-genSynth (TyLMax du dv) (bu , bv) (su , sv) =
  GenSynth.lmax (bidir-to-genCheck du bu su) (bidir-to-genCheck dv bv sv)
bidir-to-genSynth (TyPrimTy pt) _ _ = GenSynth.prim-ty pt
bidir-to-genSynth (TyLit l) _ _ = GenSynth.lit l
bidir-to-genSynth (TyLet _ _) () _
bidir-to-genSynth (TyAnn dl da du) (bl , ba , bu) (sl , sa , su) =
  GenSynth.ann (bidir-to-genCheck dl bl sl) (bidir-to-genCheck da ba sa) (bidir-to-genCheck du bu su)
bidir-to-genSynth (TyConv du _) bu su = bidir-to-genSynth du bu su

bidir-to-genCheck d b (frag , subs) =
  GenCheck.via (bidir-ordinary d b) (bidir-to-genSynth d b subs) frag

bidirS-to-genArgs TyNil _ _ = GenArgs.nil
bidirS-to-genArgs (TyCons du ds) (bu , bs) (su , ss) =
  GenArgs.cons (bidir-to-genCheck du bu su) (bidirS-to-genArgs ds bs ss)

-- =========================================================================
-- 3. Complete embedding of DependentFragment into GenSynth / GenCheck
--    (including DF.Synth.certified, dropping Valid & Certified!)
-- =========================================================================

@0 depFrag-to-genSynth : DF.Synth Γ u a → GenSynth Γ u a
@0 depFrag-to-genCheck : DF.Check Γ u a → GenCheck Γ u a
@0 depFrag-to-genArgs : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel} →
  DF.Args Γ us tel → GenArgs Γ us tel
@0 depFrag-to-genArms : ∀ {Γ : Context α} {d : NameData} {cs x ps ix u}
  {rt : Type (α ◂▸ dataIxScope d ▸ x)} {bs : Branches α d cs} →
  DF.Arms Γ ps ix u rt bs → GenArms Γ ps ix u rt bs

depFrag-to-genSynth (DF.Synth.certified _ d b _ subs) = bidir-to-genSynth d b subs
depFrag-to-genSynth DF.Synth.var = GenSynth.var
depFrag-to-genSynth DF.Synth.level = GenSynth.level
depFrag-to-genSynth DF.Synth.lzero = GenSynth.lzero
depFrag-to-genSynth (DF.Synth.lsuc p) = GenSynth.lsuc (depFrag-to-genCheck p)
depFrag-to-genSynth (DF.Synth.universe p) = GenSynth.universe (depFrag-to-genCheck p)
depFrag-to-genSynth (DF.Synth.pi l k p q) =
  GenSynth.pi (depFrag-to-genCheck l) (depFrag-to-genCheck k)
              (depFrag-to-genCheck p) (depFrag-to-genCheck q)
depFrag-to-genSynth (DF.Synth.ann l w t) =
  GenSynth.ann (depFrag-to-genCheck l) (depFrag-to-genCheck w) (depFrag-to-genCheck t)
depFrag-to-genSynth (DF.Synth.app f red w t) =
  GenSynth.app (depFrag-to-genSynth f) red (depFrag-to-genCheck w) (depFrag-to-genCheck t)
depFrag-to-genSynth (DF.Synth.let-infer t w d z) =
  GenSynth.let-infer (depFrag-to-genSynth t) (depFrag-to-genCheck w)
                     (depFrag-to-genSynth d) (depFrag-to-genCheck z)
depFrag-to-genSynth (DF.Synth.family p i) =
  GenSynth.family (depFrag-to-genArgs p) (depFrag-to-genArgs i)
depFrag-to-genSynth (DF.Synth.record-type p) =
  GenSynth.record-type (depFrag-to-genArgs p)
depFrag-to-genSynth (DF.Synth.project t r w p) =
  GenSynth.project (depFrag-to-genSynth t) r (depFrag-to-genCheck w) p
depFrag-to-genSynth (DF.Synth.split t r p w s m b) =
  GenSynth.split (depFrag-to-genSynth t) r p (depFrag-to-genCheck w) s
                 (depFrag-to-genCheck m) (depFrag-to-genArms b)

depFrag-to-genCheck (DF.Check.via p d c) = GenCheck.via p (depFrag-to-genSynth d) c
depFrag-to-genCheck (DF.Check.lam r w z d p) =
  GenCheck.lam r (depFrag-to-genCheck w) (depFrag-to-genCheck z) (depFrag-to-genCheck d) p
depFrag-to-genCheck (DF.Check.let-at t w d c) =
  GenCheck.let-at (depFrag-to-genSynth t) (depFrag-to-genCheck w) (depFrag-to-genCheck d) c
depFrag-to-genCheck (DF.Check.construct r p f c) =
  GenCheck.construct r (depFrag-to-genArgs p) (depFrag-to-genArgs f) c
depFrag-to-genCheck (DF.Check.build-record r p f c) =
  GenCheck.build-record r (depFrag-to-genArgs p) (depFrag-to-genArgs f) c

depFrag-to-genArgs DF.Args.nil = GenArgs.nil
depFrag-to-genArgs (DF.Args.cons t ts) =
  GenArgs.cons (depFrag-to-genCheck t) (depFrag-to-genArgs ts)

depFrag-to-genArms DF.Arms.done = GenArms.done
depFrag-to-genArms (DF.Arms.unindexed r e t bs) =
  GenArms.unindexed r e (depFrag-to-genCheck t) (depFrag-to-genArms bs)
depFrag-to-genArms (DF.Arms.index-stuck r e plan t bs) =
  GenArms.index-stuck r e plan (depFrag-to-genCheck t) (depFrag-to-genArms bs)
depFrag-to-genArms (DF.Arms.index-match r e tree t bs) =
  GenArms.index-match r e tree (depFrag-to-genCheck t) (depFrag-to-genArms bs)
depFrag-to-genArms (DF.Arms.index-refine r e ref t bs) =
  GenArms.index-refine r e ref (depFrag-to-genCheck t) (depFrag-to-genArms bs)
depFrag-to-genArms (DF.Arms.index-clash r plan bs) =
  GenArms.index-clash r plan (depFrag-to-genArms bs)
depFrag-to-genArms (DF.Arms.selected r t bs) =
  GenArms.selected r (depFrag-to-genCheck t) (depFrag-to-genArms bs)
depFrag-to-genArms (DF.Arms.excluded r neq bs) =
  GenArms.excluded r neq (depFrag-to-genArms bs)

-- =========================================================================
-- 4. Explicit declarative conversion chains (no unrestricted transitivity)
-- =========================================================================

-- Tracks a finite sequence of declarative type conversions from `a` to `b`
-- without assuming that `Γ ⊢ _ ≅ᵀ _` is unconditionally transitive.
data ConvChain (Γ : Context α) (a : Type α) : Type α → Set where
  cnil  : ConvChain Γ a a
  csnoc : ∀ {b c} → ConvChain Γ a b → Γ ⊢ b ≅ᵀ c → ConvChain Γ a c

@0 convChain-append : ∀ {Γ : Context α} {a b c} →
  ConvChain Γ a b → ConvChain Γ b c → ConvChain Γ a c
convChain-append p cnil = p
convChain-append p (csnoc q cv) = csnoc (convChain-append p q) cv

-- Strip all outer TyConv applications from any declarative derivation,
-- separating the core derivation at `synthesis d` from its outer conversion chain.
@0 stripOuterConv : (d : Γ ⊢ u ∶ a) →
  Σ[ d' ∈ (Γ ⊢ u ∶ synthesis d) ] ConvChain Γ (synthesis d) a
stripOuterConv (TyConv du cv) =
  let d' , ch = stripOuterConv du
  in d' , csnoc ch cv
stripOuterConv TyTVar = TyTVar , cnil
stripOuterConv TyDef = TyDef , cnil
stripOuterConv d@(TyData _ _) = d , cnil
stripOuterConv d@(TyRec _) = d , cnil
stripOuterConv d@(TyDataCon _) = d , cnil
stripOuterConv d@(TyRecCon _) = d , cnil
stripOuterConv d@(TyLam _) = d , cnil
stripOuterConv d@(TyApp _ _) = d , cnil
stripOuterConv d@(TyCase _ _ _ _) = d , cnil
stripOuterConv d@(TyProj _ _ _) = d , cnil
stripOuterConv d@(TyPi _ _ _ _) = d , cnil
stripOuterConv d@(TyType _) = d , cnil
stripOuterConv d@(TyProp _) = d , cnil
stripOuterConv d@(TySSet _) = d , cnil
stripOuterConv d@TyInf = d , cnil
stripOuterConv d@TyPropInf = d , cnil
stripOuterConv d@TySSetInf = d , cnil
stripOuterConv d@TyLevel = d , cnil
stripOuterConv d@TyLZero = d , cnil
stripOuterConv d@(TyLSuc _) = d , cnil
stripOuterConv d@(TyLMax _ _) = d , cnil
stripOuterConv d@(TyPrimTy _) = d , cnil
stripOuterConv d@(TyLit _) = d , cnil
stripOuterConv d@(TyLet _ _) = d , cnil
stripOuterConv d@(TyAnn _ _ _) = d , cnil

-- Declarative-to-bidirectional bridge for any BidirComplete derivation
-- with a Fragment solver for its ConvChain + Subsites:
@0 decl-bidir-bridge : (d : Γ ⊢ u ∶ a) → BidirComplete d →
  Subsites Fragment d →
  (ConvChain Γ (synthesis d) a → Fragment Γ (synthesis d) a) →
  GenSynth Γ u (synthesis d) × GenCheck Γ u a
decl-bidir-bridge d b subs solveChain =
  let syn = bidir-to-genSynth d b subs
      _ , ch = stripOuterConv d
  in syn , GenCheck.via (bidir-ordinary d b) syn (solveChain ch)
