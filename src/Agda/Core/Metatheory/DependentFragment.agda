{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Valid)
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.Metatheory.LevelComparison using (SortPath)
import Agda.Core.Metatheory.DependentCompleteness as D
import Agda.Core.Metatheory.InferencePrincipality as P
import Agda.Core.Metatheory.CrossFuelAgreement as X
open import Agda.Core.Metatheory.CheckerAgreement using (NonLet; conversion)

import Agda.Core.Metatheory.ConstructorCompleteness as C
import Agda.Core.Metatheory.EliminationCompleteness as E
open import Agda.Core.Rules.Unification using (branchIndexEq)
import Agda.Core.Metatheory.IndexOutcome as I
import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.NeutralCompleteness as N

module Agda.Core.Metatheory.DependentFragment
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- These rules contain no checker calls, budgets or success predicates.
-- The two judgments describe the different paths taken for a let.
data Synth : ∀ {@0 α} → Context α → Term α → Type α → Set
data Check : ∀ {@0 α} → Context α → Term α → Type α → Set

data Args : ∀ {@0 α r} → Context α → TermS α r → Telescope α r → Set
data Arms {α : Scope Name} (Γ : Context α) {d : NameData} (ps : TermS α (dataParScope d))
  (ix : TermS α (dataIxScope d)) (u : Term α) {x : Name} (rt : Type (α ◂▸ dataIxScope d ▸ x))
  : ∀ {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Set

@0 Form : Context α → Type α → Set
Form Γ a = Check Γ (unType a) (sortType (typeSort a))

data Synth where
  certified : Valid Γ → (d : Γ ⊢ u ∶ a) → BidirComplete d → Certified d →
    Subsites Fragment d → Synth Γ u (synthesis d)
  var : ∀ {Γ : Context α} {x} → Synth Γ (TVar x) (lookupVar Γ x)
  level : Synth Γ TLevel (sortType levelSort)
  lzero : Synth Γ TLZero levelType
  lsuc : Check Γ u levelType → Synth Γ (TLSuc u) levelType
  universe : Check Γ u levelType → Synth Γ (TSort (STyp u)) (sortType (STyp (TLSuc u)))
  pi : ∀ {Γ : Context α} {q x a} {b : Type (α ▸ x)} →
    Check Γ (annotationLevel (typeSort a)) levelType →
    Check (Γ , x ∶ a) (annotationLevel (typeSort b)) levelType →
    Form Γ a → Form (Γ , x ∶ a) b →
    Synth Γ (TPi q x a b) (sortType (piSort (typeSort a) (typeSort b)))
  ann : Check Γ (annotationLevel (typeSort a)) levelType → Form Γ a → Check Γ u a → Synth Γ (TAnn u a) a
  app : ∀ {Γ : Context α} {u v s t q x a b} →
    Synth Γ u (El s t) → ReducesTo Γ t (TPi q x a b) →
    Check Γ (TPi q x a b) (sortType s) → Check Γ v a →
    Synth Γ (TApp u v) (substTop (singScope Γ) v b)
  let-infer : ∀ {Γ : Context α} {x : Name} {u a} {v : Term (α ▸ x)} {b} →
    Synth Γ u a → Form Γ a → Synth (CtxLet Γ x u a) v b → Form (CtxLet Γ x u a) b →
    Synth Γ (TLet x u v) (substTop (singScope Γ) u b)

  family : ∀ {Γ : Context α} {d : NameData} {ps ix} →
    (let dt = sigData sig d) →
    Args Γ ps (instDataParTel dt) → Args Γ ix (instDataIxTel dt ps) →
    Synth Γ (TData d ps ix) (sortType (instDataSort dt ps))
  record-type : ∀ {Γ : Context α} {r : NameRec} {ps} →
    Args Γ ps (instRecParTel (sigRecs sig r)) →
    Synth Γ (TRec r ps) (sortType (instRecSort (sigRecs sig r) ps))
  project : ∀ {Γ : Context α} {r : NameRec} {u s t ps} {f : NameProj r} →
    Synth Γ u (El s t) → ReducesTo Γ t (TRec r ps) →
    Check Γ (TRec r ps) (sortType s) →
    propProjOk s (typeSort (E.field-type Γ u ps f)) ≡ True →
    Synth Γ (TProj u f) (E.field-type Γ u ps f)
  split : ∀ {Γ : Context α} {x : Name} {d : NameData} {u s t ps ix}
    {bs : Branches α d (AllNameCon d)} {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
    (let dt = sigData sig d
         ds = instDataSort dt ps) →
    Synth Γ u (El s t) → ReducesTo Γ t (TData d ps ix) →
    propElimOk ds (typeSort rt) bs ≡ True →
    Check Γ (TData d ps ix) (sortType ds) → SortPath Γ s ds →
    Form (caseMotiveCtx Γ d dt (sing (dataIxScope d)) ps x) rt →
    Arms Γ ps ix u rt bs →
    Synth Γ (TCase d (sing (dataIxScope d)) u bs rt) (caseReturnType Γ u ix rt)

data Check where
  via : Ordinary u → Synth Γ u a → Fragment Γ a b → Check Γ u b
  lam : ∀ {Γ : Context α} {x y : Name} {s t q a} {b : Type (α ▸ y)}
    {u : Term (α ▸ x)} → ReducesTo Γ t (TPi q y a b) → Form Γ a →
    (let c = renameTopType {x = y} {y = x} (singScope Γ) b) →
    Form (Γ , x ∶ a) c → Check (Γ , x ∶ a) u c →
    SortPath Γ (piSort (typeSort a) (typeSort c)) s →
    Check Γ (TLam x u) (El s t)
  let-at : ∀ {Γ : Context α} {x : Name} {u a b} {v : Term (α ▸ x)} →
    Synth Γ u a → Form Γ a →
    Check (CtxLet Γ x u a) v (weakenType (subBindDrop subRefl) b) →
    Fragment Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) b)) b →
    Check Γ (TLet x u v) b

  construct : ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d} {us s t ps ix} →
    (let dt = sigData sig d
         con = sigCons sig d c) →
    ReducesTo Γ t (TData d ps ix) →
    Args Γ ps (instDataParTel dt) → Args Γ us (instConIndTel con ps) →
    Fragment Γ (dataConstructorType dt con ps us) (El s t) →
    Check Γ (TDataCon c us) (El s t)
  build-record : ∀ {Γ : Context α} {d : NameRec} {us s t ps} →
    (let dt = sigRecs sig d) →
    ReducesTo Γ t (TRec d ps) →
    Args Γ ps (instRecParTel dt) → Args Γ us (instRecConArgTel dt ps) →
    Fragment Γ (recordConstructorType dt ps) (El s t) →
    Check Γ (TRecCon d us) (El s t)

data Args where
  nil : Args Γ TSNil EmptyTel
  cons : ∀ {@0 r} {Γ : Context α} {x q a u} {us : TermS α r} {tel : Telescope (α ▸ x) r} →
    Check Γ u a → Args Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel) →
    Args Γ (TSCons {x = x} u us) (ExtendTel q x a tel)

-- A variable scrutinee can trigger index unification. A known constructor selects its branch directly.
data Arms {α} Γ {d} ps ix u {x} rt where
  done : Arms Γ ps ix u rt BsNil
  unindexed : ∀ {cs y} {c : NameDataCon d} {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
    (let con = sigCons sig d c) →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ True →
    Check (branchCtx Γ con ps) rhs (branchReturnType Γ c con (sing (dataFieldScope c)) ps rt) →
    Arms Γ ps ix u rt bs →
    Arms Γ ps ix u rt (BsCons (BBranch (sing c) (sing (dataFieldScope c)) rhs) bs)
  index-stuck : ∀ {cs y β} {c : NameDataCon d}
    {Θ : Context β} {σ : (α ◂▸ dataFieldScope c) ⇒ β} {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
    (let con = sigCons sig d c
         r = sing (dataFieldScope {d = d} c)) →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False →
    V.Plan (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) Θ σ I.stalled →
    Check (branchCtx Γ con ps) rhs (branchReturnType Γ c con r ps rt) →
    Arms Γ ps ix u rt bs →
    Arms Γ ps ix u rt (BsCons (BBranch (sing c) r rhs) bs)
  index-match : ∀ {cs y} {c : NameDataCon d} {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
    (let con = sigCons sig d c
         r = sing (dataFieldScope {d = d} c)) →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False →
    I.Match (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) →
    Check (branchCtx Γ con ps) rhs (branchReturnType Γ c con r ps rt) →
    Arms Γ ps ix u rt bs →
    Arms Γ ps ix u rt (BsCons (BBranch (sing c) r rhs) bs)
  index-refine : ∀ {cs y β} {c : NameDataCon d}
    {Θ : Context β} {σ : (α ◂▸ dataFieldScope c) ⇒ β} {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
    (let con = sigCons sig d c
         r = sing (dataFieldScope {d = d} c)) →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False →
    V.Refine (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) Θ σ →
    Check Θ (subst σ rhs) (subst σ (branchReturnType Γ c con r ps rt)) →
    Arms Γ ps ix u rt bs →
    Arms Γ ps ix u rt (BsCons (BBranch (sing c) r rhs) bs)
  index-clash : ∀ {cs y β} {Θ : Context β} {c : NameDataCon d} {σ : (α ◂▸ dataFieldScope c) ⇒ β} {bs : Branches α d cs} →
    (let con = sigCons sig d c
         r = sing (dataFieldScope {d = d} c)) →
    ReducesTo Γ u (TVar y) →
    V.Plan (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) Θ σ I.clashing →
    Arms Γ ps ix u rt bs → Arms Γ ps ix u rt (BsCons (BAbsurd (sing c) r) bs)
  selected : ∀ {cs} {c : NameDataCon d} {args} {rhs : Term (α ◂▸ dataFieldScope c)}
    {bs : Branches α d cs} →
    ReducesTo Γ u (TDataCon c args) →
    Check Γ (subst (extSubst (idSubst (singScope Γ)) args) rhs) (caseReturnType Γ u ix rt) →
    Arms Γ ps ix u rt bs →
    Arms Γ ps ix u rt (BsCons (BBranch (sing c) (sing (dataFieldScope c)) rhs) bs)
  excluded : ∀ {cs} {c k : NameDataCon d} {args} {bs : Branches α d cs} →
    ReducesTo Γ u (TDataCon k args) → (k ≡ c → ⊥) → Arms Γ ps ix u rt bs →
    Arms Γ ps ix u rt (BsCons (BAbsurd (sing c) (sing (dataFieldScope c))) bs)

module @0 Solve (rs : Singleton sig) where
  @0 syn : Synth Γ u a → D.Infers rs Γ u a
  @0 chk : Check Γ u a → D.Checks rs Γ u a
  @0 args : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel} →
    Args Γ us tel → C.Spine rs Γ us tel
  @0 arms : ∀ {Γ : Context α} {d : NameData} {cs x ps ix u}
    {rt : Type (α ◂▸ dataIxScope d ▸ x)} {bs : Branches α d cs} →
    Arms Γ ps ix u rt bs → E.BranchesOK rs Γ bs ps ix u rt
  syn (certified g d p t h) = D.seed g d p t h
  syn {Γ = Γ} var = inferTypeF-complete-gen Γ TyTVar tt
  syn {Γ = Γ} level = inferTypeF-complete-gen Γ TyLevel tt
  syn {Γ = Γ} lzero = inferTypeF-complete-gen Γ TyLZero tt
  syn (lsuc p) = D.successor (chk p)
  syn (universe p) = D.universe (chk p)
  syn (pi l k p q) = D.function (chk l) (chk k) (chk p) (chk q)
  syn (ann l w t) = D.annotate (chk l) (chk w) (chk t)
  syn (app f red w t) = D.application (syn f) red (chk w) (chk t)
  syn (let-infer t w d z) = D.binding (syn t) (chk w) (syn d) (chk z)
  syn (family p i) = C.family (args p) (args i)
  syn (record-type p) = C.record-type (args p)
  syn (project t r w p) = E.projection (syn t) r (chk w) p
  syn (split t r p w s m b) = E.eliminate (syn t) r p (chk w) s (chk m) (arms b)
  chk (via p d c) = D.check-at p (syn d) c
  chk (lam r w z d p) = D.abstraction r (chk w) (chk z) (chk d) p
  chk (let-at t w d c) = D.check-binding (syn t) (chk w) (chk d) c

  chk (construct r p f c) = C.construct r (args p) (args f) c
  chk (build-record r p f c) = C.build-record r (args p) (args f) c
  args nil = C.nil
  args (cons t ts) = C.cons (chk t) (args ts)
  arms done = E.Split.empty
  arms (unindexed r e t bs) = E.Split.cons (N.Split.unindexed r e (chk t)) (arms bs)
  arms (index-stuck r e plan t bs) = E.Split.cons (N.Split.index-stuck r e (V.stuck {rs = rs} plan) (chk t)) (arms bs)
  arms (index-match r e tree t bs) = E.Split.cons (N.Split.index-match r e tree (chk t)) (arms bs)
  arms (index-refine {Θ = Θ} {σ} r e ref t bs) =
    E.Split.cons (N.Split.solved {Θ = Θ} {σ = σ} r e (V.solve {rs = rs} ref) (chk t)) (arms bs)
  arms (index-clash r plan bs) = E.Split.cons (N.Split.index-clash r (V.refute {rs = rs} plan)) (arms bs)
  arms (selected r t bs) = E.Split.cons (E.Split.selected r (chk t)) (arms bs)
  arms (excluded r neq bs) = E.Split.cons (E.Split.excluded r neq) (arms bs)

  @0 inference : Synth Γ u a → Form Γ a → Check Γ (annotationLevel (typeSort a)) levelType →
    Σ[ n ∈ Fuel ] (∀ i → n ≤F i → Σ[ d ∈ (Γ ⊢ u ∶ a) ]
      runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (a , d))
  inference d w l = D.infer (syn d) (chk w) (chk l)

  @0 checking : Check Γ u a → Form Γ a → Check Γ (annotationLevel (typeSort a)) levelType → EventuallyOk rs (λ _ → checkType Γ u a)
  checking d w l = D.check (chk d) (chk w) (chk l)

  @0 Runs : Context α → Term α → Type α → Set
  Runs Γ u a = Σ[ n ∈ Fuel ] (∀ i j → n ≤F i → n ≤F j →
    (Σ[ d ∈ (Γ ⊢ u ∶ a) ]
      runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (a , d)) ×
    TCMOk (MkTCEnv rs j) (checkType Γ u a))

  @0 both : Synth Γ u a → Check Γ u a → Form Γ a → Check Γ (annotationLevel (typeSort a)) levelType → Runs Γ u a
  both p q w lev =
    let n , h = inference p w lev
        m , g = checking q w lev
    in maxFuel n m , λ i j l r →
      h i (fLe-trans (fLe-maxL n m) l) , g j (fLe-trans (fLe-maxR n m) r)

-- Soundness needs only a single budget selected by the proof.
@0 principal : Synth Γ u a → Σ[ d ∈ (Γ ⊢ u ∶ a) ] P.Principal d
principal {Γ = Γ} {u} p =
  let n , h = Solve.syn (sing sig) p
      d , i = h n n (fLe-refl n) (fLe-refl n)
  in d , P.worker n (MkTCEnv (sing sig) n) Γ u i

-- Compare at the worker level, so no additional endpoint formation
-- hypothesis is needed to show that synthesis is functional.
@0 unique : Synth Γ u a → Synth Γ u b → a ≡ b
unique p q =
  let d , h = principal p
      e , k = principal q
  in P.compare-results d e h k

@0 sound : Check Γ u a → Γ ⊢ u ∶ a
sound p =
  let n , h = Solve.chk (sing sig) p
  in fst (h n n (fLe-refl n) (fLe-refl n))

@0 validity : Form Γ a → WfType Γ a
validity = sound

@0 compatible : NonLet u → Synth Γ u a → Check Γ u b → Γ ⊢ a ≅ᵀ b
compatible {u = u} {Γ = Γ} h p q =
  let rs = sing sig
      n , hp = Solve.syn rs p
      m , hq = Solve.chk rs q
      d , i = hp n n (fLe-refl n) (fLe-refl n)
      e , j = hq m m (fLe-refl m) (fLe-refl m)
      _ , _ , tr = X.across n m (MkTCEnv rs n) (MkTCEnv rs m) Γ u i j
  in conversion h tr
