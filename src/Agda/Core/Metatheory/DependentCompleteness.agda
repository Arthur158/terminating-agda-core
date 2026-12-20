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
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary; factor)
open import Agda.Core.Metatheory.ConversionReduction using (succeeds; more-state)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment; complete; module Complete)
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Valid; children)
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.Metatheory.LevelComparison using (SortPath; sorts)

module Agda.Core.Metatheory.DependentCompleteness
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α
  @0 rs : Singleton sig

-- A common cutoff, with independent evaluation and recursion budgets.
@0 Above : (Fuel → Fuel → Set) → Set
Above P = Σ[ n ∈ Fuel ] (∀ i j → n ≤F i → n ≤F j → P i j)

private
  @0 pair : ∀ {P Q : Fuel → Fuel → Set} → Above P → Above Q → Above (λ i j → P i j × Q i j)
  pair (n , p) (m , q) = maxFuel n m , λ i j l r →
    p i j (fLe-trans (fLe-maxL n m) l) (fLe-trans (fLe-maxL n m) r) ,
    q i j (fLe-trans (fLe-maxR n m) l) (fLe-trans (fLe-maxR n m) r)

@0 Infers : Singleton sig → Context α → Term α → Type α → Set
Infers rs Γ u a = EventuallySynthesizes rs (λ j → inferTypeF {{fl = j}} Γ u) a

@0 Checks : Singleton sig → Context α → Term α → Type α → Set
Checks rs Γ u a = EventuallyOkGen rs (λ j → checkTypeF {{fl = j}} Γ u a)

@0 Forms : Singleton sig → Context α → Type α → Set
Forms rs Γ a = Checks rs Γ (unType a) (sortType (typeSort a))

-- Import the bidirectional fragment using only local conversion witnesses.
@0 seed : Valid Γ → (d : Γ ⊢ u ∶ a) → BidirComplete d → Certified d →
  Subsites Fragment d → Infers rs Γ u (synthesis d)
seed {Γ = Γ} {rs = rs} g d p t h =
  inferTypeF-complete-gen Γ d (Complete.subs rs d (children g d p t) h)

@0 check-at : Ordinary u → Infers rs Γ u a → Fragment Γ a b → Checks rs Γ u b
check-at {u = u} {rs = rs} {Γ = Γ} {b = b} p syn cv =
  let m , cmp = complete rs cv
      n , h = pair syn (m , λ i j l _ → cmp i i l l)
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore r) →
      let (d , ed) , c , ec = h i (More {{j}}) (fLe-trans (fLe-step n) l) (fLe-trans r (fLe-step j))
      in TyConv d c , trans (factor Γ u p j (MkTCEnv rs i) b)
        (either-right ed (map-right (TyConv d) ec))

@0 annotate : Checks rs Γ (annotationLevel (typeSort a)) levelType → Forms rs Γ a → Checks rs Γ u a → Infers rs Γ (TAnn u a) a
annotate {a = a} z w t =
  let n , h = pair z (pair w t)
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore r) →
      let (dl , el) , (d , ed) , e , ee = h i j (fLe-trans (fLe-step n) l) r
      in TyAnn dl d e , either-right el (either-right ed (map-right (_,_ a) (map-right (TyAnn dl d) ee)))

-- A successful reduction to a function type stays successful at larger
-- evaluation budgets, including when a local definition hides the Pi.
private
  @0 exposes : ∀ (err : String) {Γ : Context α} {t q x a b} → ReducesTo Γ t (TPi q x a b) →
    Above (λ i _ → Σ[ red ∈ ReducesTo Γ t (TPi q x a b) ]
      runTCM (reduceToPi Γ t err) (MkTCEnv rs i)
        ≡ Right (q , (⟨ x ⟩ ((a , b) ⟨ red ⟩))))
  exposes {rs = sing .sig} err {Γ = Γ} {t} {q} {x} {a} {b} (⟨ sing .sig ⟩ (n ⟨ p ⟩)) =
    n , λ i j l _ →
      let h = more-state {{globals}} {{sig}} Γ (sing sig) (makeState {{globals}} {{sig}} t) l p
      in (⟨ sing sig ⟩ (i ⟨ h ⟩)) , either-right {{globals}} {{sig}} (succeeds {{globals}} {{sig}} Γ (sing sig) i t (TPi q x a b) h) refl

@0 application : ∀ {Γ : Context α} {u v s t q x a b} →
  Infers rs Γ u (El s t) → ReducesTo Γ t (TPi q x a b) →
  Checks rs Γ (TPi q x a b) (sortType s) → Checks rs Γ v a →
  Infers rs Γ (TApp u v) (substTop (singScope Γ) v b)
application {rs = rs} f red form arg =
  let n , h = pair (pair f (exposes {rs = rs} "couldn't reduce term to a pi type" red)) (pair form arg)
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore r) →
      let ((d , ed) , p , ep) , (_ , ew) , e , ee = h i j (fLe-trans (fLe-step n) l) r
          cv = CType CSortRefl (CTRedL p CTRefl)
      in TyApp (TyConv d cv) e , either-right ed (either-right ep (either-right ew (either-right ee refl)))

@0 binding : ∀ {Γ : Context α} {x : Name} {u a} {v : Term (α ▸ x)} {b} →
  Infers rs Γ u a → Forms rs Γ a →
  Infers rs (CtxLet Γ x u a) v b → Forms rs (CtxLet Γ x u a) b →
  Infers rs Γ (TLet x u v) (substTop (singScope Γ) u b)
binding bound wa body wb =
  let n , h = pair (pair bound wa) (pair body wb)
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore r) →
      let ((d , ed) , _ , ea) , (e , ee) , _ , eb = h i j (fLe-trans (fLe-step n) l) r
      in TyLet d e , either-right ed (either-right ea (either-right ee (either-right eb refl)))

-- Public calls also check formation of the result or requested type.
@0 infer : Infers rs Γ u a → Forms rs Γ a → Checks rs Γ (annotationLevel (typeSort a)) levelType →
  Σ[ n ∈ Fuel ] (∀ i → n ≤F i → Σ[ d ∈ (Γ ⊢ u ∶ a) ]
    runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (a , d))
infer syn w lev =
  let n , h = pair syn (pair lev w)
  in n , λ i l →
    let (d , ed) , (_ , el) , _ , ew = h i i l l
    in d , either-right (either-right ed (either-right (either-right el ew) refl)) refl

@0 check : Checks rs Γ u a → Forms rs Γ a → Checks rs Γ (annotationLevel (typeSort a)) levelType →
  EventuallyOk rs (λ _ → checkType Γ u a)
check chk w lev =
  let n , h = pair chk (pair lev w)
  in n , λ i l →
    let (d , ed) , (_ , el) , _ , ew = h i i l l
    in d , map-right fst (either-right (either-right el ew) (either-right ed refl))

-- Checking a let is distinct from inferring it. In particular its body
-- can be checked directly against a weakened target.
@0 check-binding : ∀ {Γ : Context α} {x : Name} {u a b} {v : Term (α ▸ x)} →
  Infers rs Γ u a → Forms rs Γ a →
  Checks rs (CtxLet Γ x u a) v (weakenType (subBindDrop subRefl) b) →
  Fragment Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) b)) b →
  Checks rs Γ (TLet x u v) b
check-binding {rs = rs} bound wa body cv =
  let m , cmp = complete rs cv
      n , h = pair (pair bound wa) (pair body (m , λ i j l _ → cmp i i l l))
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore r) →
      let ((d , ed) , _ , ea) , (e , ee) , c , ec = h i j (fLe-trans (fLe-step n) l) r
      in TyConv (TyLet d e) c , either-right ed (either-right ea (either-right ee (map-right (TyConv (TyLet d e)) ec)))

-- The checker renames the exposed codomain to the lambda binder. The
-- domain and renamed codomain are both checked before the body.
@0 abstraction : ∀ {Γ : Context α} {x y : Name} {s t q a} {b : Type (α ▸ y)}
  {u : Term (α ▸ x)} →
  ReducesTo Γ t (TPi q y a b) → Forms rs Γ a →
  (let c = renameTopType {x = y} {y = x} (singScope Γ) b) →
  Forms rs (Γ , x ∶ a) c → Checks rs (Γ , x ∶ a) u c →
  SortPath Γ (piSort (typeSort a) (typeSort c)) s →
  Checks rs Γ (TLam x u) (El s t)
abstraction {rs = rs} {Γ = Γ} red dom cod body path =
  let m , cmp = sorts rs Γ path
      n , h = pair (pair (exposes {rs = rs} "couldn't reduce a term to a pi type" red) dom)
                (pair cod (pair body (m , λ i j l _ → cmp i i l l)))
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore r) →
      let ((p , ep) , _ , ea) , (_ , eb) , (d , ed) , cs , ec = h i j (fLe-trans (fLe-step n) l) r
          cv = CType cs (CTRedR p (CTPi CTypeRefl CTypeRefl))
      in TyConv (TyLam d) cv , either-right ep (either-right ea (either-right eb (either-right ed (either-right ec refl))))

@0 function : ∀ {Γ : Context α} {q x a} {b : Type (α ▸ x)} →
  Checks rs Γ (annotationLevel (typeSort a)) levelType →
  Checks rs (Γ , x ∶ a) (annotationLevel (typeSort b)) levelType →
  Forms rs Γ a → Forms rs (Γ , x ∶ a) b →
  Infers rs Γ (TPi q x a b) (sortType (piSort (typeSort a) (typeSort b)))
function {a = El _ _} {b = El _ _} lo hi dom cod =
  let n , h = pair (pair lo hi) (pair dom cod)
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore r) →
      let ((p , ep) , q , eq) , (d , ed) , e , ee = h i j (fLe-trans (fLe-step n) l) r
      in TyPi p q d e , either-right ep (either-right eq (either-right ed (either-right ee refl)))

@0 successor : Checks rs Γ u levelType → Infers rs Γ (TLSuc u) levelType
successor (n , h) = More {{n}} , λ where
  i (More {{j}}) l (FLeMore r) →
    let d , ed = h i j (fLe-trans (fLe-step n) l) r
    in TyLSuc d , either-right ed refl

@0 universe : Checks rs Γ u levelType →
  Infers rs Γ (TSort (STyp u)) (sortType (STyp (TLSuc u)))
universe (n , h) = More {{n}} , λ where
  i (More {{j}}) l (FLeMore r) →
    let d , ed = h i j (fLe-trans (fLe-step n) l) r
    in TyType d , either-right ed refl
