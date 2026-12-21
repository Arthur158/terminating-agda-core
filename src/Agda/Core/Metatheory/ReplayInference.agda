{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude hiding (σ)
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.ReplayExposure using (Opens; visible; computed)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ConversionConfluence using (convSort-sym)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations)
import Agda.Core.Metatheory.NeutralImages as N
import Agda.Core.Metatheory.ReverseDomain as R
import Agda.Core.Metatheory.ReplaySuccess as S

module Agda.Core.Metatheory.ReplayInference
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 σ : α ⇒ β
  @0 u v : Term α
  @0 a b : Type α

@0 both : ∀ {A B : Set} → Maybe A → Maybe B → Maybe (A × B)
both (Just p) (Just q) = Just (p , q)
both _ _ = Nothing

@0 arithmetic : ∀ {i} (p : Γ ⊢ u +[ i ]≤ˡ v) → Maybe (S.Arithmetic p)
arithmetic LLRefl = Just tt
arithmetic LLZero = Just tt
arithmetic (LLSucL p) = arithmetic p
arithmetic (LLSucR p) = arithmetic p
arithmetic (LLSucBoth p) = arithmetic p
arithmetic (LLMaxL p q) = both (arithmetic p) (arithmetic q)
arithmetic (LLMaxR1 p) = arithmetic p
arithmetic (LLMaxR2 p) = arithmetic p
arithmetic (LLRedL _ p) = arithmetic p
arithmetic (LLRedR _ p) = arithmetic p
arithmetic (LLNeu _) = Nothing

@0 sorts : ∀ {s t} (p : Γ ⊢ s ≅ˢ t) → Maybe (S.SortFit p)
sorts (CSortTyp p q) = both (arithmetic p) (arithmetic q)
sorts (CSortProp p q) = both (arithmetic p) (arithmetic q)
sorts (CSortSSet p q) = both (arithmetic p) (arithmetic q)
sorts CSortRefl = Just tt
sorts (CSortInf _ _ _) = Just tt
sorts (CSortPropInf _ _ _) = Just tt
sorts (CSortSSetInf _ _ _) = Just tt

@0 found-both : ∀ {A B : Set} (m : Maybe A) (n : Maybe B) →
  S.Found m → S.Found n → S.Found (both m n)
found-both (Just _) (Just _) _ _ = tt

@0 arithmetic-ok : ∀ {i} (p : Γ ⊢ u +[ i ]≤ˡ v) → S.Arithmetic p → S.Found (arithmetic p)
arithmetic-ok LLRefl _ = tt
arithmetic-ok LLZero _ = tt
arithmetic-ok (LLSucL p) h = arithmetic-ok p h
arithmetic-ok (LLSucR p) h = arithmetic-ok p h
arithmetic-ok (LLSucBoth p) h = arithmetic-ok p h
arithmetic-ok (LLMaxL p q) (h , k) = found-both (arithmetic p) (arithmetic q) (arithmetic-ok p h) (arithmetic-ok q k)
arithmetic-ok (LLMaxR1 p) h = arithmetic-ok p h
arithmetic-ok (LLMaxR2 p) h = arithmetic-ok p h
arithmetic-ok (LLRedL _ p) h = arithmetic-ok p h
arithmetic-ok (LLRedR _ p) h = arithmetic-ok p h
arithmetic-ok (LLNeu _) ()

@0 sorts-ok : ∀ {s t} (p : Γ ⊢ s ≅ˢ t) → S.SortFit p → S.Found (sorts p)
sorts-ok CSortRefl _ = tt
sorts-ok (CSortInf _ _ _) _ = tt
sorts-ok (CSortPropInf _ _ _) _ = tt
sorts-ok (CSortSSetInf _ _ _) _ = tt
sorts-ok (CSortTyp p q) (h , k) =
  found-both (arithmetic p) (arithmetic q) (arithmetic-ok p h) (arithmetic-ok q k)
sorts-ok (CSortProp p q) (h , k) =
  found-both (arithmetic p) (arithmetic q) (arithmetic-ok p h) (arithmetic-ok q k)
sorts-ok (CSortSSet p q) (h , k) =
  found-both (arithmetic p) (arithmetic q) (arithmetic-ok p h) (arithmetic-ok q k)

private
  @0 decision : ∀ {A : Set} (m : Maybe A) → (A → S.Found m) → Dec A
  decision (Just p) _ = True ⟨ p ⟩
  decision Nothing refute = False ⟨ refute ⟩

module Budget (@0 limit : Fuel) where
  module B = S.Budget limit

  @0 Product : (Γ : Context α) → Term α → Set
  Product Γ t = Σ0[ x ∈ Name ] Σ[ q ∈ Qty ] Σ[ d ∈ Type _ ] Σ[ c ∈ Type (_ ▸ x) ]
    Opens limit Γ t (TPi q x d c)

  @0 reduced : (Γ : Context α) (t : Term α) (m : Maybe (Term α)) →
    reduce Γ (sing sig) t {{limit}} ≡ m → Maybe (Product Γ t)
  reduced Γ t (Just (TPi q x d c)) e = Just (⟨ x ⟩ (q , d , c , computed e))
  reduced _ _ _ _ = Nothing

  @0 direct : (t : Term α) → Maybe (Σ0[ x ∈ Name ] Σ[ q ∈ Qty ] Σ[ d ∈ Type α ]
    Σ[ c ∈ Type (α ▸ x) ] (t ≡ TPi q x d c))
  direct (TPi q x d c) = Just (⟨ x ⟩ (q , d , c , refl))
  direct _ = Nothing

  @0 find-pi : (Γ : Context α) (t : Term α) → Maybe (Product Γ t)
  find-pi Γ t with direct t
  ... | Just (⟨ x ⟩ (q , d , c , refl)) = Just (⟨ x ⟩ (q , d , c , visible))
  ... | Nothing = reduced Γ t _ refl

  @0 find-ok : ∀ {q x d c} → Opens limit Γ v (TPi q x d c) →
    Σ[ r ∈ Opens limit Γ v (TPi q x d c) ] find-pi Γ v ≡ Just (⟨ x ⟩ (q , d , c , r))
  find-ok visible = visible , refl
  find-ok {Γ = Γ} {v = v} {q} {x} {d} {c} (computed e) with direct v
  ... | Nothing = go _ refl e
    where
    @0 go : (m : Maybe (Term _)) (p : reduce Γ (sing sig) v {{limit}} ≡ m) →
      m ≡ Just (TPi q x d c) →
      Σ[ r ∈ Opens limit Γ v (TPi q x d c) ] reduced Γ v m p ≡ Just (⟨ x ⟩ (q , d , c , r))
    go _ p refl = computed p , refl
  ... | Just (⟨ y ⟩ (q′ , d′ , c′ , refl))
    with ReducesTo-det {Γ = Γ} {u = TPi q′ y d′ c′} {w₂ = TPi q x d c}
      ReducesTo-refl-Pi (⟨ sing sig ⟩ (limit ⟨ e ⟩))
  ... | refl = visible , refl

  -- Infer the pre-cast result. Only the actual domain of the reconstructed
  -- prefix can tell us whether type-directed argument evidence applies.
  module At {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
    (@0 eq : Equations σ Γ Δ) (@0 vars : N.Free σ Γ Δ) where
    module A = B.At eq vars
    private variable
      @0 l r : Term α
      @0 ty : Type α

    -- Read the concrete substituted name before inspecting any proofs.
    -- The freeness witness can be opaque under a composed binder lift.
    private
      @0 name-eq : ∀ {x y : NameIn β} → TVar x ≡ TVar y → x ≡ y
      name-eq refl = refl

      @0 root : (t : Term β) (x : NameIn β) → t ≡ TVar x →
        Σ[ a ∈ Type β ] (lookupVar Δ x ≡ a)
      root (TVar y) x e = lookupVar Δ y , cong (lookupVar Δ) (sym (name-eq e))
      root _ x _ = lookupVar Δ x , refl

      @0 at-var : ∀ {@0 w} (k : w ∈ α) (e : lookupLet Γ k ≡ Nothing) →
        Σ[ t ∈ Type β ] A.Fits (CNVar {x = ⟨ w ⟩ k} e) t
      at-var {w} k e =
        let ⟨ z ⟩ (j , p , _) = N.image vars k e
        in root (lookupSubst σ w k) (⟨ z ⟩ j) p

    @0 infer : (n : Γ ⊢ l ~ r ∶ ty) → Maybe (Σ[ t ∈ Type β ] A.Fits n t)
    @0 accept : (p : Γ ⊢ l ≅ r ∶ ty) (t : Type β) → Maybe (A.Accepts p t)
    infer (CNVar {⟨ w ⟩ k} e) = Just (at-var k e)
    infer (CNDef {f} _) = Just (getType sig f , refl)
    infer {r = TApp _ w} (CNApp n _ p) = do
      t , h ← infer n
      ⟨ x ⟩ (q , d , c , red) ← find-pi Δ (unType t)
      k ← accept p d
      Just (substTop (singScope Δ) (substTerm σ w) c ,
        (⟨ x ⟩ (t , q , d , c , h , red , k , refl)))
    infer _ = Nothing

    accept (CTyRed _ p) t = accept p t
    accept CRefl _ = Just tt
    accept (CRedL _ p) t = accept p t
    accept (CRedR _ p) t = accept p t
    accept (CNeu n) _ = infer n
    accept (CLevel p q) (El _ TLevel) = both (arithmetic p) (arithmetic q)
    accept (CPropIrrel _) (El (SProp _) _) = Just tt
    accept (CPropIrrel _) (El (SPropInf _) _) = Just tt
    accept _ _ = Nothing

    -- Completeness needs the exact result index, but never equality of
    -- proof objects. The next elimination uses this index to find its head.
    @0 infer-ok : (n : Γ ⊢ l ~ r ∶ ty) (t : Type β) → A.Fits n t →
      Σ[ h ∈ A.Fits n t ] infer n ≡ Just (t , h)
    @0 accept-ok : (p : Γ ⊢ l ≅ r ∶ ty) (t : Type β) → A.Accepts p t → S.Found (accept p t)

    infer-ok (CNVar {⟨ w ⟩ k} e) t h with at-var k e
    ... | b , k′ with trans (sym k′) h
    ... | refl = k′ , refl
    infer-ok (CNDef _) _ refl = refl , refl
    infer-ok (CNApp n _ p) _ (⟨ x ⟩ (t , q , d , c , h , red , k , refl))
      with infer-ok n t h | find-ok red | accept p d in ea | accept-ok p d k
    ... | _ , ep | _ , er | Just _ | _ rewrite ep | er | ea = _ , refl
    infer-ok (CNProj _ _ _) _ ()
    infer-ok (CNCase _ _ _ _ _ _ _ _ _ _ _) _ ()

    accept-ok (CTyRed _ p) t h = accept-ok p t h
    accept-ok CRefl _ _ = tt
    accept-ok (CRedL _ p) t h = accept-ok p t h
    accept-ok (CRedR _ p) t h = accept-ok p t h
    accept-ok (CNeu n) t (b , h) with infer-ok n b h
    ... | _ , e rewrite e = tt
    accept-ok (CLevel p q) (El _ TLevel) (h , k) =
      found-both (arithmetic p) (arithmetic q) (arithmetic-ok p h) (arithmetic-ok q k)
    accept-ok (CPropIrrel _) (El (SProp _) _) _ = tt
    accept-ok (CPropIrrel _) (El (SPropInf _) _) _ = tt

    -- Two certificates for the same spine must predict the same index.
    @0 unique : (n : Γ ⊢ l ~ r ∶ ty) {t t′ : Type β} → A.Fits n t → A.Fits n t′ → t ≡ t′
    unique n {t} {t′} h k with infer-ok n t h | infer-ok n t′ k
    ... | _ , e | _ , f with trans (sym e) f
    ... | refl = refl

  @0 ready : (h : S.World σ Γ Δ) (p : Γ ⊢ a ≅ᵀ b) → Maybe (B.Ready h p)
  @0 head-fit : (h : S.World σ Γ Δ) (p : Γ ⊢ u ≅ᵀᵐ v) → Maybe (B.Head h p)
  ready h CTypeRefl = Just tt
  ready h (CType s p) = both (sorts (convSort-sym s)) (head-fit h p)
  head-fit h CTRefl = Just tt
  head-fit h CTLevel = Just tt
  head-fit h (CTSort s) = sorts (convSort-sym s)
  head-fit h (CTRedL _ p) = head-fit h p
  head-fit h (CTRedR _ p) = head-fit h p
  head-fit {σ = σ} {u = TPi _ x d _} {v = TPi _ y d′ _} h (CTPi p q) =
    both (ready h p) (ready (R.Target.across {x = x} {y = y} d (substType σ d′) h) q)
  head-fit (eq , vars) (CTNeu n) = At.infer eq vars n
  head-fit _ _ = Nothing

  @0 prepare : (p : Γ ⊢ a ≅ᵀ b) → Maybe (B.Guaranteed p)
  prepare {Γ = Γ} = ready (equations (R.unit-law Γ) , N.unit Γ)

  @0 complete : (h : S.World σ Γ Δ) (p : Γ ⊢ a ≅ᵀ b) → B.Ready h p → S.Found (ready h p)
  @0 head-ok : (h : S.World σ Γ Δ) (p : Γ ⊢ u ≅ᵀᵐ v) → B.Head h p → S.Found (head-fit h p)
  complete h CTypeRefl _ = tt
  complete h (CType s p) (i , k) = found-both (sorts (convSort-sym s)) (head-fit h p)
    (sorts-ok (convSort-sym s) i) (head-ok h p k)
  head-ok h CTRefl _ = tt
  head-ok h CTLevel _ = tt
  head-ok h (CTSort s) i = sorts-ok (convSort-sym s) i
  head-ok h (CTRedL _ p) k = head-ok h p k
  head-ok h (CTRedR _ p) k = head-ok h p k
  head-ok {σ = σ} {u = TPi _ x d _} {v = TPi _ y d′ _} h (CTPi p q) (i , k) =
    let next = R.Target.across {x = x} {y = y} d (substType σ d′) h
    in found-both (ready h p) (ready next q) (complete h p i) (complete next q k)
  head-ok (eq , vars) (CTNeu n) (t , h) with At.infer-ok eq vars n t h
  ... | _ , e rewrite e = tt
  head-ok h (CTPrimTy _ _ _) ()
  head-ok h (CTData _ _ _) ()
  head-ok h (CTRec _ _) ()

  @0 prepare-ok : (p : Γ ⊢ a ≅ᵀ b) → B.Guaranteed p → S.Found (prepare p)
  prepare-ok {Γ = Γ} = complete (equations (R.unit-law Γ) , N.unit Γ)

  -- A negative answer rules out this structural certificate only.
  @0 decide : (p : Γ ⊢ a ≅ᵀ b) → Dec (B.Guaranteed p)
  decide p = decision (prepare p) (prepare-ok p)
