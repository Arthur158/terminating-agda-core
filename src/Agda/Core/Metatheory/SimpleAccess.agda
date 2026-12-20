{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.SimpleFormation

module Agda.Core.Metatheory.SimpleAccess
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 x : Name

-- A binder introduced by the fragment is available. The worker must
-- establish its actual simple type before descending into the body.
private
  @0 outer : NameIn (α ▸ x) → Maybe (NameIn α)
  outer i = nameInBindCase i (λ k → Just (⟨ _ ⟩ k)) (λ _ → Nothing)

  @0 need : (NameIn α → Set) → Maybe (NameIn α) → Set
  need P Nothing = ⊤
  need P (Just i) = P i

@0 lift : (NameIn α → Set) → NameIn (α ▸ x) → Set
lift P i = need P (outer i)

@0 Sound : (NameIn α → Set) → Context α → Set
Sound P Γ = ∀ i → P i → Simple (lookupVar Γ i)

@0 Entry : Context α → NameIn α → Set
Entry Γ i = Simple (lookupVar Γ i)

@0 direct : Sound (Entry Γ) Γ
direct _ p = p

opaque
  unfolding ScopeThings
  @0 under : ∀ {Γ : Context α} {P : NameIn α → Set} {x a} → Sound P Γ → Simple a → Sound (lift P) (CtxExtend Γ x a)
  under g p (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ = wk-simple (subBindDrop subRefl) p
  under g p (⟨ w ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) r =
    wk-simple (subBindDrop subRefl) (g (⟨ w ⟩ (Zero ⟨ IsZero refl ⟩)) r)
  under g p (⟨ w ⟩ (Suc (Suc n) ⟨ IsSuc (IsSuc k) ⟩)) r =
    wk-simple (subBindDrop subRefl) (g (⟨ w ⟩ (Suc n ⟨ IsSuc k ⟩)) r)

@0 under-let : ∀ {Γ : Context α} {P : NameIn α → Set} {x v a} → Sound P Γ → Simple a → Sound (lift P) (CtxLet Γ x v a)
under-let {Γ = Γ} {x = x} g p = under {Γ = Γ} {x = x} g p

-- Simple type codes and numeric universe annotations cannot refer to
-- ambient variables. Their syntax proofs already enforce this.
@0 Uses : ∀ {u : Term α} → (NameIn α → Set) → Fragment u → Set
Uses P (var {v = i}) = P i
Uses P (rise p) = Uses P p
Uses P (join p q) = Uses P p × Uses P q
Uses P (lam p) = Uses (lift P) p
Uses P (app p q) = Uses P p × Uses P q
Uses P (ann p _) = Uses P p
Uses P (let-in p q) = Uses P p × Uses (lift P) q
Uses _ _ = ⊤

@0 heights : ∀ {l : Term α} (P : NameIn α → Set) (h : Height l) → Uses P (numeric h)
heights P z = tt
heights P (s′ h) = heights P h
heights P (m h r) = heights P h , heights P r

@0 codes : ∀ {a : Type α} (P : NameIn α → Set) (p : Simple a) → Uses P (code p)
codes P lev = tt
codes P prim = tt
codes P (sort h) = tt
codes P (arr p q) = tt

@0 levels : ∀ {s : Sort α} (P : NameIn α → Set) (h : Finite s) → Uses P (level-code h)
levels P (at h) = heights P h

opaque
  unfolding ScopeThings
  @0 push : ∀ {P : NameIn α → Set} → (∀ i → P i) → ∀ i → lift {x = x} P i
  push f (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = tt
  push f (⟨ w ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) = f (⟨ w ⟩ (Zero ⟨ IsZero refl ⟩))
  push f (⟨ w ⟩ (Suc (Suc n) ⟨ IsSuc (IsSuc k) ⟩)) = f (⟨ w ⟩ (Suc n ⟨ IsSuc k ⟩))

@0 total : ∀ {u : Term α} {P : NameIn α → Set} → (∀ i → P i) → (h : Fragment u) → Uses P h
total f var = f _
total f (def _) = tt
total f base = tt
total f (rise h) = total f h
total f (join h r) = total f h , total f r
total f literal = tt
total f level = tt
total f prim-term = tt
total f (universe _) = tt
total f (pi _ _) = tt
total f (lam h) = total (push f) h
total f (app h r) = total f h , total f r
total f (ann h _) = total f h
total f (let-in h r) = total f h , total (push f) r

@0 Input : Context α → Term α → Set
Input Γ u = Σ[ h ∈ Fragment u ] Uses (Entry Γ) h

@0 local-input : ∀ {Γ : Context α} {u} → Local Γ → Fragment u → Input Γ u
local-input g h = h , total (lookup-simple g) h

-- A lookup procedure is lifted in lockstep with the proof predicate.
private
  @0 read-entry : ∀ {P : NameIn α → Set} → (∀ i → Maybe (P i)) →
    (k : Maybe (NameIn α)) → Maybe (need P k)
  read-entry f Nothing = Just tt
  read-entry f (Just i) = f i

@0 probe : ∀ {P : NameIn α → Set} → (∀ i → Maybe (P i)) → ∀ i → Maybe (lift {x = x} P i)
probe f i = read-entry f (outer i)

opaque
  unfolding ScopeThings
  @0 probe-ok : ∀ {P : NameIn α → Set} {f : ∀ i → Maybe (P i)} →
    (∀ i (p : P i) → f i ≡ Just p) → ∀ i (p : lift {x = x} P i) → probe f i ≡ Just p
  probe-ok ok (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) tt = refl
  probe-ok ok (⟨ w ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) p = ok (⟨ w ⟩ (Zero ⟨ IsZero refl ⟩)) p
  probe-ok ok (⟨ w ⟩ (Suc (Suc n) ⟨ IsSuc (IsSuc k) ⟩)) p = ok (⟨ w ⟩ (Suc n ⟨ IsSuc k ⟩)) p

@0 scan : ∀ {u : Term α} {P : NameIn α → Set} →
  (∀ i → Maybe (P i)) → (h : Fragment u) → Maybe (Uses P h)
scan f var = f _
scan f (def _) = Just tt
scan f base = Just tt
scan f (rise h) = scan f h
scan f (join h r) = (_,_) <$> scan f h <*> scan f r
scan f literal = Just tt
scan f level = Just tt
scan f prim-term = Just tt
scan f (universe _) = Just tt
scan f (pi _ _) = Just tt
scan f (lam h) = scan (probe f) h
scan f (app h r) = (_,_) <$> scan f h <*> scan f r
scan f (ann h _) = scan f h
scan f (let-in h r) = (_,_) <$> scan f h <*> scan (probe f) r

@0 scan-ok : ∀ {u : Term α} {P : NameIn α → Set} {f : ∀ i → Maybe (P i)} →
  (∀ i (p : P i) → f i ≡ Just p) → (h : Fragment u) (r : Uses P h) → scan f h ≡ Just r
scan-ok ok var r = ok _ r
scan-ok ok (def _) tt = refl
scan-ok ok base tt = refl
scan-ok ok (rise h) r = scan-ok ok h r
scan-ok ok (join h k) (p , q) rewrite scan-ok ok h p | scan-ok ok k q = refl
scan-ok ok literal tt = refl
scan-ok ok level tt = refl
scan-ok ok prim-term tt = refl
scan-ok ok (universe _) tt = refl
scan-ok ok (pi _ _) tt = refl
scan-ok ok (lam h) r = scan-ok (probe-ok ok) h r
scan-ok ok (app h k) (p , q) rewrite scan-ok ok h p | scan-ok ok k q = refl
scan-ok ok (ann h _) r = scan-ok ok h r
scan-ok ok (let-in h k) (p , q) rewrite scan-ok ok h p | scan-ok (probe-ok ok) k q = refl
