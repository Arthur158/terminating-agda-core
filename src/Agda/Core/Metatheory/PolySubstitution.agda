{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk; wkVar; ctxWk-keep-extend; ctxWk-extend; weakenSort-piSort)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (substSort-piSort; substType-weaken-drop; inBindCase-there)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (substTerm-id; substType-id;
   weakenTerm-subst; weakenType-subst; lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.LevelFamilies using (Expr; var; z; up; mx; slot-type; Images; replace)
open import Agda.Core.Metatheory.PolyStrengthening using (locate)
open import Agda.Core.Metatheory.PolyFamilies using (Poly; lev; set-at; ref; arr)
open import Agda.Core.Metatheory.TypeSchemes using (pi)

module Agda.Core.Metatheory.PolySubstitution
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u l : Term α
  @0 a : Type α
  @0 x : Name
  @0 n : Nat

@0 wk-level : ∀ {p : α ⊆ β} → CtxWk p Γ Δ → Expr Γ l → Expr Δ (weakenTerm p l)
wk-level {Δ = Δ} {p = p} cw (var {⟨ w ⟩ k} s) =
  var (locate Δ _ (trans (wkVar cw k) (cong (weakenType p) (slot-type s))))
wk-level cw z = z
wk-level cw (up h) = up (wk-level cw h)
wk-level cw (mx h r) = mx (wk-level cw h) (wk-level cw r)

@0 wk-poly : ∀ {p : α ⊆ β} → CtxWk p Γ Δ → Poly Γ a n → Poly Δ (weakenType p a) n
wk-poly cw lev = lev
wk-poly cw (set-at h) = set-at (wk-level cw h)
wk-poly {p = p} cw (ref {i = ⟨ w ⟩ k} h e) =
  ref (wk-level cw h) (trans (wkVar cw k) (cong (weakenType p) e))
wk-poly {p = p} cw (arr {x = x} {a = El s u} {b = El k v} h r)
  rewrite weakenSort-piSort {x = x} p s k =
  arr (wk-poly cw h) (wk-poly (ctxWk-keep-extend cw (El s u)) r)

-- These images preserve the grammar. In contrast to semantic formation
-- alone this lets the result be inspected again as a function type.
data Image (Γ : Context α) : Term α → Type α → Set where
  variable′ : ∀ i → Image Γ (TVar i) (lookupVar Γ i)
  level : ∀ {l} → Expr Γ l → Image Γ l levelType
  type-image : ∀ {l u n} → Poly Γ (El (STyp l) u) n → Image Γ u (sortType (STyp l))

@0 push : ∀ {p : α ⊆ β} → CtxWk p Γ Δ → Image Γ u a → Image Δ (weakenTerm p u) (weakenType p a)
push {Δ = Δ} cw (variable′ (⟨ w ⟩ k)) = transport (Image Δ _) (wkVar cw k) (variable′ _)
push cw (level p) = level (wk-level cw p)
push cw (type-image p) = type-image (wk-poly cw p)

@0 as-level : Image Γ u a → a ≡ levelType → Expr Γ u
as-level {Γ = Γ} (variable′ i) e = var (locate Γ i e)
as-level (level h) e = h
as-level (type-image _) ()

@0 as-type : Image Γ u a → a ≡ sortType (STyp l) → Expr Γ l → Σ[ j ∈ Nat ] Poly Γ (El (STyp l) u) j
as-type (variable′ i) e h = zero , ref h e
as-type (level _) () h
as-type (type-image {n = n} p) refl h = n , p

@0 Env : (σ : α ⇒ β) → Context α → Context β → Set
Env {α} σ Γ Δ = ∀ {@0 w} (k : w ∈ α) →
  Image Δ (lookupSubst σ w k) (substType σ (lookupVar Γ (⟨ w ⟩ k)))

@0 levels : ∀ {σ : α ⇒ β} → Env σ Γ Δ → Images σ Γ Δ
levels {σ = σ} h {⟨ w ⟩ k} s = as-level (h k) (cong (substType σ) (slot-type s))

@0 identity : (Γ : Context α) → Env (idSubst (singScope Γ)) Γ Γ
identity Γ {w} k rewrite substTerm-id (singScope Γ) (TVar (⟨ w ⟩ k))
  | substType-id (singScope Γ) (lookupVar Γ (⟨ w ⟩ k)) = variable′ (⟨ w ⟩ k)

opaque
  unfolding ScopeThings
  @0 extend : ∀ {σ : α ⇒ β} {v} → Env σ Γ Δ → Image Δ v (substType σ a) →
    Env (σ ▹ x ↦ v) (Γ , x ∶ a) Δ
  extend {Δ = Δ} {a = a} {x = x} {σ} {v} h m (Zero ⟨ IsZero refl ⟩) =
    transport (Image Δ v) (sym (substType-weaken-drop {x = x} σ v a)) m
  extend {Γ = Γ} {Δ = Δ} {a = a} {x = x} {σ} {v} h m {w} (Suc n ⟨ IsSuc k ⟩) =
    let j = n ⟨ k ⟩
        e = trans (sym (substType-weaken-drop {x = x} σ v (lookupVar Γ (⟨ w ⟩ j))))
              (cong (substType (σ ▹ x ↦ v)) (sym (inBindCase-there j _ _)))
    in transport (Image Δ _) e (transport (λ u → Image Δ u _)
         (sym (lookupSubst-cons-there-c {y = x} σ v w j)) (h j))

  @0 lift : ∀ {σ : α ⇒ β} → Env σ Γ Δ →
    Env (liftBindSubst σ) (Γ , x ∶ a) (Δ , x ∶ substType σ a)
  lift {β = β} {Γ = Γ} {Δ = Δ} {x = x} {a} {σ} h =
    extend {Γ = Γ} {a = a} {x = x} {σ = weakenSubst p σ} old fresh
    where
    @0 p : β ⊆ (β ▸ x)
    p = subBindDrop {y = x} subRefl
    @0 old : Env (weakenSubst p σ) Γ (Δ , x ∶ substType σ a)
    old {w} k = transport (Image _ _) (weakenType-subst p σ (lookupVar Γ (⟨ w ⟩ k)))
      (transport (λ u → Image _ u (weakenType p (substType σ (lookupVar Γ (⟨ w ⟩ k))))) (weakenTerm-subst p σ (TVar (⟨ w ⟩ k)))
        (push (ctxWk-extend Δ (substType σ a)) (h k)))
    @0 fresh : Image (Δ , x ∶ substType σ a) (TVar (⟨ x ⟩ inHere)) (substType (weakenSubst p σ) a)
    fresh = transport (Image _ _) (weakenType-subst p σ a) (variable′ (⟨ x ⟩ inHere))

-- Substituting a function type for A can increase the arity of A.
-- Recompute it at references and propagate it through codomains.
@0 substitute : ∀ {σ : α ⇒ β} → Env σ Γ Δ → Poly Γ a n →
  Σ[ j ∈ Nat ] Poly Δ (substType σ a) j
substitute h lev = zero , lev
substitute {σ = σ} h (set-at p) = zero , set-at (replace {σ = σ} (levels {σ = σ} h) p)
substitute {σ = σ} h (ref {i = ⟨ w ⟩ k} p e) =
  as-type (h k) (cong (substType σ) e) (replace {σ = σ} (levels {σ = σ} h) p)
substitute {Γ = Γ} {σ = σ} h (arr {x = x} {a = El s u} {b = El k v} d r)
  rewrite substSort-piSort {x = x} σ s k =
  let _ , p = substitute {σ = σ} h d
      j , q = substitute {σ = liftBindSubst σ} (lift {Γ = Γ} {x = x} {a = El s u} {σ = σ} h) r
  in suc j , arr p q

@0 single : ∀ {Γ : Context α} {x a v n} {b : Type (α ▸ x)} →
  Image Γ v a → Poly (Γ , x ∶ a) b n → Σ[ j ∈ Nat ] Poly Γ (substTop (singScope Γ) v b) j
single {Γ = Γ} {x} {a} {v} h =
  let σ = idSubst (singScope Γ)
  in substitute {σ = σ ▹ x ↦ v}
    (extend {Γ = Γ} {a = a} {x = x} {σ = σ} (identity Γ)
      (transport (Image Γ v) (sym (substType-id (singScope Γ) a)) h))
