{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreTypingMetatheory using
  (CtxWk; wkVar; ctxWk-keep-extend; ctxWk-extend; weakenSort-piSort; just-inj)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (strengthenType-weaken-inv; substSort-piSort; inBindCase-there)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (lookupSubst-cons-there-c; lookupSubst-weaken-c; substTerm-id)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntroductionCoverage using (pi-formation)
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.SimpleFormation as S

module Agda.Core.Metatheory.TypeSchemes
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 a : Type α
  @0 x : Name

@0 set₀ : Type α
set₀ = sortType levelSort

@0 pi : ∀ {α x} → Qty → Type α → Type (α ▸ x) → Type α
pi {x = x} q a b = El (piSort (typeSort a) (typeSort b)) (TPi q x a b)

-- Term variables can occur in type position when their declared type
-- is exactly Set 0. A Pi can bind either a type or an ordinary value.
data Scheme : ∀ {@0 α} → Context α → Type α → Set where
  atom : ∀ {Γ : Context α} {a} → S.Simple a → Scheme Γ a
  ref : ∀ {Γ : Context α} {i} → lookupVar Γ i ≡ set₀ → Scheme Γ (El levelSort (TVar i))
  arr : ∀ {Γ : Context α} {x q a} {b : Type (α ▸ x)} →
    Scheme Γ a → Scheme (Γ , x ∶ a) b → Scheme Γ (pi q a b)

@0 finite : Scheme Γ a → S.Finite (typeSort a)
finite (atom h) = S.finite h
finite (ref _) = S.at S.z
finite (arr p r) = S.pi-finite (finite p) (finite r)

@0 formed : Scheme Γ a → I.Formed Γ a
formed (atom h) = S.formed h
formed {Γ = Γ} (ref {i = i} e) =
  let w = transport (I.Formed Γ) (sym e) (S.formed (S.sort S.z))
      d , n , p = transport (λ a → Γ ⊢ⁱ TVar i ∶ a) e (I.variable-at i w)
  in n , d , p
formed {Γ = Γ} (arr {x = x} {q} {a} {b} p r) =
  let w = formed p
      v = formed r
  in pi-formation {Γ = Γ} {x} q {a} {b}
      (S.index (finite p)) (S.index (finite r))
      (fst (snd w)) (formation {a = a} w) (fst (snd v)) (formation {a = b} v)
      (S.kind (S.pi-finite (finite p) (finite r)))

@0 weaken-scheme : ∀ {p : α ⊆ β} → CtxWk p Γ Δ → Scheme Γ a → Scheme Δ (weakenType p a)
weaken-scheme {p = p} cw (atom h) = atom (S.wk-simple p h)
weaken-scheme {p = p} cw (ref {i = ⟨ w ⟩ k} e) =
  ref (trans (wkVar cw k) (cong (weakenType p) e))
weaken-scheme {p = p} cw (arr {x = x} {a = El s u} {b = El k v} h r)
  rewrite weakenSort-piSort {x = x} p s k =
  arr (weaken-scheme cw h) (weaken-scheme (ctxWk-keep-extend cw (El s u)) r)

-- Only occurrences of type variables constrain this substitution.
@0 Images : (σ : α ⇒ β) → Context α → Context β → Set
Images σ Γ Δ = ∀ i → lookupVar Γ i ≡ set₀ → Scheme Δ (El levelSort (substTerm σ (TVar i)))

private
  @0 reflect-set : ∀ {p : α ⊆ β} {a : Type α} → weakenType p a ≡ set₀ → a ≡ set₀
  reflect-set {p = p} {a} e = just-inj (trans (sym (strengthenType-weaken-inv p a))
    (trans (cong (strengthenType p) e) (strengthenType-weaken-inv p set₀)))

opaque
  unfolding ScopeThings
  @0 lift : ∀ {σ : α ⇒ β} → Images σ Γ Δ →
    Images (liftBindSubst σ) (Γ , x ∶ a) (Δ , x ∶ substType σ a)
  lift {x = x} {a = a} {σ = σ} h (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) e =
    ref (cong (λ b → weakenType (subBindDrop {y = x} subRefl) (substType σ b))
      (reflect-set {p = subBindDrop {y = x} subRefl} {a} e))
  lift {Γ = Γ} {Δ = Δ} {x = x} {a = a} {σ} h (⟨ w ⟩ (Suc n ⟨ IsSuc k ⟩)) e =
    let j = n ⟨ k ⟩
        p = subBindDrop {y = x} subRefl
        old = reflect-set {p = p} {lookupVar Γ (⟨ w ⟩ j)}
          (trans (sym (inBindCase-there j _ _)) e)
        d = trans (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) σ) (TVar (⟨ x ⟩ inHere)) w j)
                  (lookupSubst-weaken-c (subBindDrop {y = x} subRefl) σ w j)
    in transport (λ t → Scheme (Δ , x ∶ substType σ a) (El levelSort t)) (sym d)
        (weaken-scheme (ctxWk-extend Δ (substType σ a)) (h (⟨ w ⟩ j) old))

  @0 single : ∀ {v} → (a ≡ set₀ → Scheme Γ (El levelSort v)) →
    Images (idSubst (singScope Γ) ▹ x ↦ v) (Γ , x ∶ a) Γ
  single {a = a} {x = x} h (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) e =
    h (reflect-set {p = subBindDrop {y = x} subRefl} {a} e)
  single {a = a} {Γ = Γ} {x = x} {v} h (⟨ w ⟩ (Suc n ⟨ IsSuc k ⟩)) e =
    let j = n ⟨ k ⟩
        p = subBindDrop {y = x} subRefl
        old = reflect-set {p = p} {lookupVar Γ (⟨ w ⟩ j)}
          (trans (sym (inBindCase-there j _ _)) e)
        d = trans (lookupSubst-cons-there-c {y = x} (idSubst (singScope Γ)) v w j)
                  (substTerm-id (singScope Γ) (TVar (⟨ w ⟩ j)))
    in transport (λ t → Scheme Γ (El levelSort t)) (sym d) (ref old)

@0 substitute : ∀ {σ : α ⇒ β} → Images σ Γ Δ → Scheme Γ a → Scheme Δ (substType σ a)
substitute {σ = σ} h (atom p) = atom (S.substitute σ p)
substitute h (ref {i = i} e) = h i e
substitute {Γ = Γ} {σ = σ} h (arr {x = x} {a = El s u} {b = El k v} p r)
  rewrite substSort-piSort {x = x} σ s k =
  arr (substitute {σ = σ} h p) (substitute {σ = liftBindSubst σ} (lift {Γ = Γ} {σ = σ} h) r)
