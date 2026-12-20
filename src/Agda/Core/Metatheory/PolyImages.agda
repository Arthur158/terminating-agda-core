{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk; wkVar; ctxWk-refl; ctxWk-extend)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ctxWk-comp; substTerm-weaken-drop; substType-weaken-drop; inBindCase-there)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (weakenTerm-comp; weakenType-comp; weakenTerm-id; weakenType-id; substTerm-id; substType-id;
   weakenTerm-subst; weakenType-subst; lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type; sort-formed)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile)
open import Agda.Core.Metatheory.LevelFamilies using (Slot; slot-type)
import Agda.Core.Metatheory.ComputedFamilies as F
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.PolyImages
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u l : Term α
  @0 a : Type α
  @0 x : Name

-- This is only the evidence needed to form types. Argument typing is
-- checked separately. In particular a type image needs formation at
-- precisely the substituted universe, including the boundary evidence.
@0 Meaning : (Γ : Context α) → Term α → Type α → Set
Meaning Γ u a =
  (a ≡ levelType → Γ ⊢ⁱ u ∶ levelType) ×
  (∀ l → a ≡ sortType (STyp l) → Γ ⊢ⁱ l ∶ levelType → I.Formed Γ (El (STyp l) u))

@0 Image : (Γ : Context α) → Term α → Type α → Set
Image {α} Γ u a = ∀ {@0 β} {Δ : Context β} {p : α ⊆ β} →
  CtxWk p Γ Δ → Meaning Δ (weakenTerm p u) (weakenType p a)

@0 here : Image Γ u a → Meaning Γ u a
here {Γ = Γ} {u} {a} h = transport (Meaning Γ u) (weakenType-id a)
  (transport (λ v → Meaning Γ v (weakenType subRefl a)) (weakenTerm-id u) (h (ctxWk-refl Γ)))

@0 level : Mobile Γ u levelType → Image Γ u levelType
level h cw = (λ _ → h cw) , (λ l ())

@0 type-image : (∀ {@0 β} {Δ : Context β} {p : α ⊆ β} → CtxWk p Γ Δ →
  I.Formed Δ (weakenType p (El (STyp l) u))) → Image Γ u (sortType (STyp l))
type-image h cw = (λ ()) , (λ where _ refl _ → h cw)

@0 variable′ : ∀ {Γ : Context α} i → Image Γ (TVar i) (lookupVar Γ i)
variable′ (⟨ w ⟩ k) {Δ = Δ} {p} cw = lo , hi
  where
  i = ⟨ w ⟩ coerce p k
  @0 lo : _ ≡ levelType → Δ ⊢ⁱ TVar i ∶ levelType
  lo e = let t = trans (wkVar cw k) e
    in transport (λ a → Δ ⊢ⁱ TVar i ∶ a) t (I.variable-at i (transport (I.Formed Δ) (sym t) level-type))
  @0 hi : ∀ l → _ ≡ sortType (STyp l) → Δ ⊢ⁱ l ∶ levelType → I.Formed Δ (El (STyp l) (TVar i))
  hi l e (d , n , h) =
    let t = trans (wkVar cw k) e
        f = transport (I.Formed Δ) (sym t) (sort-formed {s = STyp l} (n , d , h))
        b , j , r = transport (λ a → Δ ⊢ⁱ TVar i ∶ a) t (I.variable-at i f)
    in j , b , r

@0 push : ∀ {p : α ⊆ β} → CtxWk p Γ Δ → Image Γ u a → Image Δ (weakenTerm p u) (weakenType p a)
push {u = u} {a} {p} cw h {Δ = Θ} {q} dw =
  transport (Meaning Θ _) (sym (weakenType-comp p q a))
    (transport (λ t → Meaning Θ t _) (sym (weakenTerm-comp p q u)) (h (ctxWk-comp cw dw)))

@0 Env : (σ : α ⇒ β) → Context α → Context β → Set
Env {α} σ Γ Δ = ∀ {@0 w} (k : w ∈ α) →
  Image Δ (lookupSubst σ w k) (substType σ (lookupVar Γ (⟨ w ⟩ k)))

@0 levels : ∀ {σ : α ⇒ β} → Env σ Γ Δ → F.Env σ Γ Δ
levels {σ = σ} h {⟨ w ⟩ k} s {p = p} cw =
  fst (h k cw) (cong (λ b → weakenType p (substType σ b)) (slot-type s))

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
