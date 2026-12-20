{-# OPTIONS --erasure #-}

-- Environments contain recursively checked images, including all
-- dependent parameter spines. No equality on raw proofs is required.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk; wkVar)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-weaken-drop; inBindCase-there)
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.IntrinsicSubstitution
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β γ : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u v : Term α
  @0 a b : Type α

@0 Formed : (Γ : Context α) → Type α → Set
Formed Γ a = Σ[ n ∈ Nat ] Form n Γ a

@0 formed : Γ ⊢ⁱ u ∶ a → Formed Γ a
formed (_ , suc n , w , _) = n , w

@0 cast : Γ ⊢ⁱ u ∶ a → Γ ⊢ a ≅ᵀ b → Formed Γ b → Γ ⊢ⁱ u ∶ b
cast {Γ = Γ} {b = b} (d , n , p) cv (m , w) with H.merge n m
... | k , l , r = TyConv d cv , suc k , H.form r Γ b w , H.inspect l d p

@0 zero-level : Γ ⊢ⁱ TLZero ∶ levelType
zero-level = TyLZero , 1 , (TyLevel , tt) , tt

@0 successor : Γ ⊢ⁱ u ∶ levelType → Γ ⊢ⁱ TLSuc u ∶ levelType
successor (d , n , p) = TyLSuc d , suc n , (TyLevel , tt) , p

@0 maximum-level : Γ ⊢ⁱ u ∶ levelType → Γ ⊢ⁱ v ∶ levelType → Γ ⊢ⁱ TLMax u v ∶ levelType
maximum-level (d , n , p) (e , m , q) with H.merge n m
... | k , l , r = TyLMax d e , suc k , (TyLevel , tt) , H.inspect l d p , H.inspect r e q

@0 variable-at : ∀ {Γ : Context α} (x : NameIn α)
  → Formed Γ (lookupVar Γ x) → Γ ⊢ⁱ TVar x ∶ lookupVar Γ x
variable-at x (n , w) = TyTVar , suc n , w , tt

@0 Images : (σ : α ⇒ β) → Context α → Context β → Set
Images {α = α} σ Γ Δ = ∀ {@0 w} (k : w ∈ α) →
  Δ ⊢ⁱ lookupSubst σ w k ∶ substType σ (lookupVar Γ (⟨ w ⟩ k))

-- The universal quantifier is stronger than ordinary let substitution.
-- Bodies that rely on a let equation need a restricted environment.
@0 Stable : (Γ : Context α) → Term α → Type α → Set
Stable {α = α} Γ u a = ∀ {@0 β} {σ : α ⇒ β} {Δ : Context β} →
  Images σ Γ Δ → Δ ⊢ⁱ substTerm σ u ∶ substType σ a

@0 var-stable : ∀ {Γ : Context α} (x : NameIn α) → Stable Γ (TVar x) (lookupVar Γ x)
var-stable (⟨ w ⟩ k) e = e k

@0 successor-stable : Stable Γ u levelType → Stable Γ (TLSuc u) levelType
successor-stable p e = successor (p e)

@0 max-stable : Stable Γ u levelType → Stable Γ v levelType → Stable Γ (TLMax u v) levelType
max-stable p q e = maximum-level (p e) (q e)

@0 ContextOK : Context α → Set
ContextOK {α = α} Γ = (x : NameIn α) → Formed Γ (lookupVar Γ x)

@0 identity : (Γ : Context α) → ContextOK Γ → Images (idSubst (singScope Γ)) Γ Γ
identity Γ ok {w} k rewrite substTerm-id (singScope Γ) (TVar (⟨ w ⟩ k))
  | substType-id (singScope Γ) (lookupVar Γ (⟨ w ⟩ k)) = variable-at _ (ok _)

@0 now : ContextOK Γ → Stable Γ u a → Γ ⊢ⁱ u ∶ a
now {Γ = Γ} {u} {a} ok p = transport (λ v → Γ ⊢ⁱ v ∶ a) (substTerm-id (singScope Γ) u)
  (transport (λ b → Γ ⊢ⁱ substTerm (idSubst (singScope Γ)) u ∶ b)
    (substType-id (singScope Γ) a) (p (identity Γ ok)))

@0 weakening : ∀ {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
  → CtxWk p Γ Δ → ContextOK Δ → Images (subToSubst (singScope Γ) p) Γ Δ
weakening {p = p} {Γ} {Δ} cw ok {w} k
  rewrite lookup-subToSubst (singScope Γ) p w k
  = transport (λ z → Δ ⊢ⁱ TVar (⟨ w ⟩ coerce p k) ∶ z)
      (trans (wkVar cw k) (sym (substType-subToSubst-gen
        {σ = subToSubst (singScope Γ) p} {p = p} (lookup-subToSubst (singScope Γ) p) (lookupVar Γ (⟨ w ⟩ k)))))
      (variable-at _ (ok _))

@0 weaken-intrinsic : ∀ {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {u a}
  → CtxWk p Γ Δ → ContextOK Δ → Stable Γ u a → Δ ⊢ⁱ weakenTerm p u ∶ weakenType p a
weaken-intrinsic {p = p} {Γ} {Δ} {u} {a} cw ok h =
  let r = singScope Γ
  in transport (λ v → Δ ⊢ⁱ v ∶ weakenType p a) (substTerm-subToSubst r p u)
    (transport (λ z → Δ ⊢ⁱ substTerm (subToSubst r p) u ∶ z)
      (substType-subToSubst-gen (lookup-subToSubst r p) a)
      (h (weakening cw ok)))

private
  @0 move : ∀ {Γ : Context α} {u v a b} → u ≡ v → a ≡ b → Γ ⊢ⁱ u ∶ a → Γ ⊢ⁱ v ∶ b
  move refl refl p = p

opaque
  unfolding ScopeThings
  @0 empty : Images SNil CtxEmpty Δ
  empty (_ ⟨ () ⟩)

  @0 extend : ∀ {@0 x} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u : Term β} {a : Type α}
    → Images σ Γ Δ → Δ ⊢ⁱ u ∶ substType σ a → Images (σ ▹ x ↦ u) (Γ , x ∶ a) Δ
  extend {x = x} {σ} {Γ} {Δ} {u} {a} h t (Zero ⟨ IsZero refl ⟩) =
    move refl (sym (substType-weaken-drop {x = x} σ u a)) t
  extend {x = x} {σ} {Γ} {Δ} {u} {a} h t {w} (Suc n ⟨ IsSuc k ⟩) =
    move (sym (lookupSubst-cons-there-c {y = x} σ u w (n ⟨ k ⟩)))
      (trans (sym (substType-weaken-drop {x = x} σ u (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
             (cong (substType (σ ▹ x ↦ u)) (sym (inBindCase-there (n ⟨ k ⟩) _ _))))
      (h (n ⟨ k ⟩))

  @0 let-image : ∀ {@0 x} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u : Term β} {a : Type α} {v : Term α}
    → Images σ Γ Δ → Δ ⊢ⁱ u ∶ substType σ a → Images (σ ▹ x ↦ u) (CtxLet Γ x v a) Δ
  let-image {x = x} {σ} {Γ} {Δ} {u} {a} h t (Zero ⟨ IsZero refl ⟩) =
    move refl (sym (substType-weaken-drop {x = x} σ u a)) t
  let-image {x = x} {σ} {Γ} {Δ} {u} {a} h t {w} (Suc n ⟨ IsSuc k ⟩) =
    move (sym (lookupSubst-cons-there-c {y = x} σ u w (n ⟨ k ⟩)))
      (trans (sym (substType-weaken-drop {x = x} σ u (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
             (cong (substType (σ ▹ x ↦ u)) (sym (inBindCase-there (n ⟨ k ⟩) _ _))))
      (h (n ⟨ k ⟩))

-- Specialize an open body without replaying the checker. The argument
-- has to be certified at the substituted domain, not the source domain.
@0 beta : ∀ {@0 x} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
  {a : Type α} {body : Term (α ▸ x)} {b : Type (α ▸ x)} {v : Term β}
  → Images σ Γ Δ → Δ ⊢ⁱ v ∶ substType σ a → Stable (Γ , x ∶ a) body b
  → Δ ⊢ⁱ substTerm (σ ▹ x ↦ v) body ∶ substType (σ ▹ x ↦ v) b
beta {x = x} {σ} {Γ} {Δ} {a} h t body = body (extend {x = x} {σ} {Γ} {Δ} {a = a} h t)

@0 zeta : ∀ {@0 x} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
  {a : Type α} {body : Term (α ▸ x)} {b : Type (α ▸ x)} {v : Term α}
  → Images σ Γ Δ → Δ ⊢ⁱ substTerm σ v ∶ substType σ a → Stable (CtxLet Γ x v a) body b
  → Δ ⊢ⁱ substTerm (σ ▹ x ↦ substTerm σ v) body ∶ substType (σ ▹ x ↦ substTerm σ v) b
zeta {x = x} {σ} {Γ} {Δ} {a} {v = v} h t body =
  body (let-image {x = x} {σ} {Γ} {Δ} {a = a} {v = v} h t)

@0 compose : ∀ {σ : α ⇒ β} {τ : β ⇒ γ} {Γ : Context α} {Δ : Context β} {Θ : Context γ}
  → (∀ {@0 w} (k : w ∈ α) → Stable Δ (lookupSubst σ w k) (substType σ (lookupVar Γ (⟨ w ⟩ k))))
  → Images τ Δ Θ → Images (composeSubst σ τ) Γ Θ
compose {σ = σ} {τ} {Γ} p e {w} k = move (sym (lookup-composeSubst σ τ w k))
  (substType-comp σ τ (lookupVar Γ (⟨ w ⟩ k))) (p k e)

@0 specialize : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u a}
  → (∀ {@0 w} (k : w ∈ α) → Stable Δ (lookupSubst σ w k) (substType σ (lookupVar Γ (⟨ w ⟩ k))))
  → Stable Γ u a → Stable Δ (substTerm σ u) (substType σ a)
specialize {σ = σ} {Γ} {Δ} {u} {a} p h {σ = τ} e =
  move (sym (substTerm-comp σ τ u)) (sym (substType-comp σ τ a))
    (h (compose {σ = σ} {τ} {Γ} {Δ} p e))

private
  @0 more : ∀ n → H.Fits n (suc n)
  more zero = H.start
  more (suc n) = H.next (more n)

-- A dependent result type. Its two universe levels are themselves
-- certified at the same depth as the term's premises.
@0 set-at : Γ ⊢ⁱ u ∶ levelType → Γ ⊢ⁱ TSort (STyp u) ∶ sortType (STyp (TLSuc u))
set-at (d , n , p) =
  let q = H.inspect (more n) d p
      r = H.inspect (more (suc n)) d q
  in TyType d , suc (suc (suc n)) ,
     (TyType (TyLSuc d) , ((TyLevel , tt) , q) ,
       (TyLSuc (TyLSuc d) , (TyLevel , tt) , (TyLevel , tt) , p) ,
       (TyLSuc d , (TyLevel , tt) , q)) , r

@0 set-stable : Stable Γ u levelType → Stable Γ (TSort (STyp u)) (sortType (STyp (TLSuc u)))
set-stable p e = set-at (p e)

@0 annotate : Γ ⊢ⁱ annotationLevel (typeSort a) ∶ levelType → Γ ⊢ⁱ unType a ∶ sortType (typeSort a) → Γ ⊢ⁱ u ∶ a → Γ ⊢ⁱ TAnn u a ∶ a
annotate {Γ = Γ} {a = a} (dl , j , z) (w , n , h) (d , suc m , wf , c) with H.merge j n
... | i , f , g with H.merge i (suc m)
... | suc k , l , H.next r = TyAnn dl w d , suc (suc k) ,
  H.form (more k) Γ a (H.form r Γ a wf) , H.inspect l dl (H.inspect f dl z) ,
  H.inspect l w (H.inspect g w h) , H.inspect (H.next r) d (wf , c)
