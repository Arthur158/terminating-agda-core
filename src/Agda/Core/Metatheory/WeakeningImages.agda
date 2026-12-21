{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Unification using (shrinkSubstToSubst; shrinkFromCut)
open import Agda.Core.Metatheory.CoreTypingMetatheory
  using (CtxWk; DirectTy; TyTerm-wk; just-inj; ctxWk-refl)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (CtxSubst; substWk; substLet; ctxWk-comp; inBindCase-there; substTerm-weaken-drop; substType-weaken-drop)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.ConversionSubst using (ctxSubst-from-wk)
open import Agda.Core.Metatheory.LocalSubstitution using (NeedsTerm; TyTerm-local)
import Agda.Core.Metatheory.ImageEnvironment as IE
import Agda.Core.Metatheory.PersistentTyping as P

module Agda.Core.Metatheory.WeakeningImages
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β γ : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u : Term α
  @0 a : Type α

-- Exactly the stability needed for one variable of CtxSubst.
record Stable (Γ : Context α) (u : Term α) (a : Type α) : Set where
  constructor stable
  field
    @0 under : ∀ {@0 β} {p : α ⊆ β} {Δ : Context β} →
      CtxWk p Γ Δ → Δ ⊢ weakenTerm p u ∶ weakenType p a
open Stable public

@0 direct : (t : Γ ⊢ u ∶ a) → DirectTy t → Stable Γ u a
under (direct t h) cw = TyTerm-wk cw t h

@0 now : Stable Γ u a → Γ ⊢ u ∶ a
now {Γ = Γ} {u} {a} h =
  transport (λ v → Γ ⊢ v ∶ a) (weakenTerm-id u)
    (transport (λ b → Γ ⊢ _ ∶ b) (weakenType-id a) (under h (ctxWk-refl Γ)))

@0 push : ∀ {p : α ⊆ β} → CtxWk p Γ Δ → Stable Γ u a →
  Stable Δ (weakenTerm p u) (weakenType p a)
under (push {u = u} {a} {p} cw h) {p = q} cw'
  rewrite weakenTerm-comp p q u | weakenType-comp p q a = under h (ctxWk-comp cw cw')

-- Restrict instantiation to renamings. No arbitrary substitution
-- principle for conversion or unification is required.
@0 rename : (∀ {@0 β} {p : α ⊆ β} {Δ : Context β} → CtxWk p Γ Δ →
  Δ ⊢ substTerm (subToSubst (singScope Γ) p) u ∶ substType (subToSubst (singScope Γ) p) a)
  → Stable Γ u a
under (rename {Γ = Γ} {u} {a} h) {p = p} {Δ} cw =
  transport (λ v → Δ ⊢ v ∶ _) (substTerm-subToSubst (singScope Γ) p u)
    (transport (λ b → Δ ⊢ _ ∶ b)
      (substType-subToSubst-gen (lookup-subToSubst (singScope Γ) p) a) (h cw))

@0 persistent : P.Valid Γ (P.has u a) → Stable Γ u a
persistent h = rename (λ cw → P.later h (ctxSubst-from-wk cw))

@0 local : (t : Γ ⊢ u ∶ a) →
  (∀ {@0 β} {p : α ⊆ β} {Δ : Context β} → CtxWk p Γ Δ →
    NeedsTerm (subToSubst (singScope Γ) p) Δ t) → Stable Γ u a
local t h = rename (λ cw → TyTerm-local (ctxSubst-from-wk cw) t (h cw))

private
  module E = IE.For Stable (λ i → direct (TyTVar {x = i}) tt) push

-- Recover the stable image of any variable of an existing substitution.
@0 entries : ∀ {σ : α ⇒ β} → CtxSubst σ Γ Δ → ∀ {@0 w} (k : w ∈ α) →
  Stable Δ (lookupSubst σ w k) (substType σ (lookupVar Γ (⟨ w ⟩ k)))
under (entries cs k) cw = substWk cs cw k

private

  -- The old definitions are the same under either kind of binder.
  @0 older : ∀ {σ : α ⇒ β} {x w} {v : Term β} {p : β ⊆ γ} {Θ : Context γ} →
    CtxSubst σ Γ Δ → CtxWk p Δ Θ → (k : w ∈ α) (body : Term (α ▸ x)) →
    fmap {{iFunctorMaybe}} (weakenTerm (subBindDrop {y = x} subRefl)) (lookupLet Γ k) ≡ Just body →
    let t = weakenTerm p (lookupSubst (σ ▹ x ↦ v) w (inThere k))
        b = weakenTerm p (substTerm (σ ▹ x ↦ v) body)
    in Either (t ≡ b) (Σ[ j ∈ (w ∈ γ) ] Σ (t ≡ TVar (⟨ w ⟩ j)) (λ _ → lookupLet Θ j ≡ Just b))
  older {Γ = Γ} {σ = σ} {x} {w} {v} cs cw k body eq with lookupLet Γ k in e
  ... | Nothing = case eq of λ ()
  ... | Just b with just-inj eq
  ...   | refl rewrite lookupSubst-cons-there-c {y = x} σ v w k
                     | substTerm-weaken-drop {x = x} σ v b = substLet cs cw k b e

opaque
  unfolding ScopeThings
  -- Conversely, any extension already entails stability for the new entry.
  @0 newest : ∀ {σ : α ⇒ β} {x v} →
    CtxSubst (σ ▹ x ↦ v) (Γ , x ∶ a) Δ → Stable Δ v (substType σ a)
  newest {a = a} {Δ = Δ} {σ} {x} {v} cs =
    transport (Stable Δ v) (substType-weaken-drop {x = x} σ v a) (entries cs inHere)

  @0 extend : ∀ {σ : α ⇒ β} {x v} → CtxSubst σ Γ Δ → Stable Δ v (substType σ a) →
    CtxSubst (σ ▹ x ↦ v) (Γ , x ∶ a) Δ
  substWk (extend {Γ = Γ} {a = a} cs h) cw k = under (E.extend {Γ = Γ} {a = a} (entries cs) h k) cw
  substLet (extend cs h) cw (Zero ⟨ IsZero refl ⟩) body ()
  substLet (extend {Γ = Γ} {x = x} {v} cs h) cw (Suc n ⟨ IsSuc k ⟩) body eq =
    older {x = x} {v = v} cs cw (n ⟨ k ⟩) body
      (trans (sym (inBindCase-there (n ⟨ k ⟩)
        (λ j → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ j) (λ _ → Nothing))) eq)

  @0 define : ∀ {σ : α ⇒ β} {x} → CtxSubst σ Γ Δ → Stable Δ (substTerm σ u) (substType σ a) →
    CtxSubst (σ ▹ x ↦ substTerm σ u) (CtxLet Γ x u a) Δ
  substWk (define {Γ = Γ} {a = a} cs h) cw k = under (E.extend {Γ = Γ} {a = a} (entries cs) h k) cw
  substLet (define {u = u} {σ = σ} {x} cs h) {p = p} cw (Zero ⟨ IsZero refl ⟩) body eq =
    Left (cong (weakenTerm p) (trans (sym (substTerm-weaken-drop {x = x} σ (substTerm σ u) u))
      (cong (substTerm (σ ▹ x ↦ substTerm σ u)) (just-inj eq))))
  substLet (define {Γ = Γ} {u = u} {σ = σ} {x} cs h) cw (Suc n ⟨ IsSuc k ⟩) body eq =
    older {x = x} {v = substTerm σ u} cs cw (n ⟨ k ⟩) body
      (trans (sym (inBindCase-there (n ⟨ k ⟩)
        (λ j → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ j)
        (λ _ → Just (weakenTerm (subBindDrop subRefl) u)))) eq)

@0 define-as : ∀ {σ : α ⇒ β} {x v} → CtxSubst σ Γ Δ → v ≡ substTerm σ u →
  Stable Δ v (substType σ a) → CtxSubst (σ ▹ x ↦ v) (CtxLet Γ x u a) Δ
define-as cs refl h = define cs h

-- A trace solving the newest variable reads back a scope-polymorphic solution
-- independently of the size and contents of the ambient context.
opaque
  unfolding ScopeThings cut shrinkFromCut
  @0 solved-top : ∀ {@0 x : Name} (r : Singleton (α ▸ x)) (v : ∀ {@0 β} → Term β) →
    lookupSubst (shrinkSubstToSubst (shrinkFromCut r inHere v)) x inHere ≡ v
  solved-top (sing _) v = refl
