{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.SimpleFormation
open import Agda.Core.Metatheory.CoreTypingMetatheory using
  (CtxWk; wkVar; ctxWk-keep-extend; ctxWk-keep-let; ConvType-wk; weaken-getType;
   weakenType-substTop; weakenSort-piSort; weaken-sortType)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (variable-at; annotate)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.SimpleWeakening
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- Existential evidence after weakening suffices. The exact worker
-- certificate in the original context is kept separately.
@0 Mobile : (Γ : Context α) → Term α → Type α → Set
Mobile {α} Γ u a = ∀ {@0 β} {Δ : Context β} {p : α ⊆ β} →
  CtxWk p Γ Δ → Δ ⊢ⁱ weakenTerm p u ∶ weakenType p a

@0 cast : Γ ⊢ a ≅ᵀ b → Simple b → Mobile Γ u a → Mobile Γ u b
cast cv h mob {p = p} cw = I.cast (mob cw) (ConvType-wk cw cv) (formed (wk-simple p h))

@0 variable′ : ∀ {Γ : Context α} (x : NameIn α) →
  Simple (lookupVar Γ x) → Mobile Γ (TVar x) (lookupVar Γ x)
variable′ (⟨ w ⟩ k) h {Δ = Δ} {p} cw =
  let e = wkVar cw k
  in transport (λ a → Δ ⊢ⁱ TVar (⟨ w ⟩ coerce p k) ∶ a) e
    (variable-at _ (transport (I.Formed Δ) (sym e) (formed (wk-simple p h))))

private open module @0 G = Globals globals

@0 global : ∀ {Γ : Context α} (f : NameIn defScope) →
  Simple {α} (getType sig f) → Mobile Γ (TDef f) (getType sig f)
global f h {Δ = Δ} {p} cw =
  let e = weaken-getType p f
  in transport (λ a → Δ ⊢ⁱ TDef f ∶ a) (sym e)
    (TyDef , C.attach TyDef (transport (I.Formed Δ) e (formed (wk-simple p h))) 0 tt)

@0 type-code : Simple a → Mobile Γ (unType a) (sortType (typeSort a))
type-code {a = El s u} h {Δ = Δ} {p} cw =
  let f = formed {Γ = Δ} (wk-simple p h)
  in transport (λ a → Δ ⊢ⁱ weakenTerm p u ∶ a) (sym (weaken-sortType p s))
    (fst (snd f) , formation {a = weakenType p (El s u)} f)

@0 annotation : Simple a → Mobile Γ u a → Mobile Γ (TAnn u a) a
annotation {a = a} h mob {Δ = Δ} {p = p} cw =
  let k = wk-simple p h
      f = formed {Γ = Δ} k
  in annotate (index (finite k)) (fst (snd f) , formation {a = weakenType p a} f) (mob cw)

@0 lambda : ∀ {Γ : Context α} {x q a} {u : Term (α ▸ x)} {b} →
  Simple a → Simple b → Mobile (Γ , x ∶ a) u b →
  Mobile Γ (TLam x u) (El (piSort (typeSort a) (typeSort b)) (TPi q x a b))
lambda {Γ = Γ} {x} {q} {a = El s t} {b = El k v} h j mob {Δ = Δ} {p} cw
  rewrite weakenSort-piSort {x = x} p s k =
  let d , n , r = mob (ctxWk-keep-extend cw (El s t))
      a′ = wk-simple p h
      i , w = formed {Γ = Δ} a′
      l , e , f = H.merge i n
  in TyLam d , C.attach (TyLam d) (formed (arr a′ (wk-simple (subBindKeep p) j))) l
    (H.form e Δ (weakenType p (El s t)) w , H.inspect f d r)

@0 apply : ∀ {Γ : Context α} {x q a s u v} {b : Type (α ▸ x)} →
  Simple (substTop (singScope Γ) v b) → Mobile Γ u (El s (TPi q x a b)) →
  Mobile Γ v a → Mobile Γ (TApp u v) (substTop (singScope Γ) v b)
apply {Γ = Γ} {x} {v = v} {b} h mob n {Δ = Δ} {p} cw =
  let t , ht = mob cw
      d , hd = n cw
      k , c = C.join t d ht hd
      e = weakenType-substTop {x = x} p (singScope Γ) (singScope Δ) v b
      w = transport (I.Formed Δ) e (formed (wk-simple p h))
  in transport (λ a → Δ ⊢ⁱ _ ∶ a) (sym e) (TyApp t d , C.attach (TyApp t d) w k c)

@0 let-in′ : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} {b : Type (α ▸ x)} →
  Simple (substTop (singScope Γ) u b) → Mobile Γ u a → Mobile (CtxLet Γ x u a) v b →
  Mobile Γ (TLet x u v) (substTop (singScope Γ) u b)
let-in′ {Γ = Γ} {x} {u} {a} {b = b} h mob n {Δ = Δ} {p} cw =
  let t , ht = mob cw
      d , hd = n (ctxWk-keep-let cw u a)
      k , c = C.join t d ht hd
      e = weakenType-substTop {x = x} p (singScope Γ) (singScope Δ) u b
      w = transport (I.Formed Δ) e (formed (wk-simple p h))
  in transport (λ a → Δ ⊢ⁱ _ ∶ a) (sym e) (TyLet t d , C.attach (TyLet t d) w k c)
