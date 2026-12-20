{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.PolyResidual using (Stable; start-stable)
open import Agda.Core.Metatheory.PolyChecking
open import Agda.Core.Metatheory.PolyFamilies using (Poly; valid; original; arr; sort-of)
open import Agda.Core.Metatheory.PolySubstitution using (wk-level; wk-poly)
open import Agda.Core.Metatheory.LevelFamilies using (typed; index)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.CoreTypingMetatheory using
  (wkVar; ctxWk-keep-let; weaken-sortType; ctxWk-keep-extend; weakenType-substTop; weakenSort-piSort)
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.IntrinsicDepth as H
import Agda.Core.Metatheory.CheckerCoverage as C

module Agda.Core.Metatheory.PolyMobility
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α
  @0 n : Nat

@0 mobile-code : Code Γ v a → Mobile Γ v a
mobile-code (as-level h) cw = typed (wk-level cw h)
mobile-code (as-type {l = l} {u} h) {Δ = Δ} {p} cw =
  let f = weakened cw h
  in fst (snd f) , formation {a = weakenType p (El (STyp l) u)} f

@0 stable-app : ∀ {Γ : Context α} {x q a s u v n} {b : Type (α ▸ x)} →
  Stable Γ (substTop (singScope Γ) v b) n → Mobile Γ u (El s (TPi q x a b)) →
  Mobile Γ v a → Mobile Γ (TApp u v) (substTop (singScope Γ) v b)
stable-app {Γ = Γ} {x} {v = v} {b = b} h f g {Δ = Δ} {p} cw =
  let t , ht = f cw
      d , hd = g cw
      k , c = C.join t d ht hd
      e = weakenType-substTop {x = x} p (singScope Γ) (singScope Δ) v b
      w = transport (I.Formed Δ) e (valid (h cw))
  in transport (λ a → Δ ⊢ⁱ _ ∶ a) (sym e) (TyApp t d , C.attach (TyApp t d) w k c)

@0 mobile-app : ∀ {Γ : Context α} {x q a s u v n} {b : Type (α ▸ x)} →
  Poly Γ (substTop (singScope Γ) v b) n → Mobile Γ u (El s (TPi q x a b)) →
  Mobile Γ v a → Mobile Γ (TApp u v) (substTop (singScope Γ) v b)
mobile-app p = stable-app (start-stable p)

-- Rebuild a certified typing after any context weakening. This proof
-- uses body syntax alone, independently of any successful worker run.
@0 mobile : Body Γ u a n → Mobile Γ u a
mobile (use {i = ⟨ w ⟩ k} h) {Δ = Δ} {p} cw =
  let e = wkVar cw k
  in transport (λ a → Δ ⊢ⁱ TVar (⟨ w ⟩ coerce p k) ∶ a) e
    (I.variable-at _ (transport (I.Formed Δ) (sym e) (weakened cw h)))
mobile (lam {x = x} {q} {a = El s t} {b = El k v} h r) {Δ = Δ} {p} cw
  rewrite weakenSort-piSort {x = x} p s k =
  let d , n , z = mobile r (ctxWk-keep-extend cw (El s t))
      a′ = wk-poly cw h
      i , w = original a′
      l , e , f = H.merge i n
      b′ = wk-poly (ctxWk-keep-extend cw (El s t)) (shape r)
  in TyLam d , C.attach (TyLam d) (original (arr a′ b′)) l
    (H.form e Δ (weakenType p (El s t)) w , H.inspect f d z)
mobile (annotated-body {a = a} t) {Δ = Δ} {p} cw =
  let h = wk-poly cw (shape t)
      f = original h
  in I.annotate (typed (index (sort-of h))) (fst (snd f) , formation {a = weakenType p a} f) (mobile t cw)
mobile (app f t h) = mobile-app h (mobile f) (mobile t)
mobile t@(call-code f p) = mobile-app (shape t) (mobile f) (mobile-code p)

@0 mobile-type : Poly Γ a n → Mobile Γ (unType a) (sortType (typeSort a))
mobile-type {a = El s u} h {Δ = Δ} {p} cw =
  let f = weakened cw h
  in transport (λ a → Δ ⊢ⁱ weakenTerm p u ∶ a) (sym (weaken-sortType p s))
    (fst (snd f) , formation {a = weakenType p (El s u)} f)

-- Keep the let entry when weakening the body, then commute weakening
-- through the substitution that removes that entry from the result.
@0 stable-let : ∀ {Γ : Context α} {x u a n} {v : Term (α ▸ x)} {b : Type (α ▸ x)} →
  Stable Γ (substTop (singScope Γ) u b) n → Mobile Γ u a → Mobile (CtxLet Γ x u a) v b →
  Mobile Γ (TLet x u v) (substTop (singScope Γ) u b)
stable-let {Γ = Γ} {x} {u} {a} {b = b} h mob r {Δ = Δ} {p} cw =
  let t , ht = mob cw
      d , hd = r (ctxWk-keep-let cw u a)
      k , c = C.join t d ht hd
      e = weakenType-substTop {x = x} p (singScope Γ) (singScope Δ) u b
      w = transport (I.Formed Δ) e (valid (h cw))
  in transport (λ a → Δ ⊢ⁱ _ ∶ a) (sym e) (TyLet t d , C.attach (TyLet t d) w k c)

@0 mobile-let : ∀ {Γ : Context α} {x u a n} {v : Term (α ▸ x)} {b : Type (α ▸ x)} →
  Poly Γ (substTop (singScope Γ) u b) n → Mobile Γ u a → Mobile (CtxLet Γ x u a) v b →
  Mobile Γ (TLet x u v) (substTop (singScope Γ) u b)
mobile-let p = stable-let (start-stable p)
