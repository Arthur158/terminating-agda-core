{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.PolyFamilies using (Poly; lev; set-at; ref; arr)
open import Agda.Core.Metatheory.LevelFamilies using
  (Slot; top; local; skip; skip-let; slot-type; Expr; var; z; up; mx)
open import Agda.Core.Metatheory.TypeSchemes using (pi)
open import Agda.Core.Metatheory.CoreTypingMetatheory using
  (CtxWk; wkVar; ctxWk-keep-extend; ctxWk-extend; ctxWk-let; just-inj; weakenSort-piSort)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (strengthenType-weaken-inv; strengthenSort-weaken-inv)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subBindDrop-subRefl)

module Agda.Core.Metatheory.PolyStrengthening
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 a : Type α
  @0 n : Nat

@0 cancel : (p : α ⊆ β) {a b : Type α} → weakenType p a ≡ weakenType p b → a ≡ b
cancel p {a} {b} e = just-inj (trans (sym (strengthenType-weaken-inv p a))
  (trans (cong (strengthenType p) e) (strengthenType-weaken-inv p b)))

-- Slot records the path through the context. Rebuild that path from
-- lookup so that arbitrary embeddings can be reflected, including lets.
opaque
  unfolding ScopeThings
  @0 locate : (Γ : Context α) (i : NameIn α) → lookupVar Γ i ≡ levelType → Slot Γ i
  locate CtxEmpty (⟨ _ ⟩ (_ ⟨ () ⟩)) e
  locate (CtxExtend Γ x a) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) e =
    transport (λ b → Slot (CtxExtend Γ x b) (⟨ x ⟩ inHere))
      (sym (cancel (subBindDrop {y = x} subRefl) {a} {levelType} e)) top
  locate (CtxLet Γ x u a) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) e =
    transport (λ b → Slot (CtxLet Γ x u b) (⟨ x ⟩ inHere))
      (sym (cancel (subBindDrop {y = x} subRefl) {a} {levelType} e)) local
  locate (CtxExtend Γ x a) (⟨ w ⟩ (Suc n ⟨ IsSuc k ⟩)) e =
    let j = n ⟨ k ⟩
        p = subBindDrop {y = x} subRefl
        eq = coerce-subBindDrop-subRefl {y = x} j
        old = trans (sym (wkVar (ctxWk-extend {x = x} Γ a) j))
          (trans (cong (λ i → lookupVar (CtxExtend Γ x a) (⟨ w ⟩ i)) eq) e)
    in transport (λ i → Slot (CtxExtend Γ x a) (⟨ w ⟩ i)) eq
      (skip (locate Γ (⟨ w ⟩ j) (cancel p {b = levelType} old)))
  locate (CtxLet Γ x u a) (⟨ w ⟩ (Suc n ⟨ IsSuc k ⟩)) e =
    let j = n ⟨ k ⟩
        p = subBindDrop {y = x} subRefl
        eq = coerce-subBindDrop-subRefl {y = x} j
        old = trans (sym (wkVar (ctxWk-let {x = x} Γ u a) j))
          (trans (cong (λ i → lookupVar (CtxLet Γ x u a) (⟨ w ⟩ i)) eq) e)
    in transport (λ i → Slot (CtxLet Γ x u a) (⟨ w ⟩ i)) eq
      (skip-let (locate Γ (⟨ w ⟩ j) (cancel p {b = levelType} old)))

@0 lower-level : ∀ {p : α ⊆ β} → CtxWk p Γ Δ → (u : Term α) → Expr Δ (weakenTerm p u) → Expr Γ u
lower-level {Γ = Γ} {p = p} cw (TVar (⟨ w ⟩ k)) (var s) =
  var (locate Γ _ (cancel p {b = levelType} (trans (sym (wkVar cw k)) (slot-type s))))
lower-level cw TLZero z = z
lower-level cw (TLSuc l) (up h) = up (lower-level cw l h)
lower-level cw (TLMax l k) (mx h r) = mx (lower-level cw l h) (lower-level cw k r)

private
  @0 align : ∀ {p : α ⊆ β} {s k : Sort α} {u} →
    weakenSort p s ≡ weakenSort p k → Poly Γ (El k u) n → Poly Γ (El s u) n
  align {Γ = Γ} {n} {p} {s} {k} {u} e =
    transport (λ j → Poly Γ (El j u) n)
      (just-inj (trans (sym (strengthenSort-weaken-inv p k))
        (trans (cong (strengthenSort p) (sym e)) (strengthenSort-weaken-inv p s))))

-- The input type specifies the preimage. Inspect the term first, then
-- recover the stored sort by injectivity rather than assuming it canonical.
@0 reflect-poly : ∀ {p : α ⊆ β} → CtxWk p Γ Δ → (a : Type α) →
  Poly Δ (weakenType p a) n → Poly Γ a n
reflect-poly {Γ = Γ} {Δ} {p = p} cw (El s TLevel) h = go h refl
  where
  @0 go : ∀ {k j} → Poly Δ (El k TLevel) j → weakenSort p s ≡ k → Poly Γ (El s TLevel) j
  go lev e = align {p = p} e lev
reflect-poly {p = p} cw (El (STyp l) (TVar (⟨ w ⟩ k))) (ref h e) =
  ref (lower-level cw l h) (cancel p {b = sortType (STyp l)} (trans (sym (wkVar cw k)) e))
reflect-poly {Γ = Γ} {Δ} {p = p} cw (El s (TSort (STyp l))) h = go h refl
  where
  @0 go : ∀ {k j} → Poly Δ (El k (TSort (STyp (weakenTerm p l)))) j →
    weakenSort p s ≡ k → Poly Γ (El s (TSort (STyp l))) j
  go (set-at r) e = align {p = p} e (set-at (lower-level cw l r))
reflect-poly {Γ = Γ} {Δ} {p = p} cw (El s (TPi q x a@(El k t) b@(El l v))) h = go h refl
  where
  @0 go : ∀ {j m} → Poly Δ (El j (TPi q x (weakenType p a) (weakenType (subBindKeep p) b))) m →
    weakenSort p s ≡ j → Poly Γ (El s (TPi q x a b)) m
  go (arr d r) e = align {p = p} (trans e (sym (weakenSort-piSort {x = x} p k l)))
    (arr (reflect-poly cw a d) (reflect-poly (ctxWk-keep-extend cw a) b r))
