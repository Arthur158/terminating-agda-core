{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.ComputedSyntax using (same-sort)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.IntrinsicUniverses using (Kind; level-type; sort-formed)
open import Agda.Core.Metatheory.IntrinsicApplication using (Family)
open import Agda.Core.Metatheory.IntrinsicLets using (Stable)
open import Agda.Core.Metatheory.CoreSubjectReduction using (subst-sortType)

open import Agda.Core.Metatheory.SimpleWeakening using (Mobile)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (weaken-sortType; weakenSort-sucSort)
import Agda.Core.Metatheory.PolyImages as M

module Agda.Core.Metatheory.TypeReadback
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 s k : Sort α
  @0 u : Term α
  @0 a : Type α

-- Conversions may change the assigned type but leave the written sort
-- intact. Recover its levels from the original introduction.
@0 written : (d : Γ ⊢ TSort k ∶ a) → Certified d → Kind Γ k
written (TyConv t _) (suc n , _ , p) = written t (n , p)
written (TyType l) (suc n , _ , p) = n , l , p
written (TyProp l) (suc n , _ , p) = n , l , p
written (TySSet l) (suc n , _ , p) = n , l , p
written TyInf _ = 0 , tt
written TyPropInf _ = 0 , tt
written TySSetInf _ = 0 , tt

-- A stable typing of a written universe gives a family, even if its
-- assigned type is not the canonical successor.
@0 written-family : Stable Γ (TSort k) a → Family Γ (sortType k)
written-family {Γ = Γ} {k} h {σ = σ} {Δ} e =
  let d , p = h e
  in transport (Formed Δ) (sym (subst-sortType σ k))
       (sort-formed {s = substSort σ k} (written d p))

@0 Aligned : Boundary α → Set
Aligned (universe s k) = s ≡ sucSort k
Aligned _ = ⊤

private
  @0 by-head : (c : Head (El s u)) → Aligned (tag c) →
    Γ ⊢ⁱ u ∶ sortType s → Σ[ n ∈ Nat ]
      Σ[ w ∈ (Γ ⊢ u ∶ sortType s) ] Extra (tag c) n Γ (El s u) w
  by-head other-head _ (d , p , h) = p , d , h
  by-head level-head _ _ = level-type
  by-head (sort-head _ k) refl (d , p) = sort-formed {s = k} (written d p)

@0 readback : Aligned (boundary (El s u)) → Γ ⊢ⁱ u ∶ sortType s → Formed Γ (El s u)
readback {s = s} {u} = by-head (classify (El s u))

@0 align : (b : Boundary α) → Maybe (Aligned b)
align canonical = Just tt
align descend = Just tt
align (universe s k) = do
  Erased e ← same-sort s (sucSort k)
  Just e

-- Substitutions can turn a variable into a sort. Only the resulting
-- boundary matters, even when the substituted term is a computation.
@0 stable-family : ∀ {Γ : Context α} {s u} →
  Stable Γ u (sortType s) →
  (∀ {@0 β} {σ : α ⇒ β} {Δ} → Agda.Core.Metatheory.IntrinsicLets.Env σ Γ Δ →
    Aligned (boundary (substType σ (El s u)))) → Family Γ (El s u)
stable-family {s = s} {u} h ok {σ = σ} {Δ} e =
  readback {s = substSort σ s} {u = substTerm σ u} (ok e)
    (transport (λ a → Δ ⊢ⁱ substTerm σ u ∶ a) (subst-sortType σ s) (h e))

-- Renaming cannot change a head. Check alignment only once.
@0 rename : ∀ {@0 β} (p : α ⊆ β) (s : Sort α) (u : Term α) →
  Aligned (boundary (El s u)) → Aligned (boundary (weakenType p (El s u)))
rename p s (TSort k) e = trans (cong (weakenSort p) e) (weakenSort-sucSort p k)
rename p s TLevel _ = aligned-level (classify (El (weakenSort p s) TLevel))
  where
  @0 aligned-level : ∀ {@0 β} {k : Sort β} (c : Head (El k TLevel)) → Aligned (tag c)
  aligned-level level-head = tt
  aligned-level other-head = tt
rename p s (TVar _) _ = tt
rename p s (TDef _) _ = tt
rename p s (TData _ _ _) _ = tt
rename p s (TRec _ _) _ = tt
rename p s (TDataCon _ _) _ = tt
rename p s (TRecCon _ _) _ = tt
rename p s (TLam _ _) _ = tt
rename p s (TApp _ _) _ = tt
rename p s (TProj _ _) _ = tt
rename p s (TCase _ _ _ _ _) _ = tt
rename p s (TPi _ _ _ _) _ = tt
rename p s (TLZero) _ = tt
rename p s (TLSuc _) _ = tt
rename p s (TLMax _ _) _ = tt
rename p s (TPrimTy _) _ = tt
rename p s (TLit _) _ = tt
rename p s (TLet _ _ _) _ = tt
rename p s (TAnn _ _) _ = tt

@0 mobile-formation : ∀ {Γ : Context α} {s u} → Aligned (boundary (El s u)) →
  Mobile Γ u (sortType s) → ∀ {@0 β} {Δ : Context β} {p : α ⊆ β} →
  Agda.Core.Metatheory.CoreTypingMetatheory.CtxWk p Γ Δ → Formed Δ (weakenType p (El s u))
mobile-formation {s = s} {u} ok h {Δ = Δ} {p} cw =
  readback {s = weakenSort p s} {u = weakenTerm p u} (rename p s u ok)
    (transport (λ a → Δ ⊢ⁱ weakenTerm p u ∶ a) (weaken-sortType p s) (h cw))

@0 mobile-image : ∀ {Γ : Context α} {l u} → Aligned (boundary (El (STyp l) u)) →
  Mobile Γ u (sortType (STyp l)) → M.Image Γ u (sortType (STyp l))
mobile-image {l = l} {u} ok h = M.type-image (mobile-formation {s = STyp l} {u} ok h)
