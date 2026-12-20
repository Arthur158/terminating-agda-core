{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.LevelFamilies using
  (Universe; small; large; Expr; up; z; mx; lower)
open import Agda.Core.Metatheory.PolyImages
open import Agda.Core.Metatheory.TypeSchemes using (pi)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substSort-piSort; composeSubst-liftBind-cons)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (substType-comp; substTerm-id; substType-id; substType-ext; _≈S_; lookup-composeSubst)
open import Agda.Core.Metatheory.IntrinsicUniverses using (Kind; level-type; sort-formed)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntroductionCoverage using (pi-formation)
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.ComputedFamilies as F

module Agda.Core.Metatheory.PolyFamilies
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 a : Type α
  @0 n : Nat

@0 pi-kind : ∀ {Γ : Context α} {x a s} {k : Sort (α ▸ x)} →
  Universe Γ s → Universe (Γ , x ∶ a) k → Universe Γ (piSort s k)
pi-kind large large = large
pi-kind (small _) large = large
pi-kind large (small {l} p) with strengthenTerm (subBindDrop subRefl) l
... | Nothing = large
... | Just _ = large
pi-kind (small h) (small {l} p) with strengthenTerm (subBindDrop subRefl) l in e
... | Nothing = large
... | Just _ = small (mx h (lower p e))

-- Count the Pi binders in the source. Substitution for A may introduce
-- extra arrows in the result. Those are outside the declared telescope.
data Poly : ∀ {@0 α} → Context α → Type α → Nat → Set where
  lev : Poly Γ levelType zero
  set-at : ∀ {l} → Expr Γ l → Poly Γ (sortType (STyp l)) zero
  ref : ∀ {Γ : Context α} {l i} → Expr Γ l → lookupVar Γ i ≡ sortType (STyp l) →
    Poly Γ (El (STyp l) (TVar i)) zero
  arr : ∀ {Γ : Context α} {x q a m n} {b : Type (α ▸ x)} →
    Poly Γ a m → Poly (Γ , x ∶ a) b n → Poly Γ (pi q a b) (suc n)

@0 sort-of : Poly Γ a n → Universe Γ (typeSort a)
sort-of lev = small z
sort-of (set-at p) = small (up p)
sort-of (ref p _) = small p
sort-of (arr h p) = pi-kind (sort-of h) (sort-of p)

@0 formed : ∀ {σ : α ⇒ β} → Env σ Γ Δ → Poly Γ a n → I.Formed Δ (substType σ a)
formed h lev = level-type
formed {σ = σ} h (set-at p) =
  sort-formed {s = STyp _} (F.kind {σ = σ} (levels {σ = σ} h) (small p))
formed {σ = σ} h (ref {l = l} {i = ⟨ w ⟩ k} p e) =
  snd (here (h k)) (substTerm σ l) (cong (substType σ) e)
    (F.image {σ = σ} (levels {σ = σ} h) p)
formed {Γ = Γ} {Δ = Δ} {σ = σ} h (arr {x = x} {q} {a = El s t} {b = El k u} d p)
  rewrite substSort-piSort {x = x} σ s k =
  let τ = liftBindSubst {x = x} {y = x} σ
      l = lift {Γ = Γ} {x = x} {a = El s t} {σ = σ} h
      w = formed {σ = σ} h d
      r = formed {σ = τ} l p
      a = substType σ (El s t)
      b = substType τ (El k u)
  in pi-formation {Γ = Δ} {x} q {a} {b}
    (F.index {σ = σ} (levels {σ = σ} h) (sort-of d))
    (F.index {σ = τ} (levels {σ = τ} l) (sort-of p))
    (fst (snd w)) (formation {a = a} w) (fst (snd r)) (formation {a = b} r)
    (transport (Kind Δ) (substSort-piSort {x = x} σ s k)
      (F.kind {σ = σ} (levels {σ = σ} h) (pi-kind (sort-of d) (sort-of p))))

@0 original : Poly Γ a n → I.Formed Γ a
original {Γ = Γ} {a} p = transport (I.Formed Γ) (substType-id (singScope Γ) a)
  (formed {σ = idSubst (singScope Γ)} (identity Γ) p)

data Residual (Γ : Context α) : Type α → Nat → Set where
  stop : ∀ {a} → I.Formed Γ a → Residual Γ a zero
  more : ∀ {x q a n} {b : Type (α ▸ x)} → I.Formed Γ (pi q a b) → I.Formed Γ a →
    (∀ v → Image Γ v a → Residual Γ (substTop (singScope Γ) v b) n) →
    Residual Γ (pi q a b) (suc n)

@0 valid : Residual Γ a n → I.Formed Γ a
valid (stop w) = w
valid (more w _ _) = w

@0 advance : ∀ {Γ : Context α} {x q a v n} {b : Type (α ▸ x)} →
  Residual Γ (pi q a b) (suc n) → Image Γ v a →
  Residual Γ (substTop (singScope Γ) v b) n
advance (more _ _ k) m = k _ m

opaque
  unfolding _≈S_
  @0 instantiate : ∀ {σ : α ⇒ β} → Env σ Γ Δ → Poly Γ a n → Residual Δ (substType σ a) n
  instantiate h lev = stop level-type
  instantiate {σ = σ} h f@(set-at _) = stop (formed {σ = σ} h f)
  instantiate {σ = σ} h f@(ref _ _) = stop (formed {σ = σ} h f)
  instantiate {α = α} {β = β} {Γ = Γ} {Δ = Δ} {σ = σ} h
    f@(arr {x = x} {q} {a = El s t} {n = n} {b = El k u} d p)
    rewrite substSort-piSort {x = x} σ s k =
    more (transport (λ j → I.Formed Δ (El j (TPi q x (substType σ dom) (substType lifted cod))))
      (substSort-piSort {x = x} σ s k) (formed {σ = σ} h f)) (formed {σ = σ} h d) cont
    where
    @0 dom : Type α
    dom = El s t
    @0 cod : Type (α ▸ x)
    cod = El k u
    @0 lifted : (α ▸ x) ⇒ (β ▸ x)
    lifted = liftBindSubst σ
    @0 ι : β ⇒ β
    ι = idSubst (singScope Δ)
    @0 same : ∀ a → substType (composeSubst σ ι) a ≡ substType σ a
    same a = trans (sym (substType-comp σ ι a)) (substType-id (singScope Δ) (substType σ a))
    @0 base : Env (composeSubst σ ι) Γ Δ
    base {w} i rewrite lookup-composeSubst σ ι w i | substTerm-id (singScope Δ) (lookupSubst σ w i)
      | same (lookupVar Γ (⟨ w ⟩ i)) = h i
    @0 cont : ∀ v → Image Δ v (substType σ dom) →
      Residual Δ (substTop (singScope Δ) v (substType lifted cod)) n
    cont v m =
      let e = trans (substType-comp lifted (ι ▹ x ↦ v) cod)
                (substType-ext (composeSubst-liftBind-cons {y = x} σ ι v) cod)
          im = transport (Image Δ v) (sym (same dom)) m
      in transport (λ a → Residual Δ a n) (sym e)
        (instantiate {σ = composeSubst σ ι ▹ x ↦ v}
          (extend {Γ = Γ} {a = dom} {x = x} {σ = composeSubst σ ι} base im) p)

@0 initial : Poly Γ a n → Residual Γ a n
initial {Γ = Γ} {a} {n} f = transport (λ b → Residual Γ b n) (substType-id (singScope Γ) a)
  (instantiate {σ = idSubst (singScope Γ)} (identity Γ) f)
