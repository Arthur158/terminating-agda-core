{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.LevelFamilies using
  (Family; end; forall-level; arrow; Expr; var; z; up; mx; Slot; top; skip; slot-type;
   Universe; large; small; sort-of; pi-sort-of)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile; variable′)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ctxWk-refl; ctxWk-extend)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ctxWk-comp; substTerm-weaken-drop; substSort-piSort;
   composeSubst-liftBind-cons)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (weakenTerm-comp; weakenTerm-id; weakenTerm-subst; substTerm-id; substType-id;
   substType-comp; substType-ext; _≈S_; lookup-composeSubst)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type; Kind; sort-formed)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntroductionCoverage using (pi-formation)
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.SimpleFormation as S

module Agda.Core.Metatheory.ComputedFamilies
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 x : Name
  @0 a : Type α
  @0 v : Term α

@0 now : Mobile Γ v levelType → Γ ⊢ⁱ v ∶ levelType
now {Γ = Γ} {v} m = transport (λ u → Γ ⊢ⁱ u ∶ levelType) (weakenTerm-id v) (m (ctxWk-refl Γ))

@0 push : Mobile Γ v levelType →
  Mobile (Γ , x ∶ levelType) (weakenTerm (subBindDrop subRefl) v) levelType
push {Γ = Γ} {v} {x} m {Δ = Δ} {p} cw =
  transport (λ u → Δ ⊢ⁱ u ∶ levelType) (sym (weakenTerm-comp (subBindDrop subRefl) p v))
    (m (ctxWk-comp (ctxWk-extend Γ levelType) cw))

-- Images need only survive weakening. In particular a let or a beta
-- redex need not turn back into a variable/successor/max expression.
@0 Env : (σ : α ⇒ β) → Context α → Context β → Set
Env σ Γ Δ = ∀ {i} → Slot Γ i → Mobile Δ (substTerm σ (TVar i)) levelType

@0 image : ∀ {σ : α ⇒ β} {u} → Env σ Γ Δ → Expr Γ u → Δ ⊢ⁱ substTerm σ u ∶ levelType
image {σ = σ} h (var {i} p) = now {v = substTerm σ (TVar i)} (h p)
image h z = I.zero-level
image {σ = σ} h (up p) = I.successor (image {σ = σ} h p)
image {σ = σ} h (mx p q) = I.maximum-level (image {σ = σ} h p) (image {σ = σ} h q)

@0 identity : (Γ : Context α) → Env (idSubst (singScope Γ)) Γ Γ
identity Γ {i} p rewrite substTerm-id (singScope Γ) (TVar i) =
  let e = slot-type p
  in transport (Mobile Γ (TVar i)) e (variable′ i (transport S.Simple (sym e) S.lev))

opaque
  unfolding ScopeThings
  @0 extend : ∀ {σ : α ⇒ β} {v} → Env σ Γ Δ → Mobile Δ v levelType →
    Env (σ ▹ x ↦ v) (Γ , x ∶ levelType) Δ
  extend h m top = m
  extend {x = x} {σ} {v} h m (skip {w = w} {k} p)
    rewrite substTerm-weaken-drop {x = x} σ v (TVar (⟨ w ⟩ k)) = h p

  @0 lift : ∀ {σ : α ⇒ β} → Env σ Γ Δ →
    Env (liftBindSubst σ) (Γ , x ∶ levelType) (Δ , x ∶ levelType)
  lift h top = variable′ (⟨ _ ⟩ inHere) S.lev
  lift {Δ = Δ} {x = x} {σ = σ} h (skip {w = w} {k} p)
    rewrite substTerm-weaken-drop {x = x} (weakenSubst (subBindDrop subRefl) σ)
      (TVar (⟨ x ⟩ inHere)) (TVar (⟨ w ⟩ k)) =
    transport (λ u → Mobile (Δ , x ∶ levelType) u levelType)
      (weakenTerm-subst (subBindDrop subRefl) σ (TVar (⟨ w ⟩ k)))
      (push {Γ = Δ} {v = substTerm σ (TVar (⟨ w ⟩ k))} (h p))

@0 kind : ∀ {σ : α ⇒ β} {s} → Env σ Γ Δ → Universe Γ s → Kind Δ (substSort σ s)
kind h large = 0 , tt
kind {σ = σ} h (small p) = let d , n , r = image {σ = σ} h p in n , d , r

@0 index : ∀ {σ : α ⇒ β} {s} → Env σ Γ Δ → Universe Γ s →
  Δ ⊢ⁱ annotationLevel (substSort σ s) ∶ levelType
index h large = I.zero-level
index {σ = σ} h (small p) = image {σ = σ} h p

@0 formed : ∀ {σ : α ⇒ β} → Env σ Γ Δ → Family Γ a → I.Formed Δ (substType σ a)
formed {σ = σ} h (end p) = sort-formed {s = STyp _} (kind {σ = σ} h (small p))
formed {Δ = Δ} {σ = σ} h (forall-level {x = x} {q} {b = El k u} p)
  rewrite substSort-piSort {x = x} σ levelSort k =
  let τ = liftBindSubst {x = x} {y = x} σ
      l = lift {x = x} {σ = σ} h
      w = formed {σ = τ} l p
      b = substType τ (El k u)
  in pi-formation {Γ = Δ} {x} q {levelType} {b} I.zero-level (index {σ = τ} l (sort-of p))
    TyLevel (formation {a = levelType} level-type) (fst (snd w)) (formation {a = b} w)
    (transport (Kind Δ) (substSort-piSort {x = x} σ levelSort k)
      (kind {σ = σ} h (pi-sort-of (sort-of p))))

-- The remaining type need not be a syntactic Family. Keep its formation
-- and a continuation for every possible next certified argument.
data Residual (Γ : Context α) : Type α → Set where
  stop : ∀ {l} → I.Formed Γ (sortType (STyp l)) → Residual Γ (sortType (STyp l))
  more : ∀ {x q} {b : Type (α ▸ x)} → I.Formed Γ (arrow q b) →
    (∀ v → Mobile Γ v levelType → Residual Γ (substTop (singScope Γ) v b)) →
    Residual Γ (arrow q b)

@0 valid : Residual Γ a → I.Formed Γ a
valid (stop w) = w
valid (more w _) = w

@0 advance : ∀ {Γ : Context α} {x q v} {b : Type (α ▸ x)} →
  Residual Γ (arrow q b) → Mobile Γ v levelType →
  Residual Γ (substTop (singScope Γ) v b)
advance (more _ k) m = k _ m

opaque
  unfolding _≈S_
  @0 instantiate : ∀ {σ : α ⇒ β} → Env σ Γ Δ → Family Γ a → Residual Δ (substType σ a)
  instantiate {σ = σ} h f@(end p) = stop (formed {σ = σ} h f)
  instantiate {α = α} {β = β} {Γ = Γ} {Δ = Δ} {σ = σ} h f@(forall-level {x = x} {q} {b = El k u} p)
    rewrite substSort-piSort {x = x} σ levelSort k =
    more (transport (λ s → I.Formed Δ (El s (TPi q x levelType (substType lifted b))))
      (substSort-piSort {x = x} σ levelSort k) (formed {σ = σ} h f)) cont
    where
    @0 b : Type (α ▸ x)
    b = El k u
    @0 lifted : (α ▸ x) ⇒ (β ▸ x)
    lifted = liftBindSubst {x = x} {y = x} σ
    @0 ι : β ⇒ β
    ι = idSubst (singScope Δ)
    @0 base : Env (composeSubst σ ι) Γ Δ
    base {⟨ w ⟩ i} r rewrite lookup-composeSubst σ ι w i | substTerm-id (singScope Δ) (lookupSubst σ w i) = h r
    @0 cont : ∀ v → Mobile Δ v levelType → Residual Δ (substTop (singScope Δ) v (substType lifted b))
    cont v m =
      let e = trans (substType-comp lifted (ι ▹ x ↦ v) b)
                (substType-ext (composeSubst-liftBind-cons {y = x} σ ι v) b)
      in transport (Residual Δ) (sym e)
        (instantiate {σ = composeSubst σ ι ▹ x ↦ v} (extend {σ = composeSubst σ ι} base m) p)

@0 initial : Family Γ a → Residual Γ a
initial {Γ = Γ} {a} f = transport (Residual Γ) (substType-id (singScope Γ) a)
  (instantiate {σ = idSubst (singScope Γ)} (identity Γ) f)
