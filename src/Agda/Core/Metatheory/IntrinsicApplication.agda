{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (lookup-idSubst; substType-substTop; subst-sortType)
open import Agda.Core.Metatheory.IntrinsicLets using (Env; Stable; extend)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.IntrinsicApplication
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 x : Name

@0 Family : Context α → Type α → Set
Family {α} Γ a = ∀ {@0 β} {σ : α ⇒ β} {Δ} → Env σ Γ Δ → Formed Δ (substType σ a)

-- This test is invariant under substitution. In particular a variable
-- is excluded since its image could be a universe or Level.
@0 Ordinary : Term α → Set
Ordinary (TVar _) = ⊥
Ordinary (TSort _) = ⊥
Ordinary TLevel = ⊥
Ordinary _ = ⊤

private
  @0 ordinary : (σ : α ⇒ β) (s : Sort α) (t : Term α) → Ordinary t →
    boundary (substType σ (El s t)) ≡ descend
  ordinary σ s (TDef _) _ = refl
  ordinary σ s (TData _ _ _) _ = refl
  ordinary σ s (TRec _ _) _ = refl
  ordinary σ s (TDataCon _ _) _ = refl
  ordinary σ s (TRecCon _ _) _ = refl
  ordinary σ s (TLam _ _) _ = refl
  ordinary σ s (TApp _ _) _ = refl
  ordinary σ s (TProj _ _) _ = refl
  ordinary σ s (TCase _ _ _ _ _) _ = refl
  ordinary σ s (TPi _ _ _ _) _ = refl
  ordinary σ s (TLZero) _ = refl
  ordinary σ s (TLSuc _) _ = refl
  ordinary σ s (TLMax _ _) _ = refl
  ordinary σ s (TPrimTy _) _ = refl
  ordinary σ s (TLit _) _ = refl
  ordinary σ s (TLet _ _ _) _ = refl
  ordinary σ s (TAnn _ _) _ = refl

@0 ordinary-family : ∀ {Γ : Context α} {s t} →
  Ordinary t → Stable Γ t (sortType s) → Family Γ (El s t)
ordinary-family {s = s} {t} h p {σ = σ} {Δ} e with
  transport (λ b → Δ ⊢ⁱ substTerm σ t ∶ b) (subst-sortType σ s) (p e)
... | d , n , tree = n , d ,
  transport (λ tag → Extra tag n Δ (substType σ (El s t)) d) (sym (ordinary σ s t h)) tree

opaque
  unfolding ScopeThings _≈S_
  -- Direct extension and substitution into the application result agree.
  @0 direct : (σ : α ⇒ β) (r : Singleton α) (v : Term α) (c : Type (α ▸ x)) →
    substType σ (substTop r v c) ≡ substType (σ ▹ x ↦ substTerm σ v) c
  direct {x = x} σ r v c =
    trans (substType-comp (idSubst r ▹ x ↦ v) σ c) (substType-ext agree c)
    where
    @0 agree : ∀ (@0 w) (k : w ∈ (_ ▸ x)) →
      lookupSubst (composeSubst (idSubst r ▹ x ↦ v) σ) w k ≡
      lookupSubst (σ ▹ x ↦ substTerm σ v) w k
    agree _ (Zero ⟨ IsZero refl ⟩) = refl
    agree w (Suc i ⟨ IsSuc k ⟩) =
      trans (lookupSubst-cons-there-c {y = x} (composeSubst (idSubst r) σ) (substTerm σ v) w (i ⟨ k ⟩))
        (trans (lookup-composeSubst (idSubst r) σ w (i ⟨ k ⟩))
          (trans (cong (substTerm σ) (lookup-idSubst r w (i ⟨ k ⟩)))
            (sym (lookupSubst-cons-there-c {y = x} σ (substTerm σ v) w (i ⟨ k ⟩)))))

@0 result-family : ∀ {Γ : Context α} {b v} {c : Type (α ▸ x)} →
  Stable Γ v b → Family (Γ , x ∶ b) c → Family Γ (substTop {t = Type} {x = x} (singScope Γ) v c)
result-family {x = x} {Γ} {b} {v} {c} arg cod {σ = σ} {Δ} e =
  transport (Formed Δ) (sym (direct {x = x} σ (singScope Γ) v c))
    (cod (extend {x = x} {σ} {Γ} {Δ} {b} {substTerm σ v} e (arg e)))

@0 application : ∀ {Γ : Context α} {s q b f v} {c : Type (α ▸ x)} →
  Stable Γ f (El s (TPi q x b c)) → Stable Γ v b → Family (Γ , x ∶ b) c →
  Stable Γ (TApp f v) (substTop {t = Type} {x = x} (singScope Γ) v c)
application {x = x} {Γ} {s} {q} {b} {f} {v} {c} fun arg cod {σ = σ} {Δ} e
  with fun e | arg e
... | d , n , h | t , m , p with H.merge n m
... | j , l , r =
  let eq = substType-substTop {x = x} σ (singScope Γ) (singScope Δ) v c
      wf = transport (Formed Δ) eq (result-family {x = x} {Γ} {b} {v} {c} arg cod e)
      app = TyApp d t
  in transport (λ a → Δ ⊢ⁱ TApp (substTerm σ f) (substTerm σ v) ∶ a) (sym eq)
       (app , attach app wf j (H.inspect l d h , H.inspect r t p))
