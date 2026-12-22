{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (lookup-idSubst; substType-substTop; subst-sortType)
open import Agda.Core.Metatheory.IntrinsicLets using (Env; Stable; extend; define; identity)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; ContextOK; formed)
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

-- Both typing rules instantiate the same open type. Only the let
-- environment must also account for an equation at the newest slot.
data Site (Γ : Context α) (@0 x : Name) (a : Type α) (v : Term α) : Context (α ▸ x) → Set where
  argument : Site Γ x a v (Γ , x ∶ a)
  binding : Site Γ x a v (CtxLet Γ x v a)

@0 enter : ∀ {Γ : Context α} {Ξ a v} {σ : α ⇒ β} {Δ} →
  Site Γ x a v Ξ → Env σ Γ Δ → Δ ⊢ⁱ substTerm σ v ∶ substType σ a →
  Env (σ ▹ x ↦ substTerm σ v) Ξ Δ
enter {Γ = Γ} {a = a} {v} {σ} {Δ} argument e d =
  extend {σ = σ} {Γ} {Δ} {a} {substTerm σ v} e d
enter {Γ = Γ} {a = a} {v} {σ} {Δ} binding e d =
  define {σ = σ} {Γ} {Δ} {a} {v} e d

-- The argument only needs certification at this particular image.
@0 instantiate : ∀ {Γ : Context α} {Ξ a v} {c : Type (α ▸ x)} {σ : α ⇒ β} {Δ} →
  Site Γ x a v Ξ → Family Ξ c → Env σ Γ Δ →
  Δ ⊢ⁱ substTerm σ v ∶ substType σ a →
  Formed Δ (substType σ (substTop {t = Type} {x = x} (singScope Γ) v c))
instantiate {x = x} {Γ = Γ} {v = v} {c} {σ} {Δ} site cod e d =
  transport (Formed Δ) (sym (direct {x = x} σ (singScope Γ) v c)) (cod (enter site e d))

@0 at-identity : ∀ {Γ : Context α} {Ξ a v} {c : Type (α ▸ x)} →
  Site Γ x a v Ξ → ContextOK Γ → Family Ξ c → Γ ⊢ⁱ v ∶ a →
  Formed Γ (substTop {t = Type} {x = x} (singScope Γ) v c)
at-identity {x = x} {Γ = Γ} {a = a} {v} {c} site ok cod d =
  let r = singScope Γ
      arg = transport (λ z → Γ ⊢ⁱ z ∶ substType (idSubst r) a) (sym (substTerm-id r v))
        (transport (λ b → Γ ⊢ⁱ v ∶ b) (sym (substType-id r a)) d)
  in transport (Formed Γ) (substType-id r (substTop {t = Type} {x = x} r v c))
    (instantiate {c = c} site cod (identity Γ ok) arg)

@0 result-at : ∀ {Γ : Context α} {Ξ a v} {c : Type (α ▸ x)} →
  Site Γ x a v Ξ → Stable Γ v a → Family Ξ c → Family Γ (substTop {t = Type} {x = x} (singScope Γ) v c)
result-at {c = c} site arg cod e = instantiate {c = c} site cod e (arg e)

@0 result-family : ∀ {Γ : Context α} {b v} {c : Type (α ▸ x)} →
  Stable Γ v b → Family (Γ , x ∶ b) c → Family Γ (substTop {t = Type} {x = x} (singScope Γ) v c)
result-family {x = x} {Γ} {b} {v} {c} = result-at {x = x} {Γ} {a = b} {v} {c} argument

@0 let-family : ∀ {Γ : Context α} {b v} {c : Type (α ▸ x)} →
  Stable Γ v b → Family (CtxLet Γ x v b) c → Family Γ (substTop {t = Type} {x = x} (singScope Γ) v c)
let-family {x = x} {Γ} {b} {v} {c} = result-at {x = x} {Γ} {a = b} {v} {c} binding

@0 from-body : ∀ {Γ : Context α} {u b} → Stable Γ u b → Family Γ b
from-body body e = formed (body e)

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
