{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntrinsicUniverses using (Kind; kind-of; sort-formed)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ConversionConfluence using (renameTopType-refl)
import Agda.Core.Metatheory.CheckerCoverage
open import Agda.Core.Metatheory.IntroductionCoverage using (Checkable; lambda)
open import Agda.Core.Metatheory.WorkerFormation using (Supports; to-kind; covered; checked)
open import Agda.Core.Metatheory.PublicRunValidity using (module Runs)

module Agda.Core.Metatheory.ProductRunValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 x : Name

record Product (Γ : Context α) (@0 x : Name) (a : Type α) (b : Type (α ▸ x)) : Set where
  constructor pi-evidence
  field
    @0 lower : Γ ⊢ⁱ annotationLevel (typeSort a) ∶ levelType
    @0 upper : (Γ , x ∶ a) ⊢ⁱ annotationLevel (typeSort b) ∶ levelType
    @0 kind : Kind Γ (piSort (typeSort a) (typeSort b))

-- Inspect the uncast introduction. The displayed sort k at the public
-- boundary need not be the introduction's piSort.
@0 invert-pi : ∀ {Γ : Context α} {@0 q} {a : Type α} {b : Type (α ▸ x)} {ty} →
  (d : Γ ⊢ TPi q x a b ∶ ty) → Certified d → Product Γ x a b
invert-pi (TyConv t _) (suc n , _ , p) = invert-pi t (n , p)
invert-pi {a = El s u} {b = El k v} (TyPi l r _ _) (suc n , w , p , h , _) =
  pi-evidence (l , n , p) (r , n , h) (kind-of {s = piSort s k} (n , w))

@0 recover : ∀ {Γ : Context α} {@0 q} {a : Type α} {b : Type (α ▸ x)} {k} →
  Formed Γ (El k (TPi q x a b)) → Product Γ x a b
recover {x = x} {q = q} {a} {b} {k} w =
  invert-pi (fst (snd w)) (formation {a = El k (TPi q x a b)} w)

@0 Code : (Γ : Context α) → Type α → Set
Code Γ a = Checkable Γ (unType a) (sortType (typeSort a))

-- The two code handlers consume the actual worker successes. Their
-- expected sorts are formed using the levels obtained from the product introduction.
@0 abstraction : ∀ {Γ : Context α} {q} {a : Type α} {b : Type (α ▸ x)} {k} {u : Term (α ▸ x)} →
  Code Γ a → Code (Γ , x ∶ a) b → Checkable (Γ , x ∶ a) u b →
  Checkable Γ (TLam x u) (El k (TPi q x a b))
abstraction {x = x} {Γ} {q} {a} {b} {k} {u} ca cb body wf =
  let pi-evidence lo hi pk = recover {x = x} {q = q} {a = a} {b} {k} wf
      dom = covered a (ca (sort-formed {s = typeSort a} (to-kind (typeSort a) lo)))
      cod = covered b (cb (sort-formed {s = typeSort b} (to-kind (typeSort b) hi)))
      Δ = Γ , x ∶ a
      eq = sym (renameTopType-refl (singScope Γ) b)
  in lambda {Γ = Γ} {x} {x} {u} {El k (TPi q x a b)} {q} {a} {b} ReducesTo-refl-Pi lo
       (transport (λ c → Δ ⊢ⁱ annotationLevel (typeSort c) ∶ levelType) eq hi)
       dom (transport (Agda.Core.Metatheory.CheckerCoverage.TypeCovered Δ) eq cod)
       (transport (Checkable Δ u) eq body)
       (transport (λ c → Kind Γ (piSort (typeSort a) (typeSort c))) eq pk) wf

@0 public-lambda : ∀ {Γ : Context α} {q} {a : Type α} {b : Type (α ▸ x)} {k} {u : Term (α ▸ x)} →
  Supports Γ (El k (TPi q x a b)) →
  Code Γ a → Code (Γ , x ∶ a) b → Checkable (Γ , x ∶ a) u b →
  (ρ : TCEnv) (d : Γ ⊢ TLam x u ∶ El k (TPi q x a b)) → Runs.Check ρ d → Certified d
public-lambda h ca cb body ρ d = checked ρ {d = d} h (abstraction ca cb body)
