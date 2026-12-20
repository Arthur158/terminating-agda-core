{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.TypeSchemes
open import Agda.Core.Metatheory.DependentApplication
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ConversionConfluence using (renameTopType-refl)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type; Kind)
open import Agda.Core.Metatheory.IntroductionCoverage using (Checkable; lambda)
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.SimpleFormation as S
import Agda.Core.Metatheory.SimpleValidity as V
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.SchemeChecking
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α

@0 height : S.Height u → C.Covered Γ u
height S.z = C.lzero
height (S.s′ p) = C.lsuc (height p)
height (S.m p r) = C.lmax (height p) (height r)

@0 index : ∀ {s : Sort α} → S.Finite s → C.Covered Γ (annotationLevel s)
index (S.at p) = height p

@0 product-domain : ∀ {Γ : Context α} {x q a} {b : Type (α ▸ x)} →
  S.Finite (typeSort a) → S.Finite (typeSort b) →
  C.TypeCovered Γ a → C.TypeCovered (Γ , x ∶ a) b → C.TypeCovered Γ (pi q a b)
product-domain {q = q} h k p r =
  let s = S.kind (S.pi-finite h k)
  in C.ordinary refl s (C.pi-term q (C.check-at (index h) level-type)
    (C.check-at (index k) level-type) p r s)

@0 simple : S.Simple a → C.TypeCovered Γ a
simple S.lev = C.level-domain
simple (S.prim {pt = pt}) = C.ordinary refl (S.kind (S.at S.z)) (C.prim-term pt)
simple (S.sort p) = C.universe-domain {s = STyp _} (S.kind (S.at p)) (C.set-term (height p))
simple (S.arr p r) = product-domain (S.finite p) (S.finite r) (simple p) (simple r)

@0 domain : Scheme Γ a → C.TypeCovered Γ a
domain (atom p) = simple p
domain {Γ = Γ} (ref {i = i} e) =
  C.ordinary refl (S.kind (S.at S.z))
    (C.var i (transport (I.Formed Γ) (sym e) (S.formed (S.sort S.z))))
domain (arr p r) = product-domain (finite p) (finite r) (domain p) (domain r)

-- A variable leaf may refer to a type parameter or to a value of
-- that type. No supplied typing tree for the lambda is needed.
data Body : ∀ {@0 α} → Context α → Term α → Type α → Set where
  use : ∀ {Γ : Context α} {i} → Scheme Γ (lookupVar Γ i) →
    Body Γ (TVar i) (lookupVar Γ i)
  lam : ∀ {Γ : Context α} {x q a} {u : Term (α ▸ x)} {b} →
    Scheme Γ a → Body (Γ , x ∶ a) u b → Body Γ (TLam x u) (pi q a b)

@0 shape : Body Γ u a → Scheme Γ a
shape (use p) = p
shape (lam p r) = arr p (shape r)

@0 intro : Body Γ u a → Checkable Γ u a
intro (use {i = i} p) = C.check-at (C.var i (formed p))
intro {Γ = Γ} (lam {x = x} {q} {a} {u} {b} p r) =
  let Δ = Γ , x ∶ a
      e = sym (renameTopType-refl (singScope Γ) b)
      f = finite p
      s = finite (shape r)
      hi = transport (λ z → Δ ⊢ⁱ annotationLevel (typeSort z) ∶ levelType) e (S.index s)
      k = transport (λ z → Kind Γ (piSort (typeSort a) (typeSort z))) e (S.kind (S.pi-finite f s))
  in lambda {Γ = Γ} {x} {x} {u} {pi q a b} {q} {a} {b}
      ReducesTo-refl-Pi (S.index f) hi (domain p)
      (transport (C.TypeCovered Δ) e (domain (shape r))) (transport (Checkable Δ u) e (intro r)) k

@0 Ready : (Γ : Context α) → Term α → Type α → Set
Ready Γ u a = Scheme Γ a × Exact Γ u a

@0 start : Body Γ u a → Ready Γ (TAnn u a) a
start p = shape p , exact-ann (C.annotated (index (finite (shape p))) (domain (shape p)) (intro p))

@0 codomain : ∀ {Γ : Context α} {x q a} {b : Type (α ▸ x)} →
  Scheme Γ (pi q a b) → Scheme (Γ , x ∶ a) b
codomain (arr p r) = r
codomain (atom (S.arr p r)) = atom r

@0 apply : ∀ {Γ : Context α} {x q u v a} {b : Type (α ▸ x)} →
  Ready Γ u (pi q a b) → C.Checks Γ v a → (a ≡ set₀ → Scheme Γ (El levelSort v)) →
  Ready Γ (TApp u v) (substTop (singScope Γ) v b)
apply {Γ = Γ} {x} {q} {u} {v} {a} {b} (p , h) c im =
  let r = substitute {σ = idSubst (singScope Γ) ▹ x ↦ v}
            (single {a = a} {Γ = Γ} {x = x} im) (codomain p)
  in r , application h c (λ _ → formed r)

@0 at-type : ∀ {Γ : Context α} {x q u v} {b : Type (α ▸ x)} →
  Ready Γ u (pi q set₀ b) → Scheme Γ (El levelSort v) →
  Ready Γ (TApp u v) (substTop (singScope Γ) v b)
at-type h p = apply h (λ fl ρ eq → snd (domain p fl ρ eq)) (λ _ → p)

@0 level-arg : ∀ {Γ : Context α} {x q u v} {b : Type (α ▸ x)} →
  Ready Γ u (pi q levelType b) → S.Local Γ → S.Fragment v →
  Ready Γ (TApp u v) (substTop (singScope Γ) v b)
level-arg h g p = apply h (λ fl ρ → V.check fl ρ g p S.lev) (λ ())

-- A value variable may itself have a type depending on earlier type
-- parameters. Literal equality with the looked-up type suffices.
@0 variable-arg : ∀ {Γ : Context α} {x q u i} {b : Type (α ▸ x)} →
  Ready Γ u (pi q (lookupVar Γ i) b) → Scheme Γ (lookupVar Γ i) →
  Ready Γ (TApp u (TVar i)) (substTop (singScope Γ) (TVar i) b)
variable-arg {i = i} h p = apply h (C.check-at (C.var i (formed p)) (formed p)) ref
