{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.RecursiveValidity

module Agda.Core.Metatheory.BinderValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 x : Name
  @0 a : Type α
  @0 u : Term α

-- The formation proof of a function type may end in conversions.
-- Its Pi introduction types the codomain in the original extension.
@0 Components : (Γ : Context α) (x : Name) → Type α → Type (α ▸ x) → Set
Components Γ x b c = ValidType Γ b × ValidType (Γ , x ∶ b) c

@0 expose : ∀ {@0 q} {b : Type α} {c : Type (α ▸ x)} →
  Γ ⊢ⁱ TPi q x b c ∶ a → Components Γ x b c
expose (TyConv t _ , suc n , _ , p) = expose (t , n , p)
expose (TyPi _ _ t s , suc n , _ , _ , _ , p , r) = (t , n , p) , s , n , r

@0 function : ∀ {@0 q} {b : Type α} {c : Type (α ▸ x)} {k} →
  Γ ⊢ⁱ u ∶ El k (TPi q x b c) → Components Γ x b c
function (d , h) = expose (result-type d h)

-- For applications and lets retain both the open family and its
-- instantiated result. No substitution theorem is assumed here.
@0 BoundaryTypes : Property
BoundaryTypes {Γ = Γ} {u = TPi _ x b c} (TyPi _ _ _ _) = Components Γ x b c
BoundaryTypes {Γ = Γ} (TyLam {x = x} {a = b} {b = c} _) = Components Γ x b c
BoundaryTypes {Γ = Γ} {a = a} (TyApp {x = x} {c = c} {b = b} _ _) =
  Components Γ x b c × ValidType Γ a
BoundaryTypes {Γ = Γ} {u = TLet x u _} {a = a} (TyLet {a = b} {b = c} _ _) =
  ValidType Γ b × (ValidType (CtxLet Γ x u b) c × ValidType Γ a)
BoundaryTypes {Γ = Γ} {a = a} (TyConv {a = b} _ _) = ValidType Γ b × ValidType Γ a
BoundaryTypes {Γ = Γ} {a = a} (TyAnn _ _ _) = ValidType Γ a
BoundaryTypes _ = ⊤

@0 recover : (t : Γ ⊢ u ∶ a) → Certified t → BoundaryTypes t
recover d@(TyPi _ _ _ _) h = expose (d , h)
recover d@(TyLam _) h = function (d , h)
recover d@(TyApp f _) h@(suc n , _ , p , _) = function (f , n , p) , result-type d h
recover d@(TyLet t s) h@(suc n , _ , p , r) =
  result-type t (n , p) , result-type s (n , r) , result-type d h
recover d@(TyConv t _) h@(suc n , _ , p) = result-type t (n , p) , result-type d h
recover d@(TyAnn _ _ _) h = result-type d h
recover (TyDataCon _) _ = tt
recover (TyRecCon _) _ = tt
recover TyTVar _ = tt
recover TyDef _ = tt
recover (TyData p i) _ = tt
recover (TyRec p) _ = tt
recover (TyCase _ m bs v) _ = tt
recover (TyProj _ _ t) _ = tt
recover (TyType l) _ = tt
recover (TyProp l) _ = tt
recover (TySSet l) _ = tt
recover TyInf _ = tt
recover TyPropInf _ = tt
recover TySSetInf _ = tt
recover TyLevel _ = tt
recover TyLZero _ = tt
recover (TyLSuc l) _ = tt
recover (TyLMax l k) _ = tt
recover (TyPrimTy _) _ = tt
recover (TyLit _) _ = tt

@0 hereditary : (t : Γ ⊢ u ∶ a) → Certified t → Every BoundaryTypes t
hereditary t (n , h) = Traverse.read-term BoundaryTypes recover t n h
