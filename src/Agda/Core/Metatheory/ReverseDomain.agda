{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (convertType; synEqTerm)
open import Agda.Core.Metatheory.ConversionConfluence using (convSort-sym; renameTopType-refl)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.ReductionSubst using (Law; Equations; equations)
open import Agda.Core.Metatheory.EquationInspection using (inspect-sorts)
open import Agda.Core.Metatheory.IntrinsicLets using (compose-law)
open import Agda.Core.Metatheory.StableConversion using (canonical)
open import Agda.Core.Metatheory.DeclarativeConversionMetatheory using (renameTop-substitution)
import Agda.Core.Metatheory.EquationConversion as C
open import Agda.Core.Metatheory.CoreSubjectReduction using (eqPrimType-sound)

module Agda.Core.Metatheory.ReverseDomain
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- Renaming the right codomain into the left context and back cancels.
opaque
  unfolding _≈S_
  @0 cancel : ∀ {@0 x y} (r : Singleton α) (e : Type (α ▸ y)) →
    renameTopType {y = y} r (renameTopType {y = x} r e) ≡ e
  cancel {x = x} {y} r e =
    trans (substType-comp (liftBindSubst {x = y} {y = x} (idSubst r))
      (liftBindSubst {x = x} {y = y} (idSubst r)) e)
      (trans (substType-ext agree e) (renameTopType-refl r e))
    where
    @0 agree : composeSubst (liftBindSubst {x = y} {y = x} (idSubst r))
      (liftBindSubst {x = x} {y = y} (idSubst r)) ≈S liftBindSubst {x = y} {y = y} (idSubst r)
    agree w k = trans (composeSubst-liftBind {x = y} {y = x} {z = y} (idSubst r) (idSubst r) w k)
      (liftBindSubst-ext {x = y} {y = y} {σ₁ = composeSubst (idSubst r) (idSubst r)} {σ₂ = idSubst r}
        (λ j i → trans (lookup-composeSubst (idSubst r) (idSubst r) j i)
          (substTerm-id r (lookupSubst (idSubst r) j i))) w k)

-- Keep a function for future substitutions. Inspecting the result of
-- transporting a proof would force cancellation at each nested binder.
record Mobile (Γ : Context α) (a b : Type α) : Set where
  constructor mobile
  field
    @0 use : ∀ {@0 β} {σ : _ ⇒ β} {Δ} → Equations σ Γ Δ →
      Δ ⊢ substType σ a ≅ᵀ substType σ b
open Mobile public

record MobileHead (Γ : Context α) (u v : Term α) : Set where
  constructor mobile-head
  field
    @0 run : ∀ {@0 β} {σ : _ ⇒ β} {Δ} → Equations σ Γ Δ →
      Δ ⊢ substTerm σ u ≅ᵀᵐ substTerm σ v
open MobileHead public

@0 unit-law : (Γ : Context α) → Law (idSubst (singScope Γ)) Γ Γ
unit-law Γ {w} k v eq = Right (k , substTerm-id (singScope Γ) (TVar (⟨ w ⟩ k)) ,
  trans eq (cong Just (sym (substTerm-id (singScope Γ) v))))

@0 switch : ∀ {@0 x y} {d d′} {e : Type (α ▸ x)} {e′ : Type (α ▸ y)} {Γ : Context α} →
  Mobile (Γ , x ∶ d) (renameTopType (singScope Γ) e′) e →
  Mobile (Γ , y ∶ d′) e′ (renameTopType (singScope Γ) e)
switch {x = x} {y} {d} {d′} {e} {e′} {Γ} p = mobile λ {σ = σ} {Δ} witness →
  let r = singScope Γ
      l = liftBindSubst {x = x} {y = y} (idSubst r)
      first = C.rebind {x = x} {y = y} {σ = idSubst r} {Γ} {Γ} d d′ (equations (unit-law Γ))
      eq = equations (compose-law {σ = l} {τ = σ} {Γ , x ∶ d} {Γ , y ∶ d′} {Δ}
        (Equations.holds first) (Equations.holds witness))
      left = trans (sym (substType-comp l σ (renameTopType r e′)))
        (cong (substType σ) (cancel {x = x} r e′))
  in transport (λ a → Δ ⊢ a ≅ᵀ substType σ (renameTopType r e)) left
       (transport (λ b → Δ ⊢ _ ≅ᵀ b) (sym (substType-comp l σ e)) (use p eq))

@0 now : Mobile Γ a b → Γ ⊢ a ≅ᵀ b
now {Γ = Γ} {a} {b} p =
  let r = singScope Γ
  in transport (λ u → Γ ⊢ u ≅ᵀ b) (substType-id r a)
    (transport (λ v → Γ ⊢ _ ≅ᵀ v) (substType-id r b) (use p (equations (unit-law Γ))))

@0 function : ∀ {@0 x y q} {d d′} {e : Type (α ▸ x)} {e′ : Type (α ▸ y)} {Γ : Context α} →
  Mobile Γ d′ d → Mobile (Γ , y ∶ d′) e′ (renameTopType (singScope Γ) e) →
  MobileHead Γ (TPi q y d′ e′) (TPi q x d e)
function {y = y} {d′ = d′} {e} {Γ = Γ} p k = mobile-head λ {σ = σ} {Δ} eq →
  CTPi (use p eq) (transport (λ b → _ ⊢ _ ≅ᵀ b)
    (renameTop-substitution {x = y} σ (singScope Γ) (singScope Δ) e)
    (use k (C.lift {x = y} d′ eq)))

@0 portable : Γ ⊢ a ≅ᵀ b → Maybe (Mobile Γ b a)
@0 portable-head : Γ ⊢ u ≅ᵀᵐ v → Maybe (MobileHead Γ v u)
portable CTypeRefl = Just (mobile (λ _ → CTypeRefl))
portable (CType s h) = do
  ok ← inspect-sorts (convSort-sym s)
  p ← portable-head h
  Just (mobile λ eq → CType (C.sorts eq (convSort-sym s) ok) (run p eq))

portable-head CTRefl = Just (mobile-head (λ _ → CTRefl))
portable-head (CTRedL {u' = w} r h) = do
  ok ← canonical w
  p ← portable-head h
  Just (mobile-head λ eq → CTRedR (C.reduce-image eq r ok) (run p eq))
portable-head (CTRedR {v' = w} r h) = do
  ok ← canonical w
  p ← portable-head h
  Just (mobile-head λ eq → CTRedL (C.reduce-image eq r ok) (run p eq))
portable-head (CTSort s) = do
  ok ← inspect-sorts (convSort-sym s)
  Just (mobile-head λ eq → CTSort (C.sorts eq (convSort-sym s) ok))
portable-head CTLevel = Just (mobile-head (λ _ → CTLevel))
portable-head (CTPrimTy p q eq) with eqPrimType-sound {p1 = p} {p2 = q} eq
... | refl = Just (mobile-head (λ _ → CTRefl))
portable-head {v = TPi _ y d′ e′} (CTPi dom cod) = do
  d ← portable dom
  p ← portable cod
  Just (function d (switch {y = y} {d′ = d′} {e′ = e′} p))
portable-head {u = u} {v} _ with synEqTerm u v
... | Just (Erased refl) = Just (mobile-head (λ _ → CTRefl))
... | Nothing = Nothing

-- Recursively reverse both components before transporting the codomain.
@0 replay : Γ ⊢ a ≅ᵀ b → Maybe (Γ ⊢ b ≅ᵀ a)
@0 heads : Γ ⊢ u ≅ᵀᵐ v → Maybe (Γ ⊢ v ≅ᵀᵐ u)
replay CTypeRefl = Just CTypeRefl
replay (CType s h) = CType (convSort-sym s) <$> heads h

heads CTRefl = Just CTRefl
heads (CTRedL r p) = CTRedR r <$> heads p
heads (CTRedR r p) = CTRedL r <$> heads p
heads (CTSort s) = Just (CTSort (convSort-sym s))
heads CTLevel = Just CTLevel
heads (CTPrimTy p q eq) with eqPrimType-sound {p1 = p} {p2 = q} eq
... | refl = Just CTRefl
heads {v = TPi _ y d′ e′} (CTPi dom cod) = do
  d ← replay dom
  p ← portable cod
  Just (CTPi d (now (switch {y = y} {d′ = d′} {e′ = e′} p)))
heads {u = u} {v} _ with synEqTerm u v
... | Just (Erased refl) = Just CTRefl
... | Nothing = Nothing

@0 backward : Γ ⊢ a ≅ᵀ b → TCM (Γ ⊢ b ≅ᵀ a)
backward {Γ = Γ} {a} {b} cv with replay cv
... | Just p = return p
... | Nothing = convertType Γ b a
