{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi; ReducesTo-idem)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (ReducesTo-refl-Sort; ReducesTo-refl-Level; ReducesTo-refl-PrimTy;
         ReducesTo-refl-Data; ReducesTo-refl-Rec)
open import Agda.Core.Metatheory.NeutralReduction using (neutral-left)
open import Agda.Core.Metatheory.ApplyCastPath using (move; instantiate-rename)
open import Agda.Core.Metatheory.LocalSubstitution using (Solver; attempt; planTerm; convert)
open import Agda.Core.Metatheory.LocalContraction using (bind-stable; beta-stable)
open import Agda.Core.Metatheory.ReverseDomain using (backward)
open import Agda.Core.Metatheory.DirectInspection using (decideDirectTy)
import Agda.Core.Metatheory.WeakeningImages as W

module Agda.Core.Metatheory.CastBeta
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

-- Fix the actual argument before collecting obligations. A handler
-- consumes its typing at the outermost domain when finally called.
module At {@0 α x} (Γ : Context α) (body : Term (α ▸ x)) (v : Term α) where
  private variable
    @0 a : Type α

  @0 result : Term α
  result = substTerm (idSubst (singScope Γ) ▹ x ↦ v) body

  @0 Handler : ∀ {@0 y} → Type α → Type (α ▸ y) → Set
  Handler d e = W.Stable Γ v d → Γ ⊢ result ∶ substTop (singScope Γ) v e

  @0 View : Term α → Set
  View u = Σ[ q ∈ Qty ] Σ0[ y ∈ Name ] Σ[ d ∈ Type α ] Σ[ e ∈ Type (α ▸ y) ]
    (ReducesTo Γ u (TPi q y d e) × Handler d e)

  -- The argument goes back through the domain. The contracted body
  -- goes forward through the instantiated codomain, under the old binder.
  @0 across : ∀ {@0 y z} {d d′} {e : Type (α ▸ y)} {e′ : Type (α ▸ z)} →
    Solver → Γ ⊢ d ≅ᵀ d′ → Γ , y ∶ d ⊢ e ≅ᵀ renameTopType (singScope Γ) e′ →
    Handler d e → TCM (Handler d′ e′)
  across {y = y} {e′ = e′} s dom cod k = do
    rev ← backward dom
    ok ← Solver.cast s (idSubst (singScope Γ) ▹ y ↦ v) Γ cod
    return λ arg →
      let old = move arg rev
          cv = convert (bind-stable old) cod ok
      in transport (λ b → Γ ⊢ result ∶ b) (instantiate-rename {x = y} (singScope Γ) v e′)
           (TyConv (k old) cv)

  @0 finish : ∀ {u} {@0 y q} {d e} →
    ReducesTo Γ u (TPi q y d e) → View u → Handler d e
  finish r (_ , (⟨ _ ⟩ (_ , _ , p , k))) with ReducesTo-det r p
  ... | refl = k

  -- Follow reduction wrappers without inspecting their equality proofs.
  -- Only CTPi introduces new domain and codomain obligations.
  @0 advance : ∀ {u w} → Solver → Γ ⊢ u ≅ᵀᵐ w → View u → TCM (View w)
  advance s CTRefl h = return h
  advance s (CTRedL r ct) (q , (⟨ y ⟩ (d , e , p , k))) =
    advance s ct (q , (⟨ y ⟩ (d , e ,
      transport (λ u → ReducesTo Γ u _) (sym (ReducesTo-det r p)) ReducesTo-refl-Pi , k)))
  advance s (CTRedR r ct) h = do
    (q , (⟨ y ⟩ (d , e , p , k))) ← advance s ct h
    return (q , (⟨ y ⟩ (d , e , transport (ReducesTo Γ _) (ReducesTo-idem r p) r , k)))
  advance {w = TPi q z d′ e′} s (CTPi dom cod) h = do
    k ← across {z = z} {e′ = e′} s dom cod (finish ReducesTo-refl-Pi h)
    return (q , (⟨ z ⟩ (d′ , e′ , ReducesTo-refl-Pi , k)))
  advance _ (CTSort _) (_ , (⟨ _ ⟩ (_ , _ , p , _))) with ReducesTo-det p ReducesTo-refl-Sort
  ... | ()
  advance _ CTLevel (_ , (⟨ _ ⟩ (_ , _ , p , _))) with ReducesTo-det p ReducesTo-refl-Level
  ... | ()
  advance _ (CTPrimTy _ _ _) (_ , (⟨ _ ⟩ (_ , _ , p , _))) with ReducesTo-det p ReducesTo-refl-PrimTy
  ... | ()
  advance _ (CTData _ _ _) (_ , (⟨ _ ⟩ (_ , _ , p , _))) with ReducesTo-det p ReducesTo-refl-Data
  ... | ()
  advance _ (CTRec _ _) (_ , (⟨ _ ⟩ (_ , _ , p , _))) with ReducesTo-det p ReducesTo-refl-Rec
  ... | ()
  advance _ (CTNeu n) (_ , (⟨ _ ⟩ (_ , _ , p , _))) with ReducesTo-det p (neutral-left n)
  ... | refl = case n of λ ()

  @0 prepare : Solver → Γ ⊢ TLam x body ∶ a → TCM (View (unType a))
  prepare s (TyLam {a = d} {b = e} {q = q} t) = do
    ok ← attempt (planTerm (idSubst (singScope Γ) ▹ x ↦ v) Γ t) s
    return (q , (⟨ x ⟩ (d , e , ReducesTo-refl-Pi , λ h → beta-stable h t ok)))
  prepare s (TyConv t CTypeRefl) = prepare s t
  prepare s (TyConv t (CType _ ct)) = do
    h ← prepare s t
    advance s ct h

  @0 beta : ∀ {@0 y q} {d e} → Solver → Γ ⊢ TLam x body ∶ a →
    ReducesTo Γ (unType a) (TPi q y d e) → W.Stable Γ v d →
    TCM (Γ ⊢ result ∶ substTop (singScope Γ) v e)
  beta s f r h = do
    k ← prepare s f
    return (finish r k h)

  -- Preserve any casts surrounding the application itself.
  @0 contract : Solver → Γ ⊢ TApp (TLam x body) v ∶ a → TCM (Γ ⊢ result ∶ a)
  contract s (TyConv t cv) = (λ h → TyConv h cv) <$> contract s t
  contract s (TyApp f arg) = ifDec (decideDirectTy arg)
    (λ {{h}} → beta s f ReducesTo-refl-Pi (W.direct arg h))
    (λ {{_}} → tcError "Supply a weakening-stable argument to CastBeta.At.beta")
