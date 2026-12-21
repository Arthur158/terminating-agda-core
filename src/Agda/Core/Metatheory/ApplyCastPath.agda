{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-weaken-drop-cons)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ConvType-wk)
open import Agda.Core.Metatheory.BinderTransport using (identity)
open import Agda.Core.Metatheory.LocalSubstitution using (Solver; Cast; convert)
import Agda.Core.Metatheory.WeakeningImages as W
import Agda.Core.Metatheory.TypedCastHeads as H

module Agda.Core.Metatheory.ApplyCastPath
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 x y : Name
  @0 Γ : Context α
  @0 d d′ : Type α
  @0 v : Term α

-- Instantiating a renamed binder uses exactly the same argument.
-- Older entries need not be closed or definition-free.
opaque
  unfolding ScopeThings _≈S_
  @0 instantiate-rename : (r : Singleton α) (v : Term α) (e : Type (α ▸ y)) →
    substType (idSubst r ▹ x ↦ v) (renameTopType r e) ≡ substType (idSubst r ▹ y ↦ v) e
  instantiate-rename {α = α} {y = y} {x = x} r v e =
    trans (substType-comp l t e) (substType-ext agree e)
    where
    @0 i : α ⇒ α
    i = idSubst r
    @0 l : (α ▸ y) ⇒ (α ▸ x)
    l = liftBindSubst {x = y} {y = x} i
    @0 t : (α ▸ x) ⇒ α
    t = i ▹ x ↦ v
    @0 agree : composeSubst l t ≈S (i ▹ y ↦ v)
    agree _ (Zero ⟨ IsZero refl ⟩) = refl
    agree w (Suc n ⟨ IsSuc k ⟩) =
      let j = n ⟨ k ⟩
          p = subBindDrop {y = x} subRefl
          z = lookupSubst i w j
      in trans (lookup-composeSubst l t w (inThere j))
           (trans (cong (substTerm t) (trans
             (lookupSubst-cons-there-c {y = y} (weakenSubst p i) (TVar (⟨ x ⟩ inHere)) w j)
             (lookupSubst-weaken-c p i w j)))
           (trans (substTerm-weaken-drop-cons {y = x} i v z)
             (trans (substTerm-id r z) (sym (lookupSubst-cons-there-c {y = y} i v w j)))))

-- Weakening commutes with the domain cast. No new image search is needed.
@0 move : W.Stable Γ v d → Γ ⊢ d ≅ᵀ d′ → W.Stable Γ v d′
W.under (move h cv) cw = TyConv (W.under h cw) (ConvType-wk cw cv)

module At {@0 α} (Γ : Context α) (q : Qty) (v t : Term α) where
  module P = H.Pi {α = α} Γ q
  private variable
    @0 a b : Type α
    @0 dom : Type α
    @0 cod : Type (α ▸ x)

  @0 Pair : Type α → Type (α ▸ x) → Set
  Pair dom cod = W.Stable Γ v dom × (Γ ⊢ t ∶ substTop (singScope Γ) v cod)

  -- Input only at the first product. Every later argument typing follows.
  @0 Input : P.Path a dom cod b → Set
  Input {dom = d} {cod = e} (P.first _) = Pair d e
  Input (P.extend p _ _ _) = Input p

  @0 Needs : P.Path a dom cod b → Set
  Needs (P.first _) = ⊤
  Needs (P.extend {x = x} p _ _ cv) =
    Needs p × Cast (idSubst (singScope Γ) ▹ x ↦ v) Γ cv

  @0 solve : Solver → (p : P.Path a dom cod b) → TCM (Needs p)
  solve s (P.first _) = return tt
  solve s (P.extend {x = x} p _ _ cv) = do
    h ← solve s p
    k ← Solver.cast s (idSubst (singScope Γ) ▹ x ↦ v) Γ cv
    return (h , k)

  @0 apply : (p : P.Path a dom cod b) → Input p → Needs p → Pair dom cod
  apply (P.first _) h _ = h
  apply (P.extend {x = x} {d = d} {e′ = e′} p _ dom-cv cv) h (k , ok) =
    let (arg , value) = apply p h k
        r = singScope Γ
        cs = W.extend {a = d} {x = x} (identity Γ)
          (transport (W.Stable Γ v) (sym (substType-id r d)) arg)
        out = TyConv value (convert cs cv ok)
    in move arg dom-cv , transport (λ z → Γ ⊢ t ∶ z) (instantiate-rename {x = x} r v e′) out
