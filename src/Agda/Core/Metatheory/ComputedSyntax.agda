{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Checkers.Converter using (synEqTerm; synEqSort)

module Agda.Core.Metatheory.ComputedSyntax
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name

-- A partial proof of literal equality, never a conversion decision.
-- Descend through the enclosing syntax so a computed level or type
-- can be compared without reducing either side.
@0 same-type : (a b : Type α) → Maybe (Erase (a ≡ b))
@0 same-sort : (s k : Sort α) → Maybe (Erase (s ≡ k))
@0 same-term : (t v : Term α) → Maybe (Erase (t ≡ v))

same-type (El s u) (El k v) = do
  Erased refl ← same-sort s k
  Erased refl ← same-term u v
  Just (Erased refl)

same-sort (STyp u) (STyp v) = do
  Erased refl ← same-term u v
  Just (Erased refl)
same-sort (SProp u) (SProp v) = do
  Erased refl ← same-term u v
  Just (Erased refl)
same-sort (SSSet u) (SSSet v) = do
  Erased refl ← same-term u v
  Just (Erased refl)
same-sort s k = synEqSort s k

same-term (TLet x u t) (TLet y v w) =
  ifDec ((x == y) ⟨ isEquality x y ⟩) (λ where {{refl}} → do
    Erased refl ← same-term u v
    Erased refl ← same-term t w
    Just (Erased refl)) Nothing
same-term (TLam x t) (TLam y w) =
  ifDec ((x == y) ⟨ isEquality x y ⟩) (λ where {{refl}} → do
    Erased refl ← same-term t w
    Just (Erased refl)) Nothing
same-term (TPi q x a b) (TPi r y c d) with decQty q r
... | False ⟨ _ ⟩ = Nothing
... | True ⟨ refl ⟩ =
  ifDec ((x == y) ⟨ isEquality x y ⟩) (λ where {{refl}} → do
    Erased refl ← same-type a c
    Erased refl ← same-type b d
    Just (Erased refl)) Nothing
same-term (TSort s) (TSort k) = do
  Erased refl ← same-sort s k
  Just (Erased refl)
same-term (TAnn u a) (TAnn v b) = do
  Erased refl ← same-term u v
  Erased refl ← same-type a b
  Just (Erased refl)
same-term (TLSuc u) (TLSuc v) = do
  Erased refl ← same-term u v
  Just (Erased refl)
same-term (TApp u t) (TApp v w) = do
  Erased refl ← same-term u v
  Erased refl ← same-term t w
  Just (Erased refl)
same-term (TLMax u t) (TLMax v w) = do
  Erased refl ← same-term u v
  Erased refl ← same-term t w
  Just (Erased refl)
same-term u v = synEqTerm u v
