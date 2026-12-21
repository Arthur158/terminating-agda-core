{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.EquationConversion
  using (module Support)
open import Agda.Core.Metatheory.ReductionSubst using (IsStableWHNF)
open import Agda.Core.Metatheory.StableConversion using (canonical; same-head)

module Agda.Core.Metatheory.EquationInspection
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α
  @0 s t : Sort α

-- Inspect the proof already returned by the converter. A failed syntactic
-- test on neutral terms is inconclusive, so this is a partial recognizer.
private
  @0 both : ∀ {A B : Set} → Maybe A → Maybe B → Maybe (A × B)
  both (Just p) (Just q) = Just (p , q)
  both _ _ = Nothing

  @0 identical : (u v : Term α) → Maybe (u ≡ v)
  identical u v with same-head u v
  ... | Just (Erased p) = Just p
  ... | Nothing = Nothing

module Inspect (@0 Accept : ∀ {@0 α} → Term α → Set)
  (@0 test : ∀ {@0 α} (w : Term α) → Maybe (Accept w)) where
  open Support Accept

  @0 inspect-levels : ∀ {i} → (p : Γ ⊢ u +[ i ]≤ˡ v) → Maybe (LevelsOK p)
  @0 inspect-sorts : (p : Γ ⊢ s ≅ˢ t) → Maybe (SortsOK p)
  @0 inspect-types : (p : Γ ⊢ a ≅ᵀ b) → Maybe (TypesOK p)
  @0 inspect-heads : (p : Γ ⊢ u ≅ᵀᵐ v) → Maybe (HeadsOK p)
  @0 inspect-terms : (p : Γ ⊢ u ≅ v ∶ a) → Maybe (TermsOK p)
  @0 inspect-spines : ∀ {@0 r} {Γ : Context α} {us vs : TermS α r} {tel} → (p : Γ ⊢ˢ us ⇔ vs ∶ tel) → Maybe (SpinesOK p)

  inspect-levels LLRefl = Just tt
  inspect-levels LLZero = Just tt
  inspect-levels (LLSucL p) = inspect-levels p
  inspect-levels (LLSucR p) = inspect-levels p
  inspect-levels (LLSucBoth p) = inspect-levels p
  inspect-levels (LLMaxL p q) = both (inspect-levels p) (inspect-levels q)
  inspect-levels (LLMaxR1 p) = inspect-levels p
  inspect-levels (LLMaxR2 p) = inspect-levels p
  inspect-levels (LLRedL {u' = w} _ p) = both (test w) (inspect-levels p)
  inspect-levels (LLRedR {v' = w} _ p) = both (test w) (inspect-levels p)
  inspect-levels {u = u} {v} (LLNeu _) = identical u v

  inspect-sorts (CSortTyp p q) = both (inspect-levels p) (inspect-levels q)
  inspect-sorts (CSortProp p q) = both (inspect-levels p) (inspect-levels q)
  inspect-sorts (CSortSSet p q) = both (inspect-levels p) (inspect-levels q)
  inspect-sorts CSortRefl = Just tt
  inspect-sorts (CSortInf _ _ _) = Just tt
  inspect-sorts (CSortPropInf _ _ _) = Just tt
  inspect-sorts (CSortSSetInf _ _ _) = Just tt

  inspect-types CTypeRefl = Just tt
  inspect-types (CType p q) = both (inspect-sorts p) (inspect-heads q)

  inspect-heads CTRefl = Just tt
  inspect-heads (CTRedL {u' = w} _ p) = both (test w) (inspect-heads p)
  inspect-heads (CTRedR {v' = w} _ p) = both (test w) (inspect-heads p)
  inspect-heads (CTSort p) = inspect-sorts p
  inspect-heads CTLevel = Just tt
  inspect-heads (CTPrimTy _ _ _) = Just tt
  inspect-heads (CTPi p q) = both (inspect-types p) (inspect-types q)
  inspect-heads (CTData _ p q) = both (inspect-spines p) (inspect-spines q)
  inspect-heads (CTRec _ p) = inspect-spines p
  inspect-heads {u = u} {v} (CTNeu _) = identical u v

  inspect-terms CRefl = Just tt
  inspect-terms (CPropIrrel _) = Just tt
  inspect-terms (CTyRed {ta' = w} _ p) = both (test w) (inspect-terms p)
  inspect-terms (CFunEta p) = inspect-terms p
  inspect-terms (CRecEta _ _ _ p) = inspect-spines p
  inspect-terms (CRedL {u' = w} _ p) = both (test w) (inspect-terms p)
  inspect-terms (CRedR {v' = w} _ p) = both (test w) (inspect-terms p)
  inspect-terms (CDataCon _ p) = inspect-spines p
  inspect-terms (CRecCon _ p) = inspect-spines p
  inspect-terms (CTypeTerm p) = inspect-heads p
  inspect-terms (CLevel p q) = both (inspect-levels p) (inspect-levels q)
  inspect-terms (CLit _ _ _ _ _) = Just tt
  inspect-terms {u = u} {v} (CNeu _) = identical u v

  inspect-spines CSNil = Just tt
  inspect-spines (CSCons p q) = both (inspect-terms p) (inspect-spines q)

open Inspect IsStableWHNF canonical public
