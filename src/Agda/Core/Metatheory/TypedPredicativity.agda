{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.LevelDepth
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-LSuc)

module Agda.Core.Metatheory.TypedPredicativity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 s t : Sort α
  @0 a : Type α
  @0 i j : Index

-- Only equality within a family is needed. No comparison across families
-- is inferred from these numbers.
@0 index : Nat → Index
index zero = Zero
index (suc n) = Suc (index n)

@0 Rank : Context α → Sort α → Index → Set
Rank Γ (STyp u) i = Depth Γ u i
Rank Γ (SProp u) i = Depth Γ u i
Rank Γ (SSSet u) i = Depth Γ u i
Rank Γ (SInf n) i = index n ≡ i
Rank Γ (SPropInf n) i = index n ≡ i
Rank Γ (SSSetInf n) i = index n ≡ i

@0 next : (s : Sort α) → Rank Γ s i → Rank Γ (sucSort s) (Suc i)
next (STyp _) = rise ReducesTo-refl-LSuc
next (SProp _) = rise ReducesTo-refl-LSuc
next (SSSet _) = rise ReducesTo-refl-LSuc
next (SInf _) = cong Suc
next (SPropInf _) = cong Suc
next (SSSetInf _) = cong Suc

@0 single : (s : Sort α) → Rank Γ s i → Rank Γ s j → i ≡ j
single (STyp _) = unique
single (SProp _) = unique
single (SSSet _) = unique
single (SInf _) refl refl = refl
single (SPropInf _) refl refl = refl
single (SSSetInf _) refl refl = refl

@0 backward : Γ ⊢ s ≅ˢ t → Rank Γ t i → Rank Γ s i
backward CSortRefl h = h
backward (CSortTyp p q) = preserve p q
backward (CSortProp p q) = preserve p q
backward (CSortSSet p q) = preserve p q
backward (CSortInf _ _ refl) h = h
backward (CSortPropInf _ _ refl) h = h
backward (CSortSSetInf _ _ refl) h = h

-- Follow the outer sort of the type through every cast, even when the
-- intermediate type is an arbitrary computation or lacks formation evidence.
@0 formation-rank : Γ ⊢ TSort s ∶ a → Rank Γ (typeSort a) i
  → Rank Γ (sucSort (sucSort s)) i
formation-rank (TyType _) h = h
formation-rank (TyProp _) h = h
formation-rank (TySSet _) h = h
formation-rank TyInf h = h
formation-rank TyPropInf h = h
formation-rank TySSetInf h = h
formation-rank (TyConv d CTypeRefl) h = formation-rank d h
formation-rank (TyConv d (CType cv _)) h = formation-rank d (backward cv h)

@0 no-self : (s : Sort α) → Rank Γ s i → Γ ⊢ TSort s ∶ sortType s → ⊥
no-self {Γ = Γ} {i = i} s h d = no-next (single {Γ = Γ} (sucSort (sucSort s))
  (formation-rank d (next {Γ = Γ} s h)) (next {Γ = Γ} (sucSort s) (next {Γ = Γ} s h)))
  where
    no-next : ∀ {i} → i ≡ Suc i → ⊥
    no-next ()

open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicUniverses using (next-kind; sort-formed)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)

-- Conversely, if a level can be certified locally, a cycle at that
-- level is sufficient to construct an entire recursive self-typing tree.
@0 cycle-to-self : ∀ {u} → Γ ⊢ⁱ u ∶ levelType → Γ ⊢ TLSuc u +[ Zero ]≤ˡ u
  → Γ ⊢ⁱ TSort (STyp u) ∶ sortType (STyp u)
cycle-to-self {Γ = Γ} {u} (d , n , p) cycle =
  let cv : Γ ⊢ sortType (STyp (TLSuc u)) ≅ᵀ sortType (STyp u)
      cv = CType (CSortTyp (LLSucL (LLSucBoth cycle)) (LLSucR LLRefl))
                 (CTSort (CSortTyp cycle (LLSucR LLRefl)))
      i , t = attach (TyType d)
        (sort-formed {s = STyp (TLSuc u)} (next-kind {s = STyp u} (n , d , p))) n p
  in TyConv (TyType d) cv , attach (TyConv (TyType d) cv)
    (sort-formed {s = STyp u} (n , d , p)) i t

import Agda.Core.Metatheory.NumericLevels as N
import Agda.Core.Metatheory.SymbolicLevels as S
open import Agda.Core.Metatheory.NeutralReduction using (neutral)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-LZero; ReducesTo-refl-LMax)
import Agda.Core.Metatheory.LevelDepth as D

@0 numeric : ∀ {u} (l : N.Numeric Γ u) → Depth Γ u (N.height l)
numeric (N.base p) = D.leaf p refl
numeric (N.rise p l) = rise p (numeric l)
numeric (N.join p l r) = join p (numeric l) (numeric r)

@0 symbolic : ∀ {u} → S.Symbolic Γ u → Σ[ i ∈ Index ] Depth Γ u i
symbolic {Γ = Γ} (S.atom n) = Zero , D.leaf (neutral n) (right-atom n)
  where
    right-atom : ∀ {u v a} → Γ ⊢ u ~ v ∶ a → atomic v ≡ True
    right-atom (CNVar _) = refl
    right-atom (CNDef _) = refl
    right-atom (CNApp _ _ _) = refl
    right-atom (CNProj _ _ _) = refl
    right-atom (CNCase _ _ _ _ _ _ _ _ _ _ _) = refl
symbolic S.base = Zero , D.leaf ReducesTo-refl-LZero refl
symbolic (S.rise l) = _ , rise ReducesTo-refl-LSuc (snd (symbolic l))
symbolic (S.join l r) = _ , join ReducesTo-refl-LMax (snd (symbolic l)) (snd (symbolic r))
