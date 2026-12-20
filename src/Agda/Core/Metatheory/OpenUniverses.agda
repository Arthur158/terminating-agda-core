{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Metatheory.CheckerCompleteness

open import Agda.Core.Metatheory.OpenLevels using (Expr; rise; symbolic; complete)
open import Agda.Core.Metatheory.NumericUniverses using (invert-universe)
open import Agda.Core.Metatheory.CoreMetatheory using (evalLevel; natAdd-zero-r)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (_≤ℕ_; ≤ℕ-refl)
import Agda.Core.Metatheory.SymbolicLevels as S
open import Agda.Core.Metatheory.LevelComparison
open import Agda.Core.Metatheory.ConversionFragment using (Fragment; universe; ConvertsGen)
import Agda.Core.Metatheory.ConversionFragment as CF
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-Sort)

module Agda.Core.Metatheory.OpenUniverses
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 s t : Sort α
  @0 u v : Term α

data Finite (Γ : Context α) : Sort α → Set where
  set-at : Expr Γ u → Finite Γ (STyp u)
  prop-at : Expr Γ u → Finite Γ (SProp u)
  strict-at : Expr Γ u → Finite Γ (SSSet u)

-- Recover both comparison paths from pointwise equality. The outer
-- comparison of sort types uses the successor of each original level.
@0 directions : Expr Γ u → Expr Γ v → (∀ ρ → evalLevel u ρ ≡ evalLevel v ρ) →
  Below Γ u Zero v × Below Γ v Zero u
directions {u = u} {v} a b eq =
  complete a b (λ ρ → transport ((evalLevel u ρ + zero) ≤ℕ_)
    (trans (natAdd-zero-r (evalLevel u ρ)) (eq ρ)) ≤ℕ-refl) ,
  complete b a (λ ρ → transport ((evalLevel v ρ + zero) ≤ℕ_)
    (trans (natAdd-zero-r (evalLevel v ρ)) (sym (eq ρ))) ≤ℕ-refl)

@0 paired : Expr Γ u → Expr Γ v → (∀ ρ → evalLevel u ρ ≡ evalLevel v ρ) →
  (Below Γ u Zero v × Below Γ v Zero u) ×
  (Below Γ (TLSuc u) Zero (TLSuc v) × Below Γ (TLSuc v) Zero (TLSuc u))
paired a b eq = directions a b eq , directions (rise a) (rise b) (λ ρ → cong suc (eq ρ))

@0 paths : Finite Γ s → Finite Γ t → Γ ⊢ s ≅ˢ t →
  SortPath Γ s t × SortPath Γ (sucSort s) (sucSort t)
paths (set-at l) (set-at r) CSortRefl =
  let (a , b) , c , d = paired l r (λ _ → refl)
  in types a b , types c d
paths (set-at l) (set-at r) (CSortTyp p q) =
  let (a , b) , c , d = paired l r (S.equal (symbolic l) (symbolic r) p q)
  in types a b , types c d
paths (prop-at l) (prop-at r) CSortRefl =
  let (a , b) , c , d = paired l r (λ _ → refl)
  in props a b , types c d
paths (prop-at l) (prop-at r) (CSortProp p q) =
  let (a , b) , c , d = paired l r (S.equal (symbolic l) (symbolic r) p q)
  in props a b , types c d
paths (strict-at l) (strict-at r) CSortRefl =
  let (a , b) , c , d = paired l r (λ _ → refl)
  in strict a b , strict c d
paths (strict-at l) (strict-at r) (CSortSSet p q) =
  let (a , b) , c , d = paired l r (S.equal (symbolic l) (symbolic r) p q)
  in strict a b , strict c d

@0 sort-complete : (rs : Singleton sig) → Finite Γ s → Finite Γ t → Γ ⊢ s ≅ˢ t
  → EventuallyOkGen rs (λ fl → convSortsF {{fl = fl}} Γ s t)
sort-complete {Γ = Γ} rs l r d = sorts rs Γ (fst (paths l r d))

@0 covered : Finite Γ s → Finite Γ t → Γ ⊢ sortType s ≅ᵀ sortType t
  → Fragment Γ (sortType s) (sortType t)
covered {s = s} {t} l r cv =
  let a , b = paths l r (invert-universe {s = s} {t = t} cv)
  in universe {k = s} {l = t} b a ReducesTo-refl-Sort ReducesTo-refl-Sort

@0 universe-complete : (rs : Singleton sig) → Finite Γ s → Finite Γ t
  → Γ ⊢ sortType s ≅ᵀ sortType t → ConvertsGen rs Γ (sortType s) (sortType t)
universe-complete rs l r cv = CF.complete rs (covered l r cv)
