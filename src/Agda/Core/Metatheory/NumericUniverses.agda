{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Metatheory.CheckerCompleteness

open import Agda.Core.Metatheory.NumericLevels
open import Agda.Core.Metatheory.LevelComparison
open import Agda.Core.Metatheory.ConversionFragment using (Fragment; universe; ConvertsGen)
import Agda.Core.Metatheory.ConversionFragment as CF
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-Sort; ReducesTo-refl-LSuc; ConvTypeTerm-whnf-Sort)

module Agda.Core.Metatheory.NumericUniverses
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 s t : Sort α
  @0 u v : Term α

data Finite (Γ : Context α) : Sort α → Set where
  set-at : Numeric Γ u → Finite Γ (STyp u)
  prop-at : Numeric Γ u → Finite Γ (SProp u)
  strict-at : Numeric Γ u → Finite Γ (SSSet u)

@0 directions : (l : Numeric Γ u) (r : Numeric Γ v) → height l ≡ height r
  → Below Γ u Zero v × Below Γ v Zero u
directions l r e =
  inequality l r (transport (Fits (height l)) e (self (height l))) ,
  inequality r l (transport (Fits (height r)) (sym e) (self (height r)))

@0 paths : Finite Γ s → Finite Γ t → Γ ⊢ s ≅ˢ t →
  SortPath Γ s t × SortPath Γ (sucSort s) (sucSort t)
paths (set-at l) (set-at r) CSortRefl =
  let e = unique l r
      a , b = directions l r e
      c , d = directions (rise ReducesTo-refl-LSuc l) (rise ReducesTo-refl-LSuc r) (cong Suc e)
  in types a b , types c d
paths (set-at l) (set-at r) (CSortTyp p q) =
  let e = equal-height l r p q
      a , b = directions l r e
      c , d = directions (rise ReducesTo-refl-LSuc l) (rise ReducesTo-refl-LSuc r) (cong Suc e)
  in types a b , types c d
paths (prop-at l) (prop-at r) CSortRefl =
  let e = unique l r
      a , b = directions l r e
      c , d = directions (rise ReducesTo-refl-LSuc l) (rise ReducesTo-refl-LSuc r) (cong Suc e)
  in props a b , types c d
paths (prop-at l) (prop-at r) (CSortProp p q) =
  let e = equal-height l r p q
      a , b = directions l r e
      c , d = directions (rise ReducesTo-refl-LSuc l) (rise ReducesTo-refl-LSuc r) (cong Suc e)
  in props a b , types c d
paths (strict-at l) (strict-at r) CSortRefl =
  let e = unique l r
      a , b = directions l r e
      c , d = directions (rise ReducesTo-refl-LSuc l) (rise ReducesTo-refl-LSuc r) (cong Suc e)
  in strict a b , strict c d
paths (strict-at l) (strict-at r) (CSortSSet p q) =
  let e = equal-height l r p q
      a , b = directions l r e
      c , d = directions (rise ReducesTo-refl-LSuc l) (rise ReducesTo-refl-LSuc r) (cong Suc e)
  in strict a b , strict c d

@0 sort-complete : (rs : Singleton sig) → Finite Γ s → Finite Γ t → Γ ⊢ s ≅ˢ t
  → EventuallyOkGen rs (λ fl → convSortsF {{fl = fl}} Γ s t)
sort-complete {Γ = Γ} rs l r d = sorts rs Γ (fst (paths l r d))

@0 invert-universe : Γ ⊢ sortType s ≅ᵀ sortType t → Γ ⊢ s ≅ˢ t
invert-universe CTypeRefl = CSortRefl
invert-universe (CType _ h) with ConvTypeTerm-whnf-Sort h
... | k , red , cv with ReducesTo-det red ReducesTo-refl-Sort
...   | refl = cv

@0 covered : Finite Γ s → Finite Γ t → Γ ⊢ sortType s ≅ᵀ sortType t
  → Fragment Γ (sortType s) (sortType t)
covered {s = s} {t} l r cv =
  let a , b = paths l r (invert-universe {s = s} {t = t} cv)
  in universe {k = s} {l = t} b a ReducesTo-refl-Sort ReducesTo-refl-Sort

@0 universe-complete : (rs : Singleton sig) → Finite Γ s → Finite Γ t
  → Γ ⊢ sortType s ≅ᵀ sortType t → ConvertsGen rs Γ (sortType s) (sortType t)
universe-complete rs l r cv = CF.complete rs (covered l r cv)
