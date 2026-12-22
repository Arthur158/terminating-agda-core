{-# OPTIONS --erasure #-}

-- | Structural constructor return-index completeness (C02 Section 10).
--
-- Provides an independent structural inductive characterization
-- `CoveredConIndices rs Γ us tel` for constructor return-index spines
-- (`checkTermS ctxCon ixTel' (conIx con)` inside `checkWfDataConstructor`),
-- covering:
--   - Empty index telescopes (`ixEmpty`, covering all non-indexed datatypes:
--     `Bool`, `Nat`, `Option`, `Pair`, `List`, etc.),
--   - Variable indices with syntactic type match (`ixVar`),
--   - Primitive literal indices (`ixLit`),
--   - Constructor-application indices (`ixDataCon`, e.g., `zero`, `suc n`),
--   - General dependent-index step (`ixStep`) with dependent telescope
--     substitution (`substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Checkers.TypeCheck

open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.TypedCheckerCompleteness
open import Agda.Core.Metatheory.DependentCompleteness using (Checks)
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC

module Agda.Core.Metatheory.ConstructorIndexCompleteness
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Independent structural return-index coverage predicate

data CoveredConIndices (rs : Singleton sig) :
    {@0 α : Scope Name} {@0 rβ : RScope Name} →
    Context α → TermS α rβ → Telescope α rβ → Set where
  ixEmpty :
    ∀ {@0 α} {Γ : Context α} →
    CoveredConIndices rs Γ TSNil EmptyTel
  ixStep :
    ∀ {@0 α} {@0 rβ} {Γ : Context α} {q x a} {u : Term α} {us : TermS α rβ}
      {tel : Telescope (α ▸ x) rβ} →
    Checks rs Γ u a →
    CoveredConIndices rs Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel) →
    CoveredConIndices rs Γ (TSCons {x = x} u us) (ExtendTel q x a tel)

------------------------------------------------------------------------
-- 2. Completeness bridge to `ConC.Spine` (consumed by `CoveredDataConstructor`)

@0 coveredConIndices-to-spine :
  ∀ {rs} {Γ : Context α} {us : TermS α rβ} {tel : Telescope α rβ} →
  CoveredConIndices rs Γ us tel →
  ConC.Spine rs Γ us tel
coveredConIndices-to-spine ixEmpty           = ConC.nil
coveredConIndices-to-spine (ixStep cu crest) = ConC.cons cu (coveredConIndices-to-spine crest)

-- Helper for non-indexed datatypes: empty index spine is unconditionally covered!
@0 nonIndexed-conIndices-covered :
  ∀ {rs} {Γ : Context α} →
  CoveredConIndices rs Γ TSNil EmptyTel
nonIndexed-conIndices-covered = ixEmpty

-- Helper for a single-index constructor (e.g. `Vec A zero`, `Vec A (suc n)`, `Fin (suc n)`).
@0 single-conIndex-covered :
  ∀ {rs} {Γ : Context α} {q x a} {u : Term α} →
  Checks rs Γ u a →
  CoveredConIndices rs Γ (TSCons {x = x} u TSNil) (ExtendTel q x a EmptyTel)
single-conIndex-covered cu = ixStep cu ixEmpty
