{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Checkers.Converter using (convertTermCheck; reduceTo)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.DependentCompleteness using (Above)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-Level; ReducesTo-refl-LZero; ReducesTo-refl-LMax; ReducesTo-refl-LSuc)
import Agda.Core.Metatheory.NumericLevels as N
import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.EliminationCompleteness as E

module Agda.Core.Metatheory.IndexLevels
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open E.Helpers
open N using (Numeric; height; base; rise; join)
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α

open import Agda.Core.Metatheory.IndexFallback public
  using (Stuck; different; Mismatch; unequal; stuck; level-head; route; reduces)

-- Delete the level comparison, instantiating the remaining telescope
-- with the reduced left side exactly as in unifyFallback.
@0 delete-level : ∀ {α β r x q o} {Γ : Context α} {Δ : Context β} {σ : α ⇒ β}
  {u v t} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
  (a : Numeric Γ u) (b : Numeric Γ v) → height a ≡ height b → ReducesTo Γ t TLevel →
  V.Plan Γ (TelEq ls rs′ (telescopeDrop (singScope Γ) (ExtendTel q x levelType tel) (level-head a))) Δ σ o →
  V.Plan Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El levelSort t) tel)) Δ σ o
delete-level a b eq rt rest =
  let l , el = N.reduce-height a (reduces a)
      r , er = N.reduce-height b (reduces b)
  in V.delete-conv (reduces a) (reduces b) rt (route a b)
       (N.compare-levels l r (trans (sym el) (trans eq er))) rest

@0 equation : Term α → Term α → TelescopicEq α ("i" ◂ mempty)
equation u v = TelEq ("i" ↦ u ◂ TSNil) ("i" ↦ v ◂ TSNil) (ExtendTel QOmega "i" levelType EmptyTel)

opaque
  unfolding RScope ScopeThings telescopeDrop
  @0 equal : (rs : Singleton sig) (a : Numeric Γ u) (b : Numeric Γ v) → height a ≡ height b →
    Above (V.Result rs Γ (equation u v) Γ (idSubst (singScope Γ)))
  equal rs a b eq = V.solve {rs = rs} (delete-level a b eq ReducesTo-refl-Level V.done)
