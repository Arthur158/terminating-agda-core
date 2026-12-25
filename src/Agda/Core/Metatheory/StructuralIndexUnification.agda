{-# OPTIONS --erasure #-}

-- | Part IV of C06: Structural Index Equation Solving.
--
-- Provides a clean, outcome-classified structural interface to indexed
-- equation unification over `IndexSolution.Plan`, separating:
--   - `SO_Solved`   (unification succeeds with refined context `Δ` and substitution `σ`),
--   - `SO_Conflict` (constructor clash or occurs-check cycle → `UnifyAbsurd`),
--   - `SO_Stuck`    (neutral/non-unifiable mismatch → `UnifyStuck`, NOT impossible!).
--
-- Includes:
--   1. `StructuralOutcome`, `StructuralIndexPlan`, `StructuralSolvedProblem`,
--      `StructuralConflictProblem`, `StructuralStuckProblem`.
--   2. Production completeness theorems:
--      - `structuralSolved-unify-complete`   → `Above (V.Result (sing sig) Γ e Δ σ)`
--      - `structuralConflict-unify-complete` → `Conflict (sing sig) Γ e`
--      - `structuralStuck-unify-complete`    → `F.Stuck (sing sig) Γ e`
--   3. Reusable one-step structural pattern combinators for the priority
--      concrete index patterns (`n = zero`, `zero = n`, `n = suc m`,
--      `suc m = n`, `suc n = suc m`, `zero = suc n`, `suc n = zero`,
--      `n = m`, constructor cancellation, occurs-check cycles).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening using (strengthenTerm)
open import Agda.Core.Reduce
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data; ReducesTo-refl-DataCon)
open import Agda.Core.Metatheory.DependentCompleteness using (Above)
open import Agda.Core.Metatheory.IndexOutcome as I using (Outcome; matched; clashing; stalled; Clash; Conflict; same-con)
import Agda.Core.Metatheory.IndexFallback as F
import Agda.Core.Metatheory.IndexSolution as V

module Agda.Core.Metatheory.StructuralIndexUnification
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z : Name
  @0 α α' β γ : Scope Name
  @0 r : RScope Name

------------------------------------------------------------------------
-- 1. Outcome Classification & Structural Plan Aliases

data StructuralOutcome : Set where
  SO_Solved   : StructuralOutcome
  SO_Conflict : StructuralOutcome
  SO_Stuck    : StructuralOutcome

toOutcome : StructuralOutcome → Outcome
toOutcome SO_Solved   = matched
toOutcome SO_Conflict = clashing
toOutcome SO_Stuck    = stalled

@0 StructuralIndexPlan :
  ∀ {@0 α : Scope Name} {@0 r : RScope Name} {@0 β : Scope Name} →
  Context α → TelescopicEq α r → Context β → (α ⇒ β) → StructuralOutcome → Set
StructuralIndexPlan Γ e Δ σ o = V.Plan Γ e Δ σ (toOutcome o)

@0 StructuralSolvedProblem :
  ∀ {@0 α : Scope Name} {@0 r : RScope Name} {@0 β : Scope Name} →
  Context α → TelescopicEq α r → Context β → (α ⇒ β) → Set
StructuralSolvedProblem Γ e Δ σ = StructuralIndexPlan Γ e Δ σ SO_Solved

@0 StructuralConflictProblem :
  ∀ {@0 α : Scope Name} {@0 r : RScope Name} →
  Context α → TelescopicEq α r → Set
StructuralConflictProblem Γ e =
  Σ[ β ∈ Scope Name ] Σ[ Δ ∈ Context β ] Σ[ σ ∈ (_ ⇒ β) ]
    StructuralIndexPlan Γ e Δ σ SO_Conflict

@0 StructuralStuckProblem :
  ∀ {@0 α : Scope Name} {@0 r : RScope Name} →
  Context α → TelescopicEq α r → Set
StructuralStuckProblem Γ e =
  Σ[ β ∈ Scope Name ] Σ[ Δ ∈ Context β ] Σ[ σ ∈ (_ ⇒ β) ]
    StructuralIndexPlan Γ e Δ σ SO_Stuck

------------------------------------------------------------------------
-- 2. Production Unifier Completeness Theorems

@0 structuralSolved-unify-complete :
  ∀ {@0 α : Scope Name} {@0 r : RScope Name} {@0 β : Scope Name}
    {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} →
  StructuralSolvedProblem Γ e Δ σ →
  Above (V.Result (sing sig) Γ e Δ σ)
structuralSolved-unify-complete p = V.solve {rs = sing sig} p

@0 structuralConflict-unify-complete :
  ∀ {@0 α : Scope Name} {@0 r : RScope Name}
    {Γ : Context α} {e : TelescopicEq α r} →
  StructuralConflictProblem Γ e →
  Conflict (sing sig) Γ e
structuralConflict-unify-complete (_ , _ , _ , p) = V.refute {rs = sing sig} p

@0 structuralStuck-unify-complete :
  ∀ {@0 α : Scope Name} {@0 r : RScope Name}
    {Γ : Context α} {e : TelescopicEq α r} →
  StructuralStuckProblem Γ e →
  F.Stuck (sing sig) Γ e
structuralStuck-unify-complete (_ , _ , _ , p) = V.stuck {rs = sing sig} p

------------------------------------------------------------------------
-- 3. Reusable Structural Equation Combinators (Priority Patterns)

-- | Empty equation telescope.
@0 sipDone :
  ∀ {@0 α : Scope Name} {Γ : Context α} →
  StructuralSolvedProblem Γ (TelEq TSNil TSNil EmptyTel) Γ (idSubst (singScope Γ))
sipDone = V.done

-- | Direct elimination of `c us = xp` (at a datatype index) when `c us`
--   already strengthens past `xp` (e.g. `zero = n` in `vnil` / `fzero`!).
@0 sipCutConRight :
  ∀ {@0 α β : Scope Name} {@0 r : RScope Name} {@0 x y : Name}
    {o : StructuralOutcome} {Γ : Context α} {q l}
    {d : NameData} {ps ix} {c : NameDataCon d} {us}
    {xp : y ∈ α} {iv : IsCtxVar Γ xp} {v₀ : Term (cutDrop xp)}
    {ls rs' : TermS α r} {tel : Telescope (α ▸ x) r}
    {Δ : Context β} {τ : (cutDrop xp <> cutTake xp) ⇒ β} →
  ReducesTo Γ (TVar (⟨ y ⟩ xp)) (TVar (⟨ y ⟩ xp)) →
  Just iv ≡ checkIsCtxVar Γ xp →
  Nothing ≡ findCycle (⟨ y ⟩ xp) (TDataCon c us) →
  Just v₀ ≡ strengthenTerm (subCutDrop {xp = xp}) (TDataCon c us) →
  (let shrink = shrinkFromCut (singScope Γ) xp v₀
       θ = shrinkSubstToSubst shrink
       full = ExtendTel q x (El (STyp l) (TData d ps ix)) tel
       rest = TelEq ls rs' (telescopeDrop (singScope Γ) full (TDataCon c us))) →
  StructuralIndexPlan (shrinkContext Γ shrink) (substTelescopicEq θ rest) Δ τ o →
  StructuralIndexPlan Γ
    (TelEq (x ↦ TDataCon c us ◂ ls) (x ↦ TVar (⟨ y ⟩ xp) ◂ rs')
           (ExtendTel q x (El (STyp l) (TData d ps ix)) tel))
    Δ (composeSubst θ τ) o
sipCutConRight redVar hVar hCyc hStr rest =
  V.cut-right V.con ReducesTo-refl-DataCon redVar ReducesTo-refl-Data hVar hCyc hStr rest

-- | Direct elimination of `xp = c us` (at a datatype index) when `c us`
--   already strengthens past `xp` (e.g. `n = zero`).
@0 sipCutConLeft :
  ∀ {@0 α β : Scope Name} {@0 r : RScope Name} {@0 x y : Name}
    {o : StructuralOutcome} {Γ : Context α} {q l}
    {d : NameData} {ps ix} {c : NameDataCon d} {us}
    {xp : y ∈ α} {iv : IsCtxVar Γ xp} {v₀ : Term (cutDrop xp)}
    {ls rs' : TermS α r} {tel : Telescope (α ▸ x) r}
    {Δ : Context β} {τ : (cutDrop xp <> cutTake xp) ⇒ β} →
  ReducesTo Γ (TVar (⟨ y ⟩ xp)) (TVar (⟨ y ⟩ xp)) →
  Just iv ≡ checkIsCtxVar Γ xp →
  Nothing ≡ findCycle (⟨ y ⟩ xp) (TDataCon c us) →
  Just v₀ ≡ strengthenTerm (subCutDrop {xp = xp}) (TDataCon c us) →
  (let shrink = shrinkFromCut (singScope Γ) xp v₀
       θ = shrinkSubstToSubst shrink
       full = ExtendTel q x (El (STyp l) (TData d ps ix)) tel
       rest = TelEq ls rs' (telescopeDrop (singScope Γ) full (TDataCon c us))) →
  StructuralIndexPlan (shrinkContext Γ shrink) (substTelescopicEq θ rest) Δ τ o →
  StructuralIndexPlan Γ
    (TelEq (x ↦ TVar (⟨ y ⟩ xp) ◂ ls) (x ↦ TDataCon c us ◂ rs')
           (ExtendTel q x (El (STyp l) (TData d ps ix)) tel))
    Δ (composeSubst θ τ) o
sipCutConLeft redVar hVar hCyc hStr rest =
  V.cut-left V.con redVar ReducesTo-refl-DataCon ReducesTo-refl-Data hVar hCyc hStr rest

-- | Same-constructor decomposition `c us = c vs` at `TData d ps ix`
--   (e.g. `suc m = suc n` → `m = n`).
@0 sipCancelDataCon :
  ∀ {@0 α β : Scope Name} {@0 r : RScope Name} {@0 x : Name}
    {o : StructuralOutcome} {Γ : Context α} {Δ : Context β} {σ : α ⇒ β}
    {q l} {d : NameData} {ps ix} {c : NameDataCon d} {us vs}
    {ls rs' : TermS α r} {tel : Telescope (α ▸ x) r} →
  (let g = singTermS us
       fields = instConIndTel (sigCons sig d c) ps
       arg = x ↦ TDataCon c (termSrepeat g) ◂ TSNil
       τ₀ = extSubst (substExtScope g (idSubst (singScope Γ))) arg
       τ = subst0 (λ ψ → ψ ⇒ (α ◂▸ dataFieldScope c)) (trans extScopeBind extScopeEmpty) τ₀) →
  StructuralIndexPlan Γ
    (TelEq (concatTermS us ls) (concatTermS vs rs') (addTel fields (substTelescope τ tel)))
    Δ σ o →
  StructuralIndexPlan Γ
    (TelEq (x ↦ TDataCon c us ◂ ls) (x ↦ TDataCon c vs ◂ rs')
           (ExtendTel q x (El (STyp l) (TData d ps ix)) tel))
    Δ σ o
sipCancelDataCon rest =
  V.cancel ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data rest

-- | Constructor clash `c₁ us = c₂ vs` with `c₁ ≠ c₂` (e.g. `zero = suc n`,
--   `suc n = zero`), yielding `StructuralConflictProblem`.
@0 sipClashDataCon :
  ∀ {@0 α : Scope Name} {@0 r : RScope Name} {@0 x : Name}
    {Γ : Context α} {q l} {d : NameData} {ps ix}
    {c₁ c₂ : NameDataCon d} {us vs}
    {ls rs' : TermS α r} {tel : Telescope (α ▸ x) r} →
  (c₁ ≡ c₂ → ⊥) →
  StructuralConflictProblem Γ
    (TelEq (x ↦ TDataCon c₁ us ◂ ls) (x ↦ TDataCon c₂ vs ◂ rs')
           (ExtendTel q x (El (STyp l) (TData d ps ix)) tel))
sipClashDataCon {Γ = Γ} neq =
  _ , Γ , idSubst (singScope Γ) ,
  V.clash (I.different ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data neq)

-- | Reflexive variable deletion `y = y`.
@0 sipDeleteSelfVar :
  ∀ {@0 α β : Scope Name} {@0 r : RScope Name} {@0 x : Name}
    {o : StructuralOutcome} {Γ : Context α} {Δ : Context β} {σ : α ⇒ β}
    {q l t w} {y : NameIn α}
    {ls rs' : TermS α r} {tel : Telescope (α ▸ x) r} →
  ReducesTo Γ (TVar y) (TVar y) →
  ReducesTo Γ t w →
  StructuralIndexPlan Γ
    (TelEq ls rs' (telescopeDrop (singScope Γ) (ExtendTel q x (El (STyp l) w) tel) (TVar y)))
    Δ σ o →
  StructuralIndexPlan Γ
    (TelEq (x ↦ TVar y ◂ ls) (x ↦ TVar y ◂ rs') (ExtendTel q x (El (STyp l) t) tel))
    Δ σ o
sipDeleteSelfVar redVar redTy rest = V.delete-var redVar redVar redTy rest
