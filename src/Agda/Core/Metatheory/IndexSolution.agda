{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Checkers.Converter using (reduceTo)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Syntax.Strengthening using (strengthenTerm)
open import Agda.Core.Metatheory.DependentCompleteness using (Above; Checks)

open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
import Agda.Core.Metatheory.EliminationCompleteness as E
module Agda.Core.Metatheory.IndexSolution
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 rs : Singleton sig
open E.Helpers

-- Eliminate a single variable without swapping. The evidence describes the
-- three local decisions, independently of any run of the unifier.
data Refine (Γ : Context α) : ∀ {r β} → TelescopicEq α r → Context β → (α ⇒ β) → Set where
  cut-left : ∀ {x y q l u v t w} {xp : y ∈ α} {iv : IsCtxVar Γ xp}
    {d} {c : NameDataCon d} {us} {v₀ : Term (cutDrop xp)} →
    ReducesTo Γ u (TVar (⟨ y ⟩ xp)) → ReducesTo Γ v (TDataCon c us) → ReducesTo Γ t w →
    Just iv ≡ checkIsCtxVar Γ xp →
    Nothing ≡ findCycle (⟨ y ⟩ xp) (TDataCon c us) →
    Just v₀ ≡ strengthenTerm (subCutDrop {xp = xp}) (TDataCon c us) →
    (let shrink = shrinkFromCut (singScope Γ) xp v₀) →
    Refine Γ (TelEq (x ↦ u ◂ TSNil) (x ↦ v ◂ TSNil) (ExtendTel q x (El (STyp l) t) EmptyTel))
      (shrinkContext Γ shrink) (shrinkSubstToSubst shrink)

@0 Result : ∀ {r β} → Singleton sig → (Γ : Context α) → TelescopicEq α r → Context β → (α ⇒ β) → Fuel → Fuel → Set
Result rs Γ e Δ σ i j = Σ[ steps ∈ UnificationSteps Γ e Δ (TelEq TSNil TSNil EmptyTel) ]
  (runTCM (unify {{fl = j}} Γ e) (MkTCEnv rs i) ≡ Right (UnifySolved Δ steps)) ×
  (unifStepsSubst (singScope Γ) steps ≡ σ)

private
  @0 found : ∀ {A B : Set} {m : Maybe A} {a : A} {ρ : TCEnv} {z : Either String B}
    {yes : (b : A) → @0 {{Just b ≡ m}} → TCM B} {no : @0 {{Nothing ≡ m}} → TCM B} →
    (p : Just a ≡ m) → runTCM (yes a {{p}}) ρ ≡ z → runTCM (caseMaybe m yes no) ρ ≡ z
  found refl eq = eq

  @0 absent : ∀ {A B : Set} {m : Maybe A} {ρ : TCEnv} {z : Either String B}
    {yes : (b : A) → @0 {{Just b ≡ m}} → TCM B} {no : @0 {{Nothing ≡ m}} → TCM B} →
    (p : Nothing ≡ m) → runTCM (no {{p}}) ρ ≡ z → runTCM (caseMaybe m yes no) ρ ≡ z
  absent refl eq = eq

opaque
  unfolding RScope ScopeThings caseTermSCons caseTermSNil telescopeDrop
  @0 solve : ∀ {r β} {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} →
    Refine Γ e Δ σ → Above (Result rs Γ e Δ σ)
  solve {rs = rs} {Γ = Γ} {e} {Δ} {σ}
    (cut-left {x} {y} {q} {l} {u} {v} {t} {w} {xp} {iv} {d} {c} {us} {v₀} a b z var noCycle smaller) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b)) (reduce-ok {rs = rs} z)
    in More {{More {{n}}}} , λ where
      i (More {{More {{j}}}}) m (FLeMore (FLeMore k)) →
        let ((p , ep) , (r , er)) , s , es = h i j (fLe-trans (fLe-step n) (fLe-trans (fLe-step (More {{n}})) m)) k
        in go i j p r s ep er es
    where
    @0 attempt : ∀ i j →
      runTCM (trySolveVarL {{fl = More {{j}}}} {e₀ = x} Γ xp (TDataCon c us) TSNil TSNil
        (ExtendTel q x (El (STyp l) w) EmptyTel) refl) (MkTCEnv rs i) ≡
      Right (Just (UnifySolved Δ (UStepsCons (USolutionL xp iv v₀ refl smaller) UStepsNil)))
    attempt i j = found var (absent noCycle (found smaller refl))

    @0 go : ∀ i j (p : ReducesTo Γ u (TVar (⟨ y ⟩ xp))) (r : ReducesTo Γ v (TDataCon c us))
      (s : ReducesTo Γ t w) → (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TVar (⟨ y ⟩ xp) ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (TDataCon c us ⟨ r ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (w ⟨ s ⟩) →
      Result rs Γ e Δ σ i (More {{More {{j}}}})
    go i j p r s ep er es rewrite ep | er | es | attempt i j = _ , refl , refl
