{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Metatheory.CoreMetatheory using (evalLevel; natAdd-zero-r; ≤ℕ-irrefl-suc)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (_≤ℕ_)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Level)
open import Agda.Core.Metatheory.ConversionArguments using (levels)
open import Agda.Core.Metatheory.LevelComparison using (Below; below-ok)
open import Agda.Core.Metatheory.OpenLevels using (Expr; symbolic; decide; Counter)
open import Agda.Core.Metatheory.OpenUniverses using (directions)
open import Agda.Core.Metatheory.IndexLevels using (equation; Stuck)
open import Agda.Core.Metatheory.IndexClassification using (Solved)
import Agda.Core.Metatheory.IndexFallback as F
import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.IndexOutcome as I
import Agda.Core.Metatheory.SymbolicLevels as S

open import Agda.Core.Metatheory.DependentCompleteness using (Above)
import Agda.Core.Metatheory.EliminationCompleteness as E

module Agda.Core.Metatheory.OpenIndexLevels
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open E.Helpers
private variable
  @0 rs : Singleton sig
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α

@0 Same : Term α → Term α → Set
Same u v = ∀ ρ → evalLevel u ρ ≡ evalLevel v ρ

@0 Apart : Term α → Term α → Set
Apart u v = Σ[ ρ ∈ (Index → Nat) ] (evalLevel u ρ ≡ evalLevel v ρ → ⊥)

private
  -- Compare outcomes only at a common pair of sufficient budgets.
  @0 common-budget : ∀ {P Q : Fuel → Fuel → Set} → Above P → Above Q →
    Σ[ n ∈ Fuel ] P n n × Q n n
  common-budget p q = let n , h = pair p q in n , h n n (fLe-refl n) (fLe-refl n)

  @0 derivation : Below Γ u Zero v → Γ ⊢ u +[ Zero ]≤ˡ v
  derivation {Γ = Γ} p =
    let n , h = below-ok (sing sig) Γ p
    in fst (h n n (fLe-refl n) (fLe-refl n))

  @0 separate : Counter u Zero v → Apart u v
  separate {u = u} {v} (ρ , bad) = ρ , λ eq → ≤ℕ-irrefl-suc
    (transport (suc (evalLevel v ρ) ≤ℕ_) (trans (natAdd-zero-r (evalLevel u ρ)) eq) bad)

@0 decide-equality : Expr Γ u → Expr Γ v → Either (Same u v) (Apart u v)
decide-equality {u = u} {v} a b with decide Zero a b | decide Zero b a
... | Left p | Left q = Left (S.equal (symbolic a) (symbolic b) (derivation p) (derivation q))
... | Right bad | _ = Right (separate {u = u} {v} bad)
... | Left _ | Right bad = let ρ , neq = separate {u = v} {u} bad in Right (ρ , λ eq → neq (sym eq))

-- A bare variable may be solved by a cut. Require evidence that the
-- reduced heads actually take the conversion path before classifying them.
opaque
  unfolding RScope ScopeThings telescopeDrop
  @0 match : (rs : Singleton sig) → F.Fallback u v → Expr Γ u → Expr Γ v → Same u v →
    Solved rs Γ u v
  match {Γ = Γ} rs path a b eq =
    let p , q = directions a b eq
    in V.solve {rs = rs} (V.delete-conv (S.fixed (symbolic a)) (S.fixed (symbolic b))
         ReducesTo-refl-Level path (levels p q) V.done)

@0 mismatch : F.Fallback u v → Expr Γ u → Expr Γ v → Apart u v →
  F.Mismatch Γ (equation u v)
mismatch path a b (ρ , neq) = F.apart (S.fixed (symbolic a)) (S.fixed (symbolic b))
  path (λ cv → neq (S.conversion (symbolic a) (symbolic b) cv ρ)) ReducesTo-refl-Level

@0 classify : (rs : Singleton sig) → F.Fallback u v → Expr Γ u → Expr Γ v →
  Either (Same u v × Solved rs Γ u v) (Apart u v × Stuck rs Γ (equation u v))
classify rs path a b with decide-equality a b
... | Left eq = Left (eq , match rs path a b eq)
... | Right bad = Right (bad , F.stuck rs (mismatch path a b bad))

@0 solved-equal : F.Fallback u v → Expr Γ u → Expr Γ v → Solved rs Γ u v → Same u v
solved-equal {rs = rs} path a b ok with classify rs path a b
... | Left (eq , _) = eq
... | Right (_ , bad) with common-budget ok bad
... | _ , (_ , p , _) , _ , q with trans (sym p) q
... | ()

@0 stuck-apart : F.Fallback u v → Expr Γ u → Expr Γ v → Stuck rs Γ (equation u v) → Apart u v
stuck-apart {rs = rs} path a b bad with classify rs path a b
... | Right (neq , _) = neq
... | Left (_ , ok) with common-budget ok bad
... | _ , (_ , p , _) , _ , q with trans (sym p) q
... | ()

@0 no-conflict : F.Fallback u v → Expr Γ u → Expr Γ v → I.Conflict rs Γ (equation u v) → ⊥
no-conflict {rs = rs} path a b clash with classify rs path a b
... | Left (_ , ok) with common-budget ok clash
...   | _ , (_ , p , _) , _ , q with trans (sym p) q
...     | ()
no-conflict {rs = rs} path a b clash | Right (_ , bad) with common-budget bad clash
...   | _ , (_ , p) , _ , q with trans (sym p) q
...     | ()
