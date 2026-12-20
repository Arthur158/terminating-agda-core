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
open import Agda.Core.Metatheory.ConversionArguments using (same-name)
open import Agda.Core.Metatheory.DependentCompleteness using (Above; Checks)

open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
import Agda.Core.Metatheory.EliminationCompleteness as E
module Agda.Core.Metatheory.IndexOutcome
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 rs : Singleton sig
open E.Helpers

@0 Conflict : ∀ {r} → Singleton sig → (Γ : Context α) → TelescopicEq α r → Set
Conflict rs Γ e = Above λ i j → Σ[ stop ∈ UnificationStops Γ e ]
  runTCM (unify {{fl = j}} Γ e) (MkTCEnv rs i) ≡ Right (UnifyAbsurd stop)

-- Cancellation expands the fields and transports the remaining telescope.
-- The same rule propagates a later contradiction or a complete match.
data Outcome : Set where
  matched clashing stalled : Outcome

data Tree (Γ : Context α) : ∀ {r} → TelescopicEq α r → Outcome → Set where
  end : Tree Γ (TelEq TSNil TSNil EmptyTel) matched
  different : ∀ {x q l u v t d ps ix} {c c′ : NameDataCon d} {us vs}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r} →
    ReducesTo Γ u (TDataCon c us) →
    ReducesTo Γ v (TDataCon c′ vs) → ReducesTo Γ t (TData d ps ix) →
    (c ≡ c′ → ⊥) → Tree Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel)) clashing
  cancel : ∀ {out} {x q l u v t d ps ix} {c : NameDataCon d} {us vs}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r} →
    ReducesTo Γ u (TDataCon c us) → ReducesTo Γ v (TDataCon c vs) →
    ReducesTo Γ t (TData d ps ix) →
    (let g = singTermS us
         fields = instConIndTel (sigCons sig d c) ps
         arg = x ↦ TDataCon c (termSrepeat g) ◂ TSNil
         τ₀ = extSubst (substExtScope g (idSubst (singScope Γ))) arg
         τ = subst0 (λ ψ → ψ ⇒ (α ◂▸ dataFieldScope c)) (trans extScopeBind extScopeEmpty) τ₀) →
    Tree Γ (TelEq (concatTermS us ls) (concatTermS vs rs′) (addTel fields (substTelescope τ tel))) out →
    Tree Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel)) out

@0 Match Clash : ∀ {α r} → Context α → TelescopicEq α r → Set
Match Γ e = Tree Γ e matched
Clash Γ e = Tree Γ e clashing

@0 Success : ∀ {r} → Singleton sig → (Γ : Context α) → TelescopicEq α r → Fuel → Fuel → Set
Success rs Γ e i j = Σ[ steps ∈ UnificationSteps Γ e Γ (TelEq TSNil TSNil EmptyTel) ]
  (runTCM (unify {{fl = j}} Γ e) (MkTCEnv rs i) ≡ Right (UnifySolved Γ steps)) ×
  (unifStepsSubst (singScope Γ) steps ≡ idSubst (singScope Γ))

@0 same-con : ∀ {d} (c : NameDataCon d) → decNamesInR c c ≡ (True ⟨ refl ⟩)
same-con c with decNamesInR c c
... | True ⟨ refl ⟩ = refl
... | False ⟨ bad ⟩ = case bad refl of λ ()

@0 problem : ∀ {α r out} {Γ : Context α} {e : TelescopicEq α r} → Tree Γ e out → TelescopicEq α r
problem {e = e} _ = e

opaque
  unfolding RScope ScopeThings caseTermSCons caseTermSNil
  @0 conflict : ∀ {r} {Γ : Context α} {e : TelescopicEq α r} → Clash Γ e → Conflict rs Γ e
  @0 solve : ∀ {r} {Γ : Context α} {e : TelescopicEq α r} → Match Γ e → Above (Success rs Γ e)
  solve end = More {{None}} , λ where
    i (More {{j}}) l (FLeMore k) → UStepsNil , refl , refl
  solve {rs = rs} {Γ = Γ} {e = e}
    (cancel {u = u} {v} {t} {d} {ps} {ix} {c} {us} {vs} a b z rest) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b))
                     (pair (reduce-ok {rs = rs} z) (solve {rs = rs} rest))
    in More {{n}} , λ where
      i (More {{j}}) l (FLeMore k) →
        let ((p , ep) , (q , eq)) , (w , ew) , steps , eu , es = h i j (fLe-trans (fLe-step n) l) k
        in go rs i j p q w steps ep eq ew eu es
    where
    @0 go : (rs : Singleton sig) → ∀ i j (p : ReducesTo Γ u (TDataCon c us)) (q : ReducesTo Γ v (TDataCon c vs))
      (w : ReducesTo Γ t (TData d ps ix))
      (steps : UnificationSteps Γ (problem rest) Γ (TelEq TSNil TSNil EmptyTel)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TDataCon c us ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (TDataCon c vs ⟨ q ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (TData d ps ix ⟨ w ⟩) →
      runTCM (unify {{fl = j}} Γ (problem rest)) ρ ≡ Right (UnifySolved Γ steps) →
      unifStepsSubst (singScope Γ) steps ≡ idSubst (singScope Γ) →
      Success rs Γ e i (More {{j}})
    go (sing .sig) i j p q w steps ep eq ew eu es
      rewrite ep | eq | ew | same-name {{globals}} {{sig}} d | same-name {{globals}} {{sig}} d | same-con {d} c | eu = _ , refl , es

  conflict {rs = rs} {Γ = Γ} {e = e}
    (different {l = lev} {u} {v} {t} {d} {ps} {ix} {c = c} {c′ = c′} {us} {vs} a b z neq) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b)) (reduce-ok {rs = rs} z)
    in More {{n}} , λ where
      i (More {{j}}) l (FLeMore k) →
        let ((p , ep) , (q , eq)) , w , ew = h i j (fLe-trans (fLe-step n) l) k
        in go i j p q w ep eq ew
    where
    @0 go : ∀ i j (p : ReducesTo Γ u (TDataCon c us)) (q : ReducesTo Γ v (TDataCon c′ vs))
      (w : ReducesTo Γ t (TData d ps ix)) → (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TDataCon c us ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (TDataCon c′ vs ⟨ q ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (TData d ps ix ⟨ w ⟩) →
      Σ[ stop ∈ UnificationStops Γ e ] runTCM (unify {{fl = More {{j}}}} Γ e) ρ ≡ Right (UnifyAbsurd stop)
    go i j p q w ep eq ew rewrite ep | eq | ew | same-name d | same-name d with decNamesInR c c′
    ... | True ⟨ ok ⟩ = case neq ok of λ ()
    ... | False ⟨ _ ⟩ = _ , refl

  conflict {rs = rs} {Γ = Γ} {e = e}
    (cancel {u = u} {v} {t} {d} {ps} {ix} {c} {us} {vs} a b z rest) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b))
                     (pair (reduce-ok {rs = rs} z) (conflict {rs = rs} rest))
    in More {{n}} , λ where
      i (More {{j}}) l (FLeMore k) →
        let ((p , ep) , (q , eq)) , (w , ew) , stop , eu = h i j (fLe-trans (fLe-step n) l) k
        in go rs i j p q w stop ep eq ew eu
    where
    @0 go : (rs : Singleton sig) → ∀ i j (p : ReducesTo Γ u (TDataCon c us)) (q : ReducesTo Γ v (TDataCon c vs))
      (w : ReducesTo Γ t (TData d ps ix))
      (stop : UnificationStops Γ (problem rest)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TDataCon c us ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (TDataCon c vs ⟨ q ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (TData d ps ix ⟨ w ⟩) →
      runTCM (unify {{fl = j}} Γ (problem rest)) ρ ≡ Right (UnifyAbsurd stop) →
      Σ[ witness ∈ UnificationStops Γ e ]
        runTCM (unify {{fl = More {{j}}}} Γ e) ρ ≡ Right (UnifyAbsurd witness)
    go (sing .sig) i j p q w (UStop steps reason) ep eq ew eu
      rewrite ep | eq | ew | same-name {{globals}} {{sig}} d | same-name {{globals}} {{sig}} d | same-con {d} c | eu = _ , refl
