{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Checkers.Converter using (reduceTo)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Syntax.Strengthening using (strengthenTerm)
open import Agda.Core.Metatheory.DependentCompleteness using (Above)

open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
import Agda.Core.Metatheory.EliminationCompleteness as E
open import Agda.Core.Metatheory.IndexOutcome using (same-con)
open import Agda.Core.Metatheory.ConversionArguments using (same-name)
module Agda.Core.Metatheory.IndexSolution
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 rs : Singleton sig
open E.Helpers

-- Cuts apply their substitution to the residual equations before recursion.
-- Constructor cancellation expands fields without changing the context.
data Refine : ∀ {α r β} → Context α → TelescopicEq α r → Context β → (α ⇒ β) → Set where
  done : ∀ {α} {Γ : Context α} → Refine Γ (TelEq TSNil TSNil EmptyTel) Γ (idSubst (singScope Γ))
  cancel : ∀ {α β} {Γ : Context α} {Δ : Context β} {σ : α ⇒ β} {x q l u v t d ps ix} {c : NameDataCon d} {us vs}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r} →
    ReducesTo Γ u (TDataCon c us) → ReducesTo Γ v (TDataCon c vs) →
    ReducesTo Γ t (TData d ps ix) →
    (let g = singTermS us
         fields = instConIndTel (sigCons sig d c) ps
         arg = x ↦ TDataCon c (termSrepeat g) ◂ TSNil
         τ₀ = extSubst (substExtScope g (idSubst (singScope Γ))) arg
         τ = subst0 (λ ψ → ψ ⇒ (α ◂▸ dataFieldScope c)) (trans extScopeBind extScopeEmpty) τ₀) →
    Refine Γ (TelEq (concatTermS us ls) (concatTermS vs rs′) (addTel fields (substTelescope τ tel))) Δ σ →
    Refine Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel)) Δ σ
  cut-left : ∀ {α} {Γ : Context α} {x y q l u v t w} {xp : y ∈ α} {iv : IsCtxVar Γ xp}
    {d} {c : NameDataCon d} {us} {v₀ : Term (cutDrop xp)}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
    {β} {Δ : Context β} {τ : (cutDrop xp <> cutTake xp) ⇒ β} →
    ReducesTo Γ u (TVar (⟨ y ⟩ xp)) → ReducesTo Γ v (TDataCon c us) → ReducesTo Γ t w →
    Just iv ≡ checkIsCtxVar Γ xp →
    Nothing ≡ findCycle (⟨ y ⟩ xp) (TDataCon c us) →
    Just v₀ ≡ strengthenTerm (subCutDrop {xp = xp}) (TDataCon c us) →
    (let shrink = shrinkFromCut (singScope Γ) xp v₀
         θ = shrinkSubstToSubst shrink
         full = ExtendTel q x (El (STyp l) w) tel
         rest = TelEq ls rs′ (telescopeDrop (singScope Γ) full (TDataCon c us))) →
    Refine (shrinkContext Γ shrink) (substTelescopicEq θ rest) Δ τ →
    Refine Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel))
      Δ (composeSubst θ τ)
  cut-right : ∀ {α} {Γ : Context α} {x y q l u v t w} {xp : y ∈ α} {iv : IsCtxVar Γ xp}
    {d} {c : NameDataCon d} {us} {v₀ : Term (cutDrop xp)}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
    {β} {Δ : Context β} {τ : (cutDrop xp <> cutTake xp) ⇒ β} →
    ReducesTo Γ u (TDataCon c us) → ReducesTo Γ v (TVar (⟨ y ⟩ xp)) → ReducesTo Γ t w →
    Just iv ≡ checkIsCtxVar Γ xp →
    Nothing ≡ findCycle (⟨ y ⟩ xp) (TDataCon c us) →
    Just v₀ ≡ strengthenTerm (subCutDrop {xp = xp}) (TDataCon c us) →
    (let shrink = shrinkFromCut (singScope Γ) xp v₀
         θ = shrinkSubstToSubst shrink
         full = ExtendTel q x (El (STyp l) w) tel
         rest = TelEq ls rs′ (telescopeDrop (singScope Γ) full (TDataCon c us))) →
    Refine (shrinkContext Γ shrink) (substTelescopicEq θ rest) Δ τ →
    Refine Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel))
      Δ (composeSubst θ τ)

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

  @0 bind-ok : ∀ {A B : Set} {z : Either String A} {w : A} {f : A → Either String B} {v} →
    z ≡ Right w → f w ≡ v → either Left f z ≡ v
  bind-ok refl p = p

  @0 right-id : ∀ {α β} (θ : α ⇒ β) (r : Singleton β) → composeSubst θ (idSubst r) ≡ θ
  right-id SNil r = refl
  right-id (SCons θ u) r rewrite right-id θ r | substTerm-id r u = refl

  @0 unique : ∀ {α : Scope Name} (a b : Singleton α) → a ≡ b
  unique (sing _) (sing _) = refl

  -- The executable substitution skips the identity at the last cut.
  @0 direct : ∀ {α β r s} {Γ : Context α} {Θ : Context β}
    {e : TelescopicEq α r} {e′ : TelescopicEq β s} → UnificationStep Γ e Θ e′ → Set
  direct (USolutionL _ _ _ _ _) = ⊤
  direct (USolutionR _ _ _ _ _) = ⊤
  direct _ = ⊥

  @0 combine : ∀ {α β γ r s t} {Γ : Context α} {Θ : Context β} {Δ : Context γ}
    {e : TelescopicEq α r} {e′ : TelescopicEq β s} {e″ : TelescopicEq γ t}
    (st : UnificationStep Γ e Θ e′) → direct st →
    (steps : UnificationSteps Θ e′ Δ e″) →
    unifStepsSubst (singScope Γ) (UStepsCons st steps) ≡
      composeSubst (unifStepSubst (singScope Γ) st) (unifStepsSubst (singScope Θ) steps)
  combine {Γ = Γ} {Θ} st@(USolutionL xp _ _ _ _) _ UStepsNil =
    sym (right-id (unifStepSubst (singScope Γ) st) (singScope Θ))
  combine {Γ = Γ} {Θ} st@(USolutionR xp _ _ _ _) _ UStepsNil =
    sym (right-id (unifStepSubst (singScope Γ) st) (singScope Θ))
  combine {Γ = Γ} {Θ} (USolutionL xp _ _ _ _) _ (UStepsCons _ _)
    rewrite unique (cutSing (singScope Γ) xp) (singScope Θ) = refl
  combine {Γ = Γ} {Θ} (USolutionR xp _ _ _ _) _ (UStepsCons _ _)
    rewrite unique (cutSing (singScope Γ) xp) (singScope Θ) = refl

  @0 ctx : ∀ {α β r} {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} →
    Refine Γ e Δ σ → Context α
  ctx {Γ = Γ} _ = Γ

  @0 problem : ∀ {α β r} {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} →
    Refine Γ e Δ σ → TelescopicEq α r
  problem {e = e} _ = e

opaque
  unfolding RScope ScopeThings caseTermSCons caseTermSNil
  @0 solve : ∀ {r β} {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} →
    Refine Γ e Δ σ → Above (Result rs Γ e Δ σ)
  solve done = More {{None}} , λ where
    i (More {{j}}) m (FLeMore k) → UStepsNil , refl , refl
  solve {rs = rs} {Γ = Γ} {e} {Δ} {σ}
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
      (steps : UnificationSteps Γ (problem rest) Δ (TelEq TSNil TSNil EmptyTel)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TDataCon c us ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (TDataCon c vs ⟨ q ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (TData d ps ix ⟨ w ⟩) →
      runTCM (unify {{fl = j}} Γ (problem rest)) ρ ≡ Right (UnifySolved Δ steps) →
      unifStepsSubst (singScope Γ) steps ≡ σ →
      Result rs Γ e Δ σ i (More {{j}})
    go (sing .sig) i j p q w steps ep eq ew eu es
      rewrite ep | eq | ew | same-name {{globals}} {{sig}} d | same-name {{globals}} {{sig}} d | same-con {{globals}} {{sig}} {d} c | eu = _ , refl , es

  solve {rs = rs} {Γ = Γ} {e} {Δ} {σ}
    (cut-left {x = x} {y} {q} {l} {u} {v} {t} {w} {xp} {iv} {d} {c} {us} {v₀}
      {ls = ls} {rs′} {tel} {τ = τ} a b z var noCycle smaller rest) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b))
                     (pair (reduce-ok {rs = rs} z) (solve {rs = rs} rest))
    in More {{n}} , λ where
      i (More {{j}}) m (FLeMore k) →
        let ((p , ep) , (r , er)) , (s , es) , steps , eu , eq = h i j (fLe-trans (fLe-step n) m) k
        in go i j p r s steps ep er es eu eq
    where
    @0 attempt : ∀ i j (steps : UnificationSteps (ctx rest) (problem rest) Δ (TelEq TSNil TSNil EmptyTel)) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) (MkTCEnv rs i) ≡ Right (UnifySolved Δ steps) →
      runTCM (trySolveVarL {{fl = j}} {e₀ = x} Γ xp (TDataCon c us) ls rs′
        (ExtendTel q x (El (STyp l) w) tel) refl) (MkTCEnv rs i) ≡
      Right (Just (UnifySolved Δ (UStepsCons (USolutionL xp iv v₀ refl smaller) steps)))
    attempt i j steps eu = found var (absent noCycle (found smaller (bind-ok eu refl)))

    @0 go : ∀ i j (p : ReducesTo Γ u (TVar (⟨ y ⟩ xp))) (r : ReducesTo Γ v (TDataCon c us))
      (s : ReducesTo Γ t w) (steps : UnificationSteps (ctx rest) (problem rest) Δ (TelEq TSNil TSNil EmptyTel)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right ((TVar (⟨ y ⟩ xp)) ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right ((TDataCon c us) ⟨ r ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (w ⟨ s ⟩) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) ρ ≡ Right (UnifySolved Δ steps) →
      unifStepsSubst (singScope (ctx rest)) steps ≡ τ →
      Result rs Γ e Δ σ i (More {{j}})
    go i j p r s steps ep er es eu eq rewrite ep | er | es | attempt i j steps eu =
      _ , refl , trans (combine (USolutionL {δ₁ = ls} {δ₂ = rs′} {Γ = Γ} xp iv
        {u = TDataCon c us} v₀ {Ξ = ExtendTel q x (El (STyp l) w) tel} refl smaller) tt steps)
        (cong (composeSubst (shrinkSubstToSubst (shrinkFromCut (singScope Γ) xp v₀))) eq)
  solve {rs = rs} {Γ = Γ} {e} {Δ} {σ}
    (cut-right {x = x} {y} {q} {l} {u} {v} {t} {w} {xp} {iv} {d} {c} {us} {v₀}
      {ls = ls} {rs′} {tel} {τ = τ} a b z var noCycle smaller rest) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b))
                     (pair (reduce-ok {rs = rs} z) (solve {rs = rs} rest))
    in More {{n}} , λ where
      i (More {{j}}) m (FLeMore k) →
        let ((p , ep) , (r , er)) , (s , es) , steps , eu , eq = h i j (fLe-trans (fLe-step n) m) k
        in go i j p r s steps ep er es eu eq
    where
    @0 attempt : ∀ i j (steps : UnificationSteps (ctx rest) (problem rest) Δ (TelEq TSNil TSNil EmptyTel)) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) (MkTCEnv rs i) ≡ Right (UnifySolved Δ steps) →
      runTCM (trySolveVarR {{fl = j}} {e₀ = x} Γ (TDataCon c us) xp ls rs′
        (ExtendTel q x (El (STyp l) w) tel) refl) (MkTCEnv rs i) ≡
      Right (Just (UnifySolved Δ (UStepsCons (USolutionR xp iv v₀ refl smaller) steps)))
    attempt i j steps eu = found var (absent noCycle (found smaller (bind-ok eu refl)))

    @0 go : ∀ i j (p : ReducesTo Γ u (TDataCon c us)) (r : ReducesTo Γ v (TVar (⟨ y ⟩ xp)))
      (s : ReducesTo Γ t w) (steps : UnificationSteps (ctx rest) (problem rest) Δ (TelEq TSNil TSNil EmptyTel)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right ((TDataCon c us) ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right ((TVar (⟨ y ⟩ xp)) ⟨ r ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (w ⟨ s ⟩) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) ρ ≡ Right (UnifySolved Δ steps) →
      unifStepsSubst (singScope (ctx rest)) steps ≡ τ →
      Result rs Γ e Δ σ i (More {{j}})
    go i j p r s steps ep er es eu eq rewrite ep | er | es | attempt i j steps eu =
      _ , refl , trans (combine (USolutionR {δ₁ = ls} {δ₂ = rs′} {Γ = Γ} xp iv
        {u = TDataCon c us} v₀ {Ξ = ExtendTel q x (El (STyp l) w) tel} refl smaller) tt steps)
        (cong (composeSubst (shrinkSubstToSubst (shrinkFromCut (singScope Γ) xp v₀))) eq)
