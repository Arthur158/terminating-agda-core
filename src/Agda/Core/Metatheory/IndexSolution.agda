{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Checkers.Converter using (reduceTo; convertTermCheck)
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
import Agda.Core.Metatheory.IndexCycle as Cycle
import Agda.Core.Metatheory.EliminationCompleteness as E
open import Agda.Core.Metatheory.IndexOutcome using (same-con; Outcome; matched; clashing; Clash; Conflict; conflict)
open import Agda.Core.Metatheory.ConversionArguments using (same-name; Argument; arg-ok)
module Agda.Core.Metatheory.IndexSolution
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 rs : Singleton sig
open E.Helpers

-- For distinct variables the worker tries the later binder first.
data Candidate {α : Scope Name} {y} (xp : y ∈ α) : Bool → Term α → Set where
  con : ∀ {side d} {c : NameDataCon d} {us} → Candidate xp side (TDataCon c us)
  later-left : ∀ {z} {yp : z ∈ α} → (_≡_ {A = NameIn α} (⟨ y ⟩ xp) (⟨ z ⟩ yp) → ⊥) →
    indexLt xp yp ≡ True → Candidate xp True (TVar (⟨ z ⟩ yp))
  later-right : ∀ {z} {yp : z ∈ α} → (_≡_ {A = NameIn α} (⟨ z ⟩ yp) (⟨ y ⟩ xp) → ⊥) →
    indexLt yp xp ≡ False → Candidate xp False (TVar (⟨ z ⟩ yp))

private
  @0 cycle-candidate : ∀ {α y side val} {xp : y ∈ α} → CycleProof (⟨ y ⟩ xp) val → Candidate xp side val
  cycle-candidate (BasicCycle _ _) = con
  cycle-candidate (SubCycle _ _ _) = con

-- Project the actual worker result so the plan uses exactly the equations
-- and trace produced by applyRSwapSeq, even for lifted dependent swaps.
private
  @0 target : ∀ {α β r} {Γ : Context α} {Θ : Context β} {e : TelescopicEq α r} →
    AppliedSwaps α r Γ e β Θ → TelescopicEq β r
  target (MkAppliedSwaps e′ _) = e′

  @0 trace : ∀ {α β r} {Γ : Context α} {Θ : Context β} {e : TelescopicEq α r} →
    (a : AppliedSwaps α r Γ e β Θ) → UnificationSteps Γ e Θ (target a)
  trace (MkAppliedSwaps _ ss) = ss

-- Each earlier swap acts on the substitution computed by its suffix.
@0 reindex : ∀ {α β γ} {Γ : Context α} {Θ : Context β} → RSwapSeq Γ Θ → β ⇒ γ → α ⇒ γ
reindex RSNil τ = τ
reindex {Γ = Γ} (RSCons pos _ _ ss) τ =
  composeSubst (swapPosSubst (singScope Γ) pos) (reindex ss τ)

-- These reduced heads reach the converter without a variable or
-- constructor decision. Argument supplies the actual conversion evidence.
data Fallback {α : Scope Name} : Term α → Term α → Set where
  zero-zero : Fallback TLZero TLZero
  zero-suc : ∀ {v} → Fallback TLZero (TLSuc v)
  zero-max : ∀ {v w} → Fallback TLZero (TLMax v w)
  suc-zero : ∀ {u} → Fallback (TLSuc u) TLZero
  suc-suc : ∀ {u v} → Fallback (TLSuc u) (TLSuc v)
  suc-max : ∀ {u v w} → Fallback (TLSuc u) (TLMax v w)
  max-zero : ∀ {u v} → Fallback (TLMax u v) TLZero
  max-suc : ∀ {u v w} → Fallback (TLMax u v) (TLSuc w)
  max-max : ∀ {u v w t} → Fallback (TLMax u v) (TLMax w t)
  defs : ∀ {d} → Fallback (TDef d) (TDef d)
  apps : ∀ {f u} → Fallback (TApp f u) (TApp f u)
  projs : ∀ {rn u x} → Fallback (TProj {rn = rn} u x) (TProj {rn = rn} u x)
  sorts : ∀ {s} → Fallback (TSort s) (TSort s)
  types : ∀ {d ps ix} → Fallback (TData d ps ix) (TData d ps ix)
  level : Fallback TLevel TLevel

@0 fallback-route : ∀ {α r x l u v} (Γ : Context α) q (w : Term α) (ls rs′ : TermS α r)
    (tel : Telescope (α ▸ x) r) j → Fallback u v →
    unifyHead {{fl = j}} {e₀ = x} Γ q u v (STyp l) w ls rs′ tel refl ≡
    unifyFallback {{fl = j}} {e₀ = x} Γ q u v (STyp l) w ls rs′ tel
fallback-route _ _ _ _ _ _ _ zero-zero = refl
fallback-route _ _ _ _ _ _ _ zero-suc = refl
fallback-route _ _ _ _ _ _ _ zero-max = refl
fallback-route _ _ _ _ _ _ _ suc-zero = refl
fallback-route _ _ _ _ _ _ _ suc-suc = refl
fallback-route _ _ _ _ _ _ _ suc-max = refl
fallback-route _ _ _ _ _ _ _ max-zero = refl
fallback-route _ _ _ _ _ _ _ max-suc = refl
fallback-route _ _ _ _ _ _ _ max-max = refl
fallback-route _ _ _ _ _ _ _ defs = refl
fallback-route _ _ _ _ _ _ _ apps = refl
fallback-route _ _ _ _ _ _ _ projs = refl
fallback-route _ _ _ _ _ _ _ sorts = refl
fallback-route _ _ _ _ _ _ _ types = refl
fallback-route _ _ _ _ _ _ _ level = refl

-- Cuts apply their substitution to the residual equations before recursion.
-- Constructor cancellation expands fields without changing the context.
data Plan : ∀ {α r β} → Context α → TelescopicEq α r → Context β → (α ⇒ β) → Outcome → Set where
  done : ∀ {α} {Γ : Context α} → Plan Γ (TelEq TSNil TSNil EmptyTel) Γ (idSubst (singScope Γ)) matched
  clash : ∀ {α r} {Γ : Context α} {e : TelescopicEq α r} →
    Clash Γ e → Plan Γ e Γ (idSubst (singScope Γ)) clashing
  cycle-left : ∀ {α} {Γ : Context α} {x y q l u v t w} {xp : y ∈ α} {iv : IsCtxVar Γ xp}
    {val : Term α} {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r} →
    ReducesTo Γ u (TVar (⟨ y ⟩ xp)) → ReducesTo Γ v val → ReducesTo Γ t w →
    Just iv ≡ checkIsCtxVar Γ xp → CycleProof (⟨ y ⟩ xp) val →
    Plan Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel))
      Γ (idSubst (singScope Γ)) clashing
  cycle-right : ∀ {α} {Γ : Context α} {x y q l u v t w} {xp : y ∈ α} {iv : IsCtxVar Γ xp}
    {val : Term α} {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r} →
    ReducesTo Γ u val → ReducesTo Γ v (TVar (⟨ y ⟩ xp)) → ReducesTo Γ t w →
    Just iv ≡ checkIsCtxVar Γ xp → CycleProof (⟨ y ⟩ xp) val →
    Plan Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel))
      Γ (idSubst (singScope Γ)) clashing
  delete-conv : ∀ {o α β} {Γ : Context α} {Δ : Context β} {σ : α ⇒ β} {x q l u v t w a b}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r} →
    ReducesTo Γ u a → ReducesTo Γ v b → ReducesTo Γ t w →
    Fallback a b → Argument Γ a b (El (STyp l) w) →
    Plan Γ (TelEq ls rs′ (telescopeDrop (singScope Γ) (ExtendTel q x (El (STyp l) w) tel) a)) Δ σ o →
    Plan Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel)) Δ σ o
  delete-var : ∀ {o α β} {Γ : Context α} {Δ : Context β} {σ : α ⇒ β} {x q l u v t w y}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r} →
    ReducesTo Γ u (TVar y) → ReducesTo Γ v (TVar y) → ReducesTo Γ t w →
    Plan Γ (TelEq ls rs′ (telescopeDrop (singScope Γ) (ExtendTel q x (El (STyp l) w) tel) (TVar y))) Δ σ o →
    Plan Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel)) Δ σ o
  cancel : ∀ {o} {α β} {Γ : Context α} {Δ : Context β} {σ : α ⇒ β} {x q l u v t d ps ix} {c : NameDataCon d} {us vs}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r} →
    ReducesTo Γ u (TDataCon c us) → ReducesTo Γ v (TDataCon c vs) →
    ReducesTo Γ t (TData d ps ix) →
    (let g = singTermS us
         fields = instConIndTel (sigCons sig d c) ps
         arg = x ↦ TDataCon c (termSrepeat g) ◂ TSNil
         τ₀ = extSubst (substExtScope g (idSubst (singScope Γ))) arg
         τ = subst0 (λ ψ → ψ ⇒ (α ◂▸ dataFieldScope c)) (trans extScopeBind extScopeEmpty) τ₀) →
    Plan Γ (TelEq (concatTermS us ls) (concatTermS vs rs′) (addTel fields (substTelescope τ tel))) Δ σ o →
    Plan Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel)) Δ σ o
  cut-left : ∀ {o} {α} {Γ : Context α} {x y q l u v t w} {xp : y ∈ α} {iv : IsCtxVar Γ xp}
    {val : Term α} {v₀ : Term (cutDrop xp)}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
    {β} {Δ : Context β} {τ : (cutDrop xp <> cutTake xp) ⇒ β} →
    Candidate xp True val →
    ReducesTo Γ u (TVar (⟨ y ⟩ xp)) → ReducesTo Γ v val → ReducesTo Γ t w →
    Just iv ≡ checkIsCtxVar Γ xp →
    Nothing ≡ findCycle (⟨ y ⟩ xp) val →
    Just v₀ ≡ strengthenTerm (subCutDrop {xp = xp}) val →
    (let shrink = shrinkFromCut (singScope Γ) xp v₀
         θ = shrinkSubstToSubst shrink
         full = ExtendTel q x (El (STyp l) w) tel
         rest = TelEq ls rs′ (telescopeDrop (singScope Γ) full val)) →
    Plan (shrinkContext Γ shrink) (substTelescopicEq θ rest) Δ τ o →
    Plan Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel))
      Δ (composeSubst θ τ) o
  cut-right : ∀ {o} {α} {Γ : Context α} {x y q l u v t w} {xp : y ∈ α} {iv : IsCtxVar Γ xp}
    {val : Term α} {v₀ : Term (cutDrop xp)}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
    {β} {Δ : Context β} {τ : (cutDrop xp <> cutTake xp) ⇒ β} →
    Candidate xp False val →
    ReducesTo Γ u val → ReducesTo Γ v (TVar (⟨ y ⟩ xp)) → ReducesTo Γ t w →
    Just iv ≡ checkIsCtxVar Γ xp →
    Nothing ≡ findCycle (⟨ y ⟩ xp) val →
    Just v₀ ≡ strengthenTerm (subCutDrop {xp = xp}) val →
    (let shrink = shrinkFromCut (singScope Γ) xp v₀
         θ = shrinkSubstToSubst shrink
         full = ExtendTel q x (El (STyp l) w) tel
         rest = TelEq ls rs′ (telescopeDrop (singScope Γ) full val)) →
    Plan (shrinkContext Γ shrink) (substTelescopicEq θ rest) Δ τ o →
    Plan Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel))
      Δ (composeSubst θ τ) o

  swap-left : ∀ {o} {α} {Γ : Context α} {x y q l u v t w} {xp : y ∈ α} {iv : IsCtxVar Γ xp}
    {val : Term α} {γ} {Θ : Context γ} {ss : RSwapSeq Γ Θ}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
    {β} {Δ : Context β} {τ : γ ⇒ β} →
    Candidate xp True val →
    ReducesTo Γ u (TVar (⟨ y ⟩ xp)) → ReducesTo Γ v val → ReducesTo Γ t w →
    Just iv ≡ checkIsCtxVar Γ xp →
    Nothing ≡ findCycle (⟨ y ⟩ xp) val →
    Nothing ≡ strengthenTerm (subCutDrop {xp = xp}) val →
    Just (MkRSwap Θ ss) ≡ swapVarTerm Γ xp val →
    (let full = ExtendTel q x (El (STyp l) w) tel
         eqs = TelEq (x ↦ TVar (⟨ y ⟩ xp) ◂ ls) (x ↦ val ◂ rs′) full) →
    Plan Θ (target (applyRSwapSeq Γ eqs ss)) Δ τ o →
    Plan Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel))
      Δ (reindex ss τ) o
  swap-right : ∀ {o} {α} {Γ : Context α} {x y q l u v t w} {xp : y ∈ α} {iv : IsCtxVar Γ xp}
    {val : Term α} {γ} {Θ : Context γ} {ss : RSwapSeq Γ Θ}
    {r} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
    {β} {Δ : Context β} {τ : γ ⇒ β} →
    Candidate xp False val →
    ReducesTo Γ u val → ReducesTo Γ v (TVar (⟨ y ⟩ xp)) → ReducesTo Γ t w →
    Just iv ≡ checkIsCtxVar Γ xp →
    Nothing ≡ findCycle (⟨ y ⟩ xp) val →
    Nothing ≡ strengthenTerm (subCutDrop {xp = xp}) val →
    Just (MkRSwap Θ ss) ≡ swapVarTerm Γ xp val →
    (let full = ExtendTel q x (El (STyp l) w) tel
         eqs = TelEq (x ↦ val ◂ ls) (x ↦ TVar (⟨ y ⟩ xp) ◂ rs′) full) →
    Plan Θ (target (applyRSwapSeq Γ eqs ss)) Δ τ o →
    Plan Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El (STyp l) t) tel))
      Δ (reindex ss τ) o

@0 Refine : ∀ {α r β} → Context α → TelescopicEq α r → Context β → (α ⇒ β) → Set
Refine Γ e Δ σ = Plan Γ e Δ σ matched

-- A conflict is a stop in the current problem, even if its witness
-- contains earlier steps across different contexts.
data Cert {α r β} {Γ : Context α} {e : TelescopicEq α r} (Δ : Context β) (σ : α ⇒ β) :
    Outcome → UnifyOutcome α r Γ e → Set where
  success : ∀ {steps} → unifStepsSubst (singScope Γ) steps ≡ σ →
    Cert Δ σ matched (UnifySolved Δ steps)
  failure : ∀ {stop} → Cert Δ σ clashing (UnifyAbsurd stop)

@0 Run : ∀ {r β} → Singleton sig → (Γ : Context α) → TelescopicEq α r → Context β → (α ⇒ β) → Outcome → Fuel → Fuel → Set
Run rs Γ e Δ σ o i j = Σ[ out ∈ UnifyOutcome _ _ Γ e ]
  (runTCM (unify {{fl = j}} Γ e) (MkTCEnv rs i) ≡ Right out) × Cert Δ σ o out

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


  @0 choose-true : ∀ {A : Set} {ρ : TCEnv} {z : Either String A} {b : Bool}
    {t : @0 {{ b ≡ True }} → TCM A} {f : @0 {{ b ≡ False }} → TCM A} →
    (p : b ≡ True) → runTCM (t {{p}}) ρ ≡ z → runTCM (if b then t else f) ρ ≡ z
  choose-true refl eq = eq

  @0 choose-false : ∀ {A : Set} {ρ : TCEnv} {z : Either String A} {b : Bool}
    {t : @0 {{ b ≡ True }} → TCM A} {f : @0 {{ b ≡ False }} → TCM A} →
    (p : b ≡ False) → runTCM (f {{p}}) ρ ≡ z → runTCM (if b then t else f) ρ ≡ z
  choose-false refl eq = eq

  @0 dispatch-left : ∀ {α r x y q l w j} {Γ : Context α} {xp : y ∈ α} {val}
    {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r} {ρ : TCEnv} {out} →
    Candidate xp True val →
    runTCM (trySolveVarL {{fl = j}} {e₀ = x} Γ xp val ls rs′
      (ExtendTel q x (El (STyp l) w) tel) refl) ρ ≡ Right (Just out) →
    runTCM (unifyHead {{fl = j}} {e₀ = x} Γ q (TVar (⟨ y ⟩ xp)) val (STyp l) w ls rs′ tel refl) ρ ≡ Right out
  dispatch-left con eq rewrite eq = refl
  dispatch-left {xp = xp} (later-left {yp = yp} neq order) eq with decIn xp yp
  ... | True ⟨ ok ⟩ = case neq ok of λ ()
  ... | False ⟨ _ ⟩ = choose-true order (bind-ok eq refl)

  @0 dispatch-right : ∀ {α r x y q l w j} {Γ : Context α} {xp : y ∈ α} {val}
    {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r} {ρ : TCEnv} {out} →
    Candidate xp False val →
    runTCM (trySolveVarR {{fl = j}} {e₀ = x} Γ val xp ls rs′
      (ExtendTel q x (El (STyp l) w) tel) refl) ρ ≡ Right (Just out) →
    runTCM (unifyHead {{fl = j}} {e₀ = x} Γ q val (TVar (⟨ y ⟩ xp)) (STyp l) w ls rs′ tel refl) ρ ≡ Right out
  dispatch-right con eq rewrite eq = refl
  dispatch-right {xp = xp} (later-right {yp = yp} neq order) eq with decIn yp xp
  ... | True ⟨ ok ⟩ = case neq ok of λ ()
  ... | False ⟨ _ ⟩ = choose-false order (bind-ok eq refl)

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
  direct (USwap _ _) = ⊤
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

  combine {Γ = Γ} {Θ} st@(USwap _ _) _ UStepsNil =
    sym (right-id (unifStepSubst (singScope Γ) st) (singScope Θ))
  combine {Γ = Γ} {Θ} (USwap pos _) _ (UStepsCons _ _)
    rewrite unique (swapPosSing (singScope Γ) pos) (singScope Θ) = refl

  @0 lift-step : ∀ {α β γ r s} {Γ : Context α} {Θ : Context β} {Δ : Context γ}
    {e : TelescopicEq α r} {e′ : TelescopicEq β s} {σ : α ⇒ γ} {τ : β ⇒ γ}
    {o} {out : UnifyOutcome β s Θ e′} (st : UnificationStep Γ e Θ e′) →
    (∀ (steps : UnificationSteps Θ e′ Δ (TelEq TSNil TSNil EmptyTel)) → unifStepsSubst (singScope Θ) steps ≡ τ →
      unifStepsSubst (singScope Γ) (UStepsCons st steps) ≡ σ) →
    Cert Δ τ o out → Cert Δ σ o (prependStepOutcome st out)
  lift-step st f (success {steps} eq) = success (f steps eq)
  lift-step st f (failure {UStop _ _}) = failure

  @0 lift-cut : ∀ {α β γ r s} {Γ : Context α} {Θ : Context β} {Δ : Context γ}
    {e : TelescopicEq α r} {e′ : TelescopicEq β s} {τ : β ⇒ γ}
    {o} {out : UnifyOutcome β s Θ e′} (st : UnificationStep Γ e Θ e′) → direct st →
    Cert Δ τ o out → Cert Δ (composeSubst (unifStepSubst (singScope Γ) st) τ) o (prependStepOutcome st out)
  lift-cut {Γ = Γ} st ok = lift-step st λ steps eq →
    trans (combine st ok steps) (cong (composeSubst (unifStepSubst (singScope Γ) st)) eq)

  @0 Prefix : ∀ {α β γ r} {Γ : Context α} {Θ : Context β} {e : TelescopicEq α r} →
    AppliedSwaps α r Γ e β Θ → Context γ → β ⇒ γ → α ⇒ γ → Outcome → Set
  Prefix {Θ = Θ} a Δ τ σ o = ∀ (out : UnifyOutcome _ _ Θ (target a)) →
    Cert Δ τ o out → Cert Δ σ o (prependStepsOutcome (trace a) out)

  @0 extend-prefix : ∀ {α α′ β γ r} {Γ : Context α} {Ξ : Context α′} {Θ : Context β}
    {Δ : Context γ} {e : TelescopicEq α r} (pos : SwapPos α α′) (sw : CtxSwap pos Γ Ξ)
    (let θ = swapPosSubst (singScope Γ) pos
         e′ = substTelescopicEq θ e)
    (a : AppliedSwaps α′ r Ξ e′ β Θ) {τ : β ⇒ γ} {σ : α′ ⇒ γ} {o}
    → Prefix a Δ τ σ o →
    Prefix (prefixSwap (USwap pos sw) a) Δ τ (composeSubst θ σ) o
  extend-prefix pos sw (MkAppliedSwaps t steps) ih = λ where
    _ c@(success _) → lift-cut (USwap pos sw) tt (ih _ c)
    _ c@(failure {UStop _ _}) → lift-cut (USwap pos sw) tt (ih _ c)

  @0 lift-swaps : ∀ {α β γ r} {Γ : Context α} {Θ : Context β} {Δ : Context γ}
    (e : TelescopicEq α r) (ss : RSwapSeq Γ Θ) {τ : β ⇒ γ} {o} →
    Prefix (applyRSwapSeq Γ e ss) Δ τ (reindex ss τ) o
  lift-swaps e RSNil _ (success eq) = success eq
  lift-swaps e RSNil _ (failure {UStop _ _}) = failure
  lift-swaps {Γ = Γ} e (RSCons pos ctx₁ sw ss) =
    let e₁ = substTelescopicEq (swapPosSubst (singScope Γ) pos) e
    in extend-prefix {e = e} pos sw (applyRSwapSeq ctx₁ e₁ ss)
         (lift-swaps e₁ ss)

  @0 resume : ∀ {α β r} {Γ : Context α} {Θ : Context β} {e : TelescopicEq α r}
    (a : AppliedSwaps α r Γ e β Θ) {j ρ} {out : UnifyOutcome β r Θ (target a)} →
    runTCM (unify {{fl = j}} Θ (target a)) ρ ≡ Right out →
    runTCM (resumeSwaps {{fl = j}} Θ a) ρ ≡ Right (Just (prependStepsOutcome (trace a) out))
  resume (MkAppliedSwaps t steps) eu = bind-ok eu refl

  @0 ctx : ∀ {α β r o} {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} →
    Plan Γ e Δ σ o → Context α
  ctx {Γ = Γ} _ = Γ

  @0 problem : ∀ {α β r o} {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} →
    Plan Γ e Δ σ o → TelescopicEq α r
  problem {e = e} _ = e

opaque
  unfolding RScope ScopeThings caseTermSCons caseTermSNil
  @0 run : ∀ {r β o} {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} →
    Plan Γ e Δ σ o → Above (Run rs Γ e Δ σ o)
  run done = More {{None}} , λ where
    i (More {{j}}) m (FLeMore k) → UnifySolved _ UStepsNil , refl , success refl
  run {rs = rs} (clash tree) =
    let n , h = conflict {rs = rs} tree
    in n , λ i j l k → let stop , eq = h i j l k in UnifyAbsurd stop , eq , failure
  run {rs = rs} {Γ = Γ} {e}
    (cycle-left {x = x} {y} {q} {l} {u} {v} {t} {w} {xp} {iv} {val}
      {ls = ls} {rs′} {tel} a b z var cp) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b)) (reduce-ok {rs = rs} z)
        witness , proof = Cycle.complete cp
    in More {{n}} , λ where
      i (More {{j}}) m (FLeMore k) →
        let ((p , ep) , (r , er)) , s , es = h i j (fLe-trans (fLe-step n) m) k
        in go i j p r s witness proof ep er es
    where
    @0 attempt : ∀ i j (c : CycleProof (⟨ y ⟩ xp) val) → Just c ≡ findCycle (⟨ y ⟩ xp) val →
      runTCM (trySolveVarL {{fl = j}} {e₀ = x} Γ xp val ls rs′
        (ExtendTel q x (El (STyp l) w) tel) refl) (MkTCEnv rs i) ≡
      Right (Just (UnifyAbsurd (UStop UStepsNil (UCycleL xp iv refl c))))
    attempt i j c hit = found var (found hit refl)

    @0 go : ∀ i j (p : ReducesTo Γ u (TVar (⟨ y ⟩ xp))) (r : ReducesTo Γ v val)
      (s : ReducesTo Γ t w) (c : CycleProof (⟨ y ⟩ xp) val) →
      Just c ≡ findCycle (⟨ y ⟩ xp) val →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right ((TVar (⟨ y ⟩ xp)) ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (val ⟨ r ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (w ⟨ s ⟩) →
      Run rs Γ e Γ (idSubst (singScope Γ)) clashing i (More {{j}})
    go i j p r s c hit ep er es rewrite ep | er | es
      | dispatch-left {j = j} (cycle-candidate c) (attempt i j c hit) = _ , refl , failure
  run {rs = rs} {Γ = Γ} {e}
    (cycle-right {x = x} {y} {q} {l} {u} {v} {t} {w} {xp} {iv} {val}
      {ls = ls} {rs′} {tel} a b z var cp) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b)) (reduce-ok {rs = rs} z)
        witness , proof = Cycle.complete cp
    in More {{n}} , λ where
      i (More {{j}}) m (FLeMore k) →
        let ((p , ep) , (r , er)) , s , es = h i j (fLe-trans (fLe-step n) m) k
        in go i j p r s witness proof ep er es
    where
    @0 attempt : ∀ i j (c : CycleProof (⟨ y ⟩ xp) val) → Just c ≡ findCycle (⟨ y ⟩ xp) val →
      runTCM (trySolveVarR {{fl = j}} {e₀ = x} Γ val xp ls rs′
        (ExtendTel q x (El (STyp l) w) tel) refl) (MkTCEnv rs i) ≡
      Right (Just (UnifyAbsurd (UStop UStepsNil (UCycleR xp iv refl c))))
    attempt i j c hit = found var (found hit refl)

    @0 go : ∀ i j (p : ReducesTo Γ u val) (r : ReducesTo Γ v (TVar (⟨ y ⟩ xp)))
      (s : ReducesTo Γ t w) (c : CycleProof (⟨ y ⟩ xp) val) →
      Just c ≡ findCycle (⟨ y ⟩ xp) val →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (val ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right ((TVar (⟨ y ⟩ xp)) ⟨ r ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (w ⟨ s ⟩) →
      Run rs Γ e Γ (idSubst (singScope Γ)) clashing i (More {{j}})
    go i j p r s c hit ep er es rewrite ep | er | es
      | dispatch-right {j = j} (cycle-candidate c) (attempt i j c hit) = _ , refl , failure
  run {rs = rs} {o = o} {Γ = Γ} {e} {Δ} {σ}
    (delete-conv {x = x} {q} {l} {u} {v} {t} {w} {a} {b} {ls = ls} {rs′} {tel} ru rv rt route arg rest) =
    let n , h = pair (pair (reduce-ok {rs = rs} ru) (reduce-ok {rs = rs} rv))
                     (pair (reduce-ok {rs = rs} rt) (pair (arg-ok rs Γ arg) (run {rs = rs} rest)))
    in More {{n}} , λ where
      i (More {{j}}) m (FLeMore k) →
        let ((p , ep) , (r , er)) , (s , es) , (cv , ec) , out , eu , eq = h i j (fLe-trans (fLe-step n) m) k
        in go i j p r s cv out ep er es ec eu eq
    where
    @0 go : ∀ i j (p : ReducesTo Γ u a) (r : ReducesTo Γ v b) (s : ReducesTo Γ t w)
      (cv : Γ ⊢ a ≅ b ∶ El (STyp l) w) (out : UnifyOutcome _ _ Γ (problem rest)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (a ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (b ⟨ r ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (w ⟨ s ⟩) →
      runTCM (convertTermCheck {{fl = j}} Γ a b (El (STyp l) w)) ρ ≡ Right cv →
      runTCM (unify {{fl = j}} Γ (problem rest)) ρ ≡ Right out →
      Cert Δ σ o out → Run rs Γ e Δ σ o i (More {{j}})
    go i j p r s cv out ep er es ec eu eq
      rewrite ep | er | es | fallback-route {x = x} {l = l} Γ q w ls rs′ tel j route | ec | eu =
      _ , refl , lift-step (URedL p) (λ _ h → h) (lift-step (URedR r) (λ _ h → h)
        (lift-step (UTyRed s) (λ _ h → h) (lift-step (UDeletion cv) (λ _ h → h) eq)))
  run {rs = rs} {o = o} {Γ = Γ} {e} {Δ} {σ}
    (delete-var {u = u} {v} {t} {w = wh} {y} a b z rest) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b))
                     (pair (reduce-ok {rs = rs} z) (run {rs = rs} rest))
    in More {{n}} , λ where
      i (More {{j}}) l (FLeMore k) →
        let ((p , ep) , (q , eq)) , (w , ew) , out , eu , es = h i j (fLe-trans (fLe-step n) l) k
        in go rs i j p q w out ep eq ew eu es
    where
    @0 go : (rs : Singleton sig) → ∀ i j (p : ReducesTo Γ u (TVar y)) (q : ReducesTo Γ v (TVar y))
      (w : ReducesTo Γ t (wh))
      (out : UnifyOutcome _ _ Γ (problem rest)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TVar y ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (TVar y ⟨ q ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (wh ⟨ w ⟩) →
      runTCM (unify {{fl = j}} Γ (problem rest)) ρ ≡ Right out →
      Cert Δ σ o out →
      Run rs Γ e Δ σ o i (More {{j}})
    go (sing .sig) i j p q w out ep eq ew eu es
      rewrite ep | eq | ew | same-name {{globals}} {{sig}} y | eu =
        _ , refl , lift-step (URedL p) (λ _ h → h) (lift-step (URedR q) (λ _ h → h)
          (lift-step (UTyRed w) (λ _ h → h) (lift-step (UDeletion CRefl) (λ _ h → h) es)))

  run {rs = rs} {o = o} {Γ = Γ} {e} {Δ} {σ}
    (cancel {x = x} {q} {l} {u} {v} {t} {d} {ps} {ix} {c} {us} {vs} {ls = ls} {rs′} {tel} a b z rest) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b))
                     (pair (reduce-ok {rs = rs} z) (run {rs = rs} rest))
    in More {{n}} , λ where
      i (More {{j}}) l (FLeMore k) →
        let ((p , ep) , (q , eq)) , (w , ew) , out , eu , es = h i j (fLe-trans (fLe-step n) l) k
        in go rs i j p q w out ep eq ew eu es
    where
    @0 go : (rs : Singleton sig) → ∀ i j (p : ReducesTo Γ u (TDataCon c us)) (q : ReducesTo Γ v (TDataCon c vs))
      (w : ReducesTo Γ t (TData d ps ix))
      (out : UnifyOutcome _ _ Γ (problem rest)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TDataCon c us ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (TDataCon c vs ⟨ q ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (TData d ps ix ⟨ w ⟩) →
      runTCM (unify {{fl = j}} Γ (problem rest)) ρ ≡ Right out →
      Cert Δ σ o out →
      Run rs Γ e Δ σ o i (More {{j}})
    go (sing .sig) i j p q w out ep eq ew eu es
      rewrite ep | eq | ew | same-name {{globals}} {{sig}} d | same-name {{globals}} {{sig}} d | same-con {{globals}} {{sig}} {d} c | eu =
        _ , refl , lift-step (URedL p) (λ _ h → h) (lift-step (URedR q) (λ _ h → h)
          (lift-step (UTyRed w) (λ _ h → h) (lift-step (UInjectivity d c {rγRun = singTermS us} refl) (λ _ h → h) es)))

  run {rs = rs} {o = o} {Γ = Γ} {e} {Δ} {σ}
    (cut-left {x = x} {y} {q} {l} {u} {v} {t} {w} {xp} {iv} {val} {v₀}
      {ls = ls} {rs′} {tel} {τ = τ} choice a b z var noCycle smaller rest) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b))
                     (pair (reduce-ok {rs = rs} z) (run {rs = rs} rest))
    in More {{n}} , λ where
      i (More {{j}}) m (FLeMore k) →
        let ((p , ep) , (r , er)) , (s , es) , out , eu , eq = h i j (fLe-trans (fLe-step n) m) k
        in go i j p r s out ep er es eu eq
    where
    @0 attempt : ∀ i j (out : UnifyOutcome _ _ (ctx rest) (problem rest)) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) (MkTCEnv rs i) ≡ Right out →
      runTCM (trySolveVarL {{fl = j}} {e₀ = x} Γ xp val ls rs′
        (ExtendTel q x (El (STyp l) w) tel) refl) (MkTCEnv rs i) ≡
      Right (Just (prependStepOutcome (USolutionL xp iv v₀ refl smaller) out))
    attempt i j out eu = found var (absent noCycle (found smaller (bind-ok eu refl)))

    @0 go : ∀ i j (p : ReducesTo Γ u (TVar (⟨ y ⟩ xp))) (r : ReducesTo Γ v val)
      (s : ReducesTo Γ t w) (out : UnifyOutcome _ _ (ctx rest) (problem rest)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right ((TVar (⟨ y ⟩ xp)) ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (val ⟨ r ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (w ⟨ s ⟩) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) ρ ≡ Right out →
      Cert Δ τ o out →
      Run rs Γ e Δ σ o i (More {{j}})
    go i j p r s out ep er es eu eq rewrite ep | er | es | dispatch-left {j = j} choice (attempt i j out eu) =
      _ , refl , lift-step (URedL p) (λ _ h → h) (lift-step (URedR r) (λ _ h → h)
        (lift-step (UTyRed s) (λ _ h → h) (lift-cut (USolutionL {δ₁ = ls} {δ₂ = rs′} {Γ = Γ} xp iv
          {u = val} v₀ {Ξ = ExtendTel q x (El (STyp l) w) tel} refl smaller) tt eq)))
  run {rs = rs} {o = o} {Γ = Γ} {e} {Δ} {σ}
    (cut-right {x = x} {y} {q} {l} {u} {v} {t} {w} {xp} {iv} {val} {v₀}
      {ls = ls} {rs′} {tel} {τ = τ} choice a b z var noCycle smaller rest) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b))
                     (pair (reduce-ok {rs = rs} z) (run {rs = rs} rest))
    in More {{n}} , λ where
      i (More {{j}}) m (FLeMore k) →
        let ((p , ep) , (r , er)) , (s , es) , out , eu , eq = h i j (fLe-trans (fLe-step n) m) k
        in go i j p r s out ep er es eu eq
    where
    @0 attempt : ∀ i j (out : UnifyOutcome _ _ (ctx rest) (problem rest)) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) (MkTCEnv rs i) ≡ Right out →
      runTCM (trySolveVarR {{fl = j}} {e₀ = x} Γ val xp ls rs′
        (ExtendTel q x (El (STyp l) w) tel) refl) (MkTCEnv rs i) ≡
      Right (Just (prependStepOutcome (USolutionR xp iv v₀ refl smaller) out))
    attempt i j out eu = found var (absent noCycle (found smaller (bind-ok eu refl)))

    @0 go : ∀ i j (p : ReducesTo Γ u val) (r : ReducesTo Γ v (TVar (⟨ y ⟩ xp)))
      (s : ReducesTo Γ t w) (out : UnifyOutcome _ _ (ctx rest) (problem rest)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (val ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right ((TVar (⟨ y ⟩ xp)) ⟨ r ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (w ⟨ s ⟩) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) ρ ≡ Right out →
      Cert Δ τ o out →
      Run rs Γ e Δ σ o i (More {{j}})
    go i j p r s out ep er es eu eq rewrite ep | er | es | dispatch-right {j = j} choice (attempt i j out eu) =
      _ , refl , lift-step (URedL p) (λ _ h → h) (lift-step (URedR r) (λ _ h → h)
        (lift-step (UTyRed s) (λ _ h → h) (lift-cut (USolutionR {δ₁ = ls} {δ₂ = rs′} {Γ = Γ} xp iv
          {u = val} v₀ {Ξ = ExtendTel q x (El (STyp l) w) tel} refl smaller) tt eq)))

  run {rs = rs} {o = o} {Γ = Γ} {e} {Δ} {σ}
    (swap-left {α = scope} {x = x} {y} {q} {l} {u} {v} {t} {w} {xp} {iv} {val} {Θ = Θ} {ss}
      {r = tailScope} {ls} {rs′} {tel} {τ = τ} choice a b z var noCycle blocked route rest) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b))
                     (pair (reduce-ok {rs = rs} z) (run {rs = rs} rest))
    in More {{n}} , λ where
      i (More {{j}}) m (FLeMore k) →
        let ((p , ep) , (r , er)) , (s , es) , out , eu , eq = h i j (fLe-trans (fLe-step n) m) k
        in go i j p r s out ep er es eu eq
    where
    @0 reduced : TelescopicEq scope (x ◂ tailScope)
    reduced = TelEq (x ↦ TVar (⟨ y ⟩ xp) ◂ ls) (x ↦ val ◂ rs′) (ExtendTel q x (El (STyp l) w) tel)
    @0 applied : AppliedSwaps _ _ Γ reduced _ Θ
    applied = applyRSwapSeq Γ reduced ss

    @0 attempt : ∀ i j (out : UnifyOutcome _ _ (ctx rest) (problem rest)) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) (MkTCEnv rs i) ≡ Right out →
      runTCM (trySolveVarL {{fl = j}} {e₀ = x} Γ xp val ls rs′
        (ExtendTel q x (El (STyp l) w) tel) refl) (MkTCEnv rs i) ≡
      Right (Just (prependStepsOutcome (trace applied) out))
    attempt i j out eu = found var (absent noCycle (absent blocked
      (found route (resume applied {j = j} {ρ = MkTCEnv rs i} {out = out} eu))))

    @0 go : ∀ i j (p : ReducesTo Γ u (TVar (⟨ y ⟩ xp))) (r : ReducesTo Γ v val)
      (s : ReducesTo Γ t w) (out : UnifyOutcome _ _ (ctx rest) (problem rest)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right ((TVar (⟨ y ⟩ xp)) ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (val ⟨ r ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (w ⟨ s ⟩) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) ρ ≡ Right out →
      Cert Δ τ o out →
      Run rs Γ e Δ σ o i (More {{j}})
    go i j p r s out ep er es eu eq rewrite ep | er | es | dispatch-left {j = j} choice (attempt i j out eu) =
      _ , refl , lift-step (URedL p) (λ _ h → h) (lift-step (URedR r) (λ _ h → h)
        (lift-step (UTyRed s) (λ _ h → h) (lift-swaps reduced ss out eq)))
  run {rs = rs} {o = o} {Γ = Γ} {e} {Δ} {σ}
    (swap-right {α = scope} {x = x} {y} {q} {l} {u} {v} {t} {w} {xp} {iv} {val} {Θ = Θ} {ss}
      {r = tailScope} {ls} {rs′} {tel} {τ = τ} choice a b z var noCycle blocked route rest) =
    let n , h = pair (pair (reduce-ok {rs = rs} a) (reduce-ok {rs = rs} b))
                     (pair (reduce-ok {rs = rs} z) (run {rs = rs} rest))
    in More {{n}} , λ where
      i (More {{j}}) m (FLeMore k) →
        let ((p , ep) , (r , er)) , (s , es) , out , eu , eq = h i j (fLe-trans (fLe-step n) m) k
        in go i j p r s out ep er es eu eq
    where
    @0 reduced : TelescopicEq scope (x ◂ tailScope)
    reduced = TelEq (x ↦ val ◂ ls) (x ↦ TVar (⟨ y ⟩ xp) ◂ rs′) (ExtendTel q x (El (STyp l) w) tel)
    @0 applied : AppliedSwaps _ _ Γ reduced _ Θ
    applied = applyRSwapSeq Γ reduced ss

    @0 attempt : ∀ i j (out : UnifyOutcome _ _ (ctx rest) (problem rest)) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) (MkTCEnv rs i) ≡ Right out →
      runTCM (trySolveVarR {{fl = j}} {e₀ = x} Γ val xp ls rs′
        (ExtendTel q x (El (STyp l) w) tel) refl) (MkTCEnv rs i) ≡
      Right (Just (prependStepsOutcome (trace applied) out))
    attempt i j out eu = found var (absent noCycle (absent blocked
      (found route (resume applied {j = j} {ρ = MkTCEnv rs i} {out = out} eu))))

    @0 go : ∀ i j (p : ReducesTo Γ u val) (r : ReducesTo Γ v (TVar (⟨ y ⟩ xp)))
      (s : ReducesTo Γ t w) (out : UnifyOutcome _ _ (ctx rest) (problem rest)) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (val ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right ((TVar (⟨ y ⟩ xp)) ⟨ r ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (w ⟨ s ⟩) →
      runTCM (unify {{fl = j}} (ctx rest) (problem rest)) ρ ≡ Right out →
      Cert Δ τ o out →
      Run rs Γ e Δ σ o i (More {{j}})
    go i j p r s out ep er es eu eq rewrite ep | er | es | dispatch-right {j = j} choice (attempt i j out eu) =
      _ , refl , lift-step (URedL p) (λ _ h → h) (lift-step (URedR r) (λ _ h → h)
        (lift-step (UTyRed s) (λ _ h → h) (lift-swaps reduced ss out eq)))

@0 solve : ∀ {r β} {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} →
  Refine Γ e Δ σ → Above (Result rs Γ e Δ σ)
solve {rs = rs} plan =
  let n , h = run {rs = rs} plan
  in n , λ i j l k → case h i j l k of λ where
    (_ , eq , success {steps} p) → steps , eq , p

@0 refute : ∀ {r β} {Γ : Context α} {e : TelescopicEq α r} {Δ : Context β} {σ : α ⇒ β} →
  Plan Γ e Δ σ clashing → Conflict rs Γ e
refute {rs = rs} plan =
  let n , h = run {rs = rs} plan
  in n , λ i j l k → case h i j l k of λ where
    (_ , eq , failure {stop}) → stop , eq
