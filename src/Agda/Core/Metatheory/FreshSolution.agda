{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Unification
open import Agda.Core.Rules.Conversion using (CRefl)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (CtxSubst; lookup-idSubst; strengthenTerm-weaken-inv; substTerm-weaken-lift;
         subst-typeSort; substSort-preserves-prop)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (sing-eq; CtxWk)
open import Agda.Core.Metatheory.ConversionSubst using (ctxSubst-from-wk)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subBindDrop-subRefl)
open import Agda.Core.Metatheory.LocalSubstitution using (Square; square)
import Agda.Core.Metatheory.TraceFactor as T
import Agda.Core.Metatheory.TraceComposition as C

module Agda.Core.Metatheory.FreshSolution
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 x : Name

opaque
  unfolding ScopeThings cut cutSplit shrinkFromCut shrinkContext idShrinkSubst _≈S_

  @0 lift-id : (r : Singleton α) → liftBindSubst {x = x} {y = x} (idSubst r) ≡ idSubst (singBind r)
  lift-id {α = α} {x = x} r = T.Open.ext α _ _ λ where
    w (Zero ⟨ IsZero refl ⟩) → sym (lookup-idSubst (singBind r) w inHere)
    w (Suc n ⟨ IsSuc k ⟩) →
      let j = n ⟨ k ⟩
          p = subBindDrop {y = x} subRefl
      in trans (lookupSubst-cons-there-c {y = x} (weakenSubst p (idSubst r)) (TVar (⟨ x ⟩ inHere)) w j)
        (trans (lookupSubst-weaken-c p (idSubst r) w j)
          (trans (cong (weakenTerm p) (lookup-idSubst r w j))
            (trans (cong (λ i → TVar (⟨ w ⟩ i)) (coerce-subBindDrop-subRefl j))
              (sym (lookup-idSubst (singBind r) w (inThere j))))))

  @0 shrink-id : (r : Singleton α) → shrinkSubstToSubst (idShrinkSubst r) ≡ idSubst r
  shrink-id (sing []) = refl
  shrink-id (sing (Erased x ∷ xs)) =
    trans (cong (liftBindSubst {x = x} {y = x}) (shrink-id (sing xs))) (lift-id (sing xs))

  @0 context-id : (Γ : Context α) (r : Singleton α) → shrinkContext Γ (idShrinkSubst r) ≡ Γ
  context-id CtxEmpty (sing _) = refl
  context-id (CtxExtend {α = α} Γ x a) (sing _) rewrite context-id Γ (sing _)
    | shrink-id (sing α) | substType-id (sing _) a = refl
  context-id (CtxLet {α = α} Γ x u a) (sing _) rewrite context-id Γ (sing _)
    | shrink-id (sing α) | substTerm-id (sing _) u | substType-id (sing _) a = refl

data Side : Set where
  lhs rhs : Side

-- The suffix telescope may depend on the head index as well as x.
@0 problem-with : ∀ {@0 r} → Side → (x i : Name) → Qty → Type (α ▸ x) → Term α →
  TermS (α ▸ x) r → TermS (α ▸ x) r → Telescope (α ▸ x ▸ i) r →
  TelescopicEq (α ▸ x) (i ◂ r)
problem-with lhs x i q a v l k tel = TelEq (TSCons (TVar (⟨ x ⟩ inHere)) l)
  (TSCons (weakenTerm (subBindDrop subRefl) v) k) (ExtendTel q i a tel)
problem-with rhs x i q a v l k tel = TelEq (TSCons (weakenTerm (subBindDrop subRefl) v) l)
  (TSCons (TVar (⟨ x ⟩ inHere)) k) (ExtendTel q i a tel)

@0 equation : Side → (x i : Name) → Qty → Type (α ▸ x) → Term α →
  TelescopicEq (α ▸ x) (i ◂ mempty)
equation side x i q a v = problem-with side x i q a v TSNil TSNil EmptyTel

@0 tail-at : ∀ {@0 r} (Γ : Context α) (x i : Name) (dom : Type α) (v : Term α) →
  TermS (α ▸ x) r → TermS (α ▸ x) r → Telescope (α ▸ x ▸ i) r → TelescopicEq (α ▸ x) r
tail-at Γ x i dom v l k tel = TelEq l k
  (substTelescope (idSubst (singScope (CtxExtend Γ x dom)) ▹ i ↦ weakenTerm (subBindDrop subRefl) v) tel)

record Run {@0 r : RScope Name} (Γ : Context α) (e : TelescopicEq α r)
           (Δ : Context β) (σ : α ⇒ β) : Set where
  constructor run
  field
    @0 steps : UnificationSteps Γ e Δ (TelEq TSNil TSNil EmptyTel)
    @0 exact : unifStepsSubst (singScope Γ) steps ≡ σ

@0 Segment : ∀ {@0 r s} → (Γ : Context α) → TelescopicEq α r →
  (Δ : Context β) → TelescopicEq α s → α ⇒ β → Set
Segment Γ e Δ f σ = Σ[ st ∈ UnificationSteps Γ e Δ (substTelescopicEq σ f) ] (C.induced st ≡ σ)

private
  @0 finish : ∀ {@0 r s} {Γ : Context α} {e : TelescopicEq α r}
    {Ξ Δ : Context β} {σ : α ⇒ β} {f : TelescopicEq α s} →
    (st : UnificationSteps Γ e Ξ (substTelescopicEq σ f)) →
    Ξ ≡ Δ → (τ : α ⇒ β) → σ ≡ τ → C.induced st ≡ σ → Segment Γ e Δ f τ
  finish st refl _ refl h = st , h

opaque
  unfolding ScopeThings cut cutSplit shrinkFromCut shrinkContext idShrinkSubst telescopeDrop RScope
  @0 peel : ∀ {@0 r} (side : Side) (Γ : Context α) (x i : Name) (q : Qty)
    (dom : Type α) (a : Type (α ▸ x)) (v : Term α) → isPropSort (typeSort a) ≡ False →
    (l k : TermS (α ▸ x) r) (tel : Telescope (α ▸ x ▸ i) r) →
    Segment (CtxExtend Γ x dom) (problem-with side x i q a v l k tel) Γ
      (tail-at Γ x i dom v l k tel) (idSubst (singScope Γ) ▹ x ↦ v)
  peel side Γ x i q dom a v np l k tel = go side
    where
    @0 drop-context : (Γ : Context α) (x : Name) (dom : Type α) (v : Term α) →
      shrinkContext (CtxExtend Γ x dom)
        (shrinkFromCut (singScope (CtxExtend Γ x dom)) inHere v) ≡ Γ
    drop-context {α} Γ x dom v rewrite sing-eq (singScope Γ) (sing α) = context-id Γ (sing α)

    @0 drop-solution : (Γ : Context α) (x : Name) (dom : Type α) (v : Term α) →
      shrinkSubstToSubst (shrinkFromCut (singScope (CtxExtend Γ x dom)) inHere v)
        ≡ (idSubst (singScope Γ) ▹ x ↦ v)
    drop-solution {α} Γ x dom v rewrite sing-eq (singScope Γ) (sing α) =
      cong (λ θ → θ ▹ x ↦ v) (shrink-id (sing α))

    @0 go : (s : Side) → Segment (CtxExtend Γ x dom) (problem-with s x i q a v l k tel) Γ
      (tail-at Γ x i dom v l k tel) (idSubst (singScope Γ) ▹ x ↦ v)
    go lhs =
      finish {f = tail-at Γ x i dom v l k tel} (UStepsCons (USolutionL inHere IsVarHere v np
        (sym (strengthenTerm-weaken-inv (subBindDrop subRefl) v))) UStepsNil)
        (drop-context Γ x dom v) _ (drop-solution Γ x dom v) refl
    go rhs =
      finish {f = tail-at Γ x i dom v l k tel} (UStepsCons (USolutionR inHere IsVarHere v np
        (sym (strengthenTerm-weaken-inv (subBindDrop subRefl) v))) UStepsNil)
        (drop-context Γ x dom v) _ (drop-solution Γ x dom v) refl

@0 solve : (side : Side) (Γ : Context α) (x i : Name) (q : Qty)
  (dom : Type α) (a : Type (α ▸ x)) (v : Term α) → isPropSort (typeSort a) ≡ False →
  Run (CtxExtend Γ x dom) (equation side x i q a v) Γ (idSubst (singScope Γ) ▹ x ↦ v)
solve side Γ x i q dom a v np with peel side Γ x i q dom a v np TSNil TSNil EmptyTel
... | st , eq = run st eq

-- Solving the field after lifting σ has the same effect as solving
-- it in the source and applying σ to the result, including free names.
opaque
  unfolding ScopeThings
  @0 commute : (r : Singleton α) (s : Singleton β) (σ : α ⇒ β) (u : Term α) →
    composeSubst (idSubst r ▹ x ↦ u) σ ≡
    composeSubst (liftBindSubst {x = x} {y = x} σ) (idSubst s ▹ x ↦ substTerm σ u)
  commute {β = β} {x = x} r s σ u =
    cong (λ θ → θ ▹ x ↦ substTerm σ u)
      (trans (T.Open.identity β r σ)
        (sym (trans (T.Open.drop-one β {x = x} σ (idSubst s) (substTerm σ u)) (C.right-id σ s))))

-- Keep target and factor computationally visible even when the proof
-- relating the two traces uses propositional rewriting.
@0 from-run : ∀ {@0 γ ω} {@0 r : RScope Name} {Γ : Context α} {Δ : Context β}
  {Θ : Context γ} {e : TelescopicEq γ r} {δ : ω ⇒ γ} {τ : ω ⇒ α}
  {σ : α ⇒ β} {υ : γ ⇒ β} → Run Θ e Δ υ → CtxSubst σ Γ Δ →
  composeSubst τ σ ≡ composeSubst δ υ → Square δ τ Γ Θ e
from-run {Δ = Δ} {δ = δ} {σ = σ} t cs eq =
  square _ Δ (Run.steps t) σ cs (trans eq (cong (composeSubst δ) (sym (Run.exact t))))

@0 replay : ∀ {Γ : Context α} {Δ : Context β} {σ : α ⇒ β} {x i q dom a} →
  (side : Side) (u : Term α) → CtxSubst σ Γ Δ → isPropSort (typeSort a) ≡ False →
  Square (liftBindSubst {x = x} {y = x} σ) (idSubst (singScope Γ) ▹ x ↦ u) Γ
    (CtxExtend Δ x dom) (equation side x i q a (substTerm σ u))
replay {Γ = Γ} {Δ} {σ} {x} {i} {q} {dom} {a} side u cs np =
  let t = solve side Δ x i q dom a (substTerm σ u) np
  in from-run t cs (commute (singScope Γ) (singScope Δ) σ u)

-- When the substitution itself fills the field with its solution,
-- both sides coincide. Delete the equation and retain the prefix.
opaque
  unfolding ScopeThings RScope telescopeDrop
  @0 delete : (Δ : Context β) (i : Name) (q : Qty) (a : Type β) (u : Term β) →
    Run Δ (TelEq (TSCons u TSNil) (TSCons u TSNil) (ExtendTel q i a EmptyTel))
      Δ (idSubst (singScope Δ))
  delete Δ i q a u = run (UStepsCons (UDeletion CRefl) UStepsNil) refl

@0 discharge : ∀ {Γ : Context α} {Δ : Context β} {σ : α ⇒ β} {x i q a} →
  (u : Term α) → CtxSubst σ Γ Δ →
  Square (σ ▹ x ↦ substTerm σ u) (idSubst (singScope Γ) ▹ x ↦ u) Γ Δ
    (TelEq (TSCons (substTerm σ u) TSNil) (TSCons (substTerm σ u) TSNil)
      (ExtendTel q i a EmptyTel))
discharge {β = β} {Γ = Γ} {Δ} {σ} {x} {i} {q} {a} u cs =
  from-run (delete Δ i q a (substTerm σ u)) cs
    (trans (cong (λ θ → θ ▹ x ↦ substTerm σ u) (T.Open.identity β (singScope Γ) σ))
      (sym (C.right-id (σ ▹ x ↦ substTerm σ u) (singScope Δ))))

-- Relate the generated equation to literal substitution of the source
-- problem. In particular, ambient variables in u skip the fresh binder.
opaque
  unfolding ScopeThings
  @0 equation-subst : (side : Side) (σ : α ⇒ β) (x i : Name) (q : Qty)
    (a : Type (α ▸ x)) (u : Term α) →
    substTelescopicEq (liftBindSubst σ) (equation side x i q a u) ≡
      equation side x i q (substType (liftBindSubst σ) a) (substTerm σ u)
  equation-subst lhs σ x i q a u rewrite substTerm-weaken-lift {x = x} σ u = refl
  equation-subst rhs σ x i q a u rewrite substTerm-weaken-lift {x = x} σ u = refl

module Field {@0 α : Scope Name} (side : Side) (Γ : Context α) (x i : Name)
  (q : Qty) (dom : Type α) (a : Type (α ▸ x)) (u : Term α)
  (np : isPropSort (typeSort a) ≡ False) where

  @0 problem : TelescopicEq (α ▸ x) (i ◂ mempty)
  problem = equation side x i q a u
  @0 source : Run (CtxExtend Γ x dom) problem Γ (idSubst (singScope Γ) ▹ x ↦ u)
  source = solve side Γ x i q dom a u np
  @0 solution : (α ▸ x) ⇒ α
  solution = unifStepsSubst (singScope (CtxExtend Γ x dom)) (Run.steps source)

  @0 Target : (σ : α ⇒ β) → Context β → Set
  Target σ Δ = Square (liftBindSubst {x = x} {y = x} σ) solution Γ
    (CtxExtend Δ x (substType σ dom)) (substTelescopicEq (liftBindSubst σ) problem)

  @0 target-run : (σ : α ⇒ β) (Δ : Context β) →
    Run (CtxExtend Δ x (substType σ dom)) (substTelescopicEq (liftBindSubst σ) problem)
      Δ (idSubst (singScope Δ) ▹ x ↦ substTerm σ u)
  target-run σ Δ rewrite equation-subst side σ x i q a u =
    let τ = liftBindSubst {x = x} {y = x} σ
        h = trans (cong isPropSort (sym (subst-typeSort τ a)))
              (trans (substSort-preserves-prop τ (typeSort a)) np)
    in solve side Δ x i q (substType σ dom) (substType τ a) (substTerm σ u) h

  @0 substitute : ∀ {σ : α ⇒ β} {Δ} → CtxSubst σ Γ Δ → Target σ Δ
  substitute {σ = σ} {Δ} cs = from-run (target-run σ Δ) cs
    (trans (cong (λ θ → composeSubst θ σ) (Run.exact source))
      (commute (singScope Γ) (singScope Δ) σ u))

  @0 weakening : ∀ {p : α ⊆ β} {Δ} → CtxWk p Γ Δ → Target (subToSubst (singScope Γ) p) Δ
  weakening cw = substitute (ctxSubst-from-wk cw)
