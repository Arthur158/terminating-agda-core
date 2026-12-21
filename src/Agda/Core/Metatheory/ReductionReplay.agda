{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Checkers.Converter using (reduceTo)
open import Agda.Core.TCM.Instances
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; isStableWHNF-stuck; isStableWHNF-subst)
open import Agda.Core.Metatheory.StableConversion using (canonical; same-head)
import Agda.Core.Metatheory.ResumedConversion as R

open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-stuck-refl)
import Agda.Core.Metatheory.EquationConversion as C
open import Agda.Core.Metatheory.CheckerCompleteness using (TCMOk; EventuallyOk)
import Agda.Core.Metatheory.EliminationCompleteness as E
module Agda.Core.Metatheory.ReductionReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v w : Term α

-- A continuation transfers any completed run of the substituted answer.
-- It neither requires that answer to be stuck nor promises termination.
@0 Continue : Context α → Term α → Term α → Set
Continue {α} Γ u v = ∀ {@0 β} {σ : α ⇒ β} {Δ w} → Equations σ Γ Δ →
  ReducesTo Δ (substTerm σ v) w → ReducesTo Δ (substTerm σ u) w

@0 compose : Continue Γ u v → Continue Γ v w → Continue Γ u w
compose p q e run = p e (q e run)

@0 extract : ReducesTo Γ u v → Maybe (Continue Γ u v)
extract {Γ = Γ} {u} {v} (⟨ r ⟩ (f ⟨ p ⟩)) with R.trace f p
... | MkState EnvNil t st , path , _ , eq =
  Just (transport (Continue Γ u) (trans (sym (substTerm-id (singScope Γ) (unStack st t))) eq)
    (λ e run → R.resume e path run))
... | MkState (EnvCons _ _ _) _ _ , _ = Nothing

-- The resulting join is local. Its common reduct can itself be neutral.
data Result (Γ : Context α) : Term α → Term α → Set where
  unchanged : Result Γ u u
  joined : R.Join Γ u v → Result Γ u v

@0 heads : Result Γ u v → Γ ⊢ u ≅ᵀᵐ v
heads unchanged = CTRefl
heads (joined j) = R.heads j

@0 terms : ∀ {a} → Result Γ u v → Γ ⊢ u ≅ v ∶ a
terms unchanged = CRefl
terms (joined j) = R.terms j

@0 reverse-result : Result Γ u v → Result Γ v u
reverse-result unchanged = unchanged
reverse-result (joined (w , p , q)) = joined (w , q , p)

module At {@0 σ : α ⇒ β} {@0 Γ Δ} (@0 eq : Equations σ Γ Δ) where
  @0 Image : Term α → Term α → Set
  Image u v = Result Δ (substTerm σ u) (substTerm σ v)

  @0 finish : ∀ {u v : Term α} → Continue Γ u v → TCM (Image u v)
  finish {v = v} k = do
    w ⟨ q ⟩ ← reduceTo Δ (substTerm σ v)
    return (joined (w , k eq q , q))

  -- For closures retaining local bindings, compare the two actual
  -- results. No assumption about flattening machine environments.
  @0 compare-images : (u v : Term α) → TCM (Image u v)
  compare-images u v = do
    x ⟨ p ⟩ ← reduceTo Δ (substTerm σ u)
    y ⟨ q ⟩ ← reduceTo Δ (substTerm σ v)
    case same-head x y of λ where
      (Just (Erased refl)) → return (joined (x , p , q))
      Nothing → tcError "No common result for substituted reduction"

  @0 replay : ∀ {u v} → ReducesTo Γ u v → TCM (Image u v)
  replay {u} {v} p with canonical v
  ... | Just h = return (joined (_ , C.reduce-image eq p h ,
    ReducesTo-stuck-refl
      (λ r → isStableWHNF-stuck Δ r {EnvNil} {substTerm σ v}
        (isStableWHNF-subst σ v h))))
  ... | Nothing with same-head u v
  ... | Just (Erased refl) = return unchanged
  ... | Nothing with extract p
  ...   | Just k = finish {u} {v} k
  ...   | Nothing = compare-images u v

  -- The threshold for the continuation route depends only on the
  -- substituted answer. The prefix is already present in the proof.
  @0 finish-ok : ∀ {u v w} (rs : Singleton sig) (k : Continue Γ u v) →
    ReducesTo Δ (substTerm σ v) w → EventuallyOk rs (λ _ → finish {u} {v} k)
  finish-ok {u} {v} {w} rs k q =
    let n , h = E.Helpers.reduce-ok {rs = rs} q
    in n , λ i l → success i (h i i l l)
    where
    @0 success : ∀ i → (Σ[ d ∈ ReducesTo Δ (substTerm σ v) w ]
      runTCM (reduceTo Δ (substTerm σ v)) (MkTCEnv rs i) ≡ Right (w ⟨ d ⟩)) →
      TCMOk (MkTCEnv rs i) (finish {u} {v} k)
    success i (d , e) rewrite e = joined (w , k eq d , d) , refl

  @0 replay-ok : ∀ {u v w} (rs : Singleton sig) (p : ReducesTo Γ u v) →
    (Σ[ k ∈ Continue Γ u v ] extract p ≡ Just k) →
    ReducesTo Δ (substTerm σ v) w → EventuallyOk rs (λ _ → replay p)
  replay-ok {u} {v} rs p h q with canonical v
  ... | Just k = None , λ i _ → _ , refl
  ... | Nothing with same-head u v
  ...   | Just (Erased refl) = None , λ i _ → unchanged , refl
  ...   | Nothing with extract p
  ...     | Just k = finish-ok {u} {v} rs k q
  ...     | Nothing = case snd h of λ ()
