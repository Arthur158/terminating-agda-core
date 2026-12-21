{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Checkers.Converter using (reduceTo)
open import Agda.Core.TCM.Instances
open import Agda.Core.Rules.Conversion
import Agda.Core.Metatheory.ClosureReplay as Closure
open import Agda.Core.Metatheory.IntrinsicApplication using (Family)
open import Agda.Core.Metatheory.IntrinsicLets using (Stable)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations; isStableWHNF-stuck; isStableWHNF-subst)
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

@0 extract : ReducesTo Γ u v → Continue Γ u v
extract p e = Closure.resume e p

-- After substitution any finite zigzag preserves the entire set of
-- results. A single completed run suffices for the whole chain.
data Connected (Γ : Context α) : Term α → Term α → Set where
  identity : Connected Γ u u
  structural : R.Chain u v → Connected Γ u v
  edge : ReducesTo Γ u v → Connected Γ u v
  reverse-edge : Connected Γ u v → Connected Γ v u
  chain : Connected Γ u v → Connected Γ v w → Connected Γ u w

@0 transfer : Connected Γ u v → Continue Γ v u × Continue Γ u v
transfer identity = (λ _ h → h) , (λ _ h → h)
transfer (structural p) = (λ {σ = σ} _ → R.run-chain {σ = σ} p) , (λ {σ = σ} _ → R.reverse-chain {σ = σ} p)
transfer (edge p) = (λ eq → Closure.residual eq p) , extract p
transfer (reverse-edge p) = let f , g = transfer p in g , f
transfer (chain p q) =
  let f , g = transfer p
      h , k = transfer q
  in (λ eq x → h eq (f eq x)) , (λ eq x → g eq (k eq x))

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

  @0 connected : ∀ {u v w} → Connected Γ u v → ReducesTo Δ (substTerm σ u) w → Image u v
  connected p h = joined (_ , h , fst (transfer p) eq h)

  @0 replay : ∀ {u v} → ReducesTo Γ u v → TCM (Image u v)
  replay {u} {v} p with canonical v
  ... | Just h = return (joined (_ , C.reduce-image eq p h ,
    ReducesTo-stuck-refl
      (λ r → isStableWHNF-stuck Δ r {EnvNil} {substTerm σ v}
        (isStableWHNF-subst σ v h))))
  ... | Nothing with same-head u v
  ... | Just (Erased refl) = return unchanged
  ... | Nothing = finish {u} {v} (extract p)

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
    ReducesTo Δ (substTerm σ v) w → EventuallyOk rs (λ _ → replay p)
  replay-ok {u} {v} rs p q with canonical v
  ... | Just k = None , λ i _ → _ , refl
  ... | Nothing with same-head u v
  ...   | Just (Erased refl) = None , λ i _ → unchanged , refl
  ...   | Nothing = finish-ok {u} {v} rs (extract p) q

  @0 replay-source-ok : ∀ {u v w} (rs : Singleton sig) (p : ReducesTo Γ u v) →
    ReducesTo Δ (substTerm σ u) w → EventuallyOk rs (λ _ → replay p)
  replay-source-ok rs p q = replay-ok rs p (Closure.residual eq p q)

-- A single uniform weak-head termination witness covers the chain.
@0 along : Connected Γ u v → R.Ready Γ u → R.Ready Γ v
along h n e = let w , p = n e in w , fst (transfer h) (equations (snd e)) p

@0 stable-cast : ∀ {α} {Γ : Context α} {s t u v a} →
  (d : Γ ⊢ s ≅ˢ t) → C.SortsOK d → Connected Γ u v → R.Ready Γ u →
  Stable Γ a (El s u) → Family Γ (El t v) → Stable Γ a (El t v)
stable-cast {Γ = Γ} {u = u} {v} d ok h n p b {σ = σ} {Δ} e =
  let w , q = n e
      eq = equations (snd e)
  in R.cast {σ = σ} {Γ} {Δ} {u = u} {v} eq d ok
    (w , q , fst (transfer h) eq q) (p e) (b e)
