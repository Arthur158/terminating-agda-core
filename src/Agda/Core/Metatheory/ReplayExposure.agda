{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CheckerCompleteness using (_≤F_; FLeNone; FLeMore; either-right)
open import Agda.Core.Metatheory.ConversionReduction using (succeeds; more-state)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ReverseDomain using (module Target)

module Agda.Core.Metatheory.ReplayExposure
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 v w : Term α

-- A visible product requires no evaluation. A hidden one needs only
-- the reduction already witnessed by the checker, lifted to the bound.
data Opens (@0 limit : Fuel) (@0 Γ : Context α) : Term α → Term α → Set where
  visible : ∀ {v} → Opens limit Γ v v
  computed : ∀ {v w} → reduce Γ (sing sig) v {{limit}} ≡ Just w → Opens limit Γ v w

@0 within : (i j : Fuel) → Maybe (i ≤F j)
within None _ = Just FLeNone
within (More {{i}}) None = Nothing
within (More {{i}}) (More {{j}}) = FLeMore <$> within i j

-- Discard unused fuel from a completed machine run. The final
-- observation of a stuck state costs one unit.
@0 trim : ∀ {s : State α} (i : Fuel) → reduceState Γ (sing sig) s {{i}} ≡ Just w →
  Σ[ j ∈ Fuel ] (reduceState Γ (sing sig) s {{j}} ≡ Just w)
trim None ()
trim {Γ = Γ} {w} {s} (More {{i}}) p with step Γ (sing sig) s in e
... | Nothing = More {{None}} , finish
  where
  finish : reduceState Γ (sing sig) s {{More {{None}}}} ≡ Just w
  finish rewrite e = p
... | Just t = let j , q = trim {Γ = Γ} {s = t} i p in More {{j}} , advance j q
  where
  advance : (j : Fuel) → reduceState Γ (sing sig) t {{j}} ≡ Just w →
    reduceState Γ (sing sig) s {{More {{j}}}} ≡ Just w
  advance j q rewrite e = q

@0 steps : ReducesTo Γ v w → Σ[ j ∈ Fuel ] (reduce Γ (sing sig) v {{j}} ≡ Just w)
steps {Γ = Γ} {v} (⟨ sing .sig ⟩ (i ⟨ p ⟩)) =
  trim {Γ = Γ} {s = makeState {{globals}} {{sig}} v} i p

@0 recorded : (limit : Fuel) → ReducesTo Γ v w → Maybe (Opens limit Γ v w)
recorded {Γ = Γ} {v} limit red = do
  let i , p = steps red
  le ← within i limit
  Just (computed (more-state {{globals}} {{sig}} Γ (sing sig) (makeState {{globals}} {{sig}} v) le p))

@0 expose-ok : ∀ {limit} {q x a b} (env : TCEnv) → limit ≤F tcFuel env →
  Opens limit Γ v (TPi q x a b) →
  Σ[ red ∈ ReducesTo Γ v (TPi q x a b) ]
    runTCM (Target.expose Γ v) env ≡ Right (q , (⟨ x ⟩ ((a , b) ⟨ red ⟩)))
expose-ok env le visible = ReducesTo-refl-Pi , refl
expose-ok {Γ = Γ} {v} {limit} {q = q} {x} {a} {b} (MkTCEnv (sing .sig) i) le (computed p)
  with runTCM (Target.immediate Γ v) (MkTCEnv (sing sig) i)
... | Left _ =
  let h = more-state {{globals}} {{sig}} Γ (sing sig) (makeState {{globals}} {{sig}} v) le p
  in (⟨ sing sig ⟩ (i ⟨ h ⟩)) ,
    either-right {{globals}} {{sig}} (succeeds {{globals}} {{sig}} Γ (sing sig) i v (TPi q x a b) h) refl
... | Right (q′ , (⟨ y ⟩ ((d , e) ⟨ r ⟩)))
  with ReducesTo-det {{globals}} {{sig}} {Γ = Γ} {u = v}
    {w₁ = TPi q′ y d e} {w₂ = TPi q x a b} r (⟨ sing sig ⟩ (limit ⟨ p ⟩))
... | refl = r , refl
