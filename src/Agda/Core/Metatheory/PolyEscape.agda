{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.IntrinsicUniverses using (sort-formed)
open import Agda.Core.Metatheory.PolyComputedArguments using (LevelCheck; Offer)
open import Agda.Core.Metatheory.PolyFamilies using (stop)
open import Agda.Core.Metatheory.PolyResidual using (Stable)
open import Agda.Core.Metatheory.PolyImages using (Image)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile)

module Agda.Core.Metatheory.PolyEscape
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 l u : Term α

-- The two witnesses live in the outer context. The image includes
-- the extra formation evidence required at the universe boundary.
@0 restore : Mobile Γ l levelType → Image Γ u (sortType (STyp l)) →
  Stable Γ (El (STyp l) u) 0
restore {l = l} m im {p = p} cw =
  stop (snd (im cw) (weakenTerm p l) refl (m cw))

private
  @0 success : ∀ {A : Set} (r : Either TCError A) → Maybe (Σ[ x ∈ A ] r ≡ Right x)
  success (Left _) = Nothing
  success (Right x) = Just (x , refl)

  @0 found : ∀ {A : Set} {r : Either TCError A} {x} (e : r ≡ Right x) →
    success r ≡ Just (x , e)
  found refl = refl

@0 recheck : (ρ : TCEnv) → LevelCheck Γ l → Offer Γ u (sortType (STyp l)) →
  Maybe (Stable Γ (El (STyp l) u) 0)
recheck {Γ = Γ} {l} {u} ρ h k = do
  t , el ← success (runTCM (checkTypeF {{fl = tcFuel ρ}} Γ l levelType) ρ)
  _ , eu ← success (runTCM (checkTypeF {{fl = tcFuel ρ}} Γ u (sortType (STyp l))) ρ)
  let (n , c) , m = h (tcFuel ρ) ρ el
      w = sort-formed {s = STyp l} (n , t , c)
      _ , im = k w (tcFuel ρ) ρ eu
  Just (restore m im)

-- The search is complete whenever both outer checks succeed.
@0 recheck-hit : (ρ : TCEnv) (h : LevelCheck Γ l) (k : Offer Γ u (sortType (STyp l))) →
  ∀ {t d} → runTCM (checkTypeF {{fl = tcFuel ρ}} Γ l levelType) ρ ≡ Right t →
  runTCM (checkTypeF {{fl = tcFuel ρ}} Γ u (sortType (STyp l))) ρ ≡ Right d →
  Σ[ p ∈ Stable Γ (El (STyp l) u) 0 ] recheck ρ h k ≡ Just p
recheck-hit ρ h k el eu rewrite found el | found eu = _ , refl
