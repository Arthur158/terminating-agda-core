{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.LevelTermination using
  (Kind; Local; Lookup; here; there; Program; base; up; maximum; global; ann; var; lam; app; let-in)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.TypedOpenLevels using (module In)
open import Agda.Core.Metatheory.LevelSearchRecovery using (Found)
open import Agda.Core.Metatheory.LevelTreeSearch using (both)

module Agda.Core.Metatheory.LevelLookupBudget
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α δ : Scope Name
  @0 L : Local α
  @0 t : Term α
  @0 A : Kind
  @0 X Y : Set

@0 map-ok : (p : Fuel → Maybe X) (f : X → Y) →
  Found p → Found (λ i → f <$> p i)
map-ok p f (k , run) = k , λ i e → let x , hit = run i e in
  f x , cong (λ m → f <$> m) hit

@0 pair-ok : (p : Fuel → Maybe X) (q : Fuel → Maybe Y) →
  Found p → Found q → Found (λ i → _,_ <$> p i <*> q i)
pair-ok {X = X} {Y = Y} p q l r with both l r
... | k , run = k , done
  where
  @0 done : ∀ i → k ≤F i → Σ[ z ∈ X × Y ] ((_,_ <$> p i <*> q i) ≡ Just z)
  done i e with run i e
  ... | (_ , a) , (_ , b) rewrite a | b = _ , refl

module For (@0 Δ : Context δ) (P : NameIn (Globals.defScope globals) → Kind → Set)
  (@0 supply : ∀ f K → P f K → In.Red Δ K (TDef f)) where
  open In Δ using (Policy; lift; Red)
  open In.Indexed Δ P supply using (Needs; ask; ask-under; attempt)

  -- Q describes the evidence supplied by the caller. R describes the
  -- actual values returned by lookup, which may depend on the budget.
  @0 ask-ok : (Q R : Policy L)
    (get : ∀ i → ∀ {x K} (j : Lookup L x K) → Maybe (R j)) →
    (∀ {x K} (j : Lookup L x K) → Q j → Found (λ i → get i j)) →
    (d : Program P L t A) → Needs Q d → Found (λ i → ask R (get i) d)
  ask-ok Q R get ok base _ = None , λ _ _ → tt , refl
  ask-ok Q R get ok (up d) h = ask-ok Q R get ok d h
  ask-ok Q R get ok (maximum a b) (h , k) =
    pair-ok (λ i → ask R (get i) a) (λ i → ask R (get i) b)
      (ask-ok Q R get ok a h) (ask-ok Q R get ok b k)
  ask-ok Q R get ok (global _) _ = None , λ _ _ → tt , refl
  ask-ok Q R get ok (ann d) h = ask-ok Q R get ok d h
  ask-ok Q R get ok (var j) h = ok j h
  ask-ok Q R get ok (lam d) h = ask-ok (lift Q) (lift R)
    (λ i → ask-under R (get i))
    (λ where here _ → None , λ _ _ → tt , refl ; (there j) → ok j) d h
  ask-ok Q R get ok (app a b) (h , k) =
    pair-ok (λ i → ask R (get i) a) (λ i → ask R (get i) b)
      (ask-ok Q R get ok a h) (ask-ok Q R get ok b k)
  ask-ok Q R get ok (let-in a b) (h , k) =
    pair-ok (λ i → ask R (get i) a)
      (λ i → ask (lift R) (ask-under R (get i)) b)
      (ask-ok Q R get ok a h)
      (ask-ok (lift Q) (lift R)
        (λ i → ask-under R (get i))
        (λ where here _ → None , λ _ _ → tt , refl ; (there j) → ok j) b k)

  @0 attempt-ok : ∀ {ρ : α ⇒ δ} {L : Local α} (Q : Policy L)
    (get : ∀ i → ∀ {x K} → Lookup L x K →
      Maybe (Red K (lookupSubst ρ (proj₁ x) (proj₂ x)))) →
    (∀ {x K} (j : Lookup L x K) → Q j → Found (λ i → get i j)) →
    (d : Program P L t A) → Needs Q d → Found (λ i → attempt {ρ = ρ} (get i) d)
  attempt-ok {ρ = ρ} {L} Q get ok d h with
    ask-ok Q (λ {x} {K} _ → Red K (lookupSubst ρ (proj₁ x) (proj₂ x))) get ok d h
  ... | k , run = k , done
    where
    @0 done : ∀ i → k ≤F i → Σ[ z ∈ _ ] attempt {ρ = ρ} (get i) d ≡ Just z
    done i e with run i e
    ... | _ , hit rewrite hit = _ , refl
