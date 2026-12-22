{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.ReductionSubst using (Equations)
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk)
open import Agda.Core.Metatheory.TypedLevelEvaluation using (Supported)
open import Agda.Core.Metatheory.TypedOpenLevels using (Application; Levels; application)
import Agda.Core.Metatheory.ComputedLevelType as C
import Agda.Core.Metatheory.LevelTree as T
import Agda.Core.Metatheory.FrameCompleteness as F
import Agda.Core.Metatheory.ComputingApplication as A

module Agda.Core.Metatheory.OpenLevelRecovery
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v f g : Term α

-- Compare the two residual heads. If their symbolic trees differ, the
-- original trees reflect any purported conversion to the same indices.
@0 frames-at : ∀ {a : Type α} → C.LevelAt Γ a → Application Γ f u → Application Γ g v →
  Either (F.Computes Γ f g (FApp u) (FApp v) a)
    (Γ ⊢ TApp f u ≅ TApp g v ∶ a → ⊥)
frames-at at-level ((⟨ x ⟩ (b , h)) , _ , l) ((⟨ y ⟩ (c , k)) , _ , r)
  with T.residual l | T.residual r
... | _ , p , a | _ , q , d with T.compare-trees a d
...   | Left arg = Left (F.level-runs (F.fires h refl) (F.fires k refl) (F.whole p) (F.whole q) at-level arg)
...   | Right bad = Right λ cv → bad (T.reflect-term l r (C.reflect at-level cv))

@0 frames : Application Γ f u → Application Γ g v →
  Either (F.Computes Γ f g (FApp u) (FApp v) levelType)
    (Γ ⊢ TApp f u ≅ TApp g v ∶ levelType → ⊥)
frames = frames-at C.exact

module At {@0 σ : α ⇒ β} {@0 Γ Δ} (@0 eq : Equations σ Γ Δ) where
  @0 Outcome : ∀ {s t a} → Singleton sig → Γ ⊢ s ~ t ∶ a → Set
  Outcome {s} {t} {a} rs n = Either (EventuallyOk rs (λ _ → A.recover eq n))
    (Δ ⊢ substTerm σ s ≅ substTerm σ t ∶ substType σ a → ⊥)

  @0 computed : ∀ {f g x y a} (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
    C.LevelAt Δ (substType σ a) →
    Application Δ (substTerm σ f) (substTerm σ x) →
    Application Δ (substTerm σ g) (substTerm σ y) → Outcome rs n
  computed rs n@(CNApp _ _ _) h l r with frames-at h l r
  ... | Left p = Left (F.At.recover-ok eq rs n p)
  ... | Right bad = Right bad

  @0 recover : ∀ {f g x y a} (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
    substType σ a ≡ levelType →
    Application Δ (substTerm σ f) (substTerm σ x) →
    Application Δ (substTerm σ g) (substTerm σ y) → Outcome rs n
  recover rs n same = computed rs n (transport (C.LevelAt Δ) (sym same) C.exact)

  @0 local : ∀ {f g x y a} (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
    substType σ a ≡ levelType → Levels Δ →
    (d : Δ ⊢ substTerm σ (TApp f x) ∶ levelType) →
    (e : Δ ⊢ substTerm σ (TApp g y) ∶ levelType) →
    Supported d → Supported e → Outcome rs n
  local rs n same h d e p q = recover rs n same (application h d p) (application h e q)
