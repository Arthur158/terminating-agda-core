{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.TCM.Instances
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.LevelCut
open import Agda.Core.Metatheory.ReductionSubst using (Equations)
open import Agda.Core.Metatheory.ReductionReplay using (Result; unchanged; joined; reverse-result)
import Agda.Core.Metatheory.ReductionReplay as R
open import Agda.Core.Metatheory.CheckerCompleteness using (TCMOk; tcmOk-fmap)

import Agda.Core.Metatheory.LevelComparison as L
module Agda.Core.Metatheory.LevelReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 i : Index
  @0 u v w : Term α

-- After substitution the old reduction need no longer hold. A join
-- suffices on either side of an inequality, at any offset.
@0 bridge : Result Γ u v → By (here-only Γ) u Zero v
bridge unchanged = ident
bridge (joined (_ , p , q)) = redL (reduce-step p tt) (redR (reduce-step q tt) ident)

@0 before : Result Γ u v → By (here-only Γ) v i w → By (here-only Γ) u i w
before j p = compose-bound (bridge j) p

@0 after : Result Γ w v → By (here-only Γ) u i v → By (here-only Γ) u i w
after {Γ = Γ} {w = w} {u = u} {i = i} j p =
  transport (λ k → By (here-only Γ) u k w) (plus-unit i) (compose-bound p (bridge (reverse-result j)))

module At {@0 σ : α ⇒ β} {@0 Γ Δ} (@0 eq : Equations σ Γ Δ) where
  open R.At eq using (replay)

  @0 levels : ∀ {u i v} → By (here-only Γ) u i v →
    TCM (By (here-only Δ) (substTerm σ u) i (substTerm σ v))
  levels ident = return ident
  levels bottom = return bottom
  levels (riseL p) = riseL <$> levels p
  levels (riseR p) = riseR <$> levels p
  levels (both p) = both <$> levels p
  levels (split p q) = split <$> levels p <*> levels q
  levels (max₁ p) = max₁ <$> levels p
  levels (max₂ p) = max₂ <$> levels p
  levels (redL (reduce-step h _) p) = before <$> replay h <*> levels p
  levels (redR (reduce-step h _) p) = after <$> replay h <*> levels p

  @0 sorts : ∀ {s t} → SortBy (here-only Γ) s t →
    TCM (SortBy (here-only Δ) (substSort σ s) (substSort σ t))
  sorts exact = return exact
  sorts (typ p q) = typ <$> levels p <*> levels q
  sorts (prop p q) = prop <$> levels p <*> levels q
  sorts (sset p q) = sset <$> levels p <*> levels q

  @0 transport-sort : ∀ {s t} → Γ ⊢ s ≅ˢ t → TCM (Δ ⊢ substSort σ s ≅ˢ substSort σ t)
  transport-sort p with read-local-sort p
  ... | Nothing = tcError "Level comparison needs a neutral spine proof"
  ... | Just q = emit-local-sort <$> sorts q

  -- Exact success criterion. Only the recorded reduction steps create
  -- obligations. The structural rules cannot introduce other failures.
  module Budget (env : TCEnv) where
    private
      @0 unpack : ∀ {A B C : Set} (f : A → B → C) (m : TCM A) (n : TCM B) →
        TCMOk env (f <$> m <*> n) → TCMOk env m × TCMOk env n
      unpack f m n (z , h) with runTCM m env in e | runTCM n env in g
      ... | Left _ | _ = case h of λ ()
      ... | Right _ | Left _ = case h of λ ()
      ... | Right x | Right y = (x , refl) , (y , refl)

      @0 strip : ∀ {A B : Set} (f : A → B) (m : TCM A) → TCMOk env (f <$> m) → TCMOk env m
      strip f m (z , h) with runTCM m env in e
      ... | Left _ = case h of λ ()
      ... | Right x = x , refl

    @0 Needs : ∀ {u i v} → By (here-only Γ) u i v → Set
    Needs ident = ⊤
    Needs bottom = ⊤
    Needs (riseL p) = Needs p
    Needs (riseR p) = Needs p
    Needs (both p) = Needs p
    Needs (max₁ p) = Needs p
    Needs (max₂ p) = Needs p
    Needs (split p q) = Needs p × Needs q
    Needs (redL (reduce-step h _) p) = TCMOk env (replay h) × Needs p
    Needs (redR (reduce-step h _) p) = TCMOk env (replay h) × Needs p

    @0 sufficient : ∀ {u i v} (p : By (here-only Γ) u i v) → Needs p → TCMOk env (levels p)
    sufficient ident _ = ident , refl
    sufficient bottom _ = bottom , refl
    sufficient (riseL p) k = tcmOk-fmap {env = env} riseL {m = levels p} (sufficient p k)
    sufficient (riseR p) k = tcmOk-fmap {env = env} riseR {m = levels p} (sufficient p k)
    sufficient (both p) k = tcmOk-fmap {env = env} both {m = levels p} (sufficient p k)
    sufficient (max₁ p) k = tcmOk-fmap {env = env} max₁ {m = levels p} (sufficient p k)
    sufficient (max₂ p) k = tcmOk-fmap {env = env} max₂ {m = levels p} (sufficient p k)
    sufficient (split p q) (j , k) = L.both env split (levels p) (levels q) (sufficient p j) (sufficient q k)
    sufficient (redL (reduce-step h _) p) (j , k) = L.both env before (replay h) (levels p) j (sufficient p k)
    sufficient (redR (reduce-step h _) p) (j , k) = L.both env after (replay h) (levels p) j (sufficient p k)

    @0 necessary : ∀ {u i v} (p : By (here-only Γ) u i v) → TCMOk env (levels p) → Needs p
    necessary ident _ = tt
    necessary bottom _ = tt
    necessary (riseL p) k = necessary p (strip riseL (levels p) k)
    necessary (riseR p) k = necessary p (strip riseR (levels p) k)
    necessary (both p) k = necessary p (strip both (levels p) k)
    necessary (max₁ p) k = necessary p (strip max₁ (levels p) k)
    necessary (max₂ p) k = necessary p (strip max₂ (levels p) k)
    necessary (split p q) k = let a , b = unpack split (levels p) (levels q) k in necessary p a , necessary q b
    necessary (redL (reduce-step h _) p) k = let a , b = unpack before (replay h) (levels p) k in a , necessary p b
    necessary (redR (reduce-step h _) p) k = let a , b = unpack after (replay h) (levels p) k in a , necessary p b

    @0 SortNeeds : ∀ {s t} → SortBy (here-only Γ) s t → Set
    SortNeeds exact = ⊤
    SortNeeds (typ p q) = Needs p × Needs q
    SortNeeds (prop p q) = Needs p × Needs q
    SortNeeds (sset p q) = Needs p × Needs q

    @0 build : ∀ {s t} (p : SortBy (here-only Γ) s t) → SortNeeds p → TCMOk env (sorts p)
    build exact _ = exact , refl
    build (typ p q) (j , k) = L.both env typ (levels p) (levels q) (sufficient p j) (sufficient q k)
    build (prop p q) (j , k) = L.both env prop (levels p) (levels q) (sufficient p j) (sufficient q k)
    build (sset p q) (j , k) = L.both env sset (levels p) (levels q) (sufficient p j) (sufficient q k)

    @0 invert-sort : ∀ {s t} (p : SortBy (here-only Γ) s t) → TCMOk env (sorts p) → SortNeeds p
    invert-sort exact _ = tt
    invert-sort (typ p q) k = let a , b = unpack typ (levels p) (levels q) k in necessary p a , necessary q b
    invert-sort (prop p q) k = let a , b = unpack prop (levels p) (levels q) k in necessary p a , necessary q b
    invert-sort (sset p q) k = let a , b = unpack sset (levels p) (levels q) k in necessary p a , necessary q b
