{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Termination using (idxToNat)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreMetatheory
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (_≤ℕ_; ≤ℕ-refl)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.NeutralReduction using (neutral)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-LZero; ReducesTo-refl-LMax; ReducesTo-refl-LSuc; ReducesTo-refl-Level)

module Agda.Core.Metatheory.SymbolicLevels
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 k : Index

-- The grammar is closed under taking the operands of level constructors.
-- A neutral may have arguments containing redexes. Only its head must be stuck.
data Symbolic (Γ : Context α) : Term α → Set where
  atom : ∀ {w u a} → Γ ⊢ w ~ u ∶ a → Symbolic Γ u
  base : Symbolic Γ TLZero
  rise : ∀ {u} → Symbolic Γ u → Symbolic Γ (TLSuc u)
  join : ∀ {u v} → Symbolic Γ u → Symbolic Γ v → Symbolic Γ (TLMax u v)

@0 fixed : Symbolic Γ u → ReducesTo Γ u u
fixed (atom n) = neutral n
fixed base = ReducesTo-refl-LZero
fixed (rise _) = ReducesTo-refl-LSuc
fixed (join _ _) = ReducesTo-refl-LMax

@0 same-value : ∀ {a} → Γ ⊢ u ~ v ∶ a → ∀ ρ → evalLevel u ρ ≡ evalLevel v ρ
same-value (CNVar _) _ = refl
same-value (CNDef _) _ = refl
same-value (CNApp _ _ _) _ = refl
same-value (CNProj _ _ _) _ = refl
same-value (CNCase _ _ _ _ _ _ _ _ _ _ _) _ = refl

@0 respects : (ρ : Index → Nat) → Symbolic Γ u → Symbolic Γ v
  → (d : Γ ⊢ u +[ k ]≤ˡ v) → EvalRespecting ρ d
respects ρ l r LLRefl = ERRefl
respects ρ l r LLZero = ERZero
respects ρ (rise l) r (LLSucL d) = ERSucL (respects ρ l r d)
respects ρ l (rise r) (LLSucR d) = ERSucR (respects ρ l r d)
respects ρ l (rise r) (LLSucBoth d) = ERSucBoth (respects ρ l r d)
respects ρ (join a b) r (LLMaxL d e) = ERMaxL (respects ρ a r d) (respects ρ b r e)
respects ρ l (join a b) (LLMaxR1 d) = ERMaxR1 (respects ρ l a d)
respects ρ l (join a b) (LLMaxR2 d) = ERMaxR2 (respects ρ l b d)
respects ρ l r (LLRedL p d) with ReducesTo-det (fixed l) p
... | refl = ERRedL ≤ℕ-refl (respects ρ l r d)
respects ρ l r (LLRedR p d) with ReducesTo-det (fixed r) p
... | refl = ERRedR ≤ℕ-refl (respects ρ l r d)
respects ρ l r (LLNeu n) = ERNeu (transport (_ ≤ℕ_) (same-value n ρ) ≤ℕ-refl)

@0 sound : Symbolic Γ u → Symbolic Γ v → Γ ⊢ u +[ k ]≤ˡ v
  → ∀ ρ → (evalLevel u ρ + idxToNat k) ≤ℕ evalLevel v ρ
sound l r d ρ = LevelLeq-sound ρ d (respects ρ l r d)

@0 no-cycle : Symbolic Γ u → Γ ⊢ TLSuc u +[ Zero ]≤ˡ u → ⊥
no-cycle l d = LevelLeq-no-suc-self _ d (respects (λ _ → zero) (rise l) l d)

@0 no-offset : Symbolic Γ u → Γ ⊢ u +[ Suc k ]≤ˡ u → ⊥
no-offset l d = LevelLeq-no-pos-offset-self _ d (respects (λ _ → zero) l l d)

open import Agda.Core.Rules.WellFormed

data Covered (Γ : Context α) : Sort α → Set where
  typ : ∀ {u} → Symbolic Γ u → Covered Γ (STyp u)
  prop : ∀ {u} → Symbolic Γ u → Covered Γ (SProp u)
  strict : ∀ {u} → Symbolic Γ u → Covered Γ (SSSet u)
  inf : ∀ n → Covered Γ (SInf n)
  pinf : ∀ n → Covered Γ (SPropInf n)
  sinf : ∀ n → Covered Γ (SSSetInf n)

@0 predicative : ∀ {s} → Covered Γ s → Γ ⊢ sucSort s ≤ˢ s → ⊥
predicative (typ l) (SLeqTyp d) = no-cycle l d
predicative (prop l) (SLeqTypProp d) = no-cycle l d
predicative (strict l) (SLeqSSet d) = no-cycle l d
predicative (inf n) (SLeqInf _ _ h) = natLeq-irrefl-suc n h
predicative (pinf n) (SLeqInfPInf _ _ h) = natLeq-irrefl-suc n h
predicative (sinf n) (SLeqSSetInf _ _ h) = natLeq-irrefl-suc n h

open import Agda.Core.Metatheory.OptimizePassesCorrectness using (z≤n; s≤s)

@0 equal : Symbolic Γ u → Symbolic Γ v → Γ ⊢ u +[ Zero ]≤ˡ v → Γ ⊢ v +[ Zero ]≤ˡ u
  → ∀ ρ → evalLevel u ρ ≡ evalLevel v ρ
equal {u = u} {v} l r d e ρ = antisym
  (transport (_≤ℕ _) (natAdd-zero-r (evalLevel u ρ)) (sound l r d ρ))
  (transport (_≤ℕ _) (natAdd-zero-r (evalLevel v ρ)) (sound r l e ρ))
  where
    antisym : ∀ {i j} → i ≤ℕ j → j ≤ℕ i → i ≡ j
    antisym z≤n z≤n = refl
    antisym (s≤s p) (s≤s q) = cong suc (antisym p q)

@0 conversion : Symbolic Γ u → Symbolic Γ v → Γ ⊢ u ≅ v ∶ levelType
  → ∀ ρ → evalLevel u ρ ≡ evalLevel v ρ
conversion l r CRefl ρ = refl
conversion l r (CPropIrrel ()) ρ
conversion l r (CTyRed p d) ρ with ReducesTo-det ReducesTo-refl-Level p
... | refl = conversion l r d ρ
conversion l r (CRedL p d) ρ with ReducesTo-det (fixed l) p
... | refl = conversion l r d ρ
conversion l r (CRedR p d) ρ with ReducesTo-det (fixed r) p
... | refl = conversion l r d ρ
conversion l r (CLevel d e) ρ = equal l r d e ρ
conversion l r (CNeu n) ρ = same-value n ρ

open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter using (convertType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.CheckerTransfer using (check-worker; map-ok)
open import Agda.Core.Metatheory.NumericUniverses using (invert-universe)

@0 checked-sort : (Γ : Context α) (u : Term α) (s : Sort α) (fl : Fuel) (env : TCEnv) → ∀ {d}
  → runTCM (checkTypeF {{fl = fl}} Γ (TSort (STyp u)) (sortType s)) env ≡ Right d
  → Γ ⊢ STyp (TLSuc u) ≅ˢ s
checked-sort Γ u s None env ()
checked-sort Γ u s (More {{fl}}) env eq with runTCM (checkTypeF {{fl = fl}} Γ u levelType) env
... | Left _ = case eq of λ ()
... | Right t = map-ok (runTCM (convertType Γ (sortType (STyp (TLSuc u))) (sortType s)) env)
  (TyConv (TyType t)) eq λ cv _ _ → invert-universe cv

@0 reject-self : Symbolic Γ u → ∀ env → TCMOk env (checkType Γ (TSort (STyp u)) (sortType (STyp u))) → ⊥
reject-self {Γ = Γ} {u} l env (d , h) = predicative (typ l)
  (ConvSort-to-SortLeq (checked-sort Γ u (STyp u) (tcFuel env) env (check-worker env h)))

@0 set-sound : Symbolic Γ u → Symbolic Γ v → ∀ env →
  TCMOk env (checkType Γ (TSort (STyp u)) (sortType (STyp (TLSuc v)))) →
  ∀ ρ → evalLevel u ρ ≡ evalLevel v ρ
set-sound {Γ = Γ} {u} {v} l r env (d , h) ρ
  with checked-sort Γ u (STyp (TLSuc v)) (tcFuel env) env (check-worker env h)
... | CSortRefl = refl
... | CSortTyp p q = inject (equal (rise l) (rise r) p q ρ)
  where
    inject : ∀ {i j} → suc i ≡ suc j → i ≡ j
    inject refl = refl
