{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.TCM
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk; _≤F_)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.ConversionElaboration
open import Agda.Core.Metatheory.DerivationElaboration

-- | Part VI: General Lambda, Application, Beta-Redex, and Application-Spine
-- Elaboration.
--
-- Covers:
--   1. `elaborate-lambda-check` (at any converted Pi type `El s t` reducing to `TPi`).
--   2. `elaborate-lambda-synth` (promotes checked lambda to synthesis via `TAnn`).
--   3. `elaborate-nested-lambda` (curried multi-binder lambdas).
--   4. `elaborate-app-from-synth` (ZERO extra annotation on already-synthesizing head,
--      supporting arbitrary nested application spines `f v₁ v₂ ... vₖ`).
--   5. `elaborate-app-from-check` (inserts `TAnn` on check-only head `u`, recovering
--      unannotated beta-redexes `(λ x → body) arg`!).
--   6. `elaborate-beta-redex` (general theorem over arbitrary `Γ, q, x, y, s, t, a, b, u, v`).
module Agda.Core.Metatheory.ApplicationElaboration
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x y : Name
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Lambda elaboration (checking & synthesis modes)
-- =========================================================================

@0 elaborate-lambda-check : ∀ {Γ : Context α} {@0 x y : Name} {s t q a}
  {b : Type (α ▸ y)} {u : Term (α ▸ x)} →
  ReducesTo Γ t (TPi q y a b) →
  GenForm Γ a →
  (let c = renameTopType {x = y} {y = x} (singScope Γ) b) →
  GenForm (Γ , x ∶ a) c →
  ElaboratedCheck (Γ , x ∶ a) u c →
  LC.SortPath Γ (piSort (typeSort a) (typeSort c)) s →
  ElaboratedCheck Γ (TLam x u) (El s t)
elaborate-lambda-check red formA formC eb sp =
  mkElabCheck (TLam _ (ecTerm eb))
              (atLam (ecAnn eb))
              (GenCheck.lam red formA formC (ecCheck eb) sp)

@0 elaborate-lambda-synth : ∀ {Γ : Context α} {@0 x y : Name} {s t q a}
  {b : Type (α ▸ y)} {u : Term (α ▸ x)} →
  ReducesTo Γ t (TPi q y a b) →
  GenForm Γ (El s t) → GenLevel Γ s →
  GenForm Γ a →
  (let c = renameTopType {x = y} {y = x} (singScope Γ) b) →
  GenForm (Γ , x ∶ a) c →
  ElaboratedCheck (Γ , x ∶ a) u c →
  LC.SortPath Γ (piSort (typeSort a) (typeSort c)) s →
  ElaboratedSynth Γ (TLam x u) (El s t)
elaborate-lambda-synth red formPi levPi formA formC eb sp =
  elabCheck-to-synth (elaborate-lambda-check red formA formC eb sp) formPi levPi

-- Nested curried lambda: λ x → λ y → body
@0 elaborate-nested-lambda : ∀ {Γ : Context α} {@0 x x' y y' : Name}
  {s₁ t₁ q₁ a₁} {b₁ : Type (α ▸ x')}
  {s₂ t₂ q₂ a₂} {b₂ : Type ((α ▸ x) ▸ y')}
  {body : Term ((α ▸ x) ▸ y)} →
  ReducesTo Γ t₁ (TPi q₁ x' a₁ b₁) →
  GenForm Γ a₁ →
  (let c₁ = renameTopType {x = x'} {y = x} (singScope Γ) b₁) →
  (c₁ ≡ El s₂ t₂) →
  GenForm (Γ , x ∶ a₁) (El s₂ t₂) →
  ReducesTo (Γ , x ∶ a₁) t₂ (TPi q₂ y' a₂ b₂) →
  GenForm (Γ , x ∶ a₁) a₂ →
  (let c₂ = renameTopType {x = y'} {y = y} (singScope (Γ , x ∶ a₁)) b₂) →
  GenForm ((Γ , x ∶ a₁) , y ∶ a₂) c₂ →
  ElaboratedCheck ((Γ , x ∶ a₁) , y ∶ a₂) body c₂ →
  LC.SortPath (Γ , x ∶ a₁) (piSort (typeSort a₂) (typeSort c₂)) s₂ →
  LC.SortPath Γ (piSort (typeSort a₁) (typeSort c₁)) s₁ →
  ElaboratedCheck Γ (TLam x (TLam y body)) (El s₁ t₁)
elaborate-nested-lambda red₁ formA₁ eqC₁ formC₁ red₂ formA₂ formC₂ ebody sp₂ sp₁ =
  let inner = elaborate-lambda-check red₂ formA₂ formC₂ ebody sp₂
      inner' = subst0 (λ ty → ElaboratedCheck _ _ ty) (sym eqC₁) inner
      formC₁' = subst0 (λ ty → GenForm _ ty) (sym eqC₁) formC₁
  in elaborate-lambda-check red₁ formA₁ formC₁' inner' sp₁

-- =========================================================================
-- 2. Application elaboration (synthesizing head vs check-only head)
-- =========================================================================

-- When the function head already synthesizes, ZERO extra TAnn is inserted on `u`!
@0 elaborate-app-from-synth : ∀ {Γ : Context α} {u v : Term α} {s t q} {@0 x : Name}
  {a : Type α} {b : Type (α ▸ x)} →
  ElaboratedSynth Γ u (El s t) →
  ReducesTo Γ t (TPi q x a b) →
  GenCheck Γ (TPi q x a b) (sortType s) →
  (ev : ElaboratedCheck Γ v a) →
  ElaboratedSynth Γ (TApp u v) (substTop {t = Type} (singScope Γ) (ecTerm ev) b)
elaborate-app-from-synth esu redPi formPi ev =
  mkElabSynth (TApp (esTerm esu) (ecTerm ev))
              (atApp (esAnn esu) (ecAnn ev))
              (GenSynth.app (esSynth esu) redPi formPi (ecCheck ev))

-- When the function head only checks (e.g., TLam), automatically wraps `u'` in `TAnn`!
@0 elaborate-app-from-check : ∀ {Γ : Context α} {u v : Term α} {s t q} {@0 x : Name}
  {a : Type α} {b : Type (α ▸ x)} →
  ElaboratedCheck Γ u (El s t) →
  GenForm Γ (El s t) → GenLevel Γ s →
  ReducesTo Γ t (TPi q x a b) →
  GenCheck Γ (TPi q x a b) (sortType s) →
  (ev : ElaboratedCheck Γ v a) →
  ElaboratedSynth Γ (TApp u v) (substTop {t = Type} (singScope Γ) (ecTerm ev) b)
elaborate-app-from-check ecu formPi levPi redPi formPiTerm ev =
  elaborate-app-from-synth (elabCheck-to-synth ecu formPi levPi) redPi formPiTerm ev

-- =========================================================================
-- 3. General Beta-Redex Elaboration: (λ x → u) v ──▶ ((λ x → u') : Π) v'
-- =========================================================================

@0 elaborate-beta-redex : ∀ {Γ : Context α} {@0 x y : Name} {s t q a}
  {b : Type (α ▸ y)} {u : Term (α ▸ x)} {v : Term α} →
  ReducesTo Γ t (TPi q y a b) →
  GenForm Γ (El s t) → GenLevel Γ s →
  GenForm Γ a →
  (let c = renameTopType {x = y} {y = x} (singScope Γ) b) →
  GenForm (Γ , x ∶ a) c →
  ElaboratedCheck (Γ , x ∶ a) u c →
  LC.SortPath Γ (piSort (typeSort a) (typeSort c)) s →
  GenCheck Γ (TPi q y a b) (sortType s) →
  (ev : ElaboratedCheck Γ v a) →
  ElaboratedSynth Γ (TApp (TLam x u) v) (substTop {t = Type} (singScope Γ) (ecTerm ev) b)
elaborate-beta-redex red formEl levEl formA formC eu sp formPi ev =
  elaborate-app-from-synth
    (elaborate-lambda-synth red formEl levEl formA formC eu sp)
    red formPi ev

-- Two-argument application spine `TApp (TApp f v₁) v₂` (inserts ZERO extra
-- TAnn between the first and second application!).
@0 elaborate-app2 : ∀ {Γ : Context α} {f v₁ v₂ : Term α}
  {s₁ t₁ q₁} {@0 x₁ : Name} {a₁ : Type α} {b₁ : Type (α ▸ x₁)}
  {s₂ t₂ q₂} {@0 x₂ : Name} {a₂ : Type α} {b₂ : Type (α ▸ x₂)} →
  ElaboratedSynth Γ f (El s₁ t₁) →
  ReducesTo Γ t₁ (TPi q₁ x₁ a₁ b₁) →
  GenCheck Γ (TPi q₁ x₁ a₁ b₁) (sortType s₁) →
  (ev₁ : ElaboratedCheck Γ v₁ a₁) →
  (substTop {t = Type} (singScope Γ) (ecTerm ev₁) b₁ ≡ El s₂ t₂) →
  ReducesTo Γ t₂ (TPi q₂ x₂ a₂ b₂) →
  GenCheck Γ (TPi q₂ x₂ a₂ b₂) (sortType s₂) →
  (ev₂ : ElaboratedCheck Γ v₂ a₂) →
  ElaboratedSynth Γ (TApp (TApp f v₁) v₂) (substTop {t = Type} (singScope Γ) (ecTerm ev₂) b₂)
elaborate-app2 esf red₁ form₁ ev₁ eq₁ red₂ form₂ ev₂ =
  let app₁ = elaborate-app-from-synth esf red₁ form₁ ev₁
      app₁' = subst0 (λ ty → ElaboratedSynth _ _ ty) eq₁ app₁
  in elaborate-app-from-synth app₁' red₂ form₂ ev₂
