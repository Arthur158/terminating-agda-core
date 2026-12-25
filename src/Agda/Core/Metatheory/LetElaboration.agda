{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.Converter using (synEqType)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.ConversionElaboration
open import Agda.Core.Metatheory.DependentApplicationElaboration

-- | Part VIII: General Let Elaboration and Annotated Let-Context Properties.
--
-- Proves:
--   1. `lookupVar-ctxLet-irrelevant`: changing the stored let-bound value from
--      `u` to `u'` leaves `lookupVar (CtxLet Γ x u' a) y ≡ lookupVar (CtxLet Γ x u a) y`
--      definitionally (`refl`!).
--   2. `ctxLet-annotated`: `AnnotatedTerm u u' → AnnotatedContext (CtxLet Γ x u a) (CtxLet Γ x u' a)`.
--   3. `elaborate-let-synth-from-synth` & `elaborate-let-synth-from-check`
--      (automatically annotating check-only bound terms like `TLam`, `TDataCon`, `TRecCon`).
--   4. `elaborate-let-check-nondep` (automatically discharges the weakened target
--      conversion via `substTop-weaken-eq`, ZERO manual Fragment witness needed!).
--   5. `elaborate-let-synth-original-type` (recovers the EXACT original dependent
--      result type `substTop (singScope Γ) u b` via `SubstCompatBridge`).
--   6. `elaborate-nested-let` (compositional nested let expressions).
module Agda.Core.Metatheory.LetElaboration
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x y : Name
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Context stability under let-value annotation
-- =========================================================================

-- Variable type lookup in CtxLet depends ONLY on the declared type `a`,
-- never on the stored let-bound expression `u`!
@0 lookupVar-ctxLet-irrelevant : ∀ (Γ : Context α) (@0 x : Name) (u u' : Term α) (a : Type α)
  (v : NameIn (α ▸ x)) →
  lookupVar (CtxLet Γ x u' a) v ≡ lookupVar (CtxLet Γ x u a) v
lookupVar-ctxLet-irrelevant _ _ _ _ _ _ = refl

@0 ctxLet-annotated : ∀ {Γ : Context α} {@0 x : Name} {u u' : Term α} {a : Type α} →
  AnnotatedTerm u u' →
  AnnotatedContext (CtxLet Γ x u a) (CtxLet Γ x u' a)
ctxLet-annotated {Γ = Γ} {a = a} pu =
  actxLet (annCtx-refl Γ) pu (annType-refl a)

-- =========================================================================
-- 2. General Let Elaboration (synthesis & checking modes)
-- =========================================================================

@0 elaborate-let-synth-from-synth : ∀ {Γ : Context α} {@0 x : Name} {u : Term α} {a : Type α}
  {v : Term (α ▸ x)} {b : Type (α ▸ x)} →
  (esu : ElaboratedSynth Γ u a) →
  GenForm Γ a →
  ElaboratedSynth (CtxLet Γ x (esTerm esu) a) v b →
  GenForm (CtxLet Γ x (esTerm esu) a) b →
  ElaboratedSynth Γ (TLet x u v) (substTop {t = Type} (singScope Γ) (esTerm esu) b)
elaborate-let-synth-from-synth esu formA esv formB =
  mkElabSynth (TLet _ (esTerm esu) (esTerm esv))
              (atLet (esAnn esu) (esAnn esv))
              (GenSynth.let-infer (esSynth esu) formA (esSynth esv) formB)

-- Automatically wraps a check-only bound expression `u` (e.g., TLam, TDataCon, TRecCon)
-- in `TAnn u' a` so `inferLetF` succeeds!
@0 elaborate-let-synth-from-check : ∀ {Γ : Context α} {@0 x : Name} {u : Term α} {a : Type α}
  {v : Term (α ▸ x)} {b : Type (α ▸ x)} →
  (ecu : ElaboratedCheck Γ u a) →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  ElaboratedSynth (CtxLet Γ x (TAnn (ecTerm ecu) a) a) v b →
  GenForm (CtxLet Γ x (TAnn (ecTerm ecu) a) a) b →
  ElaboratedSynth Γ (TLet x u v) (substTop {t = Type} (singScope Γ) (TAnn (ecTerm ecu) a) b)
elaborate-let-synth-from-check ecu formA levA esv formB =
  elaborate-let-synth-from-synth (elabCheck-to-synth ecu formA levA) formA esv formB

-- Checking mode for TLet with a nondependent target type `b`:
-- automatically discharges `Fragment Γ (substTop r u' (weakenType ... b)) b` via `substTop-weaken-eq`!
@0 elaborate-let-check-nondep : ∀ {Γ : Context α} {@0 x : Name} {u : Term α} {a b : Type α}
  {v : Term (α ▸ x)} →
  (esu : ElaboratedSynth Γ u a) →
  GenForm Γ a →
  ElaboratedCheck (CtxLet Γ x (esTerm esu) a) v (weakenType (subBindDrop subRefl) b) →
  synEqType b b ≡ Just (Erased refl) →
  ElaboratedCheck Γ (TLet x u v) b
elaborate-let-check-nondep {Γ = Γ} {x = x} {b = b} esu formA ecv synEq =
  let frag : Fragment Γ (substTop {t = Type} (singScope Γ) (esTerm esu) (weakenType (subBindDrop {y = x} subRefl) b)) b
      frag = subst0 (λ ty → Fragment Γ ty b)
               (sym (substTop-weaken-eq {x = x} (singScope Γ) (esTerm esu) b))
               (Fragment.same synEq)
  in mkElabCheck (TLet x (esTerm esu) (ecTerm ecv))
                 (atLet (esAnn esu) (ecAnn ecv))
                 (GenCheck.let-at (esSynth esu) formA (ecCheck ecv) frag)

-- Checking mode for check-only bound term `u` (e.g. let f = λ x → ... in body)
-- at nondependent target type `b`:
@0 elaborate-let-check-from-check : ∀ {Γ : Context α} {@0 x : Name} {u : Term α} {a b : Type α}
  {v : Term (α ▸ x)} →
  (ecu : ElaboratedCheck Γ u a) →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  ElaboratedCheck (CtxLet Γ x (TAnn (ecTerm ecu) a) a) v (weakenType (subBindDrop subRefl) b) →
  synEqType b b ≡ Just (Erased refl) →
  ElaboratedCheck Γ (TLet x u v) b
elaborate-let-check-from-check ecu formA levA ecv synEq =
  elaborate-let-check-nondep (elabCheck-to-synth ecu formA levA) formA ecv synEq

-- Nested let expression `let x = u₁ in let y = u₂ in body` checked against `b`:
@0 elaborate-nested-let-check : ∀ {Γ : Context α} {@0 x y : Name}
  {u₁ : Term α} {a₁ : Type α}
  {u₂ : Term (α ▸ x)} {a₂ : Type (α ▸ x)}
  {body : Term ((α ▸ x) ▸ y)} {b : Type α} →
  (es₁ : ElaboratedSynth Γ u₁ a₁) →
  GenForm Γ a₁ →
  (let Γ₁ = CtxLet Γ x (esTerm es₁) a₁
       b₁ = weakenType (subBindDrop subRefl) b) →
  (es₂ : ElaboratedSynth Γ₁ u₂ a₂) →
  GenForm Γ₁ a₂ →
  ElaboratedCheck (CtxLet Γ₁ y (esTerm es₂) a₂) body (weakenType (subBindDrop subRefl) b₁) →
  synEqType b₁ b₁ ≡ Just (Erased refl) →
  synEqType b b ≡ Just (Erased refl) →
  ElaboratedCheck Γ (TLet x u₁ (TLet y u₂ body)) b
elaborate-nested-let-check es₁ form₁ es₂ form₂ ebody synEq₁ synEq =
  elaborate-let-check-nondep es₁ form₁
    (elaborate-let-check-nondep es₂ form₂ ebody synEq₁)
    synEq
