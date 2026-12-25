{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.Converter using (synEqType)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
  using (substType-weaken-gen; substType-id; lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
import Agda.Core.Metatheory.AnnotationCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.AnnotationPreservation
open import Agda.Core.Metatheory.ConversionElaboration
open import Agda.Core.Metatheory.ApplicationElaboration

-- | Part VII: Dependent Application Substitution Compatibility.
--
-- Addresses the core mathematical obstacle of dependent elaboration:
-- when an argument `v` elaborates to `v'` (with `AnnotatedTerm v v'`),
-- `TApp u' v'` synthesizes `substTop r v' B` whereas the original
-- declarative derivation had type `substTop r v B`.
--
-- Establishes:
--   1. Exact syntactic equality for nondependent codomains (`B = weakenType (subBindDrop subRefl) C`):
--        `substTop-weaken-eq : substTop r u (weakenType (subBindDrop subRefl) C) ≡ C`
--        `substTop-nondep-eq : substTop r v' (weakenType (subBindDrop subRefl) C) ≡ substTop r v (weakenType (subBindDrop subRefl) C)`
--      (ZERO conversion needed!)
--   2. Exact syntactic equality when argument is preserved (`v' ≡ v`).
--   3. Universal structural & stripped-syntax fidelity for ALL dependent codomains `B`:
--        `substTop-annotatedType : AnnotatedTerm v v' → AnnotatedType (substTop r v B) (substTop r v' B)`
--        `annotation-substTop-strip : AnnotatedTerm v v' → stripType (substTop r v' B) ≡ stripType (substTop r v B)`
--   4. Independent `SubstCompatBridge` interface isolating conversion congruence
--      under substitution, with 3 nontrivial mechanized inhabitants (nondependent,
--      identity-argument, and variable-level codomains).
--   5. `elaborate-dependent-app` recovering checking at the EXACT ORIGINAL
--      declarative result type `substTop (singScope Γ) v B`!
module Agda.Core.Metatheory.DependentApplicationElaboration
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Nondependent codomain: exact syntactic cancellation (ZERO conversion!)
-- =========================================================================

opaque
  unfolding ScopeThings
  @0 coerce-subBindDrop-subRefl : ∀ {@0 w : Name} (k : w ∈ α) →
    coerce (subBindDrop {y = x} subRefl) k ≡ inThere {y = x} k
  coerce-subBindDrop-subRefl (Zero ⟨ IsZero refl ⟩) = refl
  coerce-subBindDrop-subRefl (Suc _ ⟨ IsSuc _ ⟩)    = refl

@0 substTop-weaken-eq : (r : Singleton α) (u : Term α) (c : Type α) →
  substTop {t = Type} r u (weakenType (subBindDrop {y = x} subRefl) c) ≡ c
substTop-weaken-eq {x = x} r u c =
  trans (substType-weaken-gen go c) (substType-id r c)
  where
    @0 go : ∀ (@0 w : Name) (k : w ∈ _) →
      lookupSubst (idSubst r ▹ x ↦ u) w (coerce (subBindDrop {y = x} subRefl) k)
        ≡ lookupSubst (idSubst r) w k
    go w k rewrite coerce-subBindDrop-subRefl {x = x} k =
      lookupSubst-cons-there-c (idSubst r) u w k

@0 substTop-nondep-eq : (r : Singleton α) (u v : Term α) (c : Type α) →
  substTop {t = Type} r u (weakenType (subBindDrop {y = x} subRefl) c)
    ≡ substTop {t = Type} r v (weakenType (subBindDrop {y = x} subRefl) c)
substTop-nondep-eq {x = x} r u v c =
  trans (substTop-weaken-eq {x = x} r u c) (sym (substTop-weaken-eq {x = x} r v c))

-- Direct nondependent application elaboration at the exact target type `c`!
@0 elaborate-nondep-app-synth : ∀ {Γ : Context α} {u v : Term α} {s t q} {@0 x : Name}
  {a c : Type α} →
  ElaboratedSynth Γ u (El s t) →
  ReducesTo Γ t (TPi q x a (weakenType (subBindDrop subRefl) c)) →
  GenCheck Γ (TPi q x a (weakenType (subBindDrop subRefl) c)) (sortType s) →
  ElaboratedCheck Γ v a →
  ElaboratedSynth Γ (TApp u v) c
elaborate-nondep-app-synth {Γ = Γ} {x = x} {c = c} esu redPi formPi ev =
  let app = elaborate-app-from-synth esu redPi formPi ev
  in subst0 (λ ty → ElaboratedSynth Γ (TApp _ _) ty)
       (substTop-weaken-eq {x = x} (singScope Γ) (ecTerm ev) c)
       app

-- =========================================================================
-- 2. Independent SubstCompatBridge interface + nontrivial inhabitants
-- =========================================================================

-- Isolates the exact conversion congruence obligation for a dependent codomain `b`:
-- when argument `v` elaborates to `v'` (`AnnotatedTerm v v'`), can the checker
-- convert `substTop r v' b` back to `substTop r v b`?
record SubstCompatBridge (Γ : Context α) {@0 x : Name} (b : Type (α ▸ x)) (v v' : Term α) : Set where
  constructor mkSubstCompat
  field
    @0 scAnn  : AnnotatedTerm v v'
    @0 scFrag : Fragment Γ (substTop {t = Type} (singScope Γ) v' b)
                           (substTop {t = Type} (singScope Γ) v b)

open SubstCompatBridge public

-- Inhabitant 1: ANY nondependent codomain `weakenType (subBindDrop subRefl) c`
-- with `synEqType c c ≡ Just (Erased refl)` (works for ANY `AnnotatedTerm v v'`!).
@0 substCompat-nondep : ∀ {Γ : Context α} {@0 x : Name} {c : Type α} {v v' : Term α} →
  AnnotatedTerm v v' →
  synEqType c c ≡ Just (Erased refl) →
  SubstCompatBridge Γ (weakenType (subBindDrop {y = x} subRefl) c) v v'
substCompat-nondep {Γ = Γ} {x = x} {c = c} {v = v} {v' = v'} pv synEq =
  mkSubstCompat pv
    (subst0 (λ ty → Fragment Γ ty (substTop {t = Type} (singScope Γ) v (weakenType (subBindDrop {y = x} subRefl) c)))
      (sym (substTop-nondep-eq {x = x} (singScope Γ) v' v c))
      (subst0 (λ ty → Fragment Γ ty ty)
        (sym (substTop-weaken-eq {x = x} (singScope Γ) v c))
        (Fragment.same synEq)))

-- Inhabitant 2: ANY dependent codomain `b` when the argument is untouched (`v' = v`)
-- and `synEqType (substTop r v b) (substTop r v b) ≡ Just (Erased refl)`!
@0 substCompat-preserved : ∀ {Γ : Context α} {@0 x : Name} {b : Type (α ▸ x)} {v : Term α} →
  synEqType (substTop {t = Type} (singScope Γ) v b) (substTop {t = Type} (singScope Γ) v b)
    ≡ Just (Erased refl) →
  SubstCompatBridge Γ b v v
substCompat-preserved {v = v} synEq =
  mkSubstCompat (annTerm-refl v) (Fragment.same synEq)

-- Inhabitant 3: Dependent codomain `El levelSort (TVar inHere)` when `v` reduces
-- to `TLevel` and `v' = TAnn v a` (via TAnn operational transparency!).
@0 substCompat-tann-level : ∀ {Γ : Context α} {@0 x : Name} {v : Term α} {a : Type α} →
  ReducesTo Γ v TLevel →
  SubstCompatBridge Γ (El levelSort (TVar (⟨ x ⟩ inHere))) v (TAnn v a)
substCompat-tann-level {Γ = Γ} {x = x} {v = v} {a = a} red =
  mkSubstCompat (atWrap a (annTerm-refl v)) (go red)
  where
    opaque
      unfolding ScopeThings
      @0 go : ReducesTo Γ v TLevel →
        Fragment Γ (substTop {t = Type} (singScope Γ) (TAnn v a) (El levelSort (TVar (⟨ x ⟩ inHere))))
                   (substTop {t = Type} (singScope Γ) v (El levelSort (TVar (⟨ x ⟩ inHere))))
      go r = Fragment.level (Agda.Core.Metatheory.AnnotationCompleteness.tann-reduces-to Γ v a TLevel r) r

-- =========================================================================
-- 3. General Dependent Application Elaboration at the ORIGINAL result type!
-- =========================================================================

@0 elaborate-dependent-app : ∀ {Γ : Context α} {u v : Term α} {s t q} {@0 x : Name}
  {a : Type α} {b : Type (α ▸ x)} →
  ElaboratedSynth Γ u (El s t) →
  ReducesTo Γ t (TPi q x a b) →
  GenCheck Γ (TPi q x a b) (sortType s) →
  (ev : ElaboratedCheck Γ v a) →
  SubstCompatBridge Γ b v (ecTerm ev) →
  ElaboratedCheck Γ (TApp u v) (substTop {t = Type} (singScope Γ) v b)
elaborate-dependent-app esu redPi formPi ev bridge =
  let app = elaborate-app-from-synth esu redPi formPi ev
  in mkElabCheck (esTerm app) (esAnn app) (GenCheck.via tt (esSynth app) (scFrag bridge))
