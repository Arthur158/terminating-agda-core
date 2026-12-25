{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.Checkers.Converter using (synEqType; synEqSort)
open import Agda.Core.Metatheory.CheckerCompleteness
  using (BidirComplete; BidirCompleteS; synthesis; Sites; Subsites; SpineSites)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (LevelReady)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge

-- | Part VIII: Automatic derivation of LevelReady, Fragment, and
-- Sites/Subsites Fragment on syntactic-equality and canonical-sort fragments.
--
-- Eliminates manual LevelReady / Sites / Subsites construction for:
--   * All finite-zero, successor, maximum, and infinite universe sorts.
--   * All BidirComplete derivations whose conversion sites are syntactically
--     equal (no manual Sites/Subsites Fragment tuples required).
module Agda.Core.Metatheory.AutomaticComparisonCoverage
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 rβ : RScope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Automatic GenLevel (sort annotation level readiness)
-- =========================================================================

@0 GenLevel : Context α → Sort α → Set
GenLevel Γ s = GenCheck Γ (annotationLevel s) levelType

@0 genCheck-lzero : GenCheck Γ TLZero levelType
genCheck-lzero = GenCheck.via tt GenSynth.lzero (Fragment.same refl)

@0 genLevel-zero : GenLevel Γ (STyp TLZero)
genLevel-zero = genCheck-lzero

@0 genLevel-prop-zero : GenLevel Γ (SProp TLZero)
genLevel-prop-zero = genCheck-lzero

@0 genLevel-sset-zero : GenLevel Γ (SSSet TLZero)
genLevel-sset-zero = genCheck-lzero

@0 genLevel-inf : ∀ {n : Nat} → GenLevel Γ (SInf n)
genLevel-inf = genCheck-lzero

@0 genLevel-propInf : ∀ {n : Nat} → GenLevel Γ (SPropInf n)
genLevel-propInf = genCheck-lzero

@0 genLevel-ssetInf : ∀ {n : Nat} → GenLevel Γ (SSSetInf n)
genLevel-ssetInf = genCheck-lzero

@0 genLevel-levelSort : GenLevel Γ levelSort
genLevel-levelSort = genCheck-lzero

@0 genLevel-suc : GenCheck Γ u levelType → GenLevel Γ (STyp (TLSuc u))
genLevel-suc hu = GenCheck.via tt (GenSynth.lsuc hu) (Fragment.same refl)

@0 genLevel-prop-suc : GenCheck Γ u levelType → GenLevel Γ (SProp (TLSuc u))
genLevel-prop-suc hu = GenCheck.via tt (GenSynth.lsuc hu) (Fragment.same refl)

@0 genLevel-sset-suc : GenCheck Γ u levelType → GenLevel Γ (SSSet (TLSuc u))
genLevel-sset-suc hu = GenCheck.via tt (GenSynth.lsuc hu) (Fragment.same refl)

@0 genLevel-max : GenCheck Γ u levelType → GenCheck Γ v levelType →
  GenLevel Γ (STyp (TLMax u v))
genLevel-max hu hv = GenCheck.via tt (GenSynth.lmax hu hv) (Fragment.same refl)

@0 genLevel-sucSort : ∀ {s : Sort α} → GenLevel Γ s → GenLevel Γ (sucSort s)
genLevel-sucSort {s = STyp l}     h = genLevel-suc h
genLevel-sucSort {s = SProp l}    h = genLevel-suc h
genLevel-sucSort {s = SSSet l}    h = genLevel-sset-suc h
genLevel-sucSort {s = SInf _}     _ = genCheck-lzero
genLevel-sucSort {s = SPropInf _} _ = genCheck-lzero
genLevel-sucSort {s = SSSetInf _} _ = genCheck-lzero

-- =========================================================================
-- 2. Automatic TypedCheckerCompleteness.LevelReady for standard sorts
-- =========================================================================

@0 certified-lzero : Certified {Γ = Γ} TyLZero
certified-lzero = suc zero , (TyLevel , tt) , tt

@0 auto-levelReady-zero : LevelReady Fragment Γ (STyp TLZero)
auto-levelReady-zero = TyLZero , certified-lzero , tt , Fragment.same refl , tt

@0 auto-levelReady-prop-zero : LevelReady Fragment Γ (SProp TLZero)
auto-levelReady-prop-zero = TyLZero , certified-lzero , tt , Fragment.same refl , tt

@0 auto-levelReady-sset-zero : LevelReady Fragment Γ (SSSet TLZero)
auto-levelReady-sset-zero = TyLZero , certified-lzero , tt , Fragment.same refl , tt

@0 auto-levelReady-inf : ∀ {n : Nat} → LevelReady Fragment Γ (SInf n)
auto-levelReady-inf = TyLZero , certified-lzero , tt , Fragment.same refl , tt

@0 auto-levelReady-propInf : ∀ {n : Nat} → LevelReady Fragment Γ (SPropInf n)
auto-levelReady-propInf = TyLZero , certified-lzero , tt , Fragment.same refl , tt

@0 auto-levelReady-ssetInf : ∀ {n : Nat} → LevelReady Fragment Γ (SSSetInf n)
auto-levelReady-ssetInf = TyLZero , certified-lzero , tt , Fragment.same refl , tt

-- =========================================================================
-- 3. Automatic Fragment witnesses for common canonical types
-- =========================================================================

@0 auto-frag-level : Fragment Γ levelType levelType
auto-frag-level = Fragment.same refl

@0 auto-frag-sort-level : Fragment Γ (sortType levelSort) (sortType levelSort)
auto-frag-sort-level = Fragment.same refl

@0 auto-frag-sort-zero : Fragment Γ (sortType (STyp TLZero)) (sortType (STyp TLZero))
auto-frag-sort-zero = Fragment.same refl

@0 auto-frag-sort-prop-zero : Fragment Γ (sortType (SProp TLZero)) (sortType (SProp TLZero))
auto-frag-sort-prop-zero = Fragment.same refl

@0 auto-frag-sort-sset-zero : Fragment Γ (sortType (SSSet TLZero)) (sortType (SSSet TLZero))
auto-frag-sort-sset-zero = Fragment.same refl

-- =========================================================================
-- 4. Automatic Sites/Subsites Fragment elimination for syntactic derivations
-- =========================================================================

-- A derivation is syntactically self-matching when every checking site has
-- `synthesis d ≡ a` and `synEqType a a ≡ Just (Erased refl)`.
@0 SynSites    : {Γ : Context α} {u : Term α} {a : Type α} → Γ ⊢ u ∶ a → Set
@0 SynSubsites : {Γ : Context α} {u : Term α} {a : Type α} → Γ ⊢ u ∶ a → Set
@0 SynSpine    : {Γ : Context α} {us : TermS α rβ} {tel : Telescope α rβ} → Γ ⊢ˢ us ∶ tel → Set

SynSites {a = a} d = (Σ[ eq ∈ (synthesis d ≡ a) ] (synEqType a a ≡ Just (Erased refl))) × SynSubsites d

SynSubsites TyTVar             = ⊤
SynSubsites TyDef              = ⊤
SynSubsites (TyData dp di)     = SynSpine dp × SynSpine di
SynSubsites (TyRec dp)         = SynSpine dp
SynSubsites (TyPi dl dk du dv) = SynSites dl × (SynSites dk × (SynSites du × SynSites dv))
SynSubsites TyLevel            = ⊤
SynSubsites TyLZero            = ⊤
SynSubsites (TyLSuc du)        = SynSites du
SynSubsites (TyLMax du dv)     = SynSites du × SynSites dv
SynSubsites (TyPrimTy _)       = ⊤
SynSubsites (TyLit _)          = ⊤
SynSubsites (TyType dl)        = SynSites dl
SynSubsites (TyProp dl)        = SynSites dl
SynSubsites (TySSet dl)        = SynSites dl
SynSubsites TyInf              = ⊤
SynSubsites TyPropInf          = ⊤
SynSubsites TySSetInf          = ⊤
SynSubsites (TyAnn dl da du)   = SynSites dl × (SynSites da × SynSites du)
SynSubsites (TyConv du _)      = SynSubsites du
SynSubsites _                  = ⊥

SynSpine TyNil          = ⊤
SynSpine (TyCons du ds) = SynSites du × SynSpine ds

@0 auto-sites-syntactic    : (d : Γ ⊢ u ∶ a) → SynSites d → Sites Fragment d
@0 auto-subsites-syntactic : (d : Γ ⊢ u ∶ a) → SynSubsites d → Subsites Fragment d
@0 auto-spine-syntactic    : ∀ {us : TermS α rβ} {tel} (ds : Γ ⊢ˢ us ∶ tel) →
  SynSpine ds → SpineSites Fragment ds

auto-sites-syntactic d ((eq , synEq) , subs) rewrite eq =
  Fragment.same synEq , auto-subsites-syntactic d subs

auto-subsites-syntactic TyTVar _ = tt
auto-subsites-syntactic TyDef _ = tt
auto-subsites-syntactic (TyData dp di) (sp , si) =
  auto-spine-syntactic dp sp , auto-spine-syntactic di si
auto-subsites-syntactic (TyRec dp) sp = auto-spine-syntactic dp sp
auto-subsites-syntactic (TyPi dl dk du dv) (sl , sk , su , sv) =
  auto-sites-syntactic dl sl , auto-sites-syntactic dk sk ,
  auto-sites-syntactic du su , auto-sites-syntactic dv sv
auto-subsites-syntactic TyLevel _ = tt
auto-subsites-syntactic TyLZero _ = tt
auto-subsites-syntactic (TyLSuc du) su = auto-sites-syntactic du su
auto-subsites-syntactic (TyLMax du dv) (su , sv) =
  auto-sites-syntactic du su , auto-sites-syntactic dv sv
auto-subsites-syntactic (TyPrimTy _) _ = tt
auto-subsites-syntactic (TyLit _) _ = tt
auto-subsites-syntactic (TyType dl) sl = auto-sites-syntactic dl sl
auto-subsites-syntactic (TyProp dl) sl = auto-sites-syntactic dl sl
auto-subsites-syntactic (TySSet dl) sl = auto-sites-syntactic dl sl
auto-subsites-syntactic TyInf _ = tt
auto-subsites-syntactic TyPropInf _ = tt
auto-subsites-syntactic TySSetInf _ = tt
auto-subsites-syntactic (TyAnn dl da du) (sl , sa , su) =
  auto-sites-syntactic dl sl , auto-sites-syntactic da sa , auto-sites-syntactic du su
auto-subsites-syntactic (TyConv du _) su = auto-subsites-syntactic du su

auto-spine-syntactic TyNil _ = tt
auto-spine-syntactic (TyCons du ds) (su , ss) =
  auto-sites-syntactic du su , auto-spine-syntactic ds ss
