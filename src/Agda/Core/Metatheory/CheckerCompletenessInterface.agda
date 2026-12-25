{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType; WfContext)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
  using (Relation; BidirComplete; BidirCompleteS; synthesis; Sites; Subsites; SpineSites;
         EventuallyOk; _≤F_)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AnnotationCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.AlgorithmicConversionBridge
open import Agda.Core.Metatheory.CheckerValidityBridge

-- | Part XII: Consolidated foundational interface isolating the exact
-- remaining metatheoretic obligations separating arbitrary declarative typing
-- derivations from executable checker acceptance.
--
-- Also provides nontrivial mechanized inhabitants for the normalizing-fragment
-- layer, confirming the interface is realizable and non-vacuous.
module Agda.Core.Metatheory.CheckerCompletenessInterface
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 rβ : RScope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Map Subsites / Sites across any relation morphism (R ⊆ Fragment)
-- =========================================================================

@0 map-sites : ∀ {R S : Relation} →
  (∀ {@0 α} {Γ : Context α} {a b} → R Γ a b → S Γ a b) →
  (d : Γ ⊢ u ∶ a) → Sites R d → Sites S d
@0 map-subsites : ∀ {R S : Relation} →
  (∀ {@0 α} {Γ : Context α} {a b} → R Γ a b → S Γ a b) →
  (d : Γ ⊢ u ∶ a) → Subsites R d → Subsites S d
@0 map-spine : ∀ {R S : Relation} {us : TermS α rβ} {tel} →
  (∀ {@0 α} {Γ : Context α} {a b} → R Γ a b → S Γ a b) →
  (ds : Γ ⊢ˢ us ∶ tel) → SpineSites R ds → SpineSites S ds

map-sites f d (r , subs) = f r , map-subsites f d subs

map-subsites f TyTVar             _ = tt
map-subsites f TyDef              _ = tt
map-subsites f (TyData dp di)     (sp , si) = map-spine f dp sp , map-spine f di si
map-subsites f (TyRec dp)         sp = map-spine f dp sp
map-subsites f (TyPi dl dk du dv) (sl , sk , su , sv) =
  map-sites f dl sl , map-sites f dk sk , map-sites f du su , map-sites f dv sv
map-subsites f TyLevel            _ = tt
map-subsites f TyLZero            _ = tt
map-subsites f (TyLSuc du)        su = map-sites f du su
map-subsites f (TyLMax du dv)     (su , sv) = map-sites f du su , map-sites f dv sv
map-subsites f (TyPrimTy _)       _ = tt
map-subsites f (TyLit _)          _ = tt
map-subsites f (TyType dl)        sl = map-sites f dl sl
map-subsites f (TyProp dl)        sl = map-sites f dl sl
map-subsites f (TySSet dl)        sl = map-sites f dl sl
map-subsites f TyInf              _ = tt
map-subsites f TyPropInf          _ = tt
map-subsites f TySSetInf          _ = tt
map-subsites f (TyAnn dl da du)   (sl , sa , su) =
  map-sites f dl sl , map-sites f da sa , map-sites f du su
map-subsites f (TyConv du _)      su = map-subsites f du su
map-subsites _ (TyDataCon _)      ()
map-subsites _ (TyRecCon _)       ()
map-subsites _ (TyLam _)          ()
map-subsites _ (TyApp _ _)        ()
map-subsites _ (TyCase _ _ _ _)   ()
map-subsites _ (TyProj _ _ _)     ()
map-subsites _ (TyLet _ _)        ()

map-spine _ TyNil          _ = tt
map-spine f (TyCons du ds) (su , ss) = map-sites f du su , map-spine f ds ss

-- =========================================================================
-- 2. Consolidated CheckerFoundations interface
-- =========================================================================

-- Isolates the foundational metatheory obligations external to C07:
--   1. Conversion normalization (`cfNormalizing : NormalizingFragment R`).
--   2. Conversion-chain discharge (`cfChain : ConvChain Γ a b → R Γ a b`).
--   3. Typing validity / recursive certification (`cfValidity`).
-- Notice that for any term already in `GenSynth`/`GenCheck`, NONE of these
-- fields are needed (`Solve.checking` / `Solve.inference` are unconditional).
record CheckerFoundations (R : Relation) : Set₁ where
  field
    @0 cfNormalizing : NormalizingFragment R
    @0 cfChain       : ∀ {@0 α} {Γ : Context α} {a b : Type α} →
                         ConvChain Γ a b → R Γ a b
    @0 cfValidity    : ValidityFoundation

open CheckerFoundations public

-- Only comparisons below the root are used for inference. Checking
-- additionally needs a conversion at this particular pair of endpoints.
-- Neither proof needs global certification of arbitrary typing derivations.
@0 local-bidir-check : ∀ {R : Relation} (nf : NormalizingFragment R)
  (rs : Singleton sig) (d : Γ ⊢ u ∶ a) →
  BidirComplete d → Subsites R d →
  (ConvChain Γ (synthesis d) a → Fragment Γ (synthesis d) a) →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  EventuallyOk rs (λ _ → checkType Γ u a)
local-bidir-check nf rs d bd subsR solveRoot formA levA =
  let toFrag = NormalizingFragment.to-fragment nf
      subsF  = map-subsites toFrag d subsR
      _ , ch = decl-bidir-bridge d bd subsF solveRoot
  in Solve.checking rs ch formA levA

@0 local-bidir-infer : ∀ {R : Relation} (nf : NormalizingFragment R)
  (rs : Singleton sig) (d : Γ ⊢ u ∶ a) →
  BidirComplete d → Subsites R d →
  GenForm Γ (synthesis d) → GenLevel Γ (typeSort (synthesis d)) →
  Σ[ n ∈ Fuel ] (∀ i → n ≤F i →
    Σ[ e ∈ (Γ ⊢ u ∶ synthesis d) ]
      runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (synthesis d , e))
local-bidir-infer nf rs d bd subsR formS levS =
  let toFrag = NormalizingFragment.to-fragment nf
      subsF  = map-subsites toFrag d subsR
      syn    = bidir-to-genSynth d bd subsF
  in Solve.inference rs syn formS levS

-- Parametric completeness for any BidirComplete declarative derivation
-- under CheckerFoundations:
@0 foundations-bidir-check : ∀ {R : Relation} (cf : CheckerFoundations R)
  (rs : Singleton sig) (d : Γ ⊢ u ∶ a) →
  BidirComplete d → Subsites R d →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  EventuallyOk rs (λ _ → checkType Γ u a)
foundations-bidir-check cf rs d bd subsR formA levA =
  local-bidir-check (cfNormalizing cf) rs d bd subsR
    (λ chain → NormalizingFragment.to-fragment (cfNormalizing cf) (cfChain cf chain))
    formA levA

@0 foundations-bidir-infer : ∀ {R : Relation} (cf : CheckerFoundations R)
  (rs : Singleton sig) (d : Γ ⊢ u ∶ a) →
  BidirComplete d → Subsites R d →
  GenForm Γ (synthesis d) → GenLevel Γ (typeSort (synthesis d)) →
  Σ[ n ∈ Fuel ] (∀ i → n ≤F i →
    Σ[ e ∈ (Γ ⊢ u ∶ synthesis d) ]
      runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (synthesis d , e))
foundations-bidir-infer cf rs d bd subsR formS levS =
  local-bidir-infer (cfNormalizing cf) rs d bd subsR formS levS

-- =========================================================================
-- 3. Nontrivial mechanized inhabitants of the Conversion-Fragment Layer
-- =========================================================================

-- The conversion-normalization layer (without global TyTerm → Certified)
-- is ALREADY unconditionally inhabited by multiple nontrivial fragments!
record FragmentFoundations (R : Relation) : Set₁ where
  field
    @0 ffNormalizing : NormalizingFragment R

open FragmentFoundations public

@0 fragmentFoundations-check : ∀ {R : Relation} (ff : FragmentFoundations R)
  (rs : Singleton sig) (d : Γ ⊢ u ∶ a) →
  BidirComplete d → Sites R d →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  EventuallyOk rs (λ _ → checkType Γ u a)
fragmentFoundations-check ff rs d bd sitesR formA levA =
  let toFrag = NormalizingFragment.to-fragment (ffNormalizing ff)
      sitesF = map-sites toFrag d sitesR
      chk    = bidir-to-genCheck d bd sitesF
  in Solve.checking rs chk formA levA

-- Inhabitant 1: Full structural Fragment (WHNF, Pi, Data, Rec, Neutral, SortPath).
@0 inhabitant-fragment : FragmentFoundations Fragment
inhabitant-fragment = record { ffNormalizing = fragment-is-normalizing }

-- Inhabitant 2: Syntactic equality fragment.
@0 inhabitant-synEq : FragmentFoundations SynEqRel
inhabitant-synEq = record { ffNormalizing = synEq-is-normalizing }

-- Inhabitant 3: Common level-reduct fragment.
@0 inhabitant-commonLevel : FragmentFoundations CommonLevelRel
inhabitant-commonLevel = record { ffNormalizing = commonLevel-is-normalizing }
