{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.TCM
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk; _≤F_)
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.DependentCompleteness as D
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure

-- | Part XI: Stepwise Conversion-Chain Elaboration via Explicit TAnn Insertion.
--
-- Key insight: Given a finite declarative conversion chain
--   A₀ ≅ A₁ ≅ A₂ ≅ ... ≅ Aₙ
-- we do NOT need global conversion transitivity or a single monolithic
-- `Fragment Γ A₀ Aₙ` witness connecting the endpoints!
--
-- Instead, inserting an explicit `TAnn` at each intermediate type constructs:
--   (((u' : A₀) : A₁) ... : Aₙ₋₁)
-- where each step uses ONLY local formation (`GenForm Γ Aᵢ`, `GenLevel Γ (typeSort Aᵢ)`)
-- and a single local conversion (`Fragment Γ Aᵢ Aᵢ₊₁`), because `TAnn u' Aᵢ` is
-- ALWAYS `Ordinary` and synthesizes `Aᵢ` via `GenSynth.ann`.
--
-- Note: This does NOT claim transitivity of the underlying conversion relation;
-- it constructs a distinct elaborated term `u''` with `AnnotatedTerm u u''`
-- (hence `stripTerm u'' ≡ stripTerm u`) that is accepted by the production checker!
module Agda.Core.Metatheory.ConversionElaboration
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b c : Type α

-- =========================================================================
-- 1. Core Elaboration Result Records
-- =========================================================================

-- Checking elaboration result: `u'` annotates `u` and checks against `a`.
record ElaboratedCheck (Γ : Context α) (u : Term α) (a : Type α) : Set where
  constructor mkElabCheck
  field
    ecTerm : Term α
    @0 ecAnn : AnnotatedTerm u ecTerm
    @0 ecCheck : GenCheck Γ ecTerm a

open ElaboratedCheck public

-- Synthesis elaboration result: `u'` annotates `u` and synthesizes `a`.
record ElaboratedSynth (Γ : Context α) (u : Term α) (a : Type α) : Set where
  constructor mkElabSynth
  field
    esTerm : Term α
    @0 esAnn : AnnotatedTerm u esTerm
    @0 esSynth : GenSynth Γ esTerm a

open ElaboratedSynth public

-- Every elaboration result automatically preserves stripped syntax and declarative typing.
@0 elabCheck-strip : (ec : ElaboratedCheck Γ u a) → stripTerm (ecTerm ec) ≡ stripTerm u
elabCheck-strip ec = annotatedTerm-strip (ecAnn ec)

@0 elabCheck-sound : (ec : ElaboratedCheck Γ u a) → Γ ⊢ ecTerm ec ∶ a
elabCheck-sound ec = genCheck-sound (ecCheck ec)

@0 elabCheck-complete : (rs : Singleton sig) (ec : ElaboratedCheck Γ u a) →
  D.Checks rs Γ (ecTerm ec) a
elabCheck-complete rs ec = Solve.chk rs (ecCheck ec)

@0 elabCheck-public : (rs : Singleton sig) (ec : ElaboratedCheck Γ u a) →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  EventuallyOk rs (λ _ → checkType Γ (ecTerm ec) a)
elabCheck-public rs ec formA levA = Solve.checking rs (ecCheck ec) formA levA

@0 elabSynth-strip : (es : ElaboratedSynth Γ u a) → stripTerm (esTerm es) ≡ stripTerm u
elabSynth-strip es = annotatedTerm-strip (esAnn es)

@0 elabSynth-sound : (es : ElaboratedSynth Γ u a) → Γ ⊢ esTerm es ∶ a
elabSynth-sound es = genSynth-sound (esSynth es)

@0 elabSynth-complete : (rs : Singleton sig) (es : ElaboratedSynth Γ u a) →
  D.Infers rs Γ (esTerm es) a
elabSynth-complete rs es = Solve.syn rs (esSynth es)

@0 elabSynth-public : (rs : Singleton sig) (es : ElaboratedSynth Γ u a) →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  Σ[ n ∈ Fuel ] (∀ i → n ≤F i →
    Σ[ d ∈ (Γ ⊢ esTerm es ∶ a) ]
      runTCM (inferType Γ (esTerm es)) (MkTCEnv rs i) ≡ Right (a , d))
elabSynth-public rs es formA levA = Solve.inference rs (esSynth es) formA levA

-- =========================================================================
-- 2. Promotion between Checking and Synthesis via TAnn
-- =========================================================================

-- Promote ANY elaborated check result (even for TLam, TDataCon, TRecCon, TLet!)
-- to a synthesis result at the EXACT same type `a` by inserting one `TAnn`.
@0 elabCheck-to-synth : ElaboratedCheck Γ u a →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  ElaboratedSynth Γ u a
elabCheck-to-synth {a = a} ec formA levA =
  mkElabSynth (TAnn (ecTerm ec) a)
              (atWrap a (ecAnn ec))
              (GenSynth.ann levA formA (ecCheck ec))

-- Convert ANY elaborated synthesis result into a checking result at `b`
-- given `Ordinary (esTerm es)` and a local `Fragment Γ a b`.
@0 elabSynth-to-check : (es : ElaboratedSynth Γ u a) →
  Ordinary (esTerm es) → Fragment Γ a b →
  ElaboratedCheck Γ u b
elabSynth-to-check es ord frag =
  mkElabCheck (esTerm es) (esAnn es) (GenCheck.via ord (esSynth es) frag)

-- Single local conversion step on an ElaboratedCheck: wraps `ecTerm ec` in
-- `TAnn _ a` (which is ALWAYS Ordinary!) and coerces `a` to `b` via `Fragment Γ a b`.
@0 elaborate-conversion-step : ElaboratedCheck Γ u a →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  Fragment Γ a b →
  ElaboratedCheck Γ u b
elaborate-conversion-step {a = a} ec formA levA frag =
  let es = elabCheck-to-synth ec formA levA
  in mkElabCheck (esTerm es) (esAnn es) (GenCheck.via tt (esSynth es) frag)

-- =========================================================================
-- 3. Arbitrary Finite Stepwise Conversion Chains (ZERO Global Transitivity!)
-- =========================================================================

-- A finite sequence of local conversion steps A₀ ≅ A₁ ≅ ... ≅ Aₙ, where
-- each intermediate type Aᵢ is formed and each adjacent pair is in Fragment.
data SupportedStepChain (Γ : Context α) : Type α → Type α → Set where
  sscNil  : ∀ {a : Type α} → SupportedStepChain Γ a a
  sscCons : ∀ {a b c : Type α} →
    GenForm Γ a →
    GenLevel Γ (typeSort a) →
    Fragment Γ a b →
    SupportedStepChain Γ b c →
    SupportedStepChain Γ a c

@0 stepChain-len : ∀ {Γ : Context α} {a b : Type α} → SupportedStepChain Γ a b → Nat
stepChain-len sscNil               = zero
stepChain-len (sscCons _ _ _ rest) = suc (stepChain-len rest)

@0 stepChain-append : ∀ {Γ : Context α} {a b c : Type α} →
  SupportedStepChain Γ a b → SupportedStepChain Γ b c → SupportedStepChain Γ a c
stepChain-append sscNil q                 = q
stepChain-append (sscCons f l fr rest) q  = sscCons f l fr (stepChain-append rest q)

-- Flagship Theorem: Elaborate an arbitrary finite conversion chain by
-- inserting one `TAnn` per step (`(((u' : A₀) : A₁) ... : Aₙ₋₁)`).
-- Eliminates global conversion transitivity & monolithic chain normalization!
@0 elaborate-conversion-chain : ElaboratedCheck Γ u a →
  SupportedStepChain Γ a b →
  ElaboratedCheck Γ u b
elaborate-conversion-chain ec sscNil = ec
elaborate-conversion-chain ec (sscCons formA levA frag rest) =
  elaborate-conversion-chain (elaborate-conversion-step ec formA levA frag) rest

-- Same, ending in synthesis mode at the target type `b`:
@0 elaborate-conversion-chain-synth : ElaboratedCheck Γ u a →
  SupportedStepChain Γ a b →
  GenForm Γ b → GenLevel Γ (typeSort b) →
  ElaboratedSynth Γ u b
elaborate-conversion-chain-synth ec chain formB levB =
  elabCheck-to-synth (elaborate-conversion-chain ec chain) formB levB
