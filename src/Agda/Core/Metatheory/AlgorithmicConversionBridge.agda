{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (convertType; synEqType; synEqSort)
open import Agda.Core.Metatheory.CheckerCompleteness
  using (Relation; Converts; EventuallyOk; EventuallyOkGen; fLe-refl; _≤F_)
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Solver)
open import Agda.Core.Metatheory.ConversionFragment
  using (Fragment; ConvertsGen; complete; solver)
open import Agda.Core.Metatheory.LevelComparison using (SortPath)
open import Agda.Core.Metatheory.AnnotationCompleteness using (tann-reduces-to)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge using (ConvChain)

-- | Part IX: Algorithmic conversion completeness bridge.
--
-- Connects declarative conversion chains and independent normalizing
-- fragments to the production converter (`convertType` / `convertTypeCheck`)
-- without circularly assuming converter success:
--   1. Soundness and completeness of `Fragment` (`fragment-sound`,
--      `fragment-to-converts`).
--   2. Common-reduct and TAnn-transparent Fragment builders.
--   3. Independent mathematical `NormalizingFragment` interface (zero
--      checker calls) with conditional conversion completeness
--      (`normalizing-to-convertsGen`, `normalizing-solver`) and nontrivial
--      mechanized inhabitants.
module Agda.Core.Metatheory.AlgorithmicConversionBridge
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Soundness and completeness of Fragment
-- =========================================================================

@0 fragment-to-convertsGen : (rs : Singleton sig) → Fragment Γ a b → ConvertsGen rs Γ a b
fragment-to-convertsGen = complete

@0 fragment-to-converts : (rs : Singleton sig) → Fragment Γ a b → Converts rs Γ a b
fragment-to-converts rs frag =
  let n , h = complete rs frag
  in n , λ fl le → h fl fl le le

@0 fragment-sound : Fragment Γ a b → Γ ⊢ a ≅ᵀ b
fragment-sound frag =
  let n , h = fragment-to-converts (sing sig) frag
  in fst (h n (fLe-refl n))

-- =========================================================================
-- 2. TAnn-transparent common-reduct builders
-- =========================================================================

@0 fragment-tann-level-left : ∀ {c : Type α} →
  ReducesTo Γ u TLevel → ReducesTo Γ v TLevel →
  Fragment Γ (El levelSort (TAnn u c)) (El levelSort v)
fragment-tann-level-left {Γ = Γ} {u = u} {c = c} ru rv =
  Fragment.level (tann-reduces-to Γ u c TLevel ru) rv

@0 fragment-tann-level-right : ∀ {c : Type α} →
  ReducesTo Γ u TLevel → ReducesTo Γ v TLevel →
  Fragment Γ (El levelSort u) (El levelSort (TAnn v c))
fragment-tann-level-right {Γ = Γ} {v = v} {c = c} ru rv =
  Fragment.level ru (tann-reduces-to Γ v c TLevel rv)

@0 fragment-tann-sort-left : ∀ {s t k l} {c : Type α} →
  SortPath Γ s t → SortPath Γ k l →
  ReducesTo Γ u (TSort k) → ReducesTo Γ v (TSort l) →
  Fragment Γ (El s (TAnn u c)) (El t v)
fragment-tann-sort-left {Γ = Γ} {u = u} {k = k} {c = c} sp sk ru rv =
  Fragment.universe sp sk (tann-reduces-to Γ u c (TSort k) ru) rv

-- =========================================================================
-- 3. Independent NormalizingFragment interface (no checker calls!)
-- =========================================================================

-- A relation `R` on types is a NormalizingFragment when every pair in `R`
-- admits a structural WHNF/Fragment decomposition. This isolates the
-- semantic normalization & confluence obligation cleanly from checker
-- execution, fuel budgets, and TCM.
record NormalizingFragment (R : Relation) : Set₁ where
  field
    @0 to-fragment : ∀ {@0 α} {Γ : Context α} {a b : Type α} →
      R Γ a b → Fragment Γ a b

@0 normalizing-to-convertsGen : ∀ {R : Relation} →
  NormalizingFragment R → (rs : Singleton sig) →
  ∀ {Γ : Context α} {a b : Type α} → R Γ a b → ConvertsGen rs Γ a b
normalizing-to-convertsGen nf rs r = complete rs (NormalizingFragment.to-fragment nf r)

@0 normalizing-to-converts : ∀ {R : Relation} →
  NormalizingFragment R → (rs : Singleton sig) →
  ∀ {Γ : Context α} {a b : Type α} → R Γ a b → Converts rs Γ a b
normalizing-to-converts nf rs r = fragment-to-converts rs (NormalizingFragment.to-fragment nf r)

@0 normalizing-solver : ∀ {R : Relation} →
  NormalizingFragment R → (rs : Singleton sig) → Solver rs R
normalizing-solver nf rs _ _ r = normalizing-to-converts nf rs r

@0 normalizing-sound : ∀ {R : Relation} →
  NormalizingFragment R → ∀ {Γ : Context α} {a b : Type α} → R Γ a b → Γ ⊢ a ≅ᵀ b
normalizing-sound nf r = fragment-sound (NormalizingFragment.to-fragment nf r)

-- Chain-level normalization interface: if a semantic confluence/normalization
-- theorem discharges ConvChain into Fragment, then any ConvChain converts.
record ChainNormalizing : Set₁ where
  field
    @0 chain-to-fragment : ∀ {@0 α} {Γ : Context α} {a b : Type α} →
      ConvChain Γ a b → Fragment Γ a b

@0 chainNormalizing-to-converts :
  ChainNormalizing → (rs : Singleton sig) →
  ∀ {Γ : Context α} {a b : Type α} → ConvChain Γ a b → Converts rs Γ a b
chainNormalizing-to-converts cn rs ch =
  fragment-to-converts rs (ChainNormalizing.chain-to-fragment cn ch)

-- =========================================================================
-- 4. Nontrivial mechanized inhabitants of NormalizingFragment
-- =========================================================================

-- Inhabitant 1: The full structural Fragment itself.
@0 fragment-is-normalizing : NormalizingFragment Fragment
fragment-is-normalizing = record { to-fragment = λ x → x }

-- Inhabitant 2: Syntactic equality fragment.
@0 SynEqRel : Relation
SynEqRel _ a b = Σ[ _ ∈ (a ≡ b) ] (synEqType a a ≡ Just (Erased refl))

@0 synEq-is-normalizing : NormalizingFragment SynEqRel
synEq-is-normalizing = record
  { to-fragment = λ where (refl , eq) → Fragment.same eq }

-- Inhabitant 3: Common level-reduct fragment (any two types reducing to TLevel).
@0 CommonLevelRel : Relation
CommonLevelRel Γ (El s u) (El t v) =
  (s ≡ levelSort) × ((t ≡ levelSort) × (ReducesTo Γ u TLevel × ReducesTo Γ v TLevel))

@0 commonLevel-is-normalizing : NormalizingFragment CommonLevelRel
commonLevel-is-normalizing = record
  { to-fragment = λ where
      {a = El _ _} {b = El _ _} (refl , refl , ru , rv) → Fragment.level ru rv }
