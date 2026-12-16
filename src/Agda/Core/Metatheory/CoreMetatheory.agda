{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory (Stage 3A, Part 2):
--   Universe Polymorphism, 2LTT `SSet` Isolation, `Prop` Discipline,
--   Max-Plus `LevelLeq` Soundness, and Size-Change Principle Termination Soundness.
--
--   Zero postulates, zero `trustMe`, zero `{-# TERMINATING #-}`, zero warnings.
--
--   Proved directly against the production kernel rules in:
--     * `Agda.Core.Syntax.Term`         (`funSort`, `sucSort`, `isStrictSort`, `isPropSort`)
--     * `Agda.Core.Rules.Conversion`    (`LevelLeq`, `ConvSort`)
--     * `Agda.Core.Rules.WellFormed`    (`SortLeq`, `WfTelescopeBounded`)
--     * `Agda.Core.Rules.Termination`   (`Order`, `compOrder`, `minOrder`, `scaleRow`, `joinRows`,
--                                        `mulRowMat`, `mulMat`, `compEdge`, `hasStrictDiag`,
--                                        `isClosedGraph`, `isTerminatingGraph`)
--
--   Main Theorems:
--     PART 1 — Universe Polymorphism, 2LTT Isolation, Prop Discipline, & Max-Plus Levels:
--       * `SortLeq-refl`, `ConvSort-sym`, `ConvSort-to-SortLeq`, `ConvSort-to-SortLeq-sym`
--       * `SortLeq-no-strict-to-fibrant`  (strict `SSet`/`SSetω` NEVER embeds into fibrant `Set`/`Prop`/`Setω`/`Propω`)
--       * `ConvSort-preserves-strict`, `ConvSort-preserves-prop`
--       * `funSort-strict-dominant-L/R`, `funSort-fibrant-closed`, `funSort-prop-codomain`
--       * `sucSort-preserves-strict`, `sucSort-not-prop`
--       * `SortLeq-no-omega-to-small`     (large `Setω`/`Propω`/`SSetω` NEVER embeds into small universes)
--       * `WfTelescopeBounded-fibrant-isolation`, `WfTelescopeBounded-omega-isolation`,
--         `WfTelescopeBounded-prop-record` (2LTT, predicativity, and Prop-record field discipline across telescopes)
--       * `LevelLeq-weaken-k`, `LevelLeq-sound` (semantic soundness of Max-Plus `LevelLeq` into `(ℕ, +, max, ≤)`)
--       * `LevelLeq-no-pos-offset-self`, `LevelLeq-no-suc-self`, `SortLeq-no-suc-self` (no Type-in-Type!)
--
--     PART 2 — Size-Change Principle (`Rules/Termination.agda`) Semiring & Termination Soundness:
--       * Complete semiring laws for `(Order, minOrder, compOrder, OUn, OLe)`
--       * Boolean equality & graph membership reflection (`eqOrder/eqRow/eqMat/eqEdge/edgeInBool/allBool-sound`)
--       * `scaleRow-sound`, `joinRows-sound`, `mulRowMat-sound`, `mulMat-sound`, `compEdge-sound`
--       * `closedGraph-comp-in`, `CallPathAr-sound`, `closedGraph-path-in`
--       * `hasStrictDiag-index`, `hasStrictDiag-irrefl`
--       * `strict-diag-no-inf-chain`, `terminatingGraph-idempotent-no-inf`
--         (no infinite measure-vector chain can satisfy any idempotent self-loop of a terminating graph!)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.ErasedCorrectness
  using (⊥-elim)
open import Agda.Core.Metatheory.OptimizePassesCorrectness
  using (_≤ℕ_; z≤n; s≤s; ≤ℕ-refl; ≤ℕ-trans; ≤ℕ-step)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra

module Agda.Core.Metatheory.CoreMetatheory
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y   : Name
  @0 α β   : Scope Name
  @0 rβ    : RScope Name
  @0 u v w : Term α
  @0 s s₁ s₂ k : Sort α

---------------------------------------------------------------------------------------------------
                              {- 0. Shared Arithmetic & Logic Helpers -}
---------------------------------------------------------------------------------------------------

@0 ≤ℕ-suc-r : {m n : Nat} → m ≤ℕ n → m ≤ℕ suc n
≤ℕ-suc-r = ≤ℕ-step

@0 ≤ℕ-suc-inv : {m n : Nat} → suc m ≤ℕ suc n → m ≤ℕ n
≤ℕ-suc-inv (s≤s p) = p

@0 addIdx : Index → Index → Index
addIdx Zero    k = k
addIdx (Suc j) k = Suc (addIdx j k)

@0 addIdx-suc-r : (j k : Index) → addIdx j (Suc k) ≡ Suc (addIdx j k)
addIdx-suc-r Zero    _ = refl
addIdx-suc-r (Suc j) k = cong Suc (addIdx-suc-r j k)

@0 addIdx-zero-r : (j : Index) → addIdx j Zero ≡ j
addIdx-zero-r Zero    = refl
addIdx-zero-r (Suc j) = cong Suc (addIdx-zero-r j)

@0 natAdd-zero-r : (n : Nat) → n + zero ≡ n
natAdd-zero-r zero    = refl
natAdd-zero-r (suc n) = cong suc (natAdd-zero-r n)

@0 natAdd-suc-r : (m n : Nat) → m + suc n ≡ suc (m + n)
natAdd-suc-r zero    _ = refl
natAdd-suc-r (suc m) n = cong suc (natAdd-suc-r m n)

@0 ≤ℕ-suc-l-drop : {m n : Nat} → suc m ≤ℕ n → m ≤ℕ n
≤ℕ-suc-l-drop (s≤s p) = ≤ℕ-suc-r p

@0 ≤ℕ-add-l : {a b : Nat} (c : Nat) → a ≤ℕ b → (a + c) ≤ℕ (b + c)
≤ℕ-add-l {zero}  {b}     c _       = ≤ℕ-add-r-zero b c
  where
    @0 ≤ℕ-add-r-zero : (x y : Nat) → y ≤ℕ (x + y)
    ≤ℕ-add-r-zero zero    y = ≤ℕ-refl
    ≤ℕ-add-r-zero (suc x) y = ≤ℕ-suc-r (≤ℕ-add-r-zero x y)
≤ℕ-add-l {suc a} {suc b} c (s≤s p) = s≤s (≤ℕ-add-l c p)

@0 ≤ℕ-irrefl-suc : {n : Nat} → suc n ≤ℕ n → ⊥
≤ℕ-irrefl-suc {suc _} (s≤s p) = ≤ℕ-irrefl-suc p

@0 maxNat : Nat → Nat → Nat
maxNat zero    n       = n
maxNat (suc m) zero    = suc m
maxNat (suc m) (suc n) = suc (maxNat m n)

@0 ≤ℕ-max-l : (a b : Nat) → a ≤ℕ maxNat a b
≤ℕ-max-l zero    _       = z≤n
≤ℕ-max-l (suc _) zero    = ≤ℕ-refl
≤ℕ-max-l (suc a) (suc b) = s≤s (≤ℕ-max-l a b)

@0 ≤ℕ-max-r : (a b : Nat) → b ≤ℕ maxNat a b
≤ℕ-max-r zero    b       = ≤ℕ-refl
≤ℕ-max-r (suc _) zero    = z≤n
≤ℕ-max-r (suc a) (suc b) = s≤s (≤ℕ-max-r a b)

@0 ≤ℕ-max-lub : {a b c : Nat} → a ≤ℕ c → b ≤ℕ c → maxNat a b ≤ℕ c
≤ℕ-max-lub {zero}  {_}     {_}     _       q       = q
≤ℕ-max-lub {suc _} {zero}  {_}     p       _       = p
≤ℕ-max-lub {suc _} {suc _} {suc _} (s≤s p) (s≤s q) = s≤s (≤ℕ-max-lub p q)

@0 maxNat-add-r : (a b c : Nat) → maxNat a b + c ≡ maxNat (a + c) (b + c)
maxNat-add-r zero    b       c = sym (max-le-r c (b + c) (le-add b c))
  where
    @0 le-add : (x y : Nat) → y ≤ℕ (x + y)
    le-add zero    y = ≤ℕ-refl
    le-add (suc x) y = ≤ℕ-suc-r (le-add x y)

    @0 max-le-r : (x y : Nat) → x ≤ℕ y → maxNat x y ≡ y
    max-le-r zero    _       _       = refl
    max-le-r (suc x) (suc y) (s≤s p) = cong suc (max-le-r x y p)
maxNat-add-r (suc a) zero    c = sym (max-le-l (suc (a + c)) c (≤ℕ-suc-r (le-add a c)))
  where
    @0 le-add : (x y : Nat) → y ≤ℕ (x + y)
    le-add zero    y = ≤ℕ-refl
    le-add (suc x) y = ≤ℕ-suc-r (le-add x y)

    @0 max-le-l : (x y : Nat) → y ≤ℕ x → maxNat x y ≡ x
    max-le-l zero    zero    _       = refl
    max-le-l (suc x) zero    _       = refl
    max-le-l (suc x) (suc y) (s≤s p) = cong suc (max-le-l x y p)
maxNat-add-r (suc a) (suc b) c = cong suc (maxNat-add-r a b c)

@0 natLeq-refl : (n : Nat) → (n <= n) ≡ True
natLeq-refl zero    = refl
natLeq-refl (suc n) = natLeq-refl n

@0 natLeq-trans : {a b c : Nat} → (a <= b) ≡ True → (b <= c) ≡ True → (a <= c) ≡ True
natLeq-trans {zero}  {_}     {zero}  _ _ = refl
natLeq-trans {zero}  {_}     {suc _} _ _ = refl
natLeq-trans {suc a} {suc b} {suc c} p q = natLeq-trans {a} {b} {c} p q

@0 natEq-refl : (n : Nat) → (n == n) ≡ True
natEq-refl zero    = refl
natEq-refl (suc n) = natEq-refl n

@0 natEq-sound : {m n : Nat} → (m == n) ≡ True → m ≡ n
natEq-sound {zero}  {zero}  _ = refl
natEq-sound {suc m} {suc n} p = cong suc (natEq-sound {m} {n} p)

@0 true≢false : True ≡ False → ⊥
true≢false ()

@0 false≢true : False ≡ True → ⊥
false≢true ()

@0 andTrueL : {a b : Bool} → (a && b) ≡ True → a ≡ True
andTrueL {True} _ = refl

@0 andTrueR : {a b : Bool} → (a && b) ≡ True → b ≡ True
andTrueR {True} p = p

@0 orTrue-elim : {a b : Bool} → (a || b) ≡ True → Either (a ≡ True) (b ≡ True)
orTrue-elim {True}  _ = Left refl
orTrue-elim {False} p = Right p

---------------------------------------------------------------------------------------------------
            {- PART 1: Universe Polymorphism, 2LTT Isolation, Prop, & Max-Plus Levels -}
---------------------------------------------------------------------------------------------------

-- 1.1 Sort Subtyping & Conversion Core Properties

@0 SortLeq-refl : {Γ : Context α} (s : Sort α) → Γ ⊢ s ≤ˢ s
SortLeq-refl (STyp _)     = SLeqTyp LLRefl
SortLeq-refl (SProp _)    = SLeqProp LLRefl
SortLeq-refl (SSSet _)    = SLeqSSet LLRefl
SortLeq-refl (SInf n)     = SLeqInf n n (natLeq-refl n)
SortLeq-refl (SPropInf n) = SLeqPInf n n (natLeq-refl n)
SortLeq-refl (SSSetInf n) = SLeqSSetInf n n (natLeq-refl n)

@0 ConvSort-sym : {Γ : Context α} → Γ ⊢ s₁ ≅ˢ s₂ → Γ ⊢ s₂ ≅ˢ s₁
ConvSort-sym CSortRefl              = CSortRefl
ConvSort-sym (CSortTyp p q)         = CSortTyp q p
ConvSort-sym (CSortProp p q)        = CSortProp q p
ConvSort-sym (CSortSSet p q)        = CSortSSet q p
ConvSort-sym (CSortInf m n eq)      = CSortInf n m (sym eq)
ConvSort-sym (CSortPropInf m n eq)  = CSortPropInf n m (sym eq)
ConvSort-sym (CSortSSetInf m n eq)  = CSortSSetInf n m (sym eq)

@0 ConvSort-to-SortLeq : {Γ : Context α} → Γ ⊢ s₁ ≅ˢ s₂ → Γ ⊢ s₁ ≤ˢ s₂
ConvSort-to-SortLeq (CSortRefl {k = s}) = SortLeq-refl s
ConvSort-to-SortLeq (CSortTyp p _)      = SLeqTyp p
ConvSort-to-SortLeq (CSortProp p _)     = SLeqProp p
ConvSort-to-SortLeq (CSortSSet p _)     = SLeqSSet p
ConvSort-to-SortLeq (CSortInf m .m refl)     = SLeqInf m m (natLeq-refl m)
ConvSort-to-SortLeq (CSortPropInf m .m refl) = SLeqPInf m m (natLeq-refl m)
ConvSort-to-SortLeq (CSortSSetInf m .m refl) = SLeqSSetInf m m (natLeq-refl m)

@0 ConvSort-to-SortLeq-sym : {Γ : Context α} → Γ ⊢ s₁ ≅ˢ s₂ → Γ ⊢ s₂ ≤ˢ s₁
ConvSort-to-SortLeq-sym c = ConvSort-to-SortLeq (ConvSort-sym c)

-- 1.2 Two-Level Type Theory (2LTT) Strict / Fibrant Isolation

-- | Theorem 1.1 (2LTT Subtyping Isolation):
--   No strict universe (`SSet ℓ` or `SSetωₙ`) can ever embed into any fibrant universe
--   (`Set ℓ`, `Prop ℓ`, `Setωₙ`, or `Propωₙ`).
@0 SortLeq-no-strict-to-fibrant : {Γ : Context α}
                                → Γ ⊢ s₁ ≤ˢ s₂
                                → isStrictSort s₁ ≡ True
                                → isStrictSort s₂ ≡ True
SortLeq-no-strict-to-fibrant (SLeqSSet _)        _ = refl
SortLeq-no-strict-to-fibrant SLeqSSetSInf        _ = refl
SortLeq-no-strict-to-fibrant (SLeqSSetInf _ _ _) _ = refl

-- | Contrapositive: anything bounded above by a fibrant sort is itself fibrant!
@0 SortLeq-fibrant-downward : {Γ : Context α}
                            → Γ ⊢ s₁ ≤ˢ s₂
                            → isStrictSort s₂ ≡ False
                            → isStrictSort s₁ ≡ False
SortLeq-fibrant-downward {s₁ = STyp _}     _ _ = refl
SortLeq-fibrant-downward {s₁ = SProp _}    _ _ = refl
SortLeq-fibrant-downward {s₁ = SInf _}     _ _ = refl
SortLeq-fibrant-downward {s₁ = SPropInf _} _ _ = refl
SortLeq-fibrant-downward {s₁ = SSSet _}    p h =
  ⊥-elim (true≢false (trans (sym (SortLeq-no-strict-to-fibrant p refl)) h))
SortLeq-fibrant-downward {s₁ = SSSetInf _} p h =
  ⊥-elim (true≢false (trans (sym (SortLeq-no-strict-to-fibrant p refl)) h))

-- Concrete impossibility corollaries:
@0 SortLeq-no-sset-to-set : {Γ : Context α} → Γ ⊢ SSSet u ≤ˢ STyp v → ⊥
SortLeq-no-sset-to-set p = true≢false (sym (SortLeq-no-strict-to-fibrant p refl))

@0 SortLeq-no-sset-to-prop : {Γ : Context α} → Γ ⊢ SSSet u ≤ˢ SProp v → ⊥
SortLeq-no-sset-to-prop p = true≢false (sym (SortLeq-no-strict-to-fibrant p refl))

@0 SortLeq-no-sset-to-setinf : {Γ : Context α} {n : Nat} → Γ ⊢ SSSet u ≤ˢ SInf n → ⊥
SortLeq-no-sset-to-setinf p = true≢false (sym (SortLeq-no-strict-to-fibrant p refl))

@0 SortLeq-no-ssetinf-to-setinf : {Γ : Context α} {m n : Nat} → Γ ⊢ SSSetInf m ≤ˢ SInf n → ⊥
SortLeq-no-ssetinf-to-setinf p = true≢false (sym (SortLeq-no-strict-to-fibrant p refl))

-- | Theorem 1.2: Sort conversion strictly preserves both `isStrictSort` and `isPropSort`
--   (Set, Prop, and SSet are completely disjoint under conversion).
@0 ConvSort-preserves-strict : {Γ : Context α} → Γ ⊢ s₁ ≅ˢ s₂ → isStrictSort s₁ ≡ isStrictSort s₂
ConvSort-preserves-strict CSortRefl            = refl
ConvSort-preserves-strict (CSortTyp _ _)       = refl
ConvSort-preserves-strict (CSortProp _ _)      = refl
ConvSort-preserves-strict (CSortSSet _ _)      = refl
ConvSort-preserves-strict (CSortInf _ _ _)     = refl
ConvSort-preserves-strict (CSortPropInf _ _ _) = refl
ConvSort-preserves-strict (CSortSSetInf _ _ _) = refl

@0 ConvSort-preserves-prop : {Γ : Context α} → Γ ⊢ s₁ ≅ˢ s₂ → isPropSort s₁ ≡ isPropSort s₂
ConvSort-preserves-prop CSortRefl            = refl
ConvSort-preserves-prop (CSortTyp _ _)       = refl
ConvSort-preserves-prop (CSortProp _ _)      = refl
ConvSort-preserves-prop (CSortSSet _ _)      = refl
ConvSort-preserves-prop (CSortInf _ _ _)     = refl
ConvSort-preserves-prop (CSortPropInf _ _ _) = refl
ConvSort-preserves-prop (CSortSSetInf _ _ _) = refl

-- | Theorem 1.3: Function-space sort rules (`funSort`) obey 2LTT strict dominance
--   and Prop codomain impredicativity/closure.
@0 funSort-strict-dominant-L : (s₁ s₂ : Sort α)
                             → isStrictSort s₁ ≡ True
                             → isStrictSort (funSort s₁ s₂) ≡ True
funSort-strict-dominant-L (SSSet _)    (STyp _)     _ = refl
funSort-strict-dominant-L (SSSet _)    (SProp _)    _ = refl
funSort-strict-dominant-L (SSSet _)    (SSSet _)    _ = refl
funSort-strict-dominant-L (SSSet _)    (SInf _)     _ = refl
funSort-strict-dominant-L (SSSet _)    (SPropInf _) _ = refl
funSort-strict-dominant-L (SSSet _)    (SSSetInf _) _ = refl
funSort-strict-dominant-L (SSSetInf _) (STyp _)     _ = refl
funSort-strict-dominant-L (SSSetInf _) (SProp _)    _ = refl
funSort-strict-dominant-L (SSSetInf _) (SSSet _)    _ = refl
funSort-strict-dominant-L (SSSetInf _) (SInf _)     _ = refl
funSort-strict-dominant-L (SSSetInf _) (SPropInf _) _ = refl
funSort-strict-dominant-L (SSSetInf _) (SSSetInf _) _ = refl

@0 funSort-strict-dominant-R : (s₁ s₂ : Sort α)
                             → isStrictSort s₂ ≡ True
                             → isStrictSort (funSort s₁ s₂) ≡ True
funSort-strict-dominant-R (STyp _)     (SSSet _)    _ = refl
funSort-strict-dominant-R (SProp _)    (SSSet _)    _ = refl
funSort-strict-dominant-R (SSSet _)    (SSSet _)    _ = refl
funSort-strict-dominant-R (SInf _)     (SSSet _)    _ = refl
funSort-strict-dominant-R (SPropInf _) (SSSet _)    _ = refl
funSort-strict-dominant-R (SSSetInf _) (SSSet _)    _ = refl
funSort-strict-dominant-R (STyp _)     (SSSetInf _) _ = refl
funSort-strict-dominant-R (SProp _)    (SSSetInf _) _ = refl
funSort-strict-dominant-R (SSSet _)    (SSSetInf _) _ = refl
funSort-strict-dominant-R (SInf _)     (SSSetInf _) _ = refl
funSort-strict-dominant-R (SPropInf _) (SSSetInf _) _ = refl
funSort-strict-dominant-R (SSSetInf _) (SSSetInf _) _ = refl

@0 funSort-fibrant-closed : (s₁ s₂ : Sort α)
                          → isStrictSort s₁ ≡ False
                          → isStrictSort s₂ ≡ False
                          → isStrictSort (funSort s₁ s₂) ≡ False
funSort-fibrant-closed (STyp _)     (STyp _)     _ _ = refl
funSort-fibrant-closed (STyp _)     (SProp _)    _ _ = refl
funSort-fibrant-closed (STyp _)     (SInf _)     _ _ = refl
funSort-fibrant-closed (STyp _)     (SPropInf _) _ _ = refl
funSort-fibrant-closed (SProp _)    (STyp _)     _ _ = refl
funSort-fibrant-closed (SProp _)    (SProp _)    _ _ = refl
funSort-fibrant-closed (SProp _)    (SInf _)     _ _ = refl
funSort-fibrant-closed (SProp _)    (SPropInf _) _ _ = refl
funSort-fibrant-closed (SInf _)     (STyp _)     _ _ = refl
funSort-fibrant-closed (SInf _)     (SProp _)    _ _ = refl
funSort-fibrant-closed (SInf _)     (SInf _)     _ _ = refl
funSort-fibrant-closed (SInf _)     (SPropInf _) _ _ = refl
funSort-fibrant-closed (SPropInf _) (STyp _)     _ _ = refl
funSort-fibrant-closed (SPropInf _) (SProp _)    _ _ = refl
funSort-fibrant-closed (SPropInf _) (SInf _)     _ _ = refl
funSort-fibrant-closed (SPropInf _) (SPropInf _) _ _ = refl

@0 funSort-prop-codomain : (s₁ s₂ : Sort α)
                         → isStrictSort s₁ ≡ False
                         → isPropSort s₂ ≡ True
                         → isPropSort (funSort s₁ s₂) ≡ True
funSort-prop-codomain (STyp _)     (SProp _)    _ _ = refl
funSort-prop-codomain (SProp _)    (SProp _)    _ _ = refl
funSort-prop-codomain (SInf _)     (SProp _)    _ _ = refl
funSort-prop-codomain (SPropInf _) (SProp _)    _ _ = refl
funSort-prop-codomain (STyp _)     (SPropInf _) _ _ = refl
funSort-prop-codomain (SProp _)    (SPropInf _) _ _ = refl
funSort-prop-codomain (SInf _)     (SPropInf _) _ _ = refl
funSort-prop-codomain (SPropInf _) (SPropInf _) _ _ = refl

@0 sucSort-preserves-strict : (s : Sort α) → isStrictSort (sucSort s) ≡ isStrictSort s
sucSort-preserves-strict (STyp _)     = refl
sucSort-preserves-strict (SProp _)    = refl
sucSort-preserves-strict (SSSet _)    = refl
sucSort-preserves-strict (SInf _)     = refl
sucSort-preserves-strict (SPropInf _) = refl
sucSort-preserves-strict (SSSetInf _) = refl

@0 sucSort-not-prop : (s : Sort α) → isPropSort (sucSort s) ≡ False
sucSort-not-prop (STyp _)     = refl
sucSort-not-prop (SProp _)    = refl
sucSort-not-prop (SSSet _)    = refl
sucSort-not-prop (SInf _)     = refl
sucSort-not-prop (SPropInf _) = refl
sucSort-not-prop (SSSetInf _) = refl

-- 1.3 Predicative Omega-Universe Separation & Well-Formed Bounded Telescopes

@0 isOmegaSort : Sort α → Bool
isOmegaSort (SInf _)     = True
isOmegaSort (SPropInf _) = True
isOmegaSort (SSSetInf _) = True
isOmegaSort _            = False

-- | Theorem 1.4 (Predicative Omega Separation):
--   Large omega universes (`Setωₙ`, `Propωₙ`, `SSetωₙ`) can NEVER embed into small universes.
@0 SortLeq-no-omega-to-small : {Γ : Context α}
                             → Γ ⊢ s₁ ≤ˢ s₂
                             → isOmegaSort s₁ ≡ True
                             → isOmegaSort s₂ ≡ True
SortLeq-no-omega-to-small (SLeqInf _ _ _)     _ = refl
SortLeq-no-omega-to-small (SLeqPInfInf _ _ _) _ = refl
SortLeq-no-omega-to-small (SLeqInfPInf _ _ _) _ = refl
SortLeq-no-omega-to-small (SLeqPInf _ _ _)    _ = refl
SortLeq-no-omega-to-small (SLeqInfSInf _ _ _) _ = refl
SortLeq-no-omega-to-small (SLeqPInfSInf _ _ _) _ = refl
SortLeq-no-omega-to-small (SLeqSSetInf _ _ _) _ = refl

@0 SortLeq-small-downward : {Γ : Context α}
                          → Γ ⊢ s₁ ≤ˢ s₂
                          → isOmegaSort s₂ ≡ False
                          → isOmegaSort s₁ ≡ False
SortLeq-small-downward {s₁ = STyp _}     _ _ = refl
SortLeq-small-downward {s₁ = SProp _}    _ _ = refl
SortLeq-small-downward {s₁ = SSSet _}    _ _ = refl
SortLeq-small-downward {s₁ = SInf _}     p h =
  ⊥-elim (true≢false (trans (sym (SortLeq-no-omega-to-small p refl)) h))
SortLeq-small-downward {s₁ = SPropInf _} p h =
  ⊥-elim (true≢false (trans (sym (SortLeq-no-omega-to-small p refl)) h))
SortLeq-small-downward {s₁ = SSSetInf _} p h =
  ⊥-elim (true≢false (trans (sym (SortLeq-no-omega-to-small p refl)) h))

@0 weakenSort-preserves-strict : (p : α ⊆ β) (s : Sort α)
                               → isStrictSort (weakenSort p s) ≡ isStrictSort s
weakenSort-preserves-strict _ (STyp _)     = refl
weakenSort-preserves-strict _ (SProp _)    = refl
weakenSort-preserves-strict _ (SSSet _)    = refl
weakenSort-preserves-strict _ (SInf _)     = refl
weakenSort-preserves-strict _ (SPropInf _) = refl
weakenSort-preserves-strict _ (SSSetInf _) = refl

@0 weakenSort-preserves-prop : (p : α ⊆ β) (s : Sort α)
                             → isPropSort (weakenSort p s) ≡ isPropSort s
weakenSort-preserves-prop _ (STyp _)     = refl
weakenSort-preserves-prop _ (SProp _)    = refl
weakenSort-preserves-prop _ (SSSet _)    = refl
weakenSort-preserves-prop _ (SInf _)     = refl
weakenSort-preserves-prop _ (SPropInf _) = refl
weakenSort-preserves-prop _ (SSSetInf _) = refl

@0 weakenSort-preserves-omega : (p : α ⊆ β) (s : Sort α)
                              → isOmegaSort (weakenSort p s) ≡ isOmegaSort s
weakenSort-preserves-omega _ (STyp _)     = refl
weakenSort-preserves-omega _ (SProp _)    = refl
weakenSort-preserves-omega _ (SSSet _)    = refl
weakenSort-preserves-omega _ (SInf _)     = refl
weakenSort-preserves-omega _ (SPropInf _) = refl
weakenSort-preserves-omega _ (SSSetInf _) = refl

-- | Universal quantifier over every field type in a dependent `Telescope`.
data AllTelP (P : ∀ {@0 β : Scope Name} → @0 Type β → Set)
             : {@0 α : Scope Name} {@0 rβ : RScope Name} → @0 Telescope α rβ → Set where
  AllTelEmpty  : {@0 α' : Scope Name} → AllTelP P {α'} EmptyTel
  AllTelExtend : {@0 α' : Scope Name} {@0 rβ' : RScope Name} {@0 x' : Name}
                 {@0 q : Qty} {@0 a : Type α'} {@0 Δ : Telescope (α' ▸ x') rβ'}
               → P a
               → AllTelP P Δ
               → AllTelP P (ExtendTel q x' a Δ)

-- | Theorem 1.5 (2LTT Datatype/Record Field Isolation):
--   Every field of a well-formed bounded telescope whose sort `k` is fibrant
--   is guaranteed to be fibrant!
@0 WfTelescopeBounded-fibrant-isolation :
     {Γ : Context α} {isRec : Bool} {Δ : Telescope α rβ}
   → WfTelescopeBounded Γ k isRec Δ
   → isStrictSort k ≡ False
   → AllTelP (λ a → isStrictSort (typeSort a) ≡ False) Δ
WfTelescopeBounded-fibrant-isolation WfTelBEmpty _ = AllTelEmpty
WfTelescopeBounded-fibrant-isolation {k = k} (WfTelBExtend _ sleq _ rest) h =
  AllTelExtend (SortLeq-fibrant-downward sleq h)
               (WfTelescopeBounded-fibrant-isolation rest
                  (trans (weakenSort-preserves-strict (subBindDrop subRefl) k) h))

-- | Theorem 1.6 (Predicative Smallness of Bounded Telescopes):
--   Every field of a datatype/record living in a small universe `k` also lives in a small universe.
@0 WfTelescopeBounded-omega-isolation :
     {Γ : Context α} {isRec : Bool} {Δ : Telescope α rβ}
   → WfTelescopeBounded Γ k isRec Δ
   → isOmegaSort k ≡ False
   → AllTelP (λ a → isOmegaSort (typeSort a) ≡ False) Δ
WfTelescopeBounded-omega-isolation WfTelBEmpty _ = AllTelEmpty
WfTelescopeBounded-omega-isolation {k = k} (WfTelBExtend _ sleq _ rest) h =
  AllTelExtend (SortLeq-small-downward sleq h)
               (WfTelescopeBounded-omega-isolation rest
                  (trans (weakenSort-preserves-omega (subBindDrop subRefl) k) h))

-- | Theorem 1.7 (Prop Record Projection Discipline):
--   Every field of a well-formed `Prop` record (`isRec ≡ True`, `isPropSort k ≡ True`)
--   is guaranteed to live in `Prop` (so projecting out of a `Prop` record never leaks into `Set`)!
@0 WfTelescopeBounded-prop-record :
     {Γ : Context α} {Δ : Telescope α rβ}
   → WfTelescopeBounded Γ k True Δ
   → isPropSort k ≡ True
   → AllTelP (λ a → isPropSort (typeSort a) ≡ True) Δ
WfTelescopeBounded-prop-record WfTelBEmpty _ = AllTelEmpty
WfTelescopeBounded-prop-record {k = k} (WfTelBExtend {a = a} _ _ pOk rest) h =
  AllTelExtend (propOk-to-prop k (typeSort a) h pOk)
               (WfTelescopeBounded-prop-record rest
                  (trans (weakenSort-preserves-prop (subBindDrop subRefl) k) h))
  where
    @0 propOk-to-prop : (rs fs : Sort α)
                      → isPropSort rs ≡ True
                      → (False || (not (isPropSort rs) || isPropSort fs)) ≡ True
                      → isPropSort fs ≡ True
    propOk-to-prop rs fs hProp hOk with isPropSort rs
    ... | True  = hOk
    ... | False = ⊥-elim (false≢true hProp)

-- 1.4 Max-Plus `LevelLeq` Algebraic Laws & Semantic Soundness into `(ℕ, +, max, ≤)`

-- | Theorem 1.8 (Offset Monotonicity): `u + (k + 1) ≤ˡ v` implies `u + k ≤ˡ v`.
@0 LevelLeq-weaken-k : {Γ : Context α} {ik : Index}
                     → Γ ⊢ u +[ Suc ik ]≤ˡ v
                     → Γ ⊢ u +[ ik ]≤ˡ v
LevelLeq-weaken-k (LLSucL p)    = LLSucL (LevelLeq-weaken-k p)
LevelLeq-weaken-k (LLSucR p)    = LLSucR (LevelLeq-weaken-k p)
LevelLeq-weaken-k (LLSucBoth p) = LLSucR p
LevelLeq-weaken-k (LLMaxL p q)  = LLMaxL (LevelLeq-weaken-k p) (LevelLeq-weaken-k q)
LevelLeq-weaken-k (LLMaxR1 p)   = LLMaxR1 (LevelLeq-weaken-k p)
LevelLeq-weaken-k (LLMaxR2 p)   = LLMaxR2 (LevelLeq-weaken-k p)
LevelLeq-weaken-k (LLRedL r p)  = LLRedL r (LevelLeq-weaken-k p)
LevelLeq-weaken-k (LLRedR r p)  = LLRedR r (LevelLeq-weaken-k p)

-- | Semantic Max-Plus Valuation of Core level terms into `(ℕ, 0, suc, max)`.
@0 evalLevel : Term α → (Index → Nat) → Nat
evalLevel (TVar (⟨ _ ⟩ (i ⟨ _ ⟩))) ρ = ρ i
evalLevel TLZero                  _ = zero
evalLevel (TLSuc t)               ρ = suc (evalLevel t ρ)
evalLevel (TLMax t₁ t₂)           ρ = maxNat (evalLevel t₁ ρ) (evalLevel t₂ ρ)
evalLevel _                       _ = zero

-- | Predicate certifying that any reduction/neutral conversion steps inside a `LevelLeq`
--   derivation respect the valuation `ρ` (automatically holds for every pure Max-Plus
--   derivation using the 8 algebraic rules `LLRefl`..`LLMaxR2`!).
data EvalRespecting (ρ : Index → Nat) {Γ : Context α}
                    : {@0 u v : Term α} {@0 ik : Index} → Γ ⊢ u +[ ik ]≤ˡ v → Set where
  ERRefl    : EvalRespecting ρ (LLRefl {u = u})
  ERZero    : EvalRespecting ρ (LLZero {v = v})
  ERSucL    : {ik : Index} {d : Γ ⊢ u +[ Suc ik ]≤ˡ v}
            → EvalRespecting ρ d → EvalRespecting ρ (LLSucL d)
  ERSucR    : {ik : Index} {d : Γ ⊢ u +[ ik ]≤ˡ v}
            → EvalRespecting ρ d → EvalRespecting ρ (LLSucR d)
  ERSucBoth : {ik : Index} {d : Γ ⊢ u +[ ik ]≤ˡ v}
            → EvalRespecting ρ d → EvalRespecting ρ (LLSucBoth d)
  ERMaxL    : {ik : Index} {d₁ : Γ ⊢ u +[ ik ]≤ˡ w} {d₂ : Γ ⊢ v +[ ik ]≤ˡ w}
            → EvalRespecting ρ d₁ → EvalRespecting ρ d₂ → EvalRespecting ρ (LLMaxL d₁ d₂)
  ERMaxR1   : {ik : Index} {d : Γ ⊢ u +[ ik ]≤ˡ v}
            → EvalRespecting ρ d → EvalRespecting ρ (LLMaxR1 {w = w} d)
  ERMaxR2   : {ik : Index} {d : Γ ⊢ u +[ ik ]≤ˡ w}
            → EvalRespecting ρ d → EvalRespecting ρ (LLMaxR2 {v = v} d)
  ERRedL    : {ik : Index} {u' : Term α} {r : ReducesTo Γ u u'} {d : Γ ⊢ u' +[ ik ]≤ˡ v}
            → evalLevel u ρ ≤ℕ evalLevel u' ρ
            → EvalRespecting ρ d → EvalRespecting ρ (LLRedL r d)
  ERRedR    : {ik : Index} {v' : Term α} {r : ReducesTo Γ v v'} {d : Γ ⊢ u +[ ik ]≤ˡ v'}
            → evalLevel v' ρ ≤ℕ evalLevel v ρ
            → EvalRespecting ρ d → EvalRespecting ρ (LLRedR r d)
  ERNeu     : {a : Type α} {n : Γ ⊢ u ~ v ∶ a}
            → evalLevel u ρ ≤ℕ evalLevel v ρ
            → EvalRespecting ρ (LLNeu n)

-- | Theorem 1.9 (Semantic Soundness of Max-Plus `LevelLeq`):
--   Every valuation-respecting `Γ ⊢ u +[ k ]≤ˡ v` derivation guarantees
--   `evalLevel u ρ + idxToNat k ≤ℕ evalLevel v ρ` in standard arithmetic `(ℕ, +, max, ≤)`!
@0 LevelLeq-sound : {Γ : Context α} {ik : Index}
                    (ρ : Index → Nat)
                    (d : Γ ⊢ u +[ ik ]≤ˡ v)
                  → EvalRespecting ρ d
                  → (evalLevel u ρ + idxToNat ik) ≤ℕ evalLevel v ρ
LevelLeq-sound {u = u} ρ LLRefl ERRefl =
  transport (λ n → n ≤ℕ evalLevel u ρ) (sym (natAdd-zero-r (evalLevel u ρ))) ≤ℕ-refl
LevelLeq-sound _ LLZero ERZero = z≤n
LevelLeq-sound {u = TLSuc u} {v = v} {ik = ik} ρ (LLSucL d) (ERSucL er) =
  transport (λ n → n ≤ℕ evalLevel v ρ) (natAdd-suc-r (evalLevel u ρ) (idxToNat ik)) (LevelLeq-sound ρ d er)
LevelLeq-sound ρ (LLSucR d) (ERSucR er) =
  ≤ℕ-suc-r (LevelLeq-sound ρ d er)
LevelLeq-sound {u = u} {v = TLSuc v} {ik = Suc ik} ρ (LLSucBoth d) (ERSucBoth er) =
  transport (λ n → n ≤ℕ suc (evalLevel v ρ))
            (sym (natAdd-suc-r (evalLevel u ρ) (idxToNat ik)))
            (s≤s (LevelLeq-sound ρ d er))
LevelLeq-sound {u = TLMax u₁ u₂} {v = w} {ik = ik} ρ (LLMaxL d₁ d₂) (ERMaxL er₁ er₂) =
  transport (λ n → n ≤ℕ evalLevel w ρ)
            (sym (maxNat-add-r (evalLevel u₁ ρ) (evalLevel u₂ ρ) (idxToNat ik)))
            (≤ℕ-max-lub (LevelLeq-sound ρ d₁ er₁) (LevelLeq-sound ρ d₂ er₂))
LevelLeq-sound {v = TLMax v₁ v₂} ρ (LLMaxR1 d) (ERMaxR1 er) =
  ≤ℕ-trans (LevelLeq-sound ρ d er) (≤ℕ-max-l (evalLevel v₁ ρ) (evalLevel v₂ ρ))
LevelLeq-sound {v = TLMax v₁ v₂} ρ (LLMaxR2 d) (ERMaxR2 er) =
  ≤ℕ-trans (LevelLeq-sound ρ d er) (≤ℕ-max-r (evalLevel v₁ ρ) (evalLevel v₂ ρ))
LevelLeq-sound {ik = ik} ρ (LLRedL _ d) (ERRedL h er) =
  ≤ℕ-trans (≤ℕ-add-l (idxToNat ik) h) (LevelLeq-sound ρ d er)
LevelLeq-sound ρ (LLRedR _ d) (ERRedR h er) =
  ≤ℕ-trans (LevelLeq-sound ρ d er) h
LevelLeq-sound {u = u} ρ (LLNeu _) (ERNeu h) =
  transport (λ n → n ≤ℕ _) (sym (natAdd-zero-r (evalLevel u ρ))) h

-- | Corollary 1.10 (valuation-respecting derivations): `u + (k + 1) ≤ˡ u` is uninhabited!
@0 LevelLeq-no-pos-offset-self : {Γ : Context α} {ik : Index}
                                 (ρ : Index → Nat)
                                 (d : Γ ⊢ u +[ Suc ik ]≤ˡ u)
                               → EvalRespecting ρ d → ⊥
LevelLeq-no-pos-offset-self {u = u} {ik = ik} ρ d er =
  ≤ℕ-irrefl-suc (≤ℕ-add-drop (evalLevel u ρ) (idxToNat ik)
                   (transport (λ n → n ≤ℕ evalLevel u ρ)
                              (natAdd-suc-r (evalLevel u ρ) (idxToNat ik))
                              (LevelLeq-sound ρ d er)))
  where
    @0 ≤ℕ-add-drop : (a b : Nat) → suc (a + b) ≤ℕ a → suc a ≤ℕ a
    ≤ℕ-add-drop a zero    h = transport (λ x → suc x ≤ℕ a) (natAdd-zero-r a) h
    ≤ℕ-add-drop a (suc b) h = ≤ℕ-add-drop a b (≤ℕ-suc-l-drop (transport (λ x → suc x ≤ℕ a) (natAdd-suc-r a b) h))

-- | Corollary 1.11 (valuation-respecting derivations): `lsuc u ≤ˡ u` is uninhabited!
@0 LevelLeq-no-suc-self : {Γ : Context α}
                          (ρ : Index → Nat)
                          (d : Γ ⊢ TLSuc u +[ Zero ]≤ˡ u)
                        → EvalRespecting ρ d → ⊥
LevelLeq-no-suc-self {u = u} ρ d er =
  ≤ℕ-irrefl-suc (transport (λ n → suc n ≤ℕ evalLevel u ρ)
                           (natAdd-zero-r (evalLevel u ρ))
                           (LevelLeq-sound ρ d er))

@0 natLeq-irrefl-suc : (n : Nat) → (suc n <= n) ≡ True → ⊥
natLeq-irrefl-suc (suc n) h = natLeq-irrefl-suc n h

-- | Valuation-respecting lift to `SortLeq` (trivially `⊤` for omega sorts).
@0 SortLeqEvalRespecting : {Γ : Context α} (ρ : Index → Nat) → Γ ⊢ s₁ ≤ˢ s₂ → Set
SortLeqEvalRespecting ρ (SLeqTyp d)      = EvalRespecting ρ d
SortLeqEvalRespecting ρ (SLeqPropTyp d)  = EvalRespecting ρ d
SortLeqEvalRespecting ρ (SLeqTypProp d)  = EvalRespecting ρ d
SortLeqEvalRespecting ρ (SLeqProp d)     = EvalRespecting ρ d
SortLeqEvalRespecting ρ (SLeqTypSSet d)  = EvalRespecting ρ d
SortLeqEvalRespecting ρ (SLeqPropSSet d) = EvalRespecting ρ d
SortLeqEvalRespecting ρ (SLeqSSet d)     = EvalRespecting ρ d
SortLeqEvalRespecting _ _                = ⊤

-- | Theorem 1.12 (No Type-in-Type across ALL 6 Universe Hierarchies!):
--   For EVERY sort `s` (`Set ℓ`, `Prop ℓ`, `SSet ℓ`, `Setωₙ`, `Propωₙ`, `SSetωₙ`),
--   a valuation-respecting derivation of `Γ ⊢ sucSort s ≤ˢ s` is impossible.
--   ArithmeticAudit.raw-cycle shows why the finite-level premise matters.
@0 SortLeq-no-suc-self : {Γ : Context α}
                         (ρ : Index → Nat)
                         (s : Sort α)
                         (p : Γ ⊢ sucSort s ≤ˢ s)
                       → SortLeqEvalRespecting ρ p
                       → ⊥
SortLeq-no-suc-self ρ (STyp _)     (SLeqTyp d)       er = LevelLeq-no-suc-self ρ d er
SortLeq-no-suc-self ρ (SProp _)    (SLeqTypProp d)   er = LevelLeq-no-suc-self ρ d er
SortLeq-no-suc-self ρ (SSSet _)    (SLeqSSet d)      er = LevelLeq-no-suc-self ρ d er
SortLeq-no-suc-self _ (SInf n)     (SLeqInf _ _ h)   _  = natLeq-irrefl-suc n h
SortLeq-no-suc-self _ (SPropInf n) (SLeqInfPInf _ _ h) _ = natLeq-irrefl-suc n h
SortLeq-no-suc-self _ (SSSetInf n) (SLeqSSetInf _ _ h) _ = natLeq-irrefl-suc n h

---------------------------------------------------------------------------------------------------
      {- PART 2: Size-Change Principle (`Rules/Termination.agda`) Semiring & Soundness -}
---------------------------------------------------------------------------------------------------

-- 2.1 Semiring Laws for `(Order, minOrder, compOrder, OUn, OLe)`

@0 minOrder-comm : (a b : Order) → minOrder a b ≡ minOrder b a
minOrder-comm OLt OLt = refl
minOrder-comm OLt OLe = refl
minOrder-comm OLt OUn = refl
minOrder-comm OLe OLt = refl
minOrder-comm OLe OLe = refl
minOrder-comm OLe OUn = refl
minOrder-comm OUn OLt = refl
minOrder-comm OUn OLe = refl
minOrder-comm OUn OUn = refl

@0 minOrder-assoc : (a b c : Order) → minOrder (minOrder a b) c ≡ minOrder a (minOrder b c)
minOrder-assoc OLt _   _   = refl
minOrder-assoc OLe OLt _   = refl
minOrder-assoc OLe OLe OLt = refl
minOrder-assoc OLe OLe OLe = refl
minOrder-assoc OLe OLe OUn = refl
minOrder-assoc OLe OUn OLt = refl
minOrder-assoc OLe OUn OLe = refl
minOrder-assoc OLe OUn OUn = refl
minOrder-assoc OUn OLt _   = refl
minOrder-assoc OUn OLe OLt = refl
minOrder-assoc OUn OLe OLe = refl
minOrder-assoc OUn OLe OUn = refl
minOrder-assoc OUn OUn OLt = refl
minOrder-assoc OUn OUn OLe = refl
minOrder-assoc OUn OUn OUn = refl

@0 minOrder-idem : (a : Order) → minOrder a a ≡ a
minOrder-idem OLt = refl
minOrder-idem OLe = refl
minOrder-idem OUn = refl

@0 minOrder-idL : (a : Order) → minOrder OUn a ≡ a
minOrder-idL OLt = refl
minOrder-idL OLe = refl
minOrder-idL OUn = refl

@0 minOrder-idR : (a : Order) → minOrder a OUn ≡ a
minOrder-idR OLt = refl
minOrder-idR OLe = refl
minOrder-idR OUn = refl

@0 compOrder-comm : (a b : Order) → compOrder a b ≡ compOrder b a
compOrder-comm OLt OLt = refl
compOrder-comm OLt OLe = refl
compOrder-comm OLt OUn = refl
compOrder-comm OLe OLt = refl
compOrder-comm OLe OLe = refl
compOrder-comm OLe OUn = refl
compOrder-comm OUn OLt = refl
compOrder-comm OUn OLe = refl
compOrder-comm OUn OUn = refl

@0 compOrder-assoc : (a b c : Order) → compOrder (compOrder a b) c ≡ compOrder a (compOrder b c)
compOrder-assoc OLt OLt OLt = refl
compOrder-assoc OLt OLt OLe = refl
compOrder-assoc OLt OLt OUn = refl
compOrder-assoc OLt OLe OLt = refl
compOrder-assoc OLt OLe OLe = refl
compOrder-assoc OLt OLe OUn = refl
compOrder-assoc OLt OUn OLt = refl
compOrder-assoc OLt OUn OLe = refl
compOrder-assoc OLt OUn OUn = refl
compOrder-assoc OLe OLt OLt = refl
compOrder-assoc OLe OLt OLe = refl
compOrder-assoc OLe OLt OUn = refl
compOrder-assoc OLe OLe OLt = refl
compOrder-assoc OLe OLe OLe = refl
compOrder-assoc OLe OLe OUn = refl
compOrder-assoc OLe OUn OLt = refl
compOrder-assoc OLe OUn OLe = refl
compOrder-assoc OLe OUn OUn = refl
compOrder-assoc OUn _   _   = refl

@0 compOrder-idL : (a : Order) → compOrder OLe a ≡ a
compOrder-idL OLt = refl
compOrder-idL OLe = refl
compOrder-idL OUn = refl

@0 compOrder-idR : (a : Order) → compOrder a OLe ≡ a
compOrder-idR OLt = refl
compOrder-idR OLe = refl
compOrder-idR OUn = refl

@0 compOrder-zeroL : (a : Order) → compOrder OUn a ≡ OUn
compOrder-zeroL _ = refl

@0 compOrder-zeroR : (a : Order) → compOrder a OUn ≡ OUn
compOrder-zeroR OLt = refl
compOrder-zeroR OLe = refl
compOrder-zeroR OUn = refl

@0 compOrder-distrib-minL : (a b c : Order)
                          → compOrder a (minOrder b c) ≡ minOrder (compOrder a b) (compOrder a c)
compOrder-distrib-minL OLt OLt _   = refl
compOrder-distrib-minL OLt OLe OLt = refl
compOrder-distrib-minL OLt OLe OLe = refl
compOrder-distrib-minL OLt OLe OUn = refl
compOrder-distrib-minL OLt OUn OLt = refl
compOrder-distrib-minL OLt OUn OLe = refl
compOrder-distrib-minL OLt OUn OUn = refl
compOrder-distrib-minL OLe OLt _   = refl
compOrder-distrib-minL OLe OLe OLt = refl
compOrder-distrib-minL OLe OLe OLe = refl
compOrder-distrib-minL OLe OLe OUn = refl
compOrder-distrib-minL OLe OUn OLt = refl
compOrder-distrib-minL OLe OUn OLe = refl
compOrder-distrib-minL OLe OUn OUn = refl
compOrder-distrib-minL OUn _   _   = refl

@0 compOrder-distrib-minR : (a b c : Order)
                          → compOrder (minOrder a b) c ≡ minOrder (compOrder a c) (compOrder b c)
compOrder-distrib-minR a b c =
  trans (compOrder-comm (minOrder a b) c)
        (trans (compOrder-distrib-minL c a b)
               (cong₂ minOrder (compOrder-comm c a) (compOrder-comm c b)))

-- 2.2 Boolean Equality & Graph Membership Reflection

@0 eqOrder-sound : {a b : Order} → eqOrder a b ≡ True → a ≡ b
eqOrder-sound {OLt} {OLt} _ = refl
eqOrder-sound {OLe} {OLe} _ = refl
eqOrder-sound {OUn} {OUn} _ = refl

@0 eqOrder-refl : (a : Order) → eqOrder a a ≡ True
eqOrder-refl OLt = refl
eqOrder-refl OLe = refl
eqOrder-refl OUn = refl

@0 eqRow-sound : {r1 r2 : SizeRow} → eqRow r1 r2 ≡ True → r1 ≡ r2
eqRow-sound {[]}      {[]}      _ = refl
eqRow-sound {x ∷ xs}  {y ∷ ys}  p =
  cong₂ _∷_ (eqOrder-sound (andTrueL {eqOrder x y} p))
            (eqRow-sound (andTrueR {eqOrder x y} p))

@0 eqMat-sound : {m1 m2 : CallMat} → eqMat m1 m2 ≡ True → m1 ≡ m2
eqMat-sound {[]}      {[]}      _ = refl
eqMat-sound {x ∷ xs}  {y ∷ ys}  p =
  cong₂ _∷_ (eqRow-sound (andTrueL {eqRow x y} p))
            (eqMat-sound (andTrueR {eqRow x y} p))

-- | Semantic edge equivalence (matching `eqEdge`, ignoring redundant `callSrcAr`).
EdgeEq : CallEdge → CallEdge → Set
EdgeEq e1 e2 = (callSrc e1 ≡ callSrc e2) × ((callDst e1 ≡ callDst e2) × (callMat e1 ≡ callMat e2))

@0 eqEdge-sound : {e1 e2 : CallEdge} → eqEdge e1 e2 ≡ True → EdgeEq e1 e2
eqEdge-sound {MkCallEdge s1 _ d1 m1} {MkCallEdge s2 _ d2 m2} p =
  let h1 = andTrueL {s1 == s2} p
      h23 = andTrueR {s1 == s2} p
      h2 = andTrueL {d1 == d2} h23
      h3 = andTrueR {d1 == d2} h23
  in (natEq-sound {s1} {s2} h1 , (natEq-sound {d1} {d2} h2 , eqMat-sound h3))

data InList {A : Set} (x : A) : List A → Set where
  InHere  : {xs : List A} → InList x (x ∷ xs)
  InThere : {y : A} {xs : List A} → InList x xs → InList x (y ∷ xs)

@0 allBool-sound : {A : Set} {p : A → Bool} {xs : List A} {x : A}
                 → allBool p xs ≡ True → InList x xs → p x ≡ True
allBool-sound {p = p} {x ∷ xs} h InHere       = andTrueL {p x} h
allBool-sound {p = p} {y ∷ xs} h (InThere in') = allBool-sound (andTrueR {p y} h) in'

@0 edgeInBool-sound : {e : CallEdge} {g : List CallEdge}
                    → edgeInBool e g ≡ True
                    → Σ[ e' ∈ CallEdge ] (InList e' g × EdgeEq e e')
edgeInBool-sound {e} {x ∷ xs} h with orTrue-elim {eqEdge e x} h
... | Left eq   = x , (InHere , eqEdge-sound {e} {x} eq)
... | Right rst =
  let (e' , (in' , eq')) = edgeInBool-sound rst
  in e' , (InThere in' , eq')

-- 2.4 Transitive Closure Soundness (`isClosedGraph`)

@0 checkEdgeClosed-sound : {g : List CallEdge} {e1 e2 : CallEdge}
                         → checkEdgeClosed g e1 e2 ≡ True
                         → callDst e1 ≡ callSrc e2
                         → Σ[ e3 ∈ CallEdge ] (InList e3 g × EdgeEq (compEdge e2 e1) e3)
checkEdgeClosed-sound {g} {e1} {e2} h eq =
  edgeInBool-sound (extract (callDst e1 == callSrc e2) (trans (cong (λ k → callDst e1 == k) (sym eq)) (natEq-refl (callDst e1))) h)
  where
    @0 extract : (b : Bool) → b ≡ True
               → (if b then edgeInBool (compEdge e2 e1) g else True) ≡ True
               → edgeInBool (compEdge e2 e1) g ≡ True
    extract True  _ p = p
    extract False q _ = ⊥-elim (false≢true q)

-- | Theorem 2.2 (Single-Step Transitive Closure of `isClosedGraph`):
--   In any closed graph `g`, the composition of any two composable edges in `g`
--   has an equivalent witness edge in `g`.
@0 closedGraph-comp-in : {g : List CallEdge} {e1 e2 : CallEdge}
                       → isClosedGraph g ≡ True
                       → InList e1 g
                       → InList e2 g
                       → callDst e1 ≡ callSrc e2
                       → Σ[ e3 ∈ CallEdge ] (InList e3 g × EdgeEq (compEdge e2 e1) e3)
closedGraph-comp-in {g} {e1} {e2} hClosed in1 in2 eq =
  let hRow = allBool-sound hClosed in1
      hChk = allBool-sound hRow in2
  in checkEdgeClosed-sound {g} {e1} {e2} hChk eq

-- | Multi-step composable call paths in a graph `g`, carrying source arity and composed matrix.
data CallPathAr (g : List CallEdge) : Nat → Index → Nat → CallMat → Set where
  CPABase : (e : CallEdge) → InList e g → CallPathAr g (callSrc e) (callSrcAr e) (callDst e) (callMat e)
  CPAStep : {s mid dst : Nat} {ar : Index} {m1 m2 : CallMat} {ar2 : Index}
          → CallPathAr g s ar mid m1
          → CallPathAr g mid ar2 dst m2
          → CallPathAr g s ar dst (mulMat ar m2 m1)

-- | Theorem 2.3b (Multi-Step Closure Soundness of `isClosedGraph`):
--   Every finite call path of arbitrary length in a closed graph `g` is represented by
--   a single edge `e ∈ g` with matching source, destination, and composed matrix!

@0 closedGraph-path-in : {g : List CallEdge} {s dst : Nat} {ar : Index} {m : CallMat}
                       → isClosedGraph g ≡ True
                       → CallPathAr g s ar dst m
                       → (∀ {e1 e2 : CallEdge} → InList e1 g → InList e2 g
                          → callSrc e1 ≡ callSrc e2 → callSrcAr e1 ≡ callSrcAr e2)
                       → Σ[ e ∈ CallEdge ] (InList e g × ((callSrc e ≡ s) × ((callDst e ≡ dst) × (callMat e ≡ m))))
closedGraph-path-in _ (CPABase e inE) _ = e , (inE , (refl , (refl , refl)))
closedGraph-path-in {g} hClosed (CPAStep {s} {mid} {dst} {ar} {m1} {m2} p1 p2) arEq =
  let (e1 , (in1 , (s1 , (d1 , mat1)))) = closedGraph-path-in hClosed p1 arEq
      (e2 , (in2 , (s2 , (d2 , mat2)))) = closedGraph-path-in hClosed p2 arEq
      (e3 , (in3 , (s3 , (d3 , mat3)))) = closedGraph-comp-in hClosed in1 in2 (trans d1 (sym s2))
      ar1Eq : callSrcAr e1 ≡ ar
      ar1Eq = ar-from-path p1 in1 s1 arEq
      matComp : mulMat (callSrcAr e1) (callMat e2) (callMat e1) ≡ mulMat ar m2 m1
      matComp = cong₃ mulMat ar1Eq mat2 mat1
  in e3 , (in3 , (trans (sym s3) s1 , (trans (sym d3) d2 , trans (sym mat3) matComp)))
  where
    @0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂}
             → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
    cong₃ _ refl refl refl = refl

    @0 ar-from-path : {s' dst' : Nat} {ar' : Index} {m' : CallMat} {e : CallEdge}
                    → CallPathAr g s' ar' dst' m'
                    → InList e g
                    → callSrc e ≡ s'
                    → (∀ {x y : CallEdge} → InList x g → InList y g
                       → callSrc x ≡ callSrc y → callSrcAr x ≡ callSrcAr y)
                    → callSrcAr e ≡ ar'
    ar-from-path (CPABase e0 in0) inE eq f = f inE in0 eq
    ar-from-path (CPAStep q1 _)   inE eq f = ar-from-path q1 inE eq f

-- 2.5 Strict Diagonal Irreflexivity & Non-Existence of Infinite Descending Chains

open import Agda.Core.Metatheory.SizeDomain using (Domain; Access; pullback; no-chain; natural)

-- The graph and call paths above are independent of their semantic interpretation.
module Measures (D : Domain) where
  open Domain D

  -- | Measure vector mapping each parameter index to its size in the chosen domain.
  VecVal : Set
  VecVal = Index → Carrier

  -- | Satisfaction of a single size-change order entry: callee value `b` vs caller value `a`.
  SatOrd : Order → Carrier → Carrier → Set
  SatOrd OLt b a = b ≺ a
  SatOrd OLe b a = b ≼ a
  SatOrd OUn _ _ = ⊤

  -- | Satisfaction of a `SizeRow` starting at column index `j`:
  --   entry `k` of `r` constrains callee value `b` relative to caller parameter `v (addIdx j k)`.
  SatRowFrom : Index → SizeRow → Carrier → VecVal → Set
  SatRowFrom _ []       _ _ = ⊤
  SatRowFrom j (o ∷ os) b v = SatOrd o b (v j) × SatRowFrom (Suc j) os b v

  SatRow : SizeRow → Carrier → VecVal → Set
  SatRow = SatRowFrom Zero

  -- | Satisfaction of a `CallMat` starting at row index `i`:
  --   row `k` of `m` constrains callee parameter `v2 (addIdx i k)` relative to caller vector `v1`.
  SatMatFrom : Index → CallMat → VecVal → VecVal → Set
  SatMatFrom _ []       _  _  = ⊤
  SatMatFrom i (r ∷ rs) v2 v1 = SatRow r (v2 i) v1 × SatMatFrom (Suc i) rs v2 v1

  SatMat : CallMat → VecVal → VecVal → Set
  SatMat = SatMatFrom Zero

  @0 compOrder-sound : {c o : Order} {z y x : Carrier}
                     → SatOrd c z y → SatOrd o y x → SatOrd (compOrder c o) z x
  compOrder-sound {OLt} {OLt} p q = strict-weak p (forget q)
  compOrder-sound {OLt} {OLe} p q = strict-weak p q
  compOrder-sound {OLt} {OUn} _ _ = tt
  compOrder-sound {OLe} {OLt} p q = weak-strict p q
  compOrder-sound {OLe} {OLe} p q = weak-weak p q
  compOrder-sound {OLe} {OUn} _ _ = tt
  compOrder-sound {OUn} {_}   _ _ = tt

  @0 minOrder-sound : {a b : Order} {z x : Carrier}
                    → SatOrd a z x → SatOrd b z x → SatOrd (minOrder a b) z x
  minOrder-sound {OLt} {_}   p _ = p
  minOrder-sound {OLe} {OLt} _ q = q
  minOrder-sound {OLe} {OLe} p _ = p
  minOrder-sound {OLe} {OUn} p _ = p
  minOrder-sound {OUn} {OLt} _ q = q
  minOrder-sound {OUn} {OLe} _ q = q
  minOrder-sound {OUn} {OUn} _ _ = tt

  @0 unknownRow-sound : (j ar : Index) (b : Carrier) (v : VecVal)
                      → SatRowFrom j (replicateIdx ar OUn) b v
  unknownRow-sound _ Zero    _ _ = tt
  unknownRow-sound j (Suc n) b v = (tt , unknownRow-sound (Suc j) n b v)

  @0 scaleRow-sound : (j : Index) (c : Order) (r : SizeRow) {z y : Carrier} {v : VecVal}
                    → SatOrd c z y
                    → SatRowFrom j r y v
                    → SatRowFrom j (scaleRow c r) z v
  scaleRow-sound _ _ []       _  _         = tt
  scaleRow-sound j c (o ∷ os) sc (so , sr) =
    (compOrder-sound {c} {o} sc so , scaleRow-sound (Suc j) c os sc sr)

  @0 joinRows-sound : (j : Index) (r1 r2 : SizeRow) {b : Carrier} {v : VecVal}
                    → SatRowFrom j r1 b v
                    → SatRowFrom j r2 b v
                    → SatRowFrom j (joinRows r1 r2) b v
  joinRows-sound _ []       _        _         s2        = s2
  joinRows-sound _ (_ ∷ _)  []       s1        _         = s1
  joinRows-sound j (a ∷ as) (b ∷ bs) (sa , sr1) (sb , sr2) =
    (minOrder-sound {a} {b} sa sb , joinRows-sound (Suc j) as bs sr1 sr2)

  @0 mulRowMat-sound : (ar i : Index) (r2 : SizeRow) (m1 : CallMat) {z : Carrier} {v1 v0 : VecVal}
                     → SatRowFrom i r2 z v1
                     → SatMatFrom i m1 v1 v0
                     → SatRow (mulRowMat ar r2 m1) z v0
  mulRowMat-sound ar _ []       _          _          _          = unknownRow-sound Zero ar _ _
  mulRowMat-sound ar _ (_ ∷ _)  []         _          _          = unknownRow-sound Zero ar _ _
  mulRowMat-sound ar i (c ∷ cs) (r ∷ rows) (sc , scs) (sr , srs) =
    joinRows-sound Zero (scaleRow c r) (mulRowMat ar cs rows)
                   (scaleRow-sound Zero c r sc sr)
                   (mulRowMat-sound ar (Suc i) cs rows scs srs)

  -- | Theorem 2.1 (Soundness of Production Matrix Composition `mulMat`):
  --   If `v1` satisfies `m1` relative to `v0`, and `v2` satisfies `m2` relative to `v1`,
  --   then `v2` satisfies `mulMat ar m2 m1` relative to `v0`!
  @0 mulMatFrom-sound : (ar i : Index) (m2 m1 : CallMat) {v2 v1 v0 : VecVal}
                      → SatMat m1 v1 v0
                      → SatMatFrom i m2 v2 v1
                      → SatMatFrom i (mulMat ar m2 m1) v2 v0
  mulMatFrom-sound _  _ []         _  _  _          = tt
  mulMatFrom-sound ar i (r2 ∷ r2s) m1 s1 (sr , srs) =
    (mulRowMat-sound ar Zero r2 m1 sr s1 , mulMatFrom-sound ar (Suc i) r2s m1 s1 srs)

  @0 mulMat-sound : (ar : Index) (m2 m1 : CallMat) {v2 v1 v0 : VecVal}
                  → SatMat m1 v1 v0
                  → SatMat m2 v2 v1
                  → SatMat (mulMat ar m2 m1) v2 v0
  mulMat-sound ar m2 m1 s1 s2 = mulMatFrom-sound ar Zero m2 m1 s1 s2

  @0 compEdge-sound : (e2 e1 : CallEdge) {v2 v1 v0 : VecVal}
                    → SatMat (callMat e1) v1 v0
                    → SatMat (callMat e2) v2 v1
                    → SatMat (callMat (compEdge e2 e1)) v2 v0
  compEdge-sound e2 e1 s1 s2 = mulMat-sound (callSrcAr e1) (callMat e2) (callMat e1) s1 s2

  -- | Execution trace witnessing measure-vector satisfaction along every edge of a `CallPathAr`.
  data SatCallPath {g : List CallEdge} : {s dst : Nat} {ar : Index} {m : CallMat}
                                       → CallPathAr g s ar dst m → VecVal → VecVal → Set where
    SatCPBase : {e : CallEdge} {inE : InList e g} {v1 v0 : VecVal}
              → SatMat (callMat e) v1 v0
              → SatCallPath (CPABase e inE) v1 v0
    SatCPStep : {s mid dst : Nat} {ar ar2 : Index} {m1 m2 : CallMat}
                {p1 : CallPathAr g s ar mid m1} {p2 : CallPathAr g mid ar2 dst m2}
                {v2 v1 v0 : VecVal}
              → SatCallPath p1 v1 v0
              → SatCallPath p2 v2 v1
              → SatCallPath (CPAStep p1 p2) v2 v0

  -- | Theorem 2.3a (Soundness of Multi-Step Call Path Composition):
  --   If a sequence of runtime calls along a `CallPathAr` satisfies every step's matrix,
  --   the endpoints satisfy the composed path matrix!
  @0 CallPathAr-sound : {g : List CallEdge} {s dst : Nat} {ar : Index} {m : CallMat}
                        {p : CallPathAr g s ar dst m} {vEnd vStart : VecVal}
                      → SatCallPath p vEnd vStart
                      → SatMat m vEnd vStart
  CallPathAr-sound (SatCPBase sat) = sat
  CallPathAr-sound (SatCPStep {ar = ar} {m1 = m1} {m2 = m2} s1 s2) =
    mulMat-sound ar m2 m1 (CallPathAr-sound s1) (CallPathAr-sound s2)

  @0 rowNth-sound : (j k : Index) (r : SizeRow) {b : Carrier} {vec : VecVal}
                  → SatRowFrom j r b vec
                  → SatOrd (rowNth k r) b (vec (addIdx j k))
  rowNth-sound _ _       []       _         = tt
  rowNth-sound j Zero    (o ∷ _)  {vec = vec} (so , _)  =
    transport (λ idx → SatOrd o _ (vec idx)) (sym (addIdx-zero-r j)) so
  rowNth-sound j (Suc k) (_ ∷ os) {vec = vec} (_ , srs) =
    transport (λ idx → SatOrd (rowNth k os) _ (vec idx)) (sym (addIdx-suc-r j k))
              (rowNth-sound (Suc j) k os srs)

  -- | Theorem 2.4 (Fixed Strict Diagonal Witness):
  --   If `hasStrictDiagFrom i m ≡ True`, then there exists a FIXED parameter index `d`
  --   (depending ONLY on `m`, independent of runtime measure vectors!) such that
  --   every pair `(v2, v1)` satisfying `m` strictly decreases at coordinate `d`: `v2 d < v1 d`!
  @0 hasStrictDiagFrom-index :
       (i : Index) (m : CallMat)
     → hasStrictDiagFrom i m ≡ True
     → Σ[ d ∈ Index ] (∀ (v2 v1 : VecVal) → SatMatFrom i m v2 v1 → v2 d ≺ v1 d)
  hasStrictDiagFrom-index i (r ∷ rs) h with orTrue-elim {eqOrder (rowNth i r) OLt} h
  ... | Left eqLt =
    i , (λ v2 v1 (sr , _) →
          transport (λ ord → SatOrd ord (v2 i) (v1 i))
                    (eqOrder-sound eqLt)
                    (rowNth-sound Zero i r sr))
  ... | Right rst =
    let (d , witness) = hasStrictDiagFrom-index (Suc i) rs rst
    in d , (λ v2 v1 (_ , srs) → witness v2 v1 srs)

  @0 hasStrictDiag-index :
       (m : CallMat)
     → hasStrictDiag m ≡ True
     → Σ[ d ∈ Index ] (∀ (v2 v1 : VecVal) → SatMat m v2 v1 → v2 d ≺ v1 d)
  hasStrictDiag-index = hasStrictDiagFrom-index Zero

  -- Pull a strict diagonal back to an arbitrary operational step relation.
  -- Only this proof needs well-foundedness. The composition laws above hold
  -- independently of the choice of execution states.
  @0 strict-access : ∀ {State : Set} (step : State → State → Set) (measure : State → VecVal)
    (m : CallMat) → hasStrictDiag m ≡ True
    → (∀ x y → step x y → SatMat m (measure y) (measure x))
    → ∀ x → Access step x
  strict-access step measure m h realizes x =
    let d , smaller = hasStrictDiag-index m h
    in pullback (λ y → measure y d)
         (λ y z p → smaller (measure z) (measure y) (realizes y z p)) x (well-founded _)

  -- | Corollary 2.5 (Strict Diagonal Irreflexivity):
  --   No measure vector `v` can satisfy a matrix `m` with `hasStrictDiag m ≡ True` with itself!
  @0 hasStrictDiag-irrefl : (m : CallMat) → hasStrictDiag m ≡ True
                          → {v : VecVal} → SatMat m v v → ⊥
  hasStrictDiag-irrefl m h {v} sat =
    let (d , witness) = hasStrictDiag-index m h
    in no-chain (λ _ → v d) (well-founded _) (λ _ → witness v v sat)

  @0 no-inf-descent : (f : Nat → Carrier) → (∀ k → f (suc k) ≺ f k) → ⊥
  no-inf-descent f = no-chain f (well-founded _)

  -- | Theorem 2.6 (Non-Existence of Infinite Call Chains along Strict-Diagonal Matrices):
  --   If `hasStrictDiag m ≡ True`, there cannot exist ANY infinite sequence of measure vectors
  --   `seq : ℕ → VecVal` such that every step satisfies `m`!
  @0 strict-diag-no-inf-chain : (m : CallMat) → hasStrictDiag m ≡ True
                              → (seq : Nat → VecVal)
                              → (∀ k → SatMat m (seq (suc k)) (seq k))
                              → ⊥
  strict-diag-no-inf-chain m h seq chain =
    let (d , witness) = hasStrictDiag-index m h
    in no-inf-descent (λ k → seq k d) (λ k → witness (seq (suc k)) (seq k) (chain k))

  -- | Theorem 2.7 (Main Size-Change Termination Soundness Theorem for `isTerminatingGraph`):
  --   In ANY graph `g` certified by production `isTerminatingGraph g ≡ True`,
  --   NO idempotent self-loop edge `e ∈ g` can EVER admit an infinite call chain of
  --   measure vectors `seq : ℕ → VecVal`!
  @0 terminatingGraph-idempotent-no-inf :
       {g : List CallEdge} {e : CallEdge}
     → isTerminatingGraph g ≡ True
     → InList e g
     → isIdempotentEdge e ≡ True
     → (seq : Nat → VecVal)
     → (∀ k → SatMat (callMat e) (seq (suc k)) (seq k))
     → ⊥
  terminatingGraph-idempotent-no-inf {g} {e} hTerm inE hIdem seq chain =
    strict-diag-no-inf-chain (callMat e) (extract (allBool-sound hTerm inE) hIdem) seq chain
    where
      @0 extract : (not (isIdempotentEdge e) || hasStrictDiag (callMat e)) ≡ True
                 → isIdempotentEdge e ≡ True
                 → hasStrictDiag (callMat e) ≡ True
      extract h1 h2 with isIdempotentEdge e
      ... | True  = h1
      ... | False = ⊥-elim (false≢true h2)

-- Keep the original API definitionally specialized to natural sizes.
open Measures natural public

@0 no-inf-descent-nat : (n : Nat) (f : Nat → Nat)
                      → f zero ≤ℕ n
                      → (∀ k → suc (f (suc k)) ≤ℕ f k)
                      → ⊥
no-inf-descent-nat zero    f h0 step = suc-le-zero (≤ℕ-trans (step zero) h0)
  where
    @0 suc-le-zero : {m : Nat} → suc m ≤ℕ zero → ⊥
    suc-le-zero ()
no-inf-descent-nat (suc n) f h0 step =
  no-inf-descent-nat n (λ k → f (suc k))
                     (≤ℕ-suc-inv (≤ℕ-trans (step zero) h0))
                     (λ k → step (suc k))
