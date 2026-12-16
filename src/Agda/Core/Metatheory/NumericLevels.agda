{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Metatheory.CheckerCompleteness

open import Agda.Core.Metatheory.ConversionReduction
open import Agda.Core.Metatheory.LevelComparison
open import Agda.Core.Metatheory.ConversionArguments using (Argument; levels; arg-ok)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-LZero; ReducesTo-refl-LMax; ReducesTo-refl-LSuc)

module Agda.Core.Metatheory.NumericLevels
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 i j k : Index

-- Compute the value of a finite level independently of the converter.
data Numeric (Γ : Context α) : Term α → Set where
  base : ∀ {u} → ReducesTo Γ u TLZero → Numeric Γ u
  rise : ∀ {u t} → ReducesTo Γ u (TLSuc t) → Numeric Γ t → Numeric Γ u
  join : ∀ {u l r} → ReducesTo Γ u (TLMax l r) → Numeric Γ l → Numeric Γ r → Numeric Γ u

@0 larger : Index → Index → Index
larger Zero j = j
larger (Suc i) Zero = Suc i
larger (Suc i) (Suc j) = Suc (larger i j)

@0 height : Numeric Γ u → Index
height (base _) = Zero
height (rise _ t) = Suc (height t)
height (join _ l r) = larger (height l) (height r)

data Fits : Index → Index → Set where
  least : ∀ {j} → Fits Zero j
  more : ∀ {i j} → Fits i j → Fits (Suc i) (Suc j)

@0 self : ∀ i → Fits i i
self Zero = least
self (Suc i) = more (self i)

@0 through : Fits i j → Fits j k → Fits i k
through least _ = least
through (more p) (more q) = more (through p q)

@0 left-bound : ∀ i j → Fits i (larger i j)
left-bound Zero j = least
left-bound (Suc i) Zero = self (Suc i)
left-bound (Suc i) (Suc j) = more (left-bound i j)

@0 right-bound : ∀ i j → Fits j (larger i j)
right-bound Zero j = self j
right-bound (Suc i) Zero = least
right-bound (Suc i) (Suc j) = more (right-bound i j)

@0 choose : ∀ i j → Fits k (larger i j) → Either (Fits k i) (Fits k j)
choose Zero j p = Right p
choose (Suc i) Zero p = Left p
choose (Suc i) (Suc j) least = Left least
choose (Suc i) (Suc j) (more p) with choose i j p
... | Left q = Left (more q)
... | Right q = Right (more q)

@0 reaches : (t : Numeric Γ v) → Fits k (height t) → Reaches Γ k v
reaches (base p) least = at-zero p
reaches (rise p t) least = at-suc p
reaches (rise p t) (more q) = consume p (reaches t q)
reaches (join p l r) q with choose (height l) (height r) q
... | Left h = left-max p (reaches l h)
... | Right h = right-max p (reaches r h)

-- The checker pushes successors on the left into its offset.
@0 offset : Index → Index → Index
offset Zero k = k
offset (Suc i) k = offset i (Suc k)

@0 weakening : Fits i j → ∀ k → Fits (offset i k) (offset j k)
weakening {j = Zero} least k = self k
weakening {j = Suc j} least k = through (advance k) (weakening {j = j} least (Suc k))
  where
    advance : ∀ k → Fits k (Suc k)
    advance Zero = least
    advance (Suc k) = more (advance k)
weakening (more p) k = weakening p (Suc k)

@0 below : (l : Numeric Γ u) (r : Numeric Γ v) (k : Index)
  → Fits (offset (height l) k) (height r) → Below Γ u k v
below (base p) r k h = bottom p (reaches r h)
below (rise p l) r k h = successor p (below l r (Suc k) h)
below (join p a b) r k h = maximum-of p
  (below a r k (through (weakening (left-bound (height a) (height b)) k) h))
  (below b r k (through (weakening (right-bound (height a) (height b)) k) h))

@0 offset-suc : ∀ i k → offset i (Suc k) ≡ Suc (offset i k)
offset-suc Zero k = refl
offset-suc (Suc i) k = offset-suc i (Suc k)

@0 offset-zero : ∀ i → offset i Zero ≡ i
offset-zero Zero = refl
offset-zero (Suc i) = trans (offset-suc i Zero) (cong Suc (offset-zero i))

@0 inequality : (l : Numeric Γ u) (r : Numeric Γ v) → Fits (height l) (height r) → Below Γ u Zero v
inequality l r h = below l r Zero (transport (λ i → Fits i (height r)) (sym (offset-zero (height l))) h)

@0 compare-levels : (l : Numeric Γ u) (r : Numeric Γ v)
  → height l ≡ height r → Argument Γ u v levelType
compare-levels l r eq = levels
  (inequality l r (transport (Fits (height l)) eq (self (height l))))
  (inequality r l (transport (Fits (height r)) (sym eq) (self (height r))))

@0 complete : (rs : Singleton sig) (l : Numeric Γ u) (r : Numeric Γ v) → height l ≡ height r
  → EventuallyOkGen rs (λ fl → convertTermCheck {{fl = fl}} Γ u v levelType)
complete {Γ = Γ} rs l r eq = arg-ok rs Γ (compare-levels l r eq)

open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.NeutralReduction using (neutral)

-- Heights are independent of reduction witnesses and of their fuel.
@0 unique : (l r : Numeric Γ u) → height l ≡ height r
unique (base _) (base _) = refl
unique (base p) (rise q _) with ReducesTo-det p q
... | ()
unique (base p) (join q _ _) with ReducesTo-det p q
... | ()
unique (rise p _) (base q) with ReducesTo-det p q
... | ()
unique (rise p a) (rise q b) with ReducesTo-det p q
... | refl = cong Suc (unique a b)
unique (rise p _) (join q _ _) with ReducesTo-det p q
... | ()
unique (join p _ _) (base q) with ReducesTo-det p q
... | ()
unique (join p _ _) (rise q _) with ReducesTo-det p q
... | ()
unique (join p a b) (join q c d) with ReducesTo-det p q
... | refl = trans (cong (λ i → larger i (height b)) (unique a c))
                   (cong (larger (height c)) (unique b d))

@0 reduce-height : (l : Numeric Γ u) → ReducesTo Γ u v
  → Σ[ r ∈ Numeric Γ v ] height l ≡ height r
reduce-height (base p) q with ReducesTo-det p q
... | refl = base ReducesTo-refl-LZero , refl
reduce-height (rise p a) q with ReducesTo-det p q
... | refl = rise ReducesTo-refl-LSuc a , refl
reduce-height (join p a b) q with ReducesTo-det p q
... | refl = join ReducesTo-refl-LMax a b , refl

@0 predecessor : (l : Numeric Γ (TLSuc u)) → Σ[ a ∈ Numeric Γ u ] height l ≡ Suc (height a)
predecessor (base p) with ReducesTo-det p ReducesTo-refl-LSuc
... | ()
predecessor (rise p a) with ReducesTo-det p ReducesTo-refl-LSuc
... | refl = a , refl
predecessor (join p _ _) with ReducesTo-det p ReducesTo-refl-LSuc
... | ()

@0 split-max : (l : Numeric Γ (TLMax u v)) → Σ[ a ∈ Numeric Γ u ] Σ[ b ∈ Numeric Γ v ]
  height l ≡ larger (height a) (height b)
split-max (base p) with ReducesTo-det p ReducesTo-refl-LMax
... | ()
split-max (rise p _) with ReducesTo-det p ReducesTo-refl-LMax
... | ()
split-max (join p a b) with ReducesTo-det p ReducesTo-refl-LMax
... | refl = a , b , refl

@0 not-neutral : ∀ {Γ : Context α} {u v a} → Γ ⊢ u ~ v ∶ a → Numeric Γ v → ⊥
not-neutral n (base p) with ReducesTo-det p (neutral n)
... | refl = case n of λ ()
not-neutral n (rise p _) with ReducesTo-det p (neutral n)
... | refl = case n of λ ()
not-neutral n (join p _ _) with ReducesTo-det p (neutral n)
... | refl = case n of λ ()

@0 lift-right : Fits i j → Fits i (Suc j)
lift-right least = least
lift-right (more p) = more (lift-right p)

@0 bound-max : ∀ i j k m → Fits (offset i k) m → Fits (offset j k) m → Fits (offset (larger i j) k) m
bound-max Zero j k m p q = q
bound-max (Suc i) Zero k m p q = p
bound-max (Suc i) (Suc j) k m p q = bound-max i j (Suc k) m p q

@0 sound : Γ ⊢ u +[ k ]≤ˡ v → (l : Numeric Γ u) (r : Numeric Γ v)
  → Fits (offset (height l) k) (height r)
sound LLRefl l r rewrite offset-zero (height l) | unique l r = self (height r)
sound LLZero l r rewrite unique l (base ReducesTo-refl-LZero) = least
sound (LLSucL d) l r with predecessor l
... | a , e rewrite e = sound d a r
sound (LLSucR d) l r with predecessor r
... | b , e rewrite e = lift-right (sound d l b)
sound (LLSucBoth {ik = k} d) l r with predecessor r
... | b , e rewrite e | offset-suc (height l) k = more (sound d l b)
sound (LLMaxL {ik = k} d e) l r with split-max l
... | a , b , h rewrite h = bound-max (height a) (height b) k (height r) (sound d a r) (sound e b r)
sound (LLMaxR1 d) l r with split-max r
... | a , b , h rewrite h = through (sound d l a) (left-bound (height a) (height b))
sound (LLMaxR2 d) l r with split-max r
... | a , b , h rewrite h = through (sound d l b) (right-bound (height a) (height b))
sound (LLRedL p d) l r with reduce-height l p
... | a , h rewrite h = sound d a r
sound (LLRedR p d) l r with reduce-height r p
... | b , h rewrite h = sound d l b
sound (LLNeu n) l r = case not-neutral n r of λ ()

-- Declarative inequalities in the numeric fragment always yield
-- successful runs. The reflexive shortcut is allowed at any node.
@0 leq-complete : (rs : Singleton sig) (l : Numeric Γ u) (r : Numeric Γ v)
  → Γ ⊢ u +[ k ]≤ˡ v
  → EventuallyOkGen rs (λ fl → checkLevelLeqF {{fl = fl}} Γ u k v)
leq-complete {Γ = Γ} {k = k} rs l r d = below-ok rs Γ (below l r k (sound d l r))

@0 impossible : ∀ i → Fits (Suc i) i → ⊥
impossible (Suc i) (more h) = impossible i h

@0 no-cycle : Numeric Γ u → Γ ⊢ TLSuc u +[ Zero ]≤ˡ u → ⊥
no-cycle t d = impossible (height t)
  (transport (λ i → Fits i (height t)) (offset-zero (Suc (height t)))
    (sound d (rise ReducesTo-refl-LSuc t) t))

@0 antisymmetric : Fits i j → Fits j i → i ≡ j
antisymmetric least least = refl
antisymmetric (more p) (more q) = cong Suc (antisymmetric p q)

@0 equal-height : (l : Numeric Γ u) (r : Numeric Γ v)
  → Γ ⊢ u +[ Zero ]≤ˡ v → Γ ⊢ v +[ Zero ]≤ˡ u → height l ≡ height r
equal-height l r p q = antisymmetric
  (transport (λ i → Fits i (height r)) (offset-zero (height l)) (sound p l r))
  (transport (λ i → Fits i (height l)) (offset-zero (height r)) (sound q r l))

open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Level)

@0 conversion-sound : Γ ⊢ u ≅ v ∶ levelType → (l : Numeric Γ u) (r : Numeric Γ v) → height l ≡ height r
conversion-sound CRefl l r = unique l r
conversion-sound (CPropIrrel ()) l r
conversion-sound (CTyRed p d) l r with ReducesTo-det ReducesTo-refl-Level p
... | refl = conversion-sound d l r
conversion-sound (CRedL p d) l r with reduce-height l p
... | t , h = trans h (conversion-sound d t r)
conversion-sound (CRedR p d) l r with reduce-height r p
... | t , h = trans (conversion-sound d l t) (sym h)
conversion-sound (CLevel p q) l r = equal-height l r p q
conversion-sound (CNeu n) l r = case not-neutral n r of λ ()

@0 conversion-complete : (rs : Singleton sig) (l : Numeric Γ u) (r : Numeric Γ v)
  → Γ ⊢ u ≅ v ∶ levelType
  → EventuallyOkGen rs (λ fl → convertTermCheck {{fl = fl}} Γ u v levelType)
conversion-complete rs l r d = complete rs l r (conversion-sound d l r)

@0 different : (l : Numeric Γ u) (r : Numeric Γ v)
  → (height l ≡ height r → ⊥) → ∀ env fl
  → TCMOk env (convertTermCheck {{fl = fl}} Γ u v levelType) → ⊥
different l r neq env fl (cv , _) = neq (conversion-sound cv l r)
