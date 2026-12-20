{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination using (idxToNat)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreMetatheory
open import Agda.Core.Metatheory.OptimizePassesCorrectness using
  (_≤ℕ_; z≤n; s≤s; ≤ℕ-trans; ≤ℕ-refl)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-LZero; ReducesTo-refl-LMax; ReducesTo-refl-LSuc)
open import Agda.Core.Metatheory.LevelComparison
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Checkers.Converter using (checkLevelLeqF; convertTermCheck)
open import Agda.Core.Metatheory.ConversionArguments using (Argument; levels; arg-ok)
import Agda.Core.Metatheory.SymbolicLevels as S

module Agda.Core.Metatheory.OpenLevels
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 x : NameIn α

-- Restrict atoms to free variables. evalLevel assigns the same value to
-- unrelated opaque definitions, so semantic completeness would fail there.
data Expr (Γ : Context α) : Term α → Set where
  var : ∀ {x} → lookupLet Γ (proj₂ x) ≡ Nothing → Expr Γ (TVar x)
  base : Expr Γ TLZero
  rise : ∀ {u} → Expr Γ u → Expr Γ (TLSuc u)
  join : ∀ {u v} → Expr Γ u → Expr Γ v → Expr Γ (TLMax u v)

@0 symbolic : Expr Γ u → S.Symbolic Γ u
symbolic (var e) = S.atom (CNVar e)
symbolic base = S.base
symbolic (rise a) = S.rise (symbolic a)
symbolic (join a b) = S.join (symbolic a) (symbolic b)

opaque
  unfolding ScopeThings
  @0 zeros : Index → Nat
  zeros _ = zero

  @0 number : NameIn α → Index
  number (⟨ _ ⟩ (i ⟨ _ ⟩)) = i

  @0 spike : Index → Nat → Index → Nat
  spike Zero h Zero = h
  spike Zero h (Suc _) = zero
  spike (Suc _) h Zero = zero
  spike (Suc i) h (Suc j) = spike i h j

  @0 own : ∀ i h → spike i h i ≡ h
  own Zero h = refl
  own (Suc i) h = own i h

  @0 other : ∀ {α} (x y : NameIn α) → (x ≡ y → ⊥) → ∀ h → spike (number x) h (number y) ≡ zero
  other (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) neq h = case neq refl of λ ()
  other (⟨ _ ⟩ (Zero ⟨ _ ⟩)) (⟨ _ ⟩ (Suc _ ⟨ _ ⟩)) _ _ = refl
  other (⟨ _ ⟩ (Suc _ ⟨ _ ⟩)) (⟨ _ ⟩ (Zero ⟨ _ ⟩)) _ _ = refl
  other (⟨ x ⟩ (Suc i ⟨ IsSuc p ⟩)) (⟨ y ⟩ (Suc j ⟨ IsSuc q ⟩)) neq h =
    other (⟨ x ⟩ (i ⟨ p ⟩)) (⟨ y ⟩ (j ⟨ q ⟩)) (λ where refl → neq refl) h

  @0 lower : (k : Index) → Expr Γ v →
    Either (Path Γ TLZero k v) (suc (evalLevel v zeros) ≤ℕ idxToNat k)
  lower Zero (var e) = Left (at-var (S.fixed (S.atom (CNVar e))))
  lower (Suc k) (var {⟨ _ ⟩ (_ ⟨ _ ⟩)} e) = Right (s≤s z≤n)
  lower Zero base = Left (at-zero ReducesTo-refl-LZero)
  lower (Suc k) base = Right (s≤s z≤n)
  lower Zero (rise b) = Left (at-suc ReducesTo-refl-LSuc)
  lower (Suc k) (rise b) with lower k b
  ... | Left p = Left (consume ReducesTo-refl-LSuc p)
  ... | Right p = Right (s≤s p)
  lower k (join b c) with lower k b | lower k c
  ... | Left p | _ = Left (left-max ReducesTo-refl-LMax p)
  ... | Right _ | Left q = Left (right-max ReducesTo-refl-LMax q)
  ... | Right p | Right q = Right (≤ℕ-max-lub p q)

  -- If no occurrence supplies k successors, a large value h at x
  -- forces the right side strictly below h + k. At offset zero the
  -- stronger invariant says the variable is absent altogether.
  @0 le-add : ∀ a b → a ≤ℕ (a + b)
  le-add zero b = z≤n
  le-add (suc a) b = s≤s (le-add a b)

  @0 limit : Index → Nat → Nat → Nat
  limit Zero h n = n
  limit (Suc k) h n = h + idxToNat k

  @0 search : ∀ {α} {Γ : Context α} {v} (x : NameIn α) → lookupLet Γ (proj₂ x) ≡ Nothing →
    (k : Index) → Expr Γ v → ∀ h → suc (evalLevel v zeros) ≤ℕ h →
    Either (Path Γ (TVar x) k v) (evalLevel v (spike (number x) h) ≤ℕ limit k h (evalLevel v zeros))
  search x e Zero (var {y} f) h bound with decNamesIn x y
  ... | True ⟨ refl ⟩ = Left (at-self (S.fixed (S.atom (CNVar f))) f)
  ... | False ⟨ neq ⟩ = Right (transport (_≤ℕ zero) (sym (other x y neq h)) z≤n)
  search x e (Suc k) (var {y} f) h bound with decNamesIn x y
  ... | True ⟨ refl ⟩ rewrite own (number x) h = Right (le-add h (idxToNat k))
  ... | False ⟨ neq ⟩ rewrite other x y neq h = Right z≤n
  search x e Zero base h bound = Right z≤n
  search x e (Suc k) base h bound = Right z≤n
  search x e Zero (rise b) h bound with search x e Zero b h (≤ℕ-suc-l-drop bound)
  ... | Left p = Left (under-suc ReducesTo-refl-LSuc p)
  ... | Right p = Right (s≤s p)
  search x e (Suc Zero) (rise b) h bound with search x e Zero b h (≤ℕ-suc-l-drop bound)
  ... | Left p = Left (consume-var ReducesTo-refl-LSuc p)
  ... | Right p rewrite natAdd-zero-r h = Right (≤ℕ-trans (s≤s p) (≤ℕ-suc-l-drop bound))
  search x e (Suc (Suc k)) (rise b) h bound with search x e (Suc k) b h (≤ℕ-suc-l-drop bound)
  ... | Left p = Left (consume-var ReducesTo-refl-LSuc p)
  ... | Right p rewrite natAdd-suc-r h (idxToNat k) = Right (s≤s p)
  search x e k (join {u} {v} b c) h bound
    with search x e k b h (≤ℕ-trans (s≤s (≤ℕ-max-l (evalLevel u zeros) (evalLevel v zeros))) bound)
       | search x e k c h (≤ℕ-trans (s≤s (≤ℕ-max-r (evalLevel u zeros) (evalLevel v zeros))) bound)
  ... | Left p | _ = Left (left-max ReducesTo-refl-LMax p)
  ... | Right _ | Left q = Left (right-max ReducesTo-refl-LMax q)
  ... | Right p | Right q with k
  ...   | Zero = Right (≤ℕ-max-lub (≤ℕ-trans p (≤ℕ-max-l _ _)) (≤ℕ-trans q (≤ℕ-max-r _ _)))
  ...   | Suc _ = Right (≤ℕ-max-lub p q)

-- A failed comparison exhibits one assignment that falsifies it.
@0 Counter : Term α → Index → Term α → Set
Counter u k v = Σ[ ρ ∈ (Index → Nat) ] suc (evalLevel v ρ) ≤ℕ (evalLevel u ρ + idxToNat k)

opaque
  unfolding ScopeThings zeros number spike limit
  @0 decide : (k : Index) → Expr Γ u → Expr Γ v →
    Either (Below Γ u k v) (Counter u k v)
  decide k base b with lower k b
  ... | Left p = Left (bottom ReducesTo-refl-LZero p)
  ... | Right bad = Right (zeros , bad)
  decide {v = v} k (var {x} no) b with search x no k b (suc (evalLevel v zeros)) ≤ℕ-refl
  ... | Left p = Left (free (S.fixed (S.atom (CNVar no))) p)
  ... | Right bad = Right (spike (number x) h , bound)
    where
    h : Nat
    h = suc (evalLevel v zeros)
    bound : suc (evalLevel v (spike (number x) h)) ≤ℕ (evalLevel (TVar x) (spike (number x) h) + idxToNat k)
    bound rewrite own (number x) h = finish k bad
      where
      finish : ∀ j → evalLevel v (spike (number x) h) ≤ℕ limit j h (evalLevel v zeros) →
        suc (evalLevel v (spike (number x) h)) ≤ℕ (h + idxToNat j)
      finish Zero p rewrite natAdd-zero-r h = s≤s p
      finish (Suc j) p rewrite natAdd-suc-r h (idxToNat j) = s≤s p
  decide k (rise {u} a) b with decide (Suc k) a b
  ... | Left p = Left (successor ReducesTo-refl-LSuc p)
  ... | Right (ρ , bad) rewrite natAdd-suc-r (evalLevel u ρ) (idxToNat k) = Right (ρ , bad)
  decide k (join {u} {v} a b) c with decide k a c | decide k b c
  ... | Left p | Left q = Left (maximum-of ReducesTo-refl-LMax p q)
  ... | Right (ρ , bad) | _ = Right (ρ , ≤ℕ-trans bad
    (≤ℕ-add-l (idxToNat k) (≤ℕ-max-l (evalLevel u ρ) (evalLevel v ρ))))
  ... | Left _ | Right (ρ , bad) = Right (ρ , ≤ℕ-trans bad
    (≤ℕ-add-l (idxToNat k) (≤ℕ-max-r (evalLevel u ρ) (evalLevel v ρ))))

@0 refute : ∀ {k} → Expr Γ u → Expr Γ v → Counter u k v → Γ ⊢ u +[ k ]≤ˡ v → ⊥
refute a b (ρ , bad) d = ≤ℕ-irrefl-suc (≤ℕ-trans bad (S.sound (symbolic a) (symbolic b) d ρ))

@0 complete : ∀ {k} → Expr Γ u → Expr Γ v →
  (∀ ρ → (evalLevel u ρ + idxToNat k) ≤ℕ evalLevel v ρ) → Below Γ u k v
complete {k = k} a b valid with decide k a b
... | Left p = p
... | Right (ρ , bad) = case ≤ℕ-irrefl-suc (≤ℕ-trans bad (valid ρ)) of λ ()

@0 checks : ∀ {k} (rs : Singleton sig) → Expr Γ u → Expr Γ v → Γ ⊢ u +[ k ]≤ˡ v →
  EventuallyOkGen rs (λ fl → checkLevelLeqF {{fl = fl}} Γ u k v)
checks {Γ = Γ} rs a b d = below-ok rs Γ (complete a b (S.sound (symbolic a) (symbolic b) d))

@0 compare-levels : Expr Γ u → Expr Γ v →
  Either (Argument Γ u v levelType) (Γ ⊢ u ≅ v ∶ levelType → ⊥)
compare-levels {u = u} {v = v} a b with decide Zero a b | decide Zero b a
... | Left p | Left q = Left (levels p q)
... | Right (ρ , bad) | _ = Right λ d → ≤ℕ-irrefl-suc
  (transport (suc (evalLevel v ρ) ≤ℕ_) (trans (natAdd-zero-r (evalLevel u ρ)) (S.conversion (symbolic a) (symbolic b) d ρ)) bad)
... | Left _ | Right (ρ , bad) = Right λ d → ≤ℕ-irrefl-suc
  (transport (suc (evalLevel u ρ) ≤ℕ_) (trans (natAdd-zero-r (evalLevel v ρ)) (sym (S.conversion (symbolic a) (symbolic b) d ρ))) bad)

@0 convert : (rs : Singleton sig) → Expr Γ u → Expr Γ v → Γ ⊢ u ≅ v ∶ levelType →
  EventuallyOkGen rs (λ fl → convertTermCheck {{fl = fl}} Γ u v levelType)
convert {Γ = Γ} rs a b d with compare-levels a b
... | Left p = arg-ok rs Γ p
... | Right no = case no d of λ ()
