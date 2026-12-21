{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-LZero; ReducesTo-refl-LSuc; ReducesTo-refl-LMax)
open import Agda.Core.Metatheory.ReductionSubst using
  (Law; IsStableWHNF; ReducesTo-law; isStableWHNF-subst)
open import Agda.Core.Metatheory.StableConversion using (canonical)
open import Agda.Core.Checkers.Converter using (synEqTerm)

module Agda.Core.Metatheory.LevelCut
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v w : Term α
  @0 i j : Index

-- Atoms can be arbitrary terms. Only reflexivity compares opaque atoms.
data Requirement : Set where
  persistent local-only : Requirement

@0 accepts : Requirement → Term α → Set
accepts persistent v = IsStableWHNF v
accepts local-only _ = ⊤

data Mode (@0 α : Scope Name) : Set where
  plain : Mode α
  reducing : Requirement → Context α → Mode α

-- Composition only needs determinism. Stability is a separate condition
-- for moving a result into another context without replaying a reduction.
computed here-only : Context α → Mode α
computed = reducing persistent
here-only = reducing local-only

private variable
  @0 m : Mode α

data Step {@0 α : Scope Name} : Mode α → Term α → Term α → Set where
  reduce-step : ∀ {Γ : Context α} {P : Requirement} {u v} → ReducesTo Γ u v → accepts P v →
    Step (reducing P Γ) u v

data By {@0 α : Scope Name} (m : Mode α) : Term α → Index → Term α → Set where
  ident : By m u Zero u
  bottom : By m TLZero Zero v
  riseL : By m u (Suc i) v → By m (TLSuc u) i v
  riseR : By m u i v → By m u i (TLSuc v)
  both : By m u i v → By m u (Suc i) (TLSuc v)
  split : By m u i w → By m v i w → By m (TLMax u v) i w
  max₁ : By m u i v → By m u i (TLMax v w)
  max₂ : By m u i w → By m u i (TLMax v w)

  redL : Step m u v → By m v i w → By m u i w
  redR : Step m v w → By m u i w → By m u i v

@0 Bound : Term α → Index → Term α → Set
Bound = By plain

@0 lower : By m u (Suc i) v → By m u i v
lower (riseL p) = riseL (lower p)
lower (riseR p) = riseR (lower p)
lower (both p) = riseR p
lower (split p q) = split (lower p) (lower q)
lower (max₁ p) = max₁ (lower p)
lower (max₂ p) = max₂ (lower p)

lower (redL h p) = redL h (lower p)
lower (redR h p) = redR h (lower p)

@0 floor-bound : By m u i v → By m TLZero i v
floor-bound ident = bottom
floor-bound bottom = bottom
floor-bound (riseL p) = lower (floor-bound p)
floor-bound (riseR p) = riseR (floor-bound p)
floor-bound (both p) = both (floor-bound p)
floor-bound (split p q) = floor-bound p
floor-bound (max₁ p) = max₁ (floor-bound p)
floor-bound (max₂ p) = max₂ (floor-bound p)

floor-bound (redL _ p) = floor-bound p
floor-bound (redR h p) = redR h (floor-bound p)

@0 plus : Index → Index → Index
plus Zero j = j
plus (Suc i) j = Suc (plus i j)

@0 plus-unit : ∀ i → plus i Zero ≡ i
plus-unit Zero = refl
plus-unit (Suc i) = cong Suc (plus-unit i)

@0 step-offset : ∀ i j → plus i (Suc j) ≡ Suc (plus i j)
step-offset Zero j = refl
step-offset (Suc i) j = cong Suc (step-offset i j)

-- Eliminate a middle expression without introducing a cut rule.
@0 align : ∀ {z} → v ≡ z → By m u i v → By m z j w → By m u (plus i j) w
align refl (redL h p) q = redL h (align refl p q)
align refl ident q = q
align refl bottom q = floor-bound q
align refl (riseL p) q = riseL (align refl p q)
align refl (split p r) q = split (align refl p q) (align refl r q)
align {i = i} refl p ident rewrite plus-unit i = p
align refl p (redR h q) = redR h (align refl p q)
align refl p (riseR q) = riseR (align refl p q)
align {i = i} {j = Suc j} refl p (both q) rewrite step-offset i j = both (align refl p q)
align refl p (max₁ q) = max₁ (align refl p q)
align refl p (max₂ q) = max₂ (align refl p q)
align {i = i} {j = j} refl (riseR p) (riseL q) = lower (transport (λ k → By _ _ k _) (step-offset i j) (align refl p q))
align {i = Suc i} {j = j} refl (both p) (riseL q) = transport (λ k → By _ _ k _) (step-offset i j) (align refl p q)
align refl (max₁ p) (split q _) = align refl p q
align refl (max₂ p) (split _ q) = align refl p q

-- When both derivations expose the middle term, determinism aligns
-- their reducts. A visible level constructor is already in weak head form.
align refl (redR (reduce-step h _) p) (redL (reduce-step k _) q)
  = align (ReducesTo-det h k) p q
align refl (redR (reduce-step h _) p) bottom = align (ReducesTo-det h ReducesTo-refl-LZero) p bottom
align refl (redR (reduce-step h _) p) (riseL q) = align (ReducesTo-det h ReducesTo-refl-LSuc) p (riseL q)
align refl (redR (reduce-step h _) p) (split q r) = align (ReducesTo-det h ReducesTo-refl-LMax) p (split q r)
align refl (riseR p) (redL (reduce-step h _) q) = align (ReducesTo-det ReducesTo-refl-LSuc h) (riseR p) q
align refl (both p) (redL (reduce-step h _) q) = align (ReducesTo-det ReducesTo-refl-LSuc h) (both p) q
align refl (max₁ p) (redL (reduce-step h _) q) = align (ReducesTo-det ReducesTo-refl-LMax h) (max₁ p) q
align refl (max₂ p) (redL (reduce-step h _) q) = align (ReducesTo-det ReducesTo-refl-LMax h) (max₂ p) q

@0 compose-bound : By m u i v → By m v j w → By m u (plus i j) w
compose-bound = align refl

private variable
  @0 s t r : Sort α

data SortBy {@0 α : Scope Name} (m : Mode α) : Sort α → Sort α → Set where
  exact : SortBy m s s
  typ : By m u Zero v → By m v Zero u → SortBy m (STyp u) (STyp v)
  prop : By m u Zero v → By m v Zero u → SortBy m (SProp u) (SProp v)
  sset : By m u Zero v → By m v Zero u → SortBy m (SSSet u) (SSSet v)

@0 flip-sort : SortBy m s t → SortBy m t s
flip-sort exact = exact
flip-sort (typ p q) = typ q p
flip-sort (prop p q) = prop q p
flip-sort (sset p q) = sset q p

@0 compose-sort : SortBy m s t → SortBy m t r → SortBy m s r
compose-sort exact q = q
compose-sort p exact = p
compose-sort (typ p q) (typ h k) = typ (compose-bound p h) (compose-bound k q)
compose-sort (prop p q) (prop h k) = prop (compose-bound p h) (compose-bound k q)
compose-sort (sset p q) (sset h k) = sset (compose-bound p h) (compose-bound k q)
@0 Related : Sort α → Sort α → Set
Related = SortBy plain

module Output {@0 α} {m : Mode α} {Γ : Context α}
  (@0 forget : ∀ {u v} → Step m u v → ReducesTo Γ u v) where
  private variable
    @0 x y : Term α
    @0 l k : Sort α
  @0 emit : By m x i y → Γ ⊢ x +[ i ]≤ˡ y
  emit ident = LLRefl
  emit bottom = LLZero
  emit (riseL p) = LLSucL (emit p)
  emit (riseR p) = LLSucR (emit p)
  emit (both p) = LLSucBoth (emit p)
  emit (split p q) = LLMaxL (emit p) (emit q)
  emit (max₁ p) = LLMaxR1 (emit p)
  emit (max₂ p) = LLMaxR2 (emit p)
  emit (redL h p) = LLRedL (forget h) (emit p)
  emit (redR h p) = LLRedR (forget h) (emit p)

  @0 emit-sort : SortBy m l k → Γ ⊢ l ≅ˢ k
  emit-sort exact = CSortRefl
  emit-sort (typ p q) = CSortTyp (emit p) (emit q)
  emit-sort (prop p q) = CSortProp (emit p) (emit q)
  emit-sort (sset p q) = CSortSSet (emit p) (emit q)

module PlainOut {@0 α} {Γ : Context α} = Output {m = plain} {Γ} (λ ())
open PlainOut public

@0 forget-step : ∀ {P : Requirement} {Γ : Context α} {u v} → Step (reducing P Γ) u v → ReducesTo Γ u v
forget-step (reduce-step h _) = h

module ComputedOut {@0 α} {Γ : Context α} = Output {m = computed Γ} {Γ} forget-step
open ComputedOut public renaming (emit to emit-computed; emit-sort to emit-computed-sort)

module Map {@0 α β} {m : Mode α} {n : Mode β} (σ : α ⇒ β)
  (@0 push : ∀ {u v} → Step m u v → Step n (substTerm σ u) (substTerm σ v)) where
  @0 subst-bound : {u v : Term α} → By m u i v → By n (substTerm σ u) i (substTerm σ v)
  subst-bound ident = ident
  subst-bound bottom = bottom
  subst-bound (riseL p) = riseL (subst-bound p)
  subst-bound (riseR p) = riseR (subst-bound p)
  subst-bound (both p) = both (subst-bound p)
  subst-bound (split p q) = split (subst-bound p) (subst-bound q)
  subst-bound (max₁ p) = max₁ (subst-bound p)
  subst-bound (max₂ p) = max₂ (subst-bound p)
  subst-bound (redL h p) = redL (push h) (subst-bound p)
  subst-bound (redR h p) = redR (push h) (subst-bound p)

  @0 subst-related : {s t : Sort α} → SortBy m s t → SortBy n (substSort σ s) (substSort σ t)
  subst-related exact = exact
  subst-related (typ p q) = typ (subst-bound p) (subst-bound q)
  subst-related (prop p q) = prop (subst-bound p) (subst-bound q)
  subst-related (sset p q) = sset (subst-bound p) (subst-bound q)

@0 subst-bound : (σ : α ⇒ β) {u v : Term α} → Bound u i v → Bound (substTerm σ u) i (substTerm σ v)
subst-bound σ = Map.subst-bound σ (λ ())

@0 subst-related : (σ : α ⇒ β) {s t : Sort α} → Related s t → Related (substSort σ s) (substSort σ t)
subst-related σ = Map.subst-related σ (λ ())

@0 move-step : ∀ {σ : α ⇒ β} {Γ Δ u v} → Law σ Γ Δ → Step (computed Γ) u v →
  Step (computed Δ) (substTerm σ u) (substTerm σ v)
move-step {σ = σ} {v = v} law (reduce-step h k) =
  reduce-step (ReducesTo-law law h k) (isStableWHNF-subst σ v k)

@0 move-sort : ∀ {σ : α ⇒ β} {Γ Δ s t} → Law σ Γ Δ → SortBy (computed Γ) s t →
  SortBy (computed Δ) (substSort σ s) (substSort σ t)
move-sort {σ = σ} law = Map.subst-related σ (move-step law)

module Read {@0 α} {Γ : Context α} {m : Mode α}
  (@0 accept : ∀ {u v} → ReducesTo Γ u v → Maybe (Step m u v)) where
  private variable
    @0 x y : Term α
    @0 l k : Sort α
  @0 inspect : Γ ⊢ x +[ i ]≤ˡ y → Maybe (By m x i y)
  inspect LLRefl = Just ident
  inspect LLZero = Just bottom
  inspect (LLSucL p) = riseL <$> inspect p
  inspect (LLSucR p) = riseR <$> inspect p
  inspect (LLSucBoth p) = both <$> inspect p
  inspect (LLMaxL p q) = do
    l ← inspect p
    k ← inspect q
    Just (split l k)
  inspect (LLMaxR1 p) = max₁ <$> inspect p
  inspect (LLMaxR2 p) = max₂ <$> inspect p
  inspect {x = u} (LLRedL {u' = t} h p) with accept h
  ... | Just k = redL k <$> inspect p
  ... | Nothing = do
    Erased refl ← synEqTerm u t
    inspect p
  inspect {y = v} (LLRedR {v' = t} h p) with accept h
  ... | Just k = redR k <$> inspect p
  ... | Nothing = do
    Erased refl ← synEqTerm v t
    inspect p
  inspect {x = u} {y = v} (LLNeu _) = do
    Erased refl ← synEqTerm u v
    Just ident
  @0 read-sort : Γ ⊢ l ≅ˢ k → Maybe (SortBy m l k)
  read-sort CSortRefl = Just exact
  read-sort (CSortInf _ _ refl) = Just exact
  read-sort (CSortPropInf _ _ refl) = Just exact
  read-sort (CSortSSetInf _ _ refl) = Just exact
  read-sort (CSortTyp p q) = do
    l ← inspect p
    k ← inspect q
    Just (typ l k)
  read-sort (CSortProp p q) = do
    l ← inspect p
    k ← inspect q
    Just (prop l k)
  read-sort (CSortSSet p q) = do
    l ← inspect p
    k ← inspect q
    Just (sset l k)

module PlainRead {@0 α} {Γ : Context α} = Read {Γ = Γ} {plain} (λ _ → Nothing)
open PlainRead public

@0 accept-step : ReducesTo Γ u v → Maybe (Step (computed Γ) u v)
accept-step {v = v} h = reduce-step h <$> canonical v

module ComputedRead {@0 α} {Γ : Context α} = Read {Γ = Γ} {computed Γ} accept-step
open ComputedRead public renaming (inspect to inspect-computed; read-sort to read-computed-sort)

-- Ordinary reduction witnesses suffice after the last substitution.
module LocalOut {@0 α} {Γ : Context α} = Output {m = here-only Γ} {Γ} forget-step
open LocalOut public renaming (emit to emit-local; emit-sort to emit-local-sort)

module LocalRead {@0 α} {Γ : Context α} =
  Read {Γ = Γ} {here-only Γ} (λ h → Just (reduce-step h tt))
open LocalRead public renaming (inspect to inspect-local; read-sort to read-local-sort)
