{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.Converter using (synEqTerm)

module Agda.Core.Metatheory.LevelCut
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v w : Term α
  @0 i j : Index

-- Atoms can be arbitrary terms. Only reflexivity compares opaque atoms.
data Bound {@0 α : Scope Name} : Term α → Index → Term α → Set where
  ident : Bound u Zero u
  bottom : Bound TLZero Zero v
  riseL : Bound u (Suc i) v → Bound (TLSuc u) i v
  riseR : Bound u i v → Bound u i (TLSuc v)
  both : Bound u i v → Bound u (Suc i) (TLSuc v)
  split : Bound u i w → Bound v i w → Bound (TLMax u v) i w
  max₁ : Bound u i v → Bound u i (TLMax v w)
  max₂ : Bound u i w → Bound u i (TLMax v w)

@0 lower : Bound u (Suc i) v → Bound u i v
lower (riseL p) = riseL (lower p)
lower (riseR p) = riseR (lower p)
lower (both p) = riseR p
lower (split p q) = split (lower p) (lower q)
lower (max₁ p) = max₁ (lower p)
lower (max₂ p) = max₂ (lower p)

@0 floor-bound : Bound u i v → Bound TLZero i v
floor-bound ident = bottom
floor-bound bottom = bottom
floor-bound (riseL p) = lower (floor-bound p)
floor-bound (riseR p) = riseR (floor-bound p)
floor-bound (both p) = both (floor-bound p)
floor-bound (split p q) = floor-bound p
floor-bound (max₁ p) = max₁ (floor-bound p)
floor-bound (max₂ p) = max₂ (floor-bound p)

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
@0 compose-bound : Bound u i v → Bound v j w → Bound u (plus i j) w
compose-bound ident q = q
compose-bound bottom q = floor-bound q
compose-bound (riseL p) q = riseL (compose-bound p q)
compose-bound (split p r) q = split (compose-bound p q) (compose-bound r q)
compose-bound {i = i} p ident rewrite plus-unit i = p
compose-bound p (riseR q) = riseR (compose-bound p q)
compose-bound {i = i} {j = Suc j} p (both q) rewrite step-offset i j = both (compose-bound p q)
compose-bound p (max₁ q) = max₁ (compose-bound p q)
compose-bound p (max₂ q) = max₂ (compose-bound p q)
compose-bound {i = i} {j = j} (riseR p) (riseL q) = lower (transport (λ k → Bound _ k _) (step-offset i j) (compose-bound p q))
compose-bound {i = Suc i} {j = j} (both p) (riseL q) = transport (λ k → Bound _ k _) (step-offset i j) (compose-bound p q)
compose-bound (max₁ p) (split q _) = compose-bound p q
compose-bound (max₂ p) (split _ q) = compose-bound p q

@0 emit : Bound u i v → Γ ⊢ u +[ i ]≤ˡ v
emit ident = LLRefl
emit bottom = LLZero
emit (riseL p) = LLSucL (emit p)
emit (riseR p) = LLSucR (emit p)
emit (both p) = LLSucBoth (emit p)
emit (split p q) = LLMaxL (emit p) (emit q)
emit (max₁ p) = LLMaxR1 (emit p)
emit (max₂ p) = LLMaxR2 (emit p)

@0 subst-bound : (σ : α ⇒ β) {u v : Term α} → Bound u i v → Bound (substTerm σ u) i (substTerm σ v)
subst-bound σ ident = ident
subst-bound σ bottom = bottom
subst-bound σ (riseL p) = riseL (subst-bound σ p)
subst-bound σ (riseR p) = riseR (subst-bound σ p)
subst-bound σ (both p) = both (subst-bound σ p)
subst-bound σ (split p q) = split (subst-bound σ p) (subst-bound σ q)
subst-bound σ (max₁ p) = max₁ (subst-bound σ p)
subst-bound σ (max₂ p) = max₂ (subst-bound σ p)

-- Drop reduction wrappers only when their endpoints coincide.
@0 inspect : Γ ⊢ u +[ i ]≤ˡ v → Maybe (Bound u i v)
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
inspect {u = u} (LLRedL {u' = t} _ p) = do
  Erased refl ← synEqTerm u t
  inspect p
inspect {v = v} (LLRedR {v' = t} _ p) = do
  Erased refl ← synEqTerm v t
  inspect p
inspect {u = u} {v = v} (LLNeu _) = do
  Erased refl ← synEqTerm u v
  Just ident

private variable
  @0 s t r : Sort α

data Related {@0 α : Scope Name} : Sort α → Sort α → Set where
  exact : Related s s
  typ : Bound u Zero v → Bound v Zero u → Related (STyp u) (STyp v)
  prop : Bound u Zero v → Bound v Zero u → Related (SProp u) (SProp v)
  sset : Bound u Zero v → Bound v Zero u → Related (SSSet u) (SSSet v)

@0 flip-sort : Related s t → Related t s
flip-sort exact = exact
flip-sort (typ p q) = typ q p
flip-sort (prop p q) = prop q p
flip-sort (sset p q) = sset q p

@0 compose-sort : Related s t → Related t r → Related s r
compose-sort exact q = q
compose-sort p exact = p
compose-sort (typ p q) (typ h k) = typ (compose-bound p h) (compose-bound k q)
compose-sort (prop p q) (prop h k) = prop (compose-bound p h) (compose-bound k q)
compose-sort (sset p q) (sset h k) = sset (compose-bound p h) (compose-bound k q)

@0 subst-related : (σ : α ⇒ β) {s t : Sort α} → Related s t → Related (substSort σ s) (substSort σ t)
subst-related σ exact = exact
subst-related σ (typ p q) = typ (subst-bound σ p) (subst-bound σ q)
subst-related σ (prop p q) = prop (subst-bound σ p) (subst-bound σ q)
subst-related σ (sset p q) = sset (subst-bound σ p) (subst-bound σ q)

@0 emit-sort : Related s t → Γ ⊢ s ≅ˢ t
emit-sort exact = CSortRefl
emit-sort (typ p q) = CSortTyp (emit p) (emit q)
emit-sort (prop p q) = CSortProp (emit p) (emit q)
emit-sort (sset p q) = CSortSSet (emit p) (emit q)

@0 read-sort : Γ ⊢ s ≅ˢ t → Maybe (Related s t)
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
