{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicSubstitution using
  (Formed; formed; zero-level; successor; maximum-level)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntrinsicUniverses
open import Agda.Core.Metatheory.IntroductionCoverage using (pi-formation)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substSort-piSort)
import Agda.Core.Metatheory.LevelFamilies as L
import Agda.Core.Metatheory.PolyFamilies as P
import Agda.Core.Metatheory.TypeReadback as T

module Agda.Core.Metatheory.FamilyUses
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 a : Type α
  @0 n : Nat

-- Any intrinsically formed type also certifies its own sort annotation.
@0 sort-kind : Formed Γ a → Kind Γ (typeSort a)
sort-kind {a = El s t} w = kind-of {s = s} (formed (fst (snd w) , formation {a = El s t} w))

@0 annotation : (s : Sort α) → Kind Γ s → Γ ⊢ⁱ annotationLevel s ∶ levelType
annotation (STyp _) (n , t , h) = t , n , h
annotation (SProp _) (n , t , h) = t , n , h
annotation (SSSet _) (n , t , h) = t , n , h
annotation (SInf _) _ = zero-level
annotation (SPropInf _) _ = zero-level
annotation (SSSetInf _) _ = zero-level

@0 form-pi : ∀ {@0 x} (q : Qty) {b : Type α} {c : Type (α ▸ x)} →
  Formed Γ b → Formed (Γ , x ∶ b) c → Kind Γ (piSort (typeSort b) (typeSort c)) →
  Formed Γ (El (piSort (typeSort b) (typeSort c)) (TPi q x b c))
form-pi {x = x} q {b} {c} dom cod = pi-formation {x = x} q {b} {c}
  (annotation (typeSort b) (sort-kind {a = b} dom))
  (annotation (typeSort c) (sort-kind {a = c} cod))
  (fst (snd dom)) (formation {a = b} dom)
  (fst (snd cod)) (formation {a = c} cod)

-- The substitution need not carry evidence for the entire context.
-- Each level variable asks only for its actual typing at Level.
@0 LevelUses : ∀ {Γ : Context α} → (σ : α ⇒ β) → Context β → ∀ {l} → L.Expr Γ l → Set
LevelUses σ Δ (L.var {i} _) = Δ ⊢ⁱ substTerm σ (TVar i) ∶ levelType
LevelUses σ Δ L.z = ⊤
LevelUses σ Δ (L.up p) = LevelUses σ Δ p
LevelUses σ Δ (L.mx p q) = LevelUses σ Δ p × LevelUses σ Δ q

@0 level : ∀ {Γ : Context α} {Δ : Context β} → (σ : α ⇒ β) → ∀ {l} (p : L.Expr Γ l) → LevelUses σ Δ p →
  Δ ⊢ⁱ substTerm σ l ∶ levelType
level σ (L.var _) h = h
level σ L.z _ = zero-level
level σ (L.up p) h = successor (level σ p h)
level σ (L.mx p q) (h , k) = maximum-level (level σ p h) (level σ q k)

@0 SortUses : ∀ {Γ : Context α} → (σ : α ⇒ β) → Context β → ∀ {s} → L.Universe Γ s → Set
SortUses σ Δ L.large = ⊤
SortUses σ Δ (L.small p) = LevelUses σ Δ p

@0 kind : ∀ {Γ : Context α} {Δ : Context β} → (σ : α ⇒ β) → ∀ {s} (p : L.Universe Γ s) → SortUses σ Δ p →
  Kind Δ (substSort σ s)
kind σ L.large _ = 0 , tt
kind σ (L.small p) h = let d , n , z = level σ p h in n , d , z

-- A reference already carries the sort formation in its certificate.
-- Only this case needs boundary alignment. A product checks the outer
-- sort before entering the extended context for the codomain.
@0 Uses : ∀ {Γ : Context α} {a} → (σ : α ⇒ β) → Context β → P.Poly Γ a n → Set
Uses σ Δ P.lev = ⊤
Uses σ Δ (P.set-at p) = LevelUses σ Δ p
Uses σ Δ (P.ref {l = l} {i} _ _) =
  let v = substTerm σ (TVar i)
      s = STyp (substTerm σ l)
  in T.Aligned (boundary (El s v)) × (Δ ⊢ⁱ v ∶ sortType s)
Uses σ Δ p@(P.arr {x = x} {a = a} d c) =
  SortUses σ Δ (P.sort-of p) × (Uses σ Δ d ×
    Uses (liftBindSubst σ) (Δ , x ∶ substType σ a) c)

@0 instantiate : ∀ {Γ : Context α} {Δ : Context β} {a} → (σ : α ⇒ β) → (p : P.Poly Γ a n) → Uses σ Δ p →
  Formed Δ (substType σ a)
instantiate σ P.lev _ = level-type
instantiate σ (P.set-at p) h = sort-formed {s = STyp _} (kind σ (L.small p) h)
instantiate σ (P.ref {l = l} {i} _ _) (ok , h) =
  T.readback {s = STyp (substTerm σ l)} {u = substTerm σ (TVar i)} ok h
instantiate {Δ = Δ} σ p@(P.arr {x = x} {q} {a = El s t} {b = El k u} d c) (h , hd , hc)
  rewrite substSort-piSort {x = x} σ s k =
  let τ = liftBindSubst {x = x} {y = x} σ
  in form-pi {x = x} q {substType σ (El s t)} {substType τ (El k u)}
    (instantiate σ d hd) (instantiate τ c hc)
    (transport (Kind Δ) (substSort-piSort {x = x} σ s k) (kind σ (P.sort-of p) h))

-- The provider sees only an actual use in its target context. It may
-- return any intrinsic typing proof, including one from a checker run.
@0 Provider : Set
Provider = ∀ {@0 β} (Δ : Context β) (v : Term β) (a : Type β) → Maybe (Δ ⊢ⁱ v ∶ a)

module Search (@0 supply : Provider) where
  @0 levels : ∀ {Γ : Context α} (σ : α ⇒ β) (Δ : Context β) {l} (p : L.Expr Γ l) →
    Maybe (LevelUses σ Δ p)
  levels σ Δ (L.var {i} _) = supply Δ (substTerm σ (TVar i)) levelType
  levels σ Δ L.z = Just tt
  levels σ Δ (L.up p) = levels σ Δ p
  levels σ Δ (L.mx p q) = do
    h ← levels σ Δ p
    k ← levels σ Δ q
    Just (h , k)

  @0 sorts : ∀ {Γ : Context α} (σ : α ⇒ β) (Δ : Context β) {s} (p : L.Universe Γ s) →
    Maybe (SortUses σ Δ p)
  sorts σ Δ L.large = Just tt
  sorts σ Δ (L.small p) = levels σ Δ p

  @0 collect : ∀ {Γ : Context α} {a} (σ : α ⇒ β) (Δ : Context β) (p : P.Poly Γ a n) →
    Maybe (Uses σ Δ p)
  collect σ Δ P.lev = Just tt
  collect σ Δ (P.set-at p) = levels σ Δ p
  collect σ Δ (P.ref {l = l} {i} _ _) = do
    let v = substTerm σ (TVar i)
        s = STyp (substTerm σ l)
    ok ← T.align (boundary (El s v))
    h ← supply Δ v (sortType s)
    Just (ok , h)
  collect σ Δ p@(P.arr {x = x} {a = a} d c) = do
    h ← sorts σ Δ (P.sort-of p)
    hd ← collect σ Δ d
    hc ← collect (liftBindSubst σ) (Δ , x ∶ substType σ a) c
    Just (h , hd , hc)

  @0 close : ∀ {Γ : Context α} {a} (σ : α ⇒ β) (Δ : Context β) → P.Poly Γ a n →
    Maybe (Formed Δ (substType σ a))
  close σ Δ p = do
    h ← collect σ Δ p
    Just (instantiate σ p h)
