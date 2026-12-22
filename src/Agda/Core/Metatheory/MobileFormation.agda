{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.ComputedSyntax using (same-type; same-sort)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; zero-level; successor; maximum-level)
open import Agda.Core.Metatheory.IntrinsicUniverses using (Kind; level-type; sort-formed)
open import Agda.Core.Metatheory.CheckerCoverage using (primitive-type)
open import Agda.Core.Metatheory.ProductFormation using (form-pi)
open import Agda.Core.Metatheory.SimpleWeakening using
  (Mobile; StableType; StableKind; stable; stable-kind; module General)
open StableType
open StableKind
open import Agda.Core.Metatheory.CoreTypingMetatheory using
  (ctxWk-keep-extend; weaken-sortType; weakenSort-piSort)
open import Agda.Core.Metatheory.PolyRecognition using (argument)
open import Agda.Core.Metatheory.TypeReadback using (mobile-formation; align)

module Agda.Core.Metatheory.MobileFormation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name

-- Reuse existing argument proofs for computations at the leaves.
-- Successor and maximum compose their mobile typings directly.
record LevelImage (Γ : Context α) (l : Term α) : Set where
  constructor image
  field
    @0 later : Mobile Γ l levelType

@0 level : (Γ : Context α) (l : Term α) → Maybe (LevelImage Γ l)
level Γ TLZero = Just (image (λ _ → zero-level))
level Γ (TLSuc l) = do
  image m ← level Γ l
  Just (image (λ cw → successor (m cw)))
level Γ (TLMax l k) = do
  image m ← level Γ l
  image n ← level Γ k
  Just (image (λ cw → maximum-level (m cw) (n cw)))
level Γ l = do
  _ , m ← argument Γ l levelType
  Just (image m)

@0 kinds : (Γ : Context α) (s : Sort α) → Maybe (StableKind Γ s)
kinds Γ (STyp l) = do
  image m ← level Γ l
  Just (stable-kind λ cw → let t , n , h = m cw in n , t , h)
kinds Γ (SProp l) = do
  image m ← level Γ l
  Just (stable-kind λ cw → let t , n , h = m cw in n , t , h)
kinds Γ (SSSet l) = do
  image m ← level Γ l
  Just (stable-kind λ cw → let t , n , h = m cw in n , t , h)
kinds Γ (SInf _) = Just (stable-kind (λ _ → 0 , tt))
kinds Γ (SPropInf _) = Just (stable-kind (λ _ → 0 , tt))
kinds Γ (SSSetInf _) = Just (stable-kind (λ _ → 0 , tt))

@0 sort-code : ∀ {Γ : Context α} {s} → StableKind Γ s → StableType Γ (sortType s)
at-type (sort-code {s = s} h) {Δ = Δ} {p} cw =
  transport (Formed Δ) (sym (weaken-sortType p s))
    (sort-formed {s = weakenSort p s} (at-sort h cw))

-- Lookup supplies the type of the variable. The only other premise
-- needed for a variable used as a type is stability of its universe.
@0 reference : ∀ {Γ : Context α} {s i} → lookupVar Γ i ≡ sortType s →
  StableKind Γ s → StableType Γ (El s (TVar i))
reference {Γ = Γ} {s} {i} e h = stable (mobile-formation {s = s} {u = TVar i} tt
  (transport (λ a → Mobile Γ (TVar i) a) e
    (General.variable′ i (transport (StableType Γ) (sym e) (sort-code h)))))

@0 arrow : ∀ {Γ : Context α} {x q a} {b : Type (α ▸ x)} →
  StableType Γ a → StableType (Γ , x ∶ a) b →
  StableKind Γ (piSort (typeSort a) (typeSort b)) →
  StableType Γ (El (piSort (typeSort a) (typeSort b)) (TPi q x a b))
at-type (arrow {x = x} {q} {a = El s t} {b = El k u} h g j) {Δ = Δ} {p} cw
  rewrite weakenSort-piSort {x = x} p s k =
  form-pi {x = x} q {weakenType p (El s t)} {weakenType (subBindKeep p) (El k u)}
    (at-type h cw) (at-type g (ctxWk-keep-extend cw (El s t)))
    (transport (Kind Δ) (weakenSort-piSort {x = x} p s k) (at-sort j cw))

-- Keep structural descent independent of the method used to certify
-- computations at the leaves. Both children use the target telescope.
@0 Provider : Set
Provider = ∀ {@0 α} (Γ : Context α) (a : Type α) → Maybe (StableType Γ a)

module Search (@0 leaf : Provider) where
  @0 recognize : (Γ : Context α) (a : Type α) → Maybe (StableType Γ a)
  recognize Γ (El s TLevel) = do
    Erased refl ← same-sort s levelSort
    Just (stable (λ _ → level-type))
  recognize Γ (El s (TPrimTy pt)) = do
    Erased refl ← same-sort s levelSort
    Just (stable (λ _ → primitive-type pt))
  recognize Γ (El s (TSort k)) = do
    Erased refl ← same-sort s (sucSort k)
    h ← kinds Γ k
    Just (sort-code h)
  recognize Γ (El s (TVar i)) = do
    Erased e ← same-type (lookupVar Γ i) (sortType s)
    h ← kinds Γ s
    Just (reference {i = i} e h)
  recognize Γ (El s (TPi q x a b)) = do
    Erased refl ← same-sort s (piSort (typeSort a) (typeSort b))
    h ← recognize Γ a
    g ← recognize (Γ , x ∶ a) b
    j ← kinds Γ (piSort (typeSort a) (typeSort b))
    Just (arrow {x = x} {q} h g j)
  recognize Γ a = leaf Γ a

@0 recognize : Provider
recognize = Search.recognize (λ _ _ → Nothing)

@0 computed : Provider
computed Γ (El s v) = do
  ok ← align (boundary (El s v))
  _ , m ← argument Γ v (sortType s)
  Just (stable (mobile-formation {s = s} {u = v} ok m))

@0 extended : Provider
extended = Search.recognize computed
