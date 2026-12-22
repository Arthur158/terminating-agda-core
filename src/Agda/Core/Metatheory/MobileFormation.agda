{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Checkers.Converter using (convertType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.ComputedSyntax using (same-type; same-sort)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; zero-level; successor; maximum-level)
open import Agda.Core.Metatheory.IntrinsicUniverses using (Kind; level-type; sort-formed)
open import Agda.Core.Metatheory.CheckerCoverage using (primitive-type)
open import Agda.Core.Metatheory.ProductFormation using (form-pi)
open import Agda.Core.Metatheory.SimpleWeakening using
  (Mobile; StableType; StableKind; stable; stable-kind; module General)
import Agda.Core.Metatheory.MobileContext as E
open E using (Source; discover; supplied; under)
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

@0 Provider : Set
Provider = ∀ {@0 α} (Γ : Context α) (a : Type α) → Maybe (StableType Γ a)

@0 computed : Provider
computed Γ (El s v) = do
  ok ← align (boundary (El s v))
  _ , m ← argument Γ v (sortType s)
  Just (stable (mobile-formation {s = s} {u = v} ok m))

private
  @0 budget : Nat → Fuel
  budget zero = None
  budget (suc n) = More {{budget n}}

  @0 default-fuel : Fuel
  default-fuel = budget 24

-- The same rule works for a variable used as a type or as a level.
-- Neither the source nor the target is inferred from conversion.
record Lookup (Γ : Context α) (i : NameIn α) (a : Type α) : Set where
  constructor found
  field
    @0 later : Mobile Γ (TVar i) a

@0 lookup-in : Fuel → Provider → (Γ : Context α) → Source Γ → (i : NameIn α) (a : Type α) →
  StableType Γ a → Maybe (Lookup Γ i a)
lookup-in fl prove Γ env i a h
  with runTCM (convertType Γ (lookupVar Γ i) a) (MkTCEnv (sing sig) fl)
... | Left _ = Nothing
... | Right cv = do
  d ← source env
  Just (found (General.cast cv h (General.variable′ i d)))

  where
  @0 source : Source Γ → Maybe (StableType Γ (lookupVar Γ i))
  source discover = prove Γ (lookupVar Γ i)
  source (supplied e) = Just (e i)

@0 lookup-at : Fuel → Provider → (Γ : Context α) (i : NameIn α) (a : Type α) →
  StableType Γ a → Maybe (Lookup Γ i a)
lookup-at fl prove Γ = lookup-in fl prove Γ discover

-- Reuse existing argument proofs for computations at the leaves.
-- Successor and maximum compose their mobile typings directly.
record LevelImage (Γ : Context α) (l : Term α) : Set where
  constructor image
  field
    @0 later : Mobile Γ l levelType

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

module WithFuel (@0 fl : Fuel) where
  @0 level-in : (Γ : Context α) → Source Γ → (l : Term α) → Maybe (LevelImage Γ l)
  level-in Γ env TLZero = Just (image (λ _ → zero-level))
  level-in Γ env (TLSuc l) = do
    image m ← level-in Γ env l
    Just (image (λ cw → successor (m cw)))
  level-in Γ env (TLMax l k) = do
    image m ← level-in Γ env l
    image n ← level-in Γ env k
    Just (image (λ cw → maximum-level (m cw) (n cw)))
  level-in Γ env (TVar i) with argument Γ (TVar i) levelType
  ... | Just (_ , m) = Just (image m)
  ... | Nothing = do
    found m ← lookup-in fl computed Γ env i levelType (stable (λ _ → level-type))
    Just (image m)
  level-in Γ env l = do
    _ , m ← argument Γ l levelType
    Just (image m)

  @0 kinds-in : (Γ : Context α) → Source Γ → (s : Sort α) → Maybe (StableKind Γ s)
  kinds-in Γ env (STyp l) = do
    image m ← level-in Γ env l
    Just (stable-kind λ cw → let t , n , h = m cw in n , t , h)
  kinds-in Γ env (SProp l) = do
    image m ← level-in Γ env l
    Just (stable-kind λ cw → let t , n , h = m cw in n , t , h)
  kinds-in Γ env (SSSet l) = do
    image m ← level-in Γ env l
    Just (stable-kind λ cw → let t , n , h = m cw in n , t , h)
  kinds-in Γ env (SInf _) = Just (stable-kind (λ _ → 0 , tt))
  kinds-in Γ env (SPropInf _) = Just (stable-kind (λ _ → 0 , tt))
  kinds-in Γ env (SSSetInf _) = Just (stable-kind (λ _ → 0 , tt))

  @0 level : (Γ : Context α) (l : Term α) → Maybe (LevelImage Γ l)
  level Γ = level-in Γ discover

  @0 kinds : (Γ : Context α) (s : Sort α) → Maybe (StableKind Γ s)
  kinds Γ = kinds-in Γ discover

  @0 as-type : Provider → (Γ : Context α) → Source Γ → (s : Sort α) (i : NameIn α) →
    Maybe (StableType Γ (El s (TVar i)))
  as-type prove Γ env s i = do
    h ← kinds-in Γ env s
    found m ← lookup-in fl prove Γ env i (sortType s) (sort-code h)
    Just (stable (mobile-formation {s = s} {u = TVar i} tt m))

  -- Keep structural descent independent of the method used to certify
  -- computations at the leaves. Both children use the target telescope.
  module Search (@0 leaf : Provider) where
    @0 fallback : (Γ : Context α) → Source Γ → (s : Sort α) (i : NameIn α) →
      Maybe (StableType Γ (El s (TVar i)))
    fallback Γ discover s i = leaf Γ (El s (TVar i))
    fallback Γ env@(supplied _) s i = as-type computed Γ env s i

    @0 walk : (Γ : Context α) → Source Γ → (a : Type α) → Maybe (StableType Γ a)
    walk Γ env (El s TLevel) = do
      Erased refl ← same-sort s levelSort
      Just (stable (λ _ → level-type))
    walk Γ env (El s (TPrimTy pt)) = do
      Erased refl ← same-sort s levelSort
      Just (stable (λ _ → primitive-type pt))
    walk Γ env (El s (TSort k)) = do
      Erased refl ← same-sort s (sucSort k)
      h ← kinds-in Γ env k
      Just (sort-code h)
    walk Γ env (El s (TVar i)) with same-type (lookupVar Γ i) (sortType s)
    ... | Nothing = fallback Γ env s i
    ... | Just (Erased e) = do
      h ← kinds-in Γ env s
      Just (reference {i = i} e h)
    walk Γ env (El s (TPi q x a b)) = do
      Erased refl ← same-sort s (piSort (typeSort a) (typeSort b))
      h ← walk Γ env a
      g ← walk (Γ , x ∶ a) (under env h) b
      j ← kinds-in Γ env (piSort (typeSort a) (typeSort b))
      Just (arrow {x = x} {q} h g j)
    walk Γ env a = leaf Γ a

    @0 recognize : Provider
    recognize Γ = walk Γ discover

  @0 recover : Provider → Provider
  recover prove Γ (El s (TVar i)) = as-type prove Γ discover s i
  recover _ Γ a = computed Γ a

open WithFuel default-fuel public using (level; level-in; kinds; kinds-in; module Search)

@0 recognize : Provider
recognize = WithFuel.Search.recognize None (λ _ _ → Nothing)

-- Only a non-exact lookup spends a layer. Structural recursion through
-- products does not consume the lookup budget.
@0 search : Nat → Fuel → Provider
search zero fl = WithFuel.Search.recognize fl computed
search (suc n) fl = WithFuel.Search.recognize fl (WithFuel.recover fl (search n fl))

@0 extended : Provider
extended = search 1 default-fuel

@0 with-source : (Γ : Context α) → Source Γ → (a : Type α) → Maybe (StableType Γ a)
with-source Γ discover = extended Γ
with-source Γ env@(supplied _) = Search.walk computed Γ env

-- Search in each declaration's original scope and reuse the prefix
-- when the next declaration mentions an earlier variable.
@0 entries : (Γ : Context α) → Maybe (E.Entries Γ)
entries CtxEmpty = Just E.empty
entries (CtxExtend Γ x a) = do
  e ← entries Γ
  h ← with-source Γ (supplied e) a
  Just (E.extend {x = x} e h)
entries (CtxLet Γ x u a) = do
  e ← entries Γ
  h ← with-source Γ (supplied e) a
  Just (E.declare-let {x = x} {u = u} e h)

@0 resolve : ∀ {Γ : Context α} → Source Γ → Maybe (E.Entries Γ)
resolve (supplied e) = Just e
resolve {Γ = Γ} discover = entries Γ
