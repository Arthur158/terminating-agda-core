{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.ComputedSyntax using (same-sort; same-type)
open import Agda.Core.Metatheory.IntrinsicSubstitution using
  (Formed; variable-at; zero-level; successor; maximum-level)
open import Agda.Core.Metatheory.IntrinsicUniverses using (Kind; level-type; sort-formed)
open import Agda.Core.Metatheory.CheckerCoverage using (primitive-type)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substSort-piSort; subst-sortType)
open import Agda.Core.Metatheory.FamilyUses using (Provider; form-pi)
import Agda.Core.Metatheory.TypeReadback as T
import Agda.Core.Metatheory.MobileImages as M

module Agda.Core.Metatheory.OpenFormation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 H : Set

-- H is the evidence available when the parent rule is rebuilt. The
-- resolver sees the original occurrence and its required target type.
@0 Resolve : Set → α ⇒ β → Context β → Set
Resolve {α} {β} H σ Δ = (t : Term α) (b : Type β) →
  Maybe (H → Δ ⊢ⁱ substTerm σ t ∶ b)

private
  -- A variable at a known, formed type needs no global context
  -- assumption. Compare the lookup before using the target evidence.
  @0 lookup-at : (Δ : Context β) (i : NameIn β) (b : Type β) →
    lookupVar Δ i ≡ b → Formed Δ b → Δ ⊢ⁱ TVar i ∶ b
  lookup-at Δ i _ refl = variable-at i

  @0 from-lookup : (Δ : Context β) (v : Term β) (b : Type β) →
    Maybe (H → Formed Δ b) → Maybe (H → Δ ⊢ⁱ v ∶ b)
  from-lookup Δ (TVar i) b (Just f) = do
    Erased e ← same-type (lookupVar Δ i) b
    Just λ h → lookup-at Δ i b e (f h)
  from-lookup _ _ _ _ = Nothing

@0 levels : (σ : α ⇒ β) (Δ : Context β) → Resolve H σ Δ → (l : Term α) →
  Maybe (H → Δ ⊢ⁱ substTerm σ l ∶ levelType)
levels σ Δ r TLZero = Just (λ _ → zero-level)
levels σ Δ r (TLSuc l) = do
  f ← levels σ Δ r l
  Just (λ h → successor (f h))
levels σ Δ r (TLMax l k) = do
  f ← levels σ Δ r l
  g ← levels σ Δ r k
  Just (λ h → maximum-level (f h) (g h))
levels σ Δ r t with r t levelType
... | Just f = Just f
... | Nothing = from-lookup Δ (substTerm σ t) levelType (Just (λ _ → level-type))

@0 finite : (σ : α ⇒ β) (Δ : Context β) → Resolve H σ Δ → (l : Term α) →
  Maybe (H → Σ[ n ∈ Nat ] LevelTerm n Δ (substTerm σ l))
finite σ Δ r l with levels σ Δ r l
... | Nothing = Nothing
... | Just f = Just λ h → let t , n , p = f h in n , t , p

@0 kinds : (σ : α ⇒ β) (Δ : Context β) → Resolve H σ Δ → (s : Sort α) →
  Maybe (H → Kind Δ (substSort σ s))
kinds σ Δ r (STyp l) = finite σ Δ r l
kinds σ Δ r (SProp l) = finite σ Δ r l
kinds σ Δ r (SSSet l) = finite σ Δ r l
kinds σ Δ r (SInf _) = Just (λ _ → 0 , tt)
kinds σ Δ r (SPropInf _) = Just (λ _ → 0 , tt)
kinds σ Δ r (SSSetInf _) = Just (λ _ → 0 , tt)

private
  @0 at-sort : (σ : α ⇒ β) (Δ : Context β) → Resolve H σ Δ →
    (t : Term α) (s : Sort α) → Maybe (H → Δ ⊢ⁱ substTerm σ t ∶ sortType (substSort σ s))
  at-sort σ Δ r t s with r t (sortType (substSort σ s))
  ... | Just p = Just p
  ... | Nothing = from-lookup Δ (substTerm σ t) (sortType (substSort σ s)) do
    k ← kinds σ Δ r s
    Just λ h → sort-formed {s = substSort σ s} (k h)

  @0 instantiate-pi : ∀ {@0 x} (σ : α ⇒ β) (Δ : Context β) (q : Qty)
    (a : Type α) (b : Type (α ▸ x)) →
    Kind Δ (substSort σ (piSort (typeSort a) (typeSort b))) →
    Formed Δ (substType σ a) →
    Formed (Δ , x ∶ substType σ a) (substType (liftBindSubst σ) b) →
    Formed Δ (substType σ (El (piSort (typeSort a) (typeSort b)) (TPi q x a b)))
  instantiate-pi {x = x} σ Δ q (El s t) (El k u) l d c
    rewrite substSort-piSort {x = x} σ s k =
    form-pi {x = x} q {substType σ (El s t)}
      {substType (liftBindSubst σ) (El k u)} d c l

module Build (@0 supply : Provider) where
  @0 independent : (σ : α ⇒ β) (Δ : Context β) → Resolve H σ Δ
  independent σ Δ t b = do
    d ← supply Δ (substTerm σ t) b
    Just (λ _ → d)

  -- Only evidence stable under weakening survives a binder.
  @0 resume : (σ : α ⇒ β) (Δ : Context β) → M.Store σ Δ → Resolve H σ Δ
  resume σ Δ M.empty = independent σ Δ
  resume {H = H} σ Δ (M.keep tab) = backed
    where
    @0 backed : Resolve H σ Δ
    backed t b with M.use {σ = σ} tab t b
    ... | Just d = Just (λ _ → d)
    ... | Nothing = independent σ Δ t b

  -- Check stored sorts before instantiation. The substitution laws
  -- then transport those equalities even for computed level images.
  @0 carry : (σ : α ⇒ β) (Δ : Context β) → M.Store σ Δ → Resolve H σ Δ → (a : Type α) →
    Maybe (H → Formed Δ (substType σ a))
  carry σ Δ store r (El s TLevel) = do
    Erased refl ← same-sort s levelSort
    Just (λ _ → level-type)
  carry σ Δ store r (El s (TPrimTy pt)) = do
    Erased refl ← same-sort s levelSort
    Just (λ _ → primitive-type pt)
  carry σ Δ store r (El s (TSort k)) = do
    Erased refl ← same-sort s (sucSort k)
    f ← kinds σ Δ r k
    Just λ h → transport (Formed Δ) (sym (subst-sortType σ k))
      (sort-formed {s = substSort σ k} (f h))
  carry σ Δ store r (El s (TPi q x a b)) = do
    let k = piSort {x = x} (typeSort a) (typeSort b)
    Erased refl ← same-sort s k
    f ← kinds σ Δ r k
    d ← carry σ Δ store r a
    let τ = liftBindSubst {x = x} {y = x} σ
        Θ = Δ , x ∶ substType σ a
    let next = M.under {x = x} σ Δ a store
    c ← carry τ Θ next (resume τ Θ next) b
    Just λ h → instantiate-pi σ Δ q a b (f h) (d h) (c h)
  carry σ Δ store r (El s t) = do
    let k = substSort σ s
    ok ← T.align (boundary (El k (substTerm σ t)))
    p ← at-sort σ Δ r t s
    Just λ h → T.readback {s = k} {u = substTerm σ t} ok (p h)

  @0 derive : (σ : α ⇒ β) (Δ : Context β) → Resolve H σ Δ → (a : Type α) →
    Maybe (H → Formed Δ (substType σ a))
  derive σ Δ = carry σ Δ M.empty
