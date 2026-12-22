{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicApplication using (Site; argument; binding; Family; at-identity)
open import Agda.Core.Metatheory.IntrinsicSubstitution using
  (ContextOK; Formed; zero-level; successor; maximum-level)
open import Agda.Core.Metatheory.IntrinsicUniverses using (Kind; level-type; sort-formed)
open import Agda.Core.Metatheory.ComputedSyntax using (same-sort; same-type)
import Agda.Core.Metatheory.TypeReadback as T
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substType-id)
import Agda.Core.Metatheory.FamilyUses as U
import Agda.Core.Metatheory.OpenFormation as O
import Agda.Core.Metatheory.MobileImages as B
import Agda.Core.Metatheory.DerivationMobility as D
import Agda.Core.Metatheory.MobileContext as E
import Agda.Core.Metatheory.MobileFormation as MF
import Agda.Core.Metatheory.BodyFamilies as BF
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-weaken-drop; subst-sortType)
import Agda.Core.Metatheory.LevelFamilies as L
import Agda.Core.Metatheory.PolyFamilies as P
import Agda.Core.Metatheory.PolyImages as M
import Agda.Core.Metatheory.PolyRecognition as R

module Agda.Core.Metatheory.ResultFormation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 x : Name
  @0 Γ : Context α
  @0 a : Type α
  @0 v : Term α

-- Only the argument's actual intrinsic typing will be available when
-- rebuilding the parent. There is no assumption of stability of v.
@0 Result : (Γ : Context α) → Type α → Term α → Type (α ▸ x) → Set
Result {x = x} Γ a v c = Γ ⊢ⁱ v ∶ a → Formed Γ (substTop {t = Type} {x = x} (singScope Γ) v c)

@0 via-family : ∀ {Ξ} {c : Type (α ▸ x)} → Site Γ x a v Ξ →
  ContextOK Γ → Family Ξ c → Result Γ a v c
via-family {c = c} site ok fam = at-identity {c = c} site ok fam

-- A polymorphic family may mention the image under more binders.
-- In that case the image itself must be available under weakening.
@0 via-image : ∀ {Ξ n} {c : Type (α ▸ x)} → Site Γ x a v Ξ →
  P.Poly Ξ c n → M.Image Γ v a → Result Γ a v c
via-image {x = x} {Γ = Γ} {a} {v} {Ξ} site p im _ =
  let σ = idSubst (singScope Γ)
      value = transport (M.Image Γ v) (sym (substType-id (singScope Γ) a)) im
      env = M.extend {Γ = Γ} {a = a} {x = x} {σ = σ} (M.identity Γ) value
  in case site of λ where
    argument → P.formed {σ = σ ▹ x ↦ v} env p
    binding → P.formed {σ = σ ▹ x ↦ v} env p

@0 supply : U.Provider
supply Δ v a = do
  _ , m ← R.argument Δ v a
  Just (B.now m)

module Selected = U.Search supply

private
  -- For a level expression with no further binders we can avoid the
  -- weakening requirement altogether, even for an arbitrary computation.
  opaque
    unfolding ScopeThings
    @0 older : ∀ {i} → L.Slot Γ i → Γ ⊢ⁱ
      substTerm (idSubst (singScope Γ) ▹ x ↦ v)
        (weakenTerm (subBindDrop subRefl) (TVar i)) ∶ levelType
    older {Γ = Γ} {x = x} {v = v} {i} h
      rewrite substTerm-weaken-drop {x = x} (idSubst (singScope Γ)) v (TVar i)
        | substTerm-id (singScope Γ) (TVar i) = L.typed (L.var h)

    @0 slot : ∀ {Ξ i} → Site Γ x a v Ξ → Γ ⊢ⁱ v ∶ a → L.Slot Ξ i →
      Γ ⊢ⁱ substTerm (idSubst (singScope Γ) ▹ x ↦ v) (TVar i) ∶ levelType
    slot argument d L.top = d
    slot binding d L.local = d
    slot {x = x} {v = v} argument d (L.skip h) = older {x = x} {v = v} h
    slot {x = x} {v = v} binding d (L.skip-let h) = older {x = x} {v = v} h

  @0 level : ∀ {Ξ l} → Site Γ x a v Ξ → Γ ⊢ⁱ v ∶ a → L.Expr Ξ l →
    Γ ⊢ⁱ substTerm (idSubst (singScope Γ) ▹ x ↦ v) l ∶ levelType
  level site d (L.var p) = slot site d p
  level site d L.z = zero-level
  level site d (L.up p) = successor (level site d p)
  level site d (L.mx p q) = maximum-level (level site d p) (level site d q)

  @0 image : (Γ : Context α) (v : Term α) (a : Type α) → Maybe (M.Image Γ v a)
  image Γ v (El (STyp TLZero) TLevel) = do
    _ , m ← R.argument Γ v levelType
    Just (M.level m)
  image Γ v (El s (TPi _ _ _ _)) = Just (λ _ → (λ ()) , (λ l ()))
  image Γ v (El s (TSort (STyp l))) = do
    Erased refl ← same-sort s (STyp (TLSuc l))
    ok ← T.align (boundary (El (STyp l) v))
    _ , h ← R.argument Γ v (sortType (STyp l))
    Just (T.mobile-image {l = l} {u = v} ok h)
  image _ _ _ = Nothing

  @0 finite : ∀ {Ξ} → Site Γ x a v Ξ → (l : Term (α ▸ x)) →
    Maybe (Γ ⊢ⁱ v ∶ a → Σ[ n ∈ Nat ] LevelTerm n Γ
      (substTerm (idSubst (singScope Γ) ▹ x ↦ v) l))
  finite {Ξ = Ξ} site l = do
    p ← R.expression Ξ l
    Just λ d → let t , n , h = level site d p in n , t , h

  @0 kinds : ∀ {Ξ} → Site Γ x a v Ξ → (s : Sort (α ▸ x)) →
    Maybe (Γ ⊢ⁱ v ∶ a → Kind Γ (substSort (idSubst (singScope Γ) ▹ x ↦ v) s))
  kinds site (STyp l) = finite site l
  kinds site (SProp l) = finite site l
  kinds site (SSSet l) = finite site l
  kinds site (SInf _) = Just (λ _ → 0 , tt)
  kinds site (SPropInf _) = Just (λ _ → 0 , tt)
  kinds site (SSSetInf _) = Just (λ _ → 0 , tt)

  @0 sort-result : ∀ {Ξ} → Site Γ x a v Ξ → (s : Sort (α ▸ x)) →
    Maybe (Result Γ a v (sortType s))
  sort-result {Γ = Γ} {x} {v = v} site s = do
    k ← kinds site s
    let σ = idSubst (singScope Γ) ▹ x ↦ v
    Just λ d → transport (Formed Γ) (sym (subst-sortType σ s))
      (sort-formed {s = substSort σ s} (k d))

  @0 use : ∀ {Ξ n} {c : Type (α ▸ x)} → Site Γ x a v Ξ → P.Poly Ξ c n → Maybe (Result Γ a v c)
  use site P.lev = Just (λ _ → level-type)
  use {x = x} {Γ = Γ} {a = a} {v} site p with image Γ v a
  ... | Just im = Just (via-image site p im)
  ... | Nothing = do
    w ← Selected.close (idSubst (singScope Γ) ▹ x ↦ v) Γ p
    Just (λ _ → w)

  @0 poly : ∀ {Ξ} → Site Γ x a v Ξ → (c : Type (α ▸ x)) → Maybe (Result Γ a v c)
  poly {Ξ = Ξ} site c = do
    _ , p ← R.family Ξ c
    use site p

-- A direct reference to the binder needs only the actual certificate.
-- Compare the assigned type after instantiation, including its sort.
opaque
  unfolding ScopeThings
  @0 bound : ∀ {Ξ} → Site Γ x a v Ξ → (s : Sort (α ▸ x)) (i : NameIn (α ▸ x)) →
    Maybe (Result Γ a v (El s (TVar i)))
  bound {Γ = Γ} {x} {a} {v} site s (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = do
    let k = substSort (idSubst (singScope Γ) ▹ x ↦ v) s
    Erased e ← same-type a (sortType k)
    ok ← T.align (boundary (El k v))
    Just λ d → T.readback {s = k} {u = v} ok (transport (λ b → Γ ⊢ⁱ v ∶ b) e d)
  bound site s _ = Nothing

@0 known : ∀ {Ξ} → Site Γ x a v Ξ → (c : Type (α ▸ x)) → Maybe (Result Γ a v c)
known site (El k (TSort s)) with same-sort k (sucSort s)
... | Just (Erased refl) = sort-result site s
... | Nothing = Nothing
known site c@(El s (TVar i)) with bound site s i
... | Just proof = Just proof
... | Nothing = poly site c
known site c = poly site c

module Open = O.Build supply

opaque
  unfolding ScopeThings
  -- In the original target context the argument premise can discharge
  -- a use directly, even if its computation is outside the recognizer.
  @0 premise : (Γ : Context α) (x : Name) (a : Type α) (v : Term α) →
    O.Resolve (Γ ⊢ⁱ v ∶ a) (idSubst (singScope Γ) ▹ x ↦ v) Γ
  premise Γ x a v (TVar (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩))) b = do
    Erased e ← same-type a b
    Just (transport (λ c → Γ ⊢ⁱ v ∶ c) e)
  premise Γ x a v t b = Open.independent (idSubst (singScope Γ) ▹ x ↦ v) Γ t b

@0 structural : ∀ {Ξ} → Site Γ x a v Ξ → (c : Type (α ▸ x)) → Maybe (Result Γ a v c)
structural {Γ = Γ} {x} {a} {v} site c =
  Open.derive (idSubst (singScope Γ) ▹ x ↦ v) Γ (premise Γ x a v) c

@0 recognize : ∀ {Ξ} → Site Γ x a v Ξ → (c : Type (α ▸ x)) → Maybe (Result Γ a v c)
recognize site c with known site c
... | Just make = Just make
... | Nothing = structural site c

-- Clients with a separate mobility proof can bypass syntactic search.
@0 carried : ∀ {Ξ} → Site Γ x a v Ξ → Mobile Γ v a →
  (c : Type (α ▸ x)) → Maybe (Result Γ a v c)
carried {Γ = Γ} {x} {a} {v} site m c =
  Open.carry (idSubst (singScope Γ) ▹ x ↦ v) Γ
    (B.keep (B.single {Γ = Γ} {x} {v} {a} m)) (premise Γ x a v) c

@0 from-typing : ∀ {Ξ} → Site Γ x a v Ξ → Γ ⊢ v ∶ a →
  (c : Type (α ▸ x)) → Maybe (Result Γ a v c)
from-typing site t c with recognize site c
... | Just make = Just make
... | Nothing = do
  D.witness m ← D.infer t
  carried site m c

-- The validator supplies the actual certified argument later. Recover
-- the family independently of that argument and of the validation depth.
@0 from-premises : ∀ {Ξ} → Site Γ x a v Ξ → Γ ⊢ v ∶ a →
  (c : Type (α ▸ x)) → Maybe (BF.Evidence Ξ c) → Maybe (Result Γ a v c)
from-premises {Γ = Γ} site t c fam with from-typing site t c
... | Just make = Just make
... | Nothing = do
  BF.evidence h ← fam
  e ← MF.entries Γ
  Just (via-family {c = c} site (E.current e) h)
