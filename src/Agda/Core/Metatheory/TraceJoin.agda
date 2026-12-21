{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substType-id)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-weaken-drop)
open import Agda.Core.Metatheory.ReductionSubst using (Law)
open import Agda.Core.Metatheory.IntrinsicLets using (define-law)
open import Agda.Core.Metatheory.IntrinsicApplication using (direct)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-stuck-refl)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-idem)
open import Agda.Core.Metatheory.ReductionSubst using (ReducesTo-law; isStableWHNF-stuck; isStableWHNF-subst)
open import Agda.Core.Metatheory.StableConversion using (Join; same; common; reverse-join; canonical; same-head; TypeEq; typed; symmetric; transitive)
open import Agda.Core.Metatheory.CheckerAgreement using (Trace; one; under)
open import Agda.Core.Checkers.Converter using (synEqSort)
open import Agda.Core.Checkers.TypeCheck using (inferType; checkType)
open import Agda.Core.Metatheory.Regularity using (check-valid; infer-valid)
import Agda.Core.Metatheory.CrossFuelAgreement as X

open import Agda.Core.Metatheory.DependentTransport using (same-type)
module Agda.Core.Metatheory.TraceJoin
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v w : Term α
  @0 a b c : Type α

-- Reduction already ends in weak head normal form. Any further
-- reduction of its result can only return that same result.
@0 prepend : ReducesTo Γ u v → Join Γ v w → Maybe (Join Γ u w)
prepend {Γ = Γ} {v = v} r same = do
  h ← canonical v
  Just (common r (ReducesTo-stuck-refl (λ s → isStableWHNF-stuck Γ s {EnvNil} {v} h)) h)
prepend r (common p q h) = Just (common (transport (ReducesTo _ _) (ReducesTo-idem r p) r) q h)

@0 read : Γ ⊢ u ≅ᵀᵐ v → Maybe (Join Γ u v)
read CTRefl = Just same
read (CTRedL r p) = do
  j ← read p
  prepend r j
read (CTRedR r p) = do
  j ← read p
  reverse-join <$> prepend r (reverse-join j)
read {u = u@(TPi _ _ _ _)} {v@(TPi _ _ _ _)} _ = do
  Erased refl ← same-type (El levelSort u) (El levelSort v)
  Just same
read {u = u} {v} _ = do
  Erased refl ← same-head u v
  Just same

@0 Pair : Context α → Type α → Type α → Set
Pair Γ a b = typeSort a ≡ typeSort b × Join Γ (unType a) (unType b)

@0 leaf : Γ ⊢ a ≅ᵀ b → Maybe (Pair Γ a b)
leaf CTypeRefl = Just (refl , same)
leaf (CType CSortRefl p) = do
  j ← read p
  Just (refl , j)
leaf {a = a} {b} (CType _ p) = do
  Erased refl ← synEqSort (typeSort a) (typeSort b)
  j ← read p
  Just (refl , j)

@0 map-join : ∀ {σ : α ⇒ β} {Γ Δ u v} → Law σ Γ Δ → Join Γ u v →
  Join Δ (substTerm σ u) (substTerm σ v)
map-join h same = same
map-join {σ = σ} h (common {w = w} p q k) =
  common (ReducesTo-law h p k) (ReducesTo-law h q k) (isStableWHNF-subst σ w k)

@0 image : ∀ {σ : α ⇒ β} {Γ Δ a b} → Law σ Γ Δ → Pair Γ a b →
  Pair Δ (substType σ a) (substType σ b)
image {σ = σ} {a = El _ _} {El _ _} h (refl , j) = refl , map-join {σ = σ} h j

@0 follow : ∀ {σ : α ⇒ β} {Γ Δ ρ u a b} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → Law σ Γ Δ → Trace ρ d e → Maybe (Pair Δ (substType σ a) (substType σ b))
follow {σ = σ} {a = a} {b} h (one {cv = cv} _ _) = image {σ = σ} {a = a} {b} h <$> leaf cv
follow {σ = σ} {Γ} {Δ} h (under {x = x} {u} {a} {b} {c = c} _ _ tr _) = do
  j ← follow (define-law {x = x} {σ} {Γ} {Δ} {a} {u} h) tr
  Just (transport (λ l → Pair Δ l (substType σ b)) (sym (direct {x = x} σ (singScope Γ) u c))
    (transport (Pair Δ (substType (σ ▹ x ↦ substTerm σ u) c))
      (substType-weaken-drop {x = x} σ (substTerm σ u) b) j))

@0 assemble : WfType Γ a → WfType Γ b → Pair Γ a b → TypeEq Γ a b
assemble {a = El _ _} {b = El _ _} l r (refl , j) = typed l r j

-- Use public formation evidence at the endpoints. No typing evidence
-- for the intermediate reduct is needed.
@0 recover : ∀ {ρ} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} →
  WfType Γ a → WfType Γ b → Trace ρ d e → Maybe (TypeEq Γ a b)
recover {Γ = Γ} {a = a} {b} l r tr = do
  j ← follow law tr
  Just (assemble l r (transport (λ t → Pair Γ t b) (substType-id s a)
    (transport (Pair Γ (substType (idSubst s) a)) (substType-id s b) j)))
  where
  s = singScope Γ
  @0 law : Law (idSubst s) Γ Γ
  law {w} k v eq = Right (k , substTerm-id s (TVar (⟨ w ⟩ k)) ,
    trans eq (cong Just (sym (substTerm-id s v))))

@0 infer-check : ∀ (ρ τ : TCEnv) (Γ : Context α) (u : Term α) {r b} {e : Γ ⊢ u ∶ b}
  → runTCM (inferType Γ u) ρ ≡ Right r
  → runTCM (checkType Γ u b) τ ≡ Right e
  → Maybe (TypeEq Γ (fst r) b)
infer-check ρ τ Γ u {r} {b} {e} i j =
  let _ , _ , tr = X.explain ρ τ Γ u i j
  in recover (infer-valid {env = ρ} {d = snd r} i) (check-valid {env = τ} {d = e} j) tr

-- Both checks can use different environments and fuel. Transitivity
-- is applied only to typed joins, never to arbitrary raw conversions.
@0 check-check : ∀ (ρ τ υ : TCEnv) (Γ : Context α) (u : Term α)
  {r b c} {e : Γ ⊢ u ∶ b} {f : Γ ⊢ u ∶ c}
  → runTCM (inferType Γ u) ρ ≡ Right r
  → runTCM (checkType Γ u b) τ ≡ Right e
  → runTCM (checkType Γ u c) υ ≡ Right f
  → Maybe (TypeEq Γ b c)
check-check ρ τ υ Γ u i j k = do
  l ← infer-check ρ τ Γ u i j
  r ← infer-check ρ υ Γ u i k
  Just (transitive (symmetric l) r)
