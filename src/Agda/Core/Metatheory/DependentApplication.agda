{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter using (convertType; reduceToPi)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; Stable; ContextOK; beta; identity)
open import Agda.Core.Metatheory.IntrinsicUniverses using (sort-formed)
open import Agda.Core.Metatheory.IntroductionCoverage using (cast)
open import Agda.Core.Metatheory.CheckerCoverage
open import Agda.Core.Metatheory.CheckerTransfer using (infer-worker; bind-ok; map-ok)
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.DependentApplication
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α

-- Track the inferred type as well as the exact returned tree. This lets
-- the result serve as the head of another application without replay.
@0 Exact : (Γ : Context α) → Term α → Type α → Set
Exact Γ u a = (fl : Fuel) (ρ : TCEnv) → ∀ {r} →
  runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right r → fst r ≡ a × Certified (snd r)

@0 public-result : Exact Γ u a → (ρ : TCEnv) → ∀ {r} →
  runTCM (inferType Γ u) ρ ≡ Right r → fst r ≡ a × Certified (snd r)
public-result {Γ = Γ} {u} h ρ eq = h (tcFuel ρ) ρ (infer-worker {Γ = Γ} {u} ρ eq)

@0 named : ∀ {Γ : Context α} (x : NameIn α) → Formed Γ (lookupVar Γ x) →
  Exact Γ (TVar x) (lookupVar Γ x)
named x w None ρ ()
named x w (More {{fl}}) ρ refl = refl , attach TyTVar w 0 tt

@0 exact-ann : Covered Γ (TAnn u a) → Exact Γ (TAnn u a) a
exact-ann h None ρ ()
exact-ann {Γ = Γ} {u} {a} h (More {{fl}}) ρ eq = same eq , fst h fl ρ eq
  where
  @0 same : ∀ {r} → runTCM (inferTypeF {{fl = More {{fl}}}} Γ (TAnn u a)) ρ ≡ Right r → fst r ≡ a
  same e with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) ρ
  ... | Left _ = case e of λ ()
  ... | Right _ with runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ
  ...   | Left _ = case e of λ ()
  ...   | Right _ with runTCM (checkTypeF {{fl = fl}} Γ u a) ρ
  ...     | Left _ = case e of λ ()
  ...     | Right _ with e
  ...       | refl = refl

@0 application : ∀ {Γ : Context α} {u v s q x a} {b : Type (α ▸ x)} →
  Exact Γ u (El s (TPi q x a b)) → Checks Γ v a →
  (Γ ⊢ⁱ v ∶ a → Formed Γ (substTop (singScope Γ) v b)) →
  Exact Γ (TApp u v) (substTop (singScope Γ) v b)
application f arg result None ρ ()
application {Γ = Γ} {u} {v} {s} {q} {x} {a} {b} f arg result (More {{fl}}) ρ eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (ty , t) with f fl ρ et
...   | refl , ht with runTCM (reduceToPi Γ (TPi q x a b) "couldn't reduce term to a pi type") ρ
...     | Left _ = case eq of λ ()
...     | Right (_ , (⟨ _ ⟩ ((_ , _) ⟨ red ⟩))) with ReducesTo-det ReducesTo-refl-Pi red
...       | refl with runTCM (checkTypeF {{fl = fl}} Γ (TPi q x a b) (sortType s)) ρ
...         | Left _ = case eq of λ ()
...         | Right _ with runTCM (checkTypeF {{fl = fl}} Γ v a) ρ in ee
...           | Left _ = case eq of λ ()
...           | Right e with eq
...             | refl =
  let he = arg fl ρ ee
      cv = CType CSortRefl (CTRedL red CTRefl)
      t′ = TyConv {b = El s (TPi q x a b)} t cv
      n , z = join t′ e (cast {t = t} cv (I.formed (t , ht)) ht) he
  in refl , attach (TyApp t′ e) (result (e , he)) n z

@0 as-term : Exact Γ (TApp u v) a → Covered Γ (TApp u v)
as-term h = (λ fl ρ eq → snd (h (More {{fl}}) ρ eq)) , (λ _ _ _ → refl)

@0 level-family : ∀ {Γ : Context α} {x} {l : Term (α ▸ x)} {v} →
  ContextOK Γ → Stable (Γ , x ∶ levelType) l levelType →
  Γ ⊢ⁱ v ∶ levelType → Formed Γ (substTop (singScope Γ) v (sortType (STyp l)))
level-family {Γ = Γ} {x} {l} {v} ok h t =
  let d , n , p = beta {x = x} {σ = idSubst (singScope Γ)} {Γ} {Γ}
        {levelType} {l} {levelType} {v} (identity Γ ok) t h
  in sort-formed {s = STyp (substTerm (idSubst (singScope Γ) ▹ x ↦ v) l)} (n , d , p)

-- At the exact target the inferred certificate itself supplies formation.
-- No separate successful inference or regularity of conversion is assumed.
@0 check-exact : Exact Γ (TApp u v) a → Checks Γ (TApp u v) a
check-exact h None ρ ()
check-exact {Γ = Γ} {u} {v} {a} h (More {{fl}}) ρ eq =
  bind-ok (runTCM (inferTypeF {{fl = More {{fl}}}} Γ (TApp u v)) ρ)
    {f = λ r → runTCM (checkCoerce Γ (TApp u v) r a) ρ} eq λ r er ec →
  map-ok (runTCM (convertType Γ (fst r) a) ρ) (TyConv (snd r)) ec λ cv _ ed →
    let e , c = h (More {{fl}}) ρ er
        w = transport (Formed Γ) e (I.formed (snd r , c))
    in transport Certified ed (cast {t = snd r} cv w c)
