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
open import Agda.Core.Checkers.Converter using (reduceToPi)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.IntroductionCoverage using (cast)
open import Agda.Core.Metatheory.CheckerCoverage
open import Agda.Core.Metatheory.CheckerTransfer using (infer-worker)
import Agda.Core.Metatheory.IntrinsicSubstitution as I

open import Agda.Core.Metatheory.LevelFamilies using (arrow)
open import Agda.Core.Metatheory.ComputedFamilies using (Residual; initial; advance; valid)
open import Agda.Core.Metatheory.DependentApplication using (Exact; check-exact)
import Agda.Core.Metatheory.LevelSpines as L
import Agda.Core.Metatheory.SimpleValidity as V
import Agda.Core.Metatheory.SimpleFormation as S

module Agda.Core.Metatheory.ComputedSpines
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α

-- The continuation is obtained from the successful worker run. No
-- independent typing or evaluation of the argument is required.
@0 Chain : (Γ : Context α) → Term α → Type α → Set
Chain Γ u a = (fl : Fuel) (ρ : TCEnv) → ∀ {r} →
  runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right r →
  fst r ≡ a × (Certified (snd r) × Residual Γ a)

@0 start : L.Ready Γ u a → Chain Γ u a
start (p , h) fl ρ eq = let e , c = h fl ρ eq in e , c , initial p

@0 exact : Chain Γ u a → Exact Γ u a
exact h fl ρ eq = let e , c , _ = h fl ρ eq in e , c

@0 check : Chain Γ (TApp u v) a → Checks Γ (TApp u v) a
check h = check-exact (exact h)

@0 next : ∀ {Γ : Context α} {x q u v} {b : Type (α ▸ x)} →
  Chain Γ u (arrow q b) → S.Local Γ → S.Fragment v →
  Chain Γ (TApp u v) (substTop (singScope Γ) v b)
next f g arg None ρ ()
next {Γ = Γ} {x} {q} {u} {v} {b} f g arg (More {{fl}}) ρ eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (ty , t) with f fl ρ et
...   | refl , ht , res with runTCM (reduceToPi Γ (TPi q x levelType b) "couldn't reduce term to a pi type") ρ
...     | Left _ = case eq of λ ()
...     | Right (_ , (⟨ _ ⟩ ((_ , _) ⟨ red ⟩))) with ReducesTo-det ReducesTo-refl-Pi red
...       | refl with runTCM (checkTypeF {{fl = fl}} Γ (TPi q x levelType b) (sortType (piSort levelSort (typeSort b)))) ρ
...         | Left _ = case eq of λ ()
...         | Right _ with runTCM (checkTypeF {{fl = fl}} Γ v levelType) ρ in ee
...           | Left _ = case eq of λ ()
...           | Right e with eq
...             | refl =
  let he , m = V.check-mobile fl ρ g arg S.lev ee
      r = advance {v = v} res m
      cv = CType CSortRefl (CTRedL red CTRefl)
      t′ = TyConv {b = El (piSort levelSort (typeSort b)) (TPi q x levelType b)} t cv
      n , z = join t′ e (cast {t = t} cv (I.formed (t , ht)) ht) he
  in refl , attach (TyApp t′ e) (valid r) n z , r
