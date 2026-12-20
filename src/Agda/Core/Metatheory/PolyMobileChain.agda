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
open import Agda.Core.Checkers.Converter using (convertType)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk; ConvType-wk)
open import Agda.Core.Metatheory.PolyFamilies using (Residual; more; valid)
open import Agda.Core.Metatheory.PolyImages using (Image; level)
open import Agda.Core.Metatheory.PolyResidual using (Stable; current; apply-stable)
open import Agda.Core.Metatheory.PolyMobility using (stable-app)
open import Agda.Core.Metatheory.PolyLevels using (Binding)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary; factor)
open import Agda.Core.Metatheory.CheckerTransfer using (bind-ok; map-ok)
open import Agda.Core.Metatheory.IntroductionCoverage using (cast)
open import Agda.Core.Metatheory.SimpleAccess using (Input)
import Agda.Core.Metatheory.SimpleValidity as V
import Agda.Core.Metatheory.PolyComputedArguments as A
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.PolyMobileChain
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α
  @0 n : Nat

-- A conversion witness may only become available after the worker
-- runs. Retain the typing under weakening at that point.
@0 Run : Context α → Term α → Type α → Nat → Set
Run Γ u a n = (fl : Fuel) (ρ : TCEnv) → ∀ {r} →
  runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right r →
  fst r ≡ a × (Certified (snd r) × (Mobile Γ u a × Stable Γ a n))

@0 begin-run : Binding Γ u a → Stable Γ a n → Run Γ u a n
begin-run (h , m) p fl ρ eq = let e , c = h fl ρ eq in e , c , m , p

@0 Domain : Context α → Type α → Set
Domain {α} Γ a = ∀ {@0 β} {Δ : Context β} {p : α ⊆ β} →
  CtxWk p Γ Δ → I.Formed Δ (weakenType p a)

private
  @0 domain-at : ∀ {Γ : Context α} {x s q a n} {b : Type (α ▸ x)} →
    Residual Γ (El s (TPi q x a b)) (suc n) → I.Formed Γ a
  domain-at (more _ w _) = w

  @0 convert-mobile : ∀ {Γ : Context α} {u b a} → Mobile Γ u b →
    Γ ⊢ b ≅ᵀ a → Domain Γ a → Mobile Γ u a
  convert-mobile h cv w cw = I.cast (h cw) (ConvType-wk cw cv) (w cw)

@0 Supply : Context α → Term α → Type α → Set
Supply Γ v a = I.Formed Γ a → Domain Γ a → (fl : Fuel) (ρ : TCEnv) → ∀ {d} →
  runTCM (checkTypeF {{fl = fl}} Γ v a) ρ ≡ Right d →
  Certified d × (Mobile Γ v a × Image Γ v a)

@0 computed : A.LevelCheck Γ v → Supply Γ v levelType
computed h _ _ fl ρ eq = let c , m = h fl ρ eq in c , m , level m

@0 ordinary : Input Γ v → Ordinary v → A.Offer Γ v a → Supply Γ v a
ordinary p o arg w k None ρ ()
ordinary {Γ = Γ} {v} {a} p o arg w k (More {{fl}}) ρ eq =
  let c , im = arg w (More {{fl}}) ρ eq
  in bind-ok (runTCM (inferTypeF {{fl = More {{fl}}}} Γ v) ρ)
    {f = λ r → runTCM (checkCoerce Γ v r a) ρ}
    (trans (sym (factor Γ v o fl ρ a)) eq) λ r er ec →
  map-ok (runTCM (convertType Γ (fst r) a) ρ) (TyConv (snd r)) ec λ cv _ _ →
    let _ , _ , m = V.infer-input (More {{fl}}) ρ p er
    in c , convert-mobile m cv k , im

@0 consume : ∀ {Γ : Context α} {x q s u v a n} {b : Type (α ▸ x)} →
  Run Γ u (El s (TPi q x a b)) (suc n) → Supply Γ v a →
  Run Γ (TApp u v) (substTop (singScope Γ) v b) n
consume f arg None ρ ()
consume {Γ = Γ} {x} {q} {s} {u} {v} {a} {b = b} f arg (More {{fl}}) ρ eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (ty , t) with f fl ρ et
...   | refl , ht , m , p with current p
...     | more _ w _ with runTCM (reduceToPi Γ (TPi q x a b) "couldn't reduce term to a pi type") ρ
...       | Left _ = case eq of λ ()
...       | Right (_ , (⟨ _ ⟩ ((_ , _) ⟨ red ⟩))) with ReducesTo-det ReducesTo-refl-Pi red
...         | refl with runTCM (checkTypeF {{fl = fl}} Γ (TPi q x a b) (sortType (piSort (typeSort a) (typeSort b)))) ρ
...           | Left _ = case eq of λ ()
...           | Right _ with runTCM (checkTypeF {{fl = fl}} Γ v a) ρ in ee
...             | Left _ = case eq of λ ()
...             | Right e with eq
...               | refl =
  let he , g , im = arg w (λ cw → domain-at (p cw)) fl ρ ee
      r = apply-stable p im
      cv = CType CSortRefl (CTRedL red CTRefl)
      t′ = TyConv {b = El (piSort (typeSort a) (typeSort b)) (TPi q x a b)} t cv
      n , z = C.join t′ e (cast {t = t} cv (I.formed (t , ht)) ht) he
  in refl , C.attach (TyApp t′ e) (valid (current r)) n z , stable-app r m g , r

-- The inferred type may store a computed level. Use the actual final
-- conversion, even if the inferred type is syntactically different.
@0 as-level : Ordinary u → Run Γ u a n → A.LevelCheck Γ u
as-level _ h None ρ ()
as-level {u = u} {Γ = Γ} o h (More {{fl}}) ρ eq =
  bind-ok (runTCM (inferTypeF {{fl = More {{fl}}}} Γ u) ρ)
    {f = λ r → runTCM (checkCoerce Γ u r levelType) ρ} (trans (sym (factor Γ u o fl ρ levelType)) eq) λ r er ec →
  map-ok (runTCM (convertType Γ (fst r) levelType) ρ) (TyConv (snd r)) ec λ cv _ ed →
    let e , c , m , _ = h (More {{fl}}) ρ er
        g = transport (Mobile Γ u) (sym e) m
    in transport Certified ed (cast {t = snd r} cv level-type c) ,
       convert-mobile g cv (λ _ → level-type)

open import Agda.Core.Metatheory.PolyFamilies using (stop)

@0 successor : A.LevelCheck Γ u → Run Γ (TLSuc u) levelType 0
successor h None ρ ()
successor {Γ = Γ} {u} h (More {{fl}}) ρ eq
  with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ in et
... | Left _ = case eq of λ ()
... | Right t with eq
...   | refl =
  let (n , c) , m = h fl ρ et
  in refl , C.attach (TyLSuc t) level-type n c , (λ cw → I.successor (m cw)) , (λ _ → stop level-type)

@0 maximum′ : A.LevelCheck Γ u → A.LevelCheck Γ v → Run Γ (TLMax u v) levelType 0
maximum′ h k None ρ ()
maximum′ {Γ = Γ} {u} {v} h k (More {{fl}}) ρ eq
  with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ in et
... | Left _ = case eq of λ ()
... | Right t with runTCM (checkTypeF {{fl = fl}} Γ v levelType) ρ in ed
...   | Left _ = case eq of λ ()
...   | Right d with eq
...     | refl =
  let ht , m = h fl ρ et
      hd , r = k fl ρ ed
      n , c = C.join t d ht hd
  in refl , C.attach (TyLMax t d) level-type n c ,
    (λ cw → I.maximum-level (m cw) (r cw)) , (λ _ → stop level-type)

@0 supply-set : ∀ {Γ : Context α} {l a} → A.LevelCheck Γ l → Supply Γ (TSort (STyp l)) a
supply-set h w k None ρ ()
supply-set {Γ = Γ} {l} {a} h w k (More {{fl}}) ρ eq
  with A.offer-set-check h w (More {{fl}}) ρ eq
... | c , im with runTCM (checkTypeF {{fl = fl}} Γ l levelType) ρ in et
...   | Left _ = case eq of λ ()
...   | Right t =
  map-ok (runTCM (convertType Γ (sortType (STyp (TLSuc l))) a) ρ)
    (TyConv (TyType t)) eq λ cv _ _ →
    let _ , m = h fl ρ et
    in c , convert-mobile (λ cw → I.set-at (m cw)) cv k , im
