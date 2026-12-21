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
open import Agda.Core.Checkers.Converter using (convertType)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk; wkVar; ctxWk-let; ConvType-wk)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ctxWk-comp; substType-weaken-drop)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (weakenType-comp; substType-id)
open import Agda.Core.Metatheory.PolyMobileChain using (Run; Domain; Supply; begin-run; as-level)
open import Agda.Core.Metatheory.PolyResidual using (Stable; current)
open import Agda.Core.Metatheory.PolyFamilies using (Residual; valid)
open import Agda.Core.Metatheory.PolyMobility using (stable-let)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile; let-in′)
open import Agda.Core.Metatheory.SimpleFormation using (lev)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.DependentApplication using (named)
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary; factor)
open import Agda.Core.Metatheory.CheckerTransfer using (bind-ok; map-ok)
open import Agda.Core.Metatheory.IntroductionCoverage using (cast)
import Agda.Core.Metatheory.PolyComputedArguments as A
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.PolyRunLet
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u v : Term α
  @0 a b : Type α
  @0 n : Nat

@0 push : ∀ {p : α ⊆ β} → CtxWk p Γ Δ → Stable Γ a n → Stable Δ (weakenType p a) n
push {a = a} {n} {p} cw h {Δ = Θ} {q} dw =
  transport (λ t → Residual Θ t n) (sym (weakenType-comp p q a)) (h (ctxWk-comp cw dw))

@0 variable-run : ∀ {Γ : Context α} {i n} → Stable Γ (lookupVar Γ i) n →
  Run Γ (TVar i) (lookupVar Γ i) n
variable-run {Γ = Γ} {i = i@(⟨ w ⟩ k)} h =
  begin-run (named i (valid (current h)) , m) h
  where
  @0 m : Mobile Γ (TVar i) (lookupVar Γ i)
  m {Δ = Δ} {p} cw =
    let e = wkVar cw k
    in transport (λ a → Δ ⊢ⁱ TVar (⟨ w ⟩ coerce p k) ∶ a) e
      (I.variable-at _ (transport (I.Formed Δ) (sym e) (valid (h cw))))

-- Delay the body proof until the actual binding has been inferred.
@0 let-run : ∀ {Γ : Context α} {x u a i j n} {v : Term (α ▸ x)} {b} →
  Run Γ u a i → (Stable Γ a i → Run (CtxLet Γ x u a) v b j) →
  (Mobile Γ u a → Stable Γ a i → Stable Γ (substTop (singScope Γ) u b) n) →
  Run Γ (TLet x u v) (substTop (singScope Γ) u b) n
let-run h k w None ρ ()
let-run {Γ = Γ} {x} {u} {a} {v = v} h k w (More {{fl}}) ρ eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (b , t) with h fl ρ et
...   | refl , ht , m , p with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) ρ
...     | Left _ = case eq of λ ()
...     | Right _ with runTCM (inferTypeF {{fl = fl}} (CtxLet Γ x u b) v) ρ in ed
...       | Left _ = case eq of λ ()
...       | Right (c , d) with k p fl ρ ed
...         | refl , hd , r , _ with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) (unType c) (sortType (typeSort c))) ρ
...           | Left _ = case eq of λ ()
...           | Right _ with eq
...             | refl =
  let n , z = C.join t d ht hd
      s = w m p
  in refl , C.attach (TyLet t d) (valid (current s)) n z , stable-let s m r , s

@0 let-level : ∀ {Γ : Context α} {x u a n} {v : Term (α ▸ x)} →
  Run Γ u a n → (Stable Γ a n → A.LevelCheck (CtxLet Γ x u a) v) →
  A.LevelCheck Γ (TLet x u v)
let-level h k None ρ ()
let-level {Γ = Γ} {x} {u} {a} {v = v} h k (More {{fl}}) ρ eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (b , t) with h fl ρ et
...   | refl , ht , m , p with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) ρ
...     | Left _ = case eq of λ ()
...     | Right _ with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) v levelType) ρ in ed
...       | Left _ = case eq of λ ()
...       | Right d =
  let hd , r = k p fl ρ ed
      n , z = C.join t d ht hd
      c = C.attach (TyLet t d) level-type n z
  in map-ok (runTCM (convertType Γ levelType levelType) ρ) (TyConv (TyLet t d)) eq λ cv _ e →
    transport Certified e (cast {t = TyLet t d} cv level-type c) , let-in′ lev m r

opaque
  unfolding ScopeThings
  @0 rebound : ∀ {Γ : Context α} {x u a n} →
    Run Γ u a n → Run Γ (TLet x u (TVar (⟨ x ⟩ inHere))) a n
  rebound {Γ = Γ} {x} {u} {a} {n} f =
    let e = trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) u a)
                  (substType-id (singScope Γ) a)
    in transport (λ b → Run Γ (TLet x u (TVar (⟨ x ⟩ inHere))) b n) e
      (let-run f (λ p → variable-run (push (ctxWk-let Γ u a) p))
        (λ _ p → transport (λ b → Stable Γ b n) (sym e) p))

  @0 top : (Γ : Context α) (x : Name) (u : Term α) (a : Type α) (n : Nat) →
    Stable Γ a n → Stable (CtxLet Γ x u a) (lookupVar (CtxLet Γ x u a) (⟨ x ⟩ inHere)) n
  top Γ x u a n = push (ctxWk-let Γ u a)

-- A successful inference of a plain argument supplies its typing at
-- the inferred type. Conversion transports that typing to the domain.
open import Agda.Core.Metatheory.PolyImages using (Image)

@0 convert-run : Ordinary v → A.Plain v → Run Γ v b n → I.Formed Γ a →
  (fl : Fuel) (ρ : TCEnv) → ∀ {d} →
  runTCM (checkTypeF {{fl = fl}} Γ v a) ρ ≡ Right d →
  Certified d × (Image Γ v a × (Domain Γ a → Mobile Γ v a))
convert-run o plain h w None ρ ()
convert-run {v = v} {Γ = Γ} {a = a} o plain h w (More {{fl}}) ρ eq =
  bind-ok (runTCM (inferTypeF {{fl = More {{fl}}}} Γ v) ρ)
    {f = λ r → runTCM (checkCoerce Γ v r a) ρ}
    (trans (sym (factor Γ v o fl ρ a)) eq) λ r er ec →
  map-ok (runTCM (convertType Γ (fst r) a) ρ) (TyConv (snd r)) ec λ cv _ ed →
    let e , c , m , _ = h (More {{fl}}) ρ er
        g = transport (Mobile Γ v) (sym e) m
    in transport Certified ed (cast {t = snd r} cv w c) , A.converted plain g cv ,
       (λ k cw → I.cast (g cw) (ConvType-wk cw cv) (k cw))

@0 run-offer : Ordinary v → A.Plain v → Run Γ v b n → A.Offer Γ v a
run-offer o plain h w fl ρ eq =
  let c , im , _ = convert-run o plain h w fl ρ eq in c , im

@0 run-supply : Ordinary v → A.Plain v → Run Γ v b n → Supply Γ v a
run-supply o plain h w k fl ρ eq =
  let c , im , m = convert-run o plain h w fl ρ eq in c , m k , im
