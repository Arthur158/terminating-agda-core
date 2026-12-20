{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter using (convertType)
open import Agda.Core.Metatheory.CheckerTransfer using (map-ok)
open import Agda.Core.Metatheory.PolyChecking using (Body; shape; intro; synth)
open import Agda.Core.Metatheory.PolyFamilies using (original)
open import Agda.Core.Metatheory.PolyMobility using (mobile)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile; let-in′)
open import Agda.Core.Metatheory.SimpleFormation using (lev)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.DependentApplication using (Exact)
open import Agda.Core.Metatheory.IntroductionCoverage using (cast)
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.CheckerCoverage as C

module Agda.Core.Metatheory.PolyLevels
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α
  @0 n : Nat

-- The binding can have any recognized type. Its inference must recover
-- exactly the context entry used to recognize the body.
@0 Binding : Context α → Term α → Type α → Set
Binding Γ u a = Exact Γ u a × Mobile Γ u a

@0 Calculation : Context α → Term α → Set
Calculation Γ u = Binding Γ u levelType × C.Checks Γ u levelType

@0 bound : Body Γ u a n → Binding Γ u a
bound p = synth p , mobile p

@0 from-body : Body Γ u levelType n → Calculation Γ u
from-body p = bound p , intro p (original (shape p))

private
  @0 ordinary : Binding Γ u levelType → C.Coerces Γ u → Calculation Γ u
  ordinary b co = b , C.check-at ((λ fl ρ eq → snd (fst b (More {{fl}}) ρ eq)) , co) level-type

  @0 base : Exact Γ TLZero levelType
  base None ρ ()
  base (More {{fl}}) ρ refl = refl , C.attach TyLZero level-type 0 tt

  @0 rise : C.Checks Γ u levelType → Exact Γ (TLSuc u) levelType
  rise h None ρ ()
  rise {Γ = Γ} {u} h (More {{fl}}) ρ eq
    with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ in et
  ... | Left _ = case eq of λ ()
  ... | Right t with eq
  ...   | refl = let n , c = h fl ρ et in refl , C.attach (TyLSuc t) level-type n c

  @0 both : C.Checks Γ u levelType → C.Checks Γ v levelType → Exact Γ (TLMax u v) levelType
  both h k None ρ ()
  both {Γ = Γ} {u} {v} h k (More {{fl}}) ρ eq
    with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ in et
  ... | Left _ = case eq of λ ()
  ... | Right t with runTCM (checkTypeF {{fl = fl}} Γ v levelType) ρ in ed
  ...   | Left _ = case eq of λ ()
  ...   | Right d with eq
  ...     | refl =
    let n , c = C.join t d (h fl ρ et) (k fl ρ ed)
    in refl , C.attach (TyLMax t d) level-type n c

open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substType-id)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-weaken-drop)

-- Inference needs formation of the result after it leaves the binder.
@0 infer-let : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} →
  ∀ {b} → Exact Γ u a → Exact (CtxLet Γ x u a) v b →
  I.Formed Γ (substTop (singScope Γ) u b) →
  Exact Γ (TLet x u v) (substTop (singScope Γ) u b)
infer-let h k w None ρ ()
infer-let {Γ = Γ} {x} {u} {a} {v} h k w (More {{fl}}) ρ eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (b , t) with h fl ρ et
...   | refl , ht with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) ρ
...     | Left _ = case eq of λ ()
...     | Right _ with runTCM (inferTypeF {{fl = fl}} (CtxLet Γ x u b) v) ρ in ed
...       | Left _ = case eq of λ ()
...       | Right (c , d) with k fl ρ ed
...         | refl , hd with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) (unType c) (sortType (typeSort c))) ρ
...           | Left _ = case eq of λ ()
...           | Right _ with eq
...             | refl = let n , r = C.join t d ht hd in refl , C.attach (TyLet t d) w n r

-- Checking pushes the target underneath the binder before conversion.
@0 check-let : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} →
  ∀ {b} → Exact Γ u a → C.Checks (CtxLet Γ x u a) v (weakenType (subBindDrop subRefl) b) →
  I.Formed Γ b → C.Checks Γ (TLet x u v) b
check-let h k w None ρ ()
check-let {Γ = Γ} {x} {u} {a} {v} {target} h k w (More {{fl}}) ρ eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (b , t) with h fl ρ et
...   | refl , ht with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) ρ
...     | Left _ = case eq of λ ()
...     | Right _ with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) target)) ρ in ed
...       | Left _ = case eq of λ ()
...       | Right d =
  let n , r = C.join t d ht (k fl ρ ed)
      e = trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) u target)
                (substType-id (singScope Γ) target)
      c = C.attach (TyLet t d) (transport (I.Formed Γ) (sym e) w) n r
  in map-ok (runTCM (convertType Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) target)) target) ρ) (TyConv (TyLet t d)) eq λ cv _ e →
    transport Certified e (cast {t = TyLet t d} cv w c)

@0 zero′ : Calculation Γ TLZero
zero′ = ordinary (base , λ _ → I.zero-level) (λ _ _ _ → refl)

@0 up : Calculation Γ u → Calculation Γ (TLSuc u)
up ((_ , m) , h) = ordinary (rise h , λ cw → I.successor (m cw)) (λ _ _ _ → refl)

@0 maximum′ : Calculation Γ u → Calculation Γ v → Calculation Γ (TLMax u v)
maximum′ ((_ , m) , h) ((_ , n) , k) =
  ordinary (both h k , λ cw → I.maximum-level (m cw) (n cw)) (λ _ _ _ → refl)

@0 let-level : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} →
  Binding Γ u a → Calculation (CtxLet Γ x u a) v → Calculation Γ (TLet x u v)
let-level (h , m) ((k , n) , c) = (infer-let h k level-type , let-in′ lev m n) , check-let h c level-type

open import Agda.Core.Metatheory.PolyMobility using (mobile-app; mobile-let)
open import Agda.Core.Metatheory.PolyFamilies using (Poly)
open import Agda.Core.Metatheory.DependentApplication using (application; check-exact)

@0 Argument : Context α → Term α → Type α → Set
Argument Γ v a = C.Checks Γ v a × Mobile Γ v a

@0 bind-app : ∀ {Γ : Context α} {x q s a u v n} {b : Type (α ▸ x)} →
  Binding Γ u (El s (TPi q x a b)) → Argument Γ v a →
  Poly Γ (substTop (singScope Γ) v b) n → Binding Γ (TApp u v) (substTop (singScope Γ) v b)
bind-app (f , m) (g , r) p = application f g (λ _ → original p) , mobile-app p m r

@0 bind-let : ∀ {Γ : Context α} {x u a n} {v : Term (α ▸ x)} {b} →
  Binding Γ u a → Binding (CtxLet Γ x u a) v b →
  Poly Γ (substTop (singScope Γ) u b) n → Binding Γ (TLet x u v) (substTop (singScope Γ) u b)
bind-let (f , m) (g , r) p = infer-let f g (original p) , mobile-let p m r

@0 app-level : Binding Γ (TApp u v) levelType → Calculation Γ (TApp u v)
app-level h = h , check-exact (fst h)

-- Checking supplies a target from the outer context. After weakening
-- it into the let, substitution restores the same target.
@0 let-argument : ∀ {Γ : Context α} {x u a b n} {v : Term (α ▸ x)} →
  Binding Γ u a → Argument (CtxLet Γ x u a) v (weakenType (subBindDrop subRefl) b) →
  Poly Γ b n → Argument Γ (TLet x u v) b
let-argument {Γ = Γ} {x} {u} {b = b} {n} {v} (h , m) (k , r) p =
  let e = trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) u b)
                (substType-id (singScope Γ) b)
      w = transport (λ c → Poly Γ c n) (sym e) p
  in check-let h k (original p) , transport (Mobile Γ (TLet x u v)) e (mobile-let w m r)

open import Agda.Core.Metatheory.PolyResidual using (Stable; current)
open import Agda.Core.Metatheory.PolyFamilies using (valid)
open import Agda.Core.Metatheory.PolyMobility using (stable-let; stable-app)

@0 close-stable : ∀ {Γ : Context α} {x u a n} {v : Term (α ▸ x)} {b} →
  Binding Γ u a → Binding (CtxLet Γ x u a) v b →
  Stable Γ (substTop (singScope Γ) u b) n → Binding Γ (TLet x u v) (substTop (singScope Γ) u b)
close-stable (f , m) (g , r) p = infer-let f g (valid (current p)) , stable-let p m r

@0 call-stable : ∀ {Γ : Context α} {x q s a u v n} {b : Type (α ▸ x)} →
  Binding Γ u (El s (TPi q x a b)) → Argument Γ v a →
  Stable Γ (substTop (singScope Γ) v b) n → Binding Γ (TApp u v) (substTop (singScope Γ) v b)
call-stable (f , m) (g , r) p = application f g (λ _ → valid (current p)) , stable-app p m r
