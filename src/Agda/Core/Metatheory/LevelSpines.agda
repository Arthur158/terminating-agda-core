{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.LevelFamilies
open import Agda.Core.Metatheory.DependentApplication
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ConversionConfluence using (renameTopType-refl)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type; Kind)
open import Agda.Core.Metatheory.IntroductionCoverage using (Checkable; lambda)
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.SimpleValidity as V
import Agda.Core.Metatheory.SimpleFormation as S
import Agda.Core.Metatheory.LevelFunctions as L

module Agda.Core.Metatheory.LevelSpines
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α

@0 domain : Family Γ a → C.TypeCovered Γ a
domain (end p) = C.universe-domain {s = STyp _} (kind (small p)) (C.set-term (covered p))
domain (forall-level {q = q} p) =
  let k = kind (pi-sort-of (sort-of p))
  in C.ordinary refl k (C.pi-term q (C.check-at C.lzero level-type)
    (C.check-at (covered (index (sort-of p))) level-type) C.level-domain (domain p) k)

-- The type is computed along with the nested introduction. In
-- particular the binder names in the term and type agree here.
data Body : ∀ {@0 α} → Context α → Term α → Type α → Set where
  set-at : ∀ {Γ : Context α} {l} → Expr Γ l →
    Body Γ (TSort (STyp l)) (sortType (STyp (TLSuc l)))
  abstract-level : ∀ {Γ : Context α} {x q} {u : Term (α ▸ x)} {b} →
    Body (Γ , x ∶ levelType) u b → Body Γ (TLam x u) (arrow q b)

@0 shape : Body Γ u a → Family Γ a
shape (set-at p) = end (up p)
shape (abstract-level p) = forall-level (shape p)

@0 intro : Body Γ u a → Checkable Γ u a
intro (set-at p) = C.check-at (C.set-term (covered p))
intro {Γ = Γ} (abstract-level {x = x} {q} {u} {b} p) =
  let Δ = Γ , x ∶ levelType
      e = sym (renameTopType-refl (singScope Γ) b)
      s = sort-of (shape p)
      hi = transport (λ z → Δ ⊢ⁱ annotationLevel (typeSort z) ∶ levelType) e (typed (index s))
      k = transport (λ z → Kind Γ (piSort levelSort (typeSort z))) e (kind (pi-sort-of s))
  in lambda {Γ = Γ} {x} {x} {u} {arrow q b} {q} {levelType} {b}
      ReducesTo-refl-Pi I.zero-level hi C.level-domain
      (transport (C.TypeCovered Δ) e (domain (shape p))) (transport (Checkable Δ u) e (intro p)) k

-- A partial application remains usable as the next head.
@0 Ready : (Γ : Context α) → Term α → Type α → Set
Ready Γ u a = Family Γ a × Exact Γ u a

@0 start : Body Γ u a → Ready Γ (TAnn u a) a
start p = shape p , exact-ann (C.annotated (covered (index (sort-of (shape p)))) (domain (shape p)) (intro p))

@0 next : ∀ {Γ : Context α} {x q u v} {b : Type (α ▸ x)} →
  Ready Γ u (arrow q b) → Expr Γ v → Ready Γ (TApp u v) (substTop (singScope Γ) v b)
next {Γ = Γ} {x} {q} {u} {v} {b} (forall-level p , h) arg =
  let r = substitute {σ = idSubst (singScope Γ) ▹ x ↦ v} (single arg) p
  in r , application h (C.check-at (covered arg) level-type) (λ _ → formed r)

-- For the final argument there is no need to preserve the grammar.
-- The result may contain a let, annotation or function call.
@0 stable : Expr Γ u → I.Stable Γ u levelType
stable {Γ = Γ} (var {i} p) {σ = σ} {Δ} env =
  transport (λ a → Δ ⊢ⁱ substTerm σ (TVar i) ∶ a) (cong (substType σ) (slot-type p))
    (I.var-stable {Γ = Γ} i env)
stable z _ = I.zero-level
stable {Γ = Γ} (up p) env = I.successor (stable {Γ = Γ} p env)
stable {Γ = Γ} (mx p q) env = I.maximum-level (stable {Γ = Γ} p env) (stable {Γ = Γ} q env)

@0 finish : ∀ {Γ : Context α} {x q u v} {l : Term (α ▸ x)} →
  Ready Γ u (arrow q (sortType (STyp l))) → S.Local Γ → S.Fragment v →
  Exact Γ (TApp u v) (substTop (singScope Γ) v (sortType (STyp l)))
finish {Γ = Γ} {x} {q} {u} {v} {l} (forall-level (end p) , h) g arg =
  application h (λ fl ρ → V.check fl ρ g arg S.lev)
    (level-family {Γ = Γ} {x} {l} {v} (L.ok g) (stable {Γ = Γ , x ∶ levelType} p))

open import Agda.Core.Rules.WellFormed using (WfType)
import Agda.Core.Metatheory.WorkerFormation as W

@0 supports : Family Γ a → W.Supports Γ a
supports p = C.check-at (covered (index (sort-of p))) level-type ,
  (λ _ fl ρ eq → snd (domain p fl ρ eq))

-- Regular entry points also return the worker's formation proof.
-- Certify that particular proof, including its final conversion.
@0 regular-infer : ∀ {Γ : Context α} {u a} (ρ : TCEnv) → Ready Γ u a →
  ∀ {b} {d : Γ ⊢ u ∶ b} {w : WfType Γ b} →
  runTCM (inferRegular Γ u) ρ ≡ Right (b , d , w) → b ≡ a × (Certified d × Certified w)
regular-infer {Γ = Γ} {u} ρ (p , h) eq
  with runTCM (inferTypeF {{fl = tcFuel ρ}} Γ u) ρ in ed
... | Left _ = case eq of λ ()
... | Right (b , d) with runTCM (checkFormationF {{fl = tcFuel ρ}} Γ b) ρ in ew
...   | Left _ = case eq of λ ()
...   | Right w with eq
...     | refl =
  let e , c = h (tcFuel ρ) ρ ed
      s = supports (transport (Family Γ) (sym e) p)
  in e , c , W.expand b w (snd (W.validate (tcFuel ρ) ρ Γ b s ew))

@0 regular-check : ∀ {Γ : Context α} {u v a} (ρ : TCEnv) → Ready Γ (TApp u v) a →
  ∀ {d : Γ ⊢ TApp u v ∶ a} {w : WfType Γ a} →
  runTCM (checkRegular Γ (TApp u v) a) ρ ≡ Right (d , w) → Certified d × Certified w
regular-check {Γ = Γ} {u} {v} {a} ρ (p , h) eq
  with runTCM (checkFormationF {{fl = tcFuel ρ}} Γ a) ρ in ew
... | Left _ = case eq of λ ()
... | Right w with runTCM (checkTypeF {{fl = tcFuel ρ}} Γ (TApp u v) a) ρ in ed
...   | Left _ = case eq of λ ()
...   | Right d with eq
...     | refl = check-exact h (tcFuel ρ) ρ ed ,
  W.expand a w (snd (W.validate (tcFuel ρ) ρ Γ a (supports p) ew))
