{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.DependentApplication
open import Agda.Core.Metatheory.CheckerCoverage
open import Agda.Core.Metatheory.IntroductionCoverage using (lambda; Checkable)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ConversionConfluence using (renameTopType-refl)
open import Agda.Core.Metatheory.IntrinsicUniverses
import Agda.Core.Metatheory.SimpleFormation as S
import Agda.Core.Metatheory.SimpleValidity as V
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.LevelFunctions
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 x : Name
  @0 l : Term (α ▸ x)

-- The index can mention the newest binder any number of times.
data Formula {@0 α : Scope Name} {@0 x : Name} : Term (α ▸ x) → Set where
  bound : Formula (TVar (⟨ x ⟩ inHere))
  base : Formula TLZero
  rise : ∀ {i} → Formula i → Formula (TLSuc i)
  join′ : ∀ {i j} → Formula i → Formula j → Formula (TLMax i j)

opaque
  unfolding ScopeThings
  @0 stable : Formula l → I.Stable (Γ , x ∶ levelType) l levelType
  stable bound images = images inHere
  stable base _ = I.zero-level
  stable {Γ = Γ} (rise h) images = I.successor (stable {Γ = Γ} h images)
  stable {Γ = Γ} (join′ p r) images = I.maximum-level (stable {Γ = Γ} p images) (stable {Γ = Γ} r images)

  @0 covered : Formula l → Covered (Γ , x ∶ levelType) l
  covered bound = var (⟨ _ ⟩ inHere) level-type
  covered base = lzero
  covered (rise h) = lsuc (covered h)
  covered (join′ p r) = lmax (covered p) (covered r)

  -- If strengthening succeeds, the surviving expression is closed.
  @0 lower : Formula l → ∀ {k} → strengthenTerm (subBindDrop subRefl) l ≡ Just k → S.Height k
  lower bound ()
  lower base refl = S.z
  lower (rise {i} h) e with strengthenTerm (subBindDrop subRefl) i in ei
  ... | Nothing = case e of λ ()
  ... | Just j with e
  ...   | refl = S.s′ (lower h ei)
  lower (join′ {i} {j} p r) e with strengthenTerm (subBindDrop subRefl) i in ei
  ... | Nothing = case e of λ ()
  ... | Just a with strengthenTerm (subBindDrop subRefl) j in ej
  ...   | Nothing = case e of λ ()
  ...   | Just b with e
  ...     | refl = S.m (lower p ei) (lower r ej)

@0 ok : S.Local Γ → I.ContextOK Γ
ok g v = S.formed (S.lookup-simple g v)

@0 kind : Formula l → Kind Γ (piSort levelSort (STyp l))
kind {l = l} h with strengthenTerm (subBindDrop subRefl) l in e
... | Nothing = 0 , tt
... | Just k = S.kind (S.at (S.m S.z (lower h e)))

@0 index-code : Formula l → Covered Γ (annotationLevel (piSort levelSort (STyp l)))
index-code {l = l} {Γ = Γ} h with strengthenTerm (subBindDrop subRefl) l in e
... | Nothing = lzero
... | Just k = lmax lzero (closed (lower h e))
  where
  @0 closed : ∀ {t} → S.Height t → Covered Γ t
  closed S.z = lzero
  closed (S.s′ p) = lsuc (closed p)
  closed (S.m p r) = lmax (closed p) (closed r)

@0 family : ∀ {α x} → Qty → (l : Term (α ▸ x)) → Type α
family {x = x} q l = El (piSort levelSort (STyp (TLSuc l))) (TPi q x levelType (sortType (STyp l)))

@0 typed : S.Local Γ → Formula l → (Γ , x ∶ levelType) ⊢ⁱ l ∶ levelType
typed {Γ = Γ} {x} {l} g h = I.now {Γ = Γ , x ∶ levelType} {u = l} {a = levelType}
  (ok (S.extend g S.lev)) (stable {Γ = Γ} h)

@0 domain : S.Local Γ → Formula l → TypeCovered (Γ , x ∶ levelType) (sortType (STyp l))
domain g h =
  let d , n , p = typed g h
  in universe-domain {s = STyp _} (n , d , p) (set-term (covered h))

@0 function : (q : Qty) → S.Local Γ → Formula l → TypeCovered Γ (family q l)
function q g h = ordinary refl (kind (rise h))
  (pi-term q (check-at lzero level-type) (check-at (lsuc (covered h)) level-type)
    level-domain (domain g h) (kind (rise h)))

@0 abstraction : ∀ {Γ : Context α} {x} {l u : Term (α ▸ x)} (q : Qty) →
  S.Local Γ → Formula l → Covered (Γ , x ∶ levelType) u →
  Checkable Γ (TLam x u) (family q l)
abstraction {Γ = Γ} {x} {l} {u} q g h body =
  let b = sortType (STyp l)
      Δ = Γ , x ∶ levelType
      e = sym (renameTopType-refl (singScope Γ) b)
      hi = transport (λ z → Δ ⊢ⁱ annotationLevel (typeSort z) ∶ levelType) e (typed g (rise h))
      k = transport (λ z → Kind Γ (piSort levelSort (typeSort z))) e (kind (rise h))
  in lambda {Γ = Γ} {x} {x} {u} {family q l} {q} {levelType} {b}
    ReducesTo-refl-Pi I.zero-level hi level-domain
    (transport (TypeCovered Δ) e (domain g h)) (check-at body) k

@0 call : ∀ {Γ : Context α} {x} {l u : Term (α ▸ x)} {v} (q : Qty) →
  S.Local Γ → Formula l → Covered (Γ , x ∶ levelType) u → S.Fragment v →
  Exact Γ (TApp (TAnn (TLam x u) (family q l)) v)
    (substTop (singScope Γ) v (sortType (STyp l)))
call {Γ = Γ} {x} {l} {u} {v} q g h body arg =
  application (exact-ann (annotated (index-code (rise h)) (function q g h) (abstraction q g h body)))
    (λ fl ρ → V.check fl ρ g arg S.lev)
    (level-family {Γ = Γ} {x} {l} {v} (ok g) (stable {Γ = Γ} h))

-- A fully syntactic instance. The body is Set i, so its type is
-- Set (suc i). No input certificate is required for either operand.
@0 universe-call : ∀ {Γ : Context α} {x} {i : Term (α ▸ x)} {v} (q : Qty) →
  S.Local Γ → Formula i → S.Fragment v →
  Exact Γ (TApp (TAnn (TLam x (TSort (STyp i))) (family q (TLSuc i))) v)
    (sortType (STyp (TLSuc (substTerm (idSubst (singScope Γ) ▹ x ↦ v) i))))
universe-call q g h = call q g (rise h) (set-term (covered h))
