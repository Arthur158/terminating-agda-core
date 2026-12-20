{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type; sort-formed; Kind)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntroductionCoverage using (pi-formation)
open import Agda.Core.Metatheory.CheckerCoverage using (primitive-type)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (weakenSort-piSort; ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (substSort-piSort; ReducesTo-refl-Pi; ReducesTo-refl-Level; ReducesTo-refl-PrimTy; ReducesTo-refl-Sort)
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.SimpleFormation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 x : Name
  @0 a : Type α
  @0 l : Term α
  @0 s : Sort α

-- Pure syntax. No typing, conversion or checker-run premises.
data Height {@0 α : Scope Name} : Term α → Set where
  z : Height TLZero
  s′ : ∀ {l} → Height l → Height (TLSuc l)
  m : ∀ {l k} → Height l → Height k → Height (TLMax l k)

data Finite {@0 α : Scope Name} : Sort α → Set where
  at : ∀ {l} → Height l → Finite (STyp l)

data Simple : ∀ {@0 α} → Type α → Set where
  lev : Simple {α} levelType
  prim : ∀ {pt} → Simple {α} (El levelSort (TPrimTy pt))
  sort : ∀ {l : Term α} → Height l → Simple (sortType (STyp l))
  arr : ∀ {q x} {a : Type α} {b : Type (α ▸ x)} → Simple a → Simple b →
    Simple (El (piSort (typeSort a) (typeSort b)) (TPi q x a b))

@0 lower : (p : α ⊆ β) {l : Term β} → Height l →
  Σ[ k ∈ Term α ] (strengthenTerm p l ≡ Just k × Height k)
lower p z = TLZero , refl , z
lower p (s′ h) with lower p h
... | k , e , a rewrite e = TLSuc k , refl , s′ a
lower p (m h g) with lower p h | lower p g
... | k , e , a | l , f , b rewrite e | f = TLMax k l , refl , m a b

@0 pi-finite : {k : Sort (α ▸ x)} → Finite s → Finite k → Finite (piSort s k)
pi-finite {x = x} (at p) (at h) with lower (subBindDrop {y = x} subRefl) h
... | l , e , q rewrite e = at (m p q)

@0 finite : Simple a → Finite (typeSort a)
finite lev = at z
finite prim = at z
finite (sort h) = at (s′ h)
finite (arr p q) = pi-finite (finite p) (finite q)

@0 height : Height l → Γ ⊢ⁱ l ∶ levelType
height z = I.zero-level
height (s′ h) = I.successor (height h)
height (m h g) = I.maximum-level (height h) (height g)

@0 index : Finite s → Γ ⊢ⁱ annotationLevel s ∶ levelType
index (at h) = height h

@0 kind : Finite s → Kind Γ s
kind (at h) = let d , n , p = height h in n , d , p

@0 formed : Simple a → Formed Γ a
formed lev = level-type
formed (prim {pt = pt}) = primitive-type pt
formed (sort h) = sort-formed {s = STyp _} (kind (at h))
formed {Γ = Γ} (arr {q = q} {x} {a} {b} p r) =
  let w = formed {Γ = Γ} p
      v = formed {Γ = Γ , x ∶ a} r
  in pi-formation {Γ = Γ} {x} q {a} {b}
    (index (finite p)) (index (finite r))
    (fst (snd w)) (formation {a = a} w) (fst (snd v)) (formation {a = b} v)
    (kind (pi-finite (finite p) (finite r)))

@0 wk-height : (p : α ⊆ β) → Height l → Height (weakenTerm p l)
wk-height p z = z
wk-height p (s′ h) = s′ (wk-height p h)
wk-height p (m h k) = m (wk-height p h) (wk-height p k)

@0 sub-height : (σ : α ⇒ β) → Height l → Height (substTerm σ l)
sub-height σ z = z
sub-height σ (s′ h) = s′ (sub-height σ h)
sub-height σ (m h k) = m (sub-height σ h) (sub-height σ k)

@0 wk-simple : (p : α ⊆ β) → Simple a → Simple (weakenType p a)
wk-simple p lev = lev
wk-simple p prim = prim
wk-simple p (sort h) = sort (wk-height p h)
wk-simple p (arr {x = x} {a = El s u} {b = El k v} h g)
  rewrite weakenSort-piSort {x = x} p s k = arr (wk-simple p h) (wk-simple (subBindKeep p) g)

@0 substitute : (σ : α ⇒ β) → Simple a → Simple (substType σ a)
substitute σ lev = lev
substitute σ prim = prim
substitute σ (sort h) = sort (sub-height σ h)
substitute σ (arr {x = x} {a = El s u} {b = El k v} h g)
  rewrite substSort-piSort {x = x} σ s k = arr (substitute σ h) (substitute (liftBindSubst σ) g)

-- Even when the worker calls reduction, the heads in this fragment
-- are already weak-head normal. Determinism identifies both components.
@0 expose : ∀ {Γ : Context α} {q x a} {b : Type (α ▸ x)} {s t} →
  Simple (El s t) → ReducesTo Γ t (TPi q x a b) →
  Simple a × Simple b
expose lev e with ReducesTo-det ReducesTo-refl-Level e
... | ()
expose prim e with ReducesTo-det ReducesTo-refl-PrimTy e
... | ()
expose (sort _) e with ReducesTo-det ReducesTo-refl-Sort e
... | ()
expose (arr p r) e with ReducesTo-det ReducesTo-refl-Pi e
... | refl = p , r

-- Only the stored types are constrained. This is a lookup invariant,
-- not a claim that arbitrary let values in the input context are valid.
data Local : ∀ {@0 α} → Context α → Set where
  empty : Local CtxEmpty
  extend : ∀ {Γ : Context α} {x a} → Local Γ → Simple a → Local (CtxExtend Γ x a)
  define : ∀ {Γ : Context α} {x u a} → Local Γ → Simple a → Local (CtxLet Γ x u a)

opaque
  unfolding ScopeThings
  @0 lookup-simple : Local Γ → (v : NameIn α) → Simple (lookupVar Γ v)
  lookup-simple empty (⟨ _ ⟩ (_ ⟨ () ⟩))
  lookup-simple (extend g h) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = wk-simple (subBindDrop subRefl) h
  lookup-simple (extend g h) (⟨ w ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
    wk-simple (subBindDrop subRefl) (lookup-simple g (⟨ w ⟩ (Zero ⟨ IsZero refl ⟩)))
  lookup-simple (extend g h) (⟨ w ⟩ (Suc (Suc n) ⟨ IsSuc (IsSuc q) ⟩)) =
    wk-simple (subBindDrop subRefl) (lookup-simple g (⟨ w ⟩ (Suc n ⟨ IsSuc q ⟩)))
  lookup-simple (define g h) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = wk-simple (subBindDrop subRefl) h
  lookup-simple (define g h) (⟨ w ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
    wk-simple (subBindDrop subRefl) (lookup-simple g (⟨ w ⟩ (Zero ⟨ IsZero refl ⟩)))
  lookup-simple (define g h) (⟨ w ⟩ (Suc (Suc n) ⟨ IsSuc (IsSuc q) ⟩)) =
    wk-simple (subBindDrop subRefl) (lookup-simple g (⟨ w ⟩ (Suc n ⟨ IsSuc q ⟩)))

data Fragment : ∀ {@0 α} → Term α → Set where
  var : ∀ {v : NameIn α} → Fragment (TVar v)
  def : ∀ {f} → Simple {α} (getType sig f) → Fragment {α} (TDef f)
  base : Fragment {α} TLZero
  rise : ∀ {l : Term α} → Fragment l → Fragment (TLSuc l)
  join : ∀ {l r : Term α} → Fragment l → Fragment r → Fragment (TLMax l r)
  literal : ∀ {v} → Fragment {α} (TLit v)
  level : Fragment {α} TLevel
  prim-term : ∀ {v} → Fragment {α} (TPrimTy v)
  universe : ∀ {l : Term α} → Height l → Fragment (TSort (STyp l))
  pi : ∀ {q x} {a : Type α} {b : Type (α ▸ x)} → Simple a → Simple b → Fragment (TPi q x a b)
  lam : ∀ {x} {v : Term (α ▸ x)} → Fragment v → Fragment (TLam x v)
  app : ∀ {u v : Term α} → Fragment u → Fragment v → Fragment (TApp u v)
  ann : ∀ {u : Term α} {a} → Fragment u → Simple a → Fragment (TAnn u a)
  let-in : ∀ {x} {u : Term α} {v : Term (α ▸ x)} → Fragment u → Fragment v → Fragment (TLet x u v)

@0 numeric : Height l → Fragment l
numeric z = base
numeric (s′ h) = rise (numeric h)
numeric (m p r) = join (numeric p) (numeric r)

@0 code : Simple a → Fragment (unType a)
code lev = level
code prim = prim-term
code (sort h) = universe h
code (arr p r) = pi p r

@0 higher : Finite s → Simple (sortType s)
higher (at h) = sort h

@0 level-code : Finite s → Fragment (annotationLevel s)
level-code (at h) = numeric h

@0 fixed : ∀ {Γ : Context α} {s u} → Simple (El s u) → ReducesTo Γ u u
fixed lev = ReducesTo-refl-Level
fixed prim = ReducesTo-refl-PrimTy
fixed (sort _) = ReducesTo-refl-Sort
fixed (arr _ _) = ReducesTo-refl-Pi
