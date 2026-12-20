{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreTypingMetatheory using (wkVar; ctxWk-extend; ctxWk-let)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (strengthenTerm-weaken-inv; substTerm-weaken-drop; substSort-piSort)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; weakenTerm-subst)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type; Kind; sort-formed)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntroductionCoverage using (pi-formation)
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.LevelFamilies
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 x : Name
  @0 a : Type α
  @0 u v : Term α
  @0 s : Sort α

-- Only a Level entry can introduce a variable. Other entries may
-- intervene, including lets whose values are never unfolded here.
data Slot : ∀ {@0 α} → Context α → NameIn α → Set where
  top : ∀ {Γ : Context α} {x} → Slot (Γ , x ∶ levelType) (⟨ x ⟩ inHere)
  local : ∀ {Γ : Context α} {x u} → Slot (CtxLet Γ x u levelType) (⟨ x ⟩ inHere)
  skip : ∀ {Γ : Context α} {x a w} {k : w ∈ α} → Slot Γ (⟨ w ⟩ k) →
    Slot (Γ , x ∶ a) (⟨ w ⟩ coerce (subBindDrop subRefl) k)
  skip-let : ∀ {Γ : Context α} {x u a w} {k : w ∈ α} → Slot Γ (⟨ w ⟩ k) →
    Slot (CtxLet Γ x u a) (⟨ w ⟩ coerce (subBindDrop subRefl) k)

opaque
  unfolding ScopeThings
  @0 slot-type : ∀ {Γ : Context α} {i} → Slot Γ i → lookupVar Γ i ≡ levelType
  slot-type top = refl
  slot-type local = refl
  slot-type (skip {Γ = Γ} {x} {a} {k = k} p) =
    trans (wkVar (ctxWk-extend {x = x} Γ a) k) (cong (weakenType (subBindDrop subRefl)) (slot-type p))
  slot-type (skip-let {Γ = Γ} {x} {u} {a} {k = k} p) =
    trans (wkVar (ctxWk-let {x = x} Γ u a) k) (cong (weakenType (subBindDrop subRefl)) (slot-type p))

data Expr (Γ : Context α) : Term α → Set where
  var : ∀ {i} → Slot Γ i → Expr Γ (TVar i)
  z : Expr Γ TLZero
  up : ∀ {l} → Expr Γ l → Expr Γ (TLSuc l)
  mx : ∀ {l k} → Expr Γ l → Expr Γ k → Expr Γ (TLMax l k)

@0 typed : Expr Γ u → Γ ⊢ⁱ u ∶ levelType
typed {Γ = Γ} (var {i} p) rewrite sym (slot-type p) =
  I.variable-at i (transport (I.Formed Γ) (sym (slot-type p)) level-type)
typed z = I.zero-level
typed (up p) = I.successor (typed p)
typed (mx p q) = I.maximum-level (typed p) (typed q)

@0 covered : Expr Γ u → C.Covered Γ u
covered {Γ = Γ} (var {i} p) = C.var i (transport (I.Formed Γ) (sym (slot-type p)) level-type)
covered z = C.lzero
covered (up p) = C.lsuc (covered p)
covered (mx p q) = C.lmax (covered p) (covered q)

@0 push : Expr Γ u → Expr (Γ , x ∶ levelType) (weakenTerm (subBindDrop subRefl) u)
push (var p) = var (skip p)
push z = z
push (up p) = up (push p)
push (mx p q) = mx (push p) (push q)

@0 Images : (σ : α ⇒ β) → Context α → Context β → Set
Images σ Γ Δ = ∀ {i} → Slot Γ i → Expr Δ (substTerm σ (TVar i))

@0 replace : ∀ {σ : α ⇒ β} → Images σ Γ Δ → Expr Γ u → Expr Δ (substTerm σ u)
replace h (var p) = h p
replace h z = z
replace {σ = σ} h (up p) = up (replace {σ = σ} h p)
replace {σ = σ} h (mx p q) = mx (replace {σ = σ} h p) (replace {σ = σ} h q)

opaque
  unfolding ScopeThings
  @0 lift : ∀ {σ : α ⇒ β} → Images σ Γ Δ →
    Images (liftBindSubst σ) (Γ , x ∶ levelType) (Δ , x ∶ levelType)
  lift h top = var top
  lift {x = x} {σ = σ} h (skip {w = w} {k} p)
    rewrite substTerm-weaken-drop {x = x} (weakenSubst (subBindDrop subRefl) σ)
      (TVar (⟨ x ⟩ inHere)) (TVar (⟨ w ⟩ k)) =
    transport (Expr _) (weakenTerm-subst (subBindDrop subRefl) σ (TVar (⟨ w ⟩ k))) (push (h p))

  @0 single : Expr Γ v → Images (idSubst (singScope Γ) ▹ x ↦ v) (Γ , x ∶ levelType) Γ
  single h top = h
  single {Γ = Γ} {v = v} {x = x} h (skip {w = w} {k} p)
    rewrite substTerm-weaken-drop {x = x} (idSubst (singScope Γ)) v (TVar (⟨ w ⟩ k))
      | substTerm-id (singScope Γ) (TVar (⟨ w ⟩ k)) = var p

-- Successful strengthening preserves the ambient variables. The only
-- impossible case is the variable introduced by the dropped binder.
opaque
  unfolding ScopeThings
  @0 lower : ∀ {Γ : Context α} {x} {l : Term (α ▸ x)} {k} →
    Expr (Γ , x ∶ levelType) l → strengthenTerm (subBindDrop subRefl) l ≡ Just k → Expr Γ k
  lower (var top) ()
  lower {x = x} (var (skip {w = w} {k} p)) e
    rewrite strengthenTerm-weaken-inv (subBindDrop {y = x} subRefl) (TVar (⟨ w ⟩ k)) with e
  ... | refl = var p
  lower z refl = z
  lower (up {i} p) e with strengthenTerm (subBindDrop subRefl) i in ei
  ... | Nothing = case e of λ ()
  ... | Just j with e
  ...   | refl = up (lower p ei)
  lower (mx {i} {j} p q) e with strengthenTerm (subBindDrop subRefl) i in ei
  ... | Nothing = case e of λ ()
  ... | Just a with strengthenTerm (subBindDrop subRefl) j in ej
  ...   | Nothing = case e of λ ()
  ...   | Just b with e
  ...     | refl = mx (lower p ei) (lower q ej)

data Universe (Γ : Context α) : Sort α → Set where
  small : ∀ {l} → Expr Γ l → Universe Γ (STyp l)
  large : Universe Γ (SInf 0)

@0 index : Universe Γ s → Expr Γ (annotationLevel s)
index (small p) = p
index large = z

@0 kind : Universe Γ s → Kind Γ s
kind (small p) = let t , n , h = typed p in n , t , h
kind large = 0 , tt

@0 pi-sort-of : ∀ {Γ : Context α} {x} {k : Sort (α ▸ x)} →
  Universe (Γ , x ∶ levelType) k → Universe Γ (piSort levelSort k)
pi-sort-of large = large
pi-sort-of (small {l} p) with strengthenTerm (subBindDrop subRefl) l in e
... | Nothing = large
... | Just k = small (mx z (lower p e))

@0 arrow : ∀ {α x} → Qty → Type (α ▸ x) → Type α
arrow {x = x} q b = El (piSort levelSort (typeSort b)) (TPi q x levelType b)

-- Arbitrarily many dependent Level binders ending in Set l.
data Family : ∀ {@0 α} → Context α → Type α → Set where
  end : ∀ {Γ : Context α} {l} → Expr Γ l → Family Γ (sortType (STyp l))
  forall-level : ∀ {Γ : Context α} {x q} {b : Type (α ▸ x)} →
    Family (Γ , x ∶ levelType) b → Family Γ (arrow q b)

@0 sort-of : Family Γ a → Universe Γ (typeSort a)
sort-of (end p) = small (up p)
sort-of (forall-level p) = pi-sort-of (sort-of p)

@0 substitute : ∀ {σ : α ⇒ β} → Images σ Γ Δ → Family Γ a → Family Δ (substType σ a)
substitute {σ = σ} h (end p) = end (replace {σ = σ} h p)
substitute {σ = σ} h (forall-level {x = x} {b = El k u} p)
  rewrite substSort-piSort {x = x} σ levelSort k =
  forall-level (substitute {σ = liftBindSubst σ} (lift {σ = σ} h) p)

@0 formed : Family Γ a → I.Formed Γ a
formed (end p) = sort-formed {s = STyp _} (kind (small p))
formed {Γ = Γ} (forall-level {x = x} {q} {b} p) =
  let h = formed p
  in pi-formation {Γ = Γ} {x} q {levelType} {b}
      I.zero-level (typed (index (sort-of p))) TyLevel (formation {a = levelType} level-type)
      (fst (snd h)) (formation {a = b} h) (kind (pi-sort-of (sort-of p)))
