{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-weaken-lift; lookup-idSubst)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (inBindCase-there)
open import Agda.Core.Metatheory.ReductionSubst using (coerce-subBindDrop-subRefl)

module Agda.Core.Metatheory.ClosureLookup
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β γ : Scope Name
  @0 x w : Name

-- Inline the initial environment. Bindings allocated later are shared.
data Mirror (r : Singleton α) : ∀ {@0 β γ} → Environment α β → Environment α γ → (β ⇒ γ) → Set where
  start : (e : Environment α β) → Mirror r e EnvNil (envToSubst r e)
  keep : ∀ {e : Environment α β} {f : Environment α γ} {σ} →
    Mirror r e f σ → (@0 x : Name) → (v : Term β) →
    Mirror r (EnvCons e x v) (EnvCons f x (substTerm σ v)) (liftBindSubst σ)

@0 Bare : Term β → Set
Bare (TVar _) = ⊥
Bare _ = ⊤

@0 bare-wk : (v : Term β) → Bare v → Bare (weakenTerm (subBindDrop {y = x} subRefl) v)
bare-wk (TVar _) ()
bare-wk (TDef _) _ = tt
bare-wk (TData _ _ _) _ = tt
bare-wk (TRec _ _) _ = tt
bare-wk (TDataCon _ _) _ = tt
bare-wk (TRecCon _ _) _ = tt
bare-wk (TLam _ _) _ = tt
bare-wk (TApp _ _) _ = tt
bare-wk (TCase _ _ _ _ _) _ = tt
bare-wk (TProj _ _) _ = tt
bare-wk (TPi _ _ _ _) _ = tt
bare-wk (TSort _) _ = tt
bare-wk TLevel _ = tt
bare-wk TLZero _ = tt
bare-wk (TLSuc _) _ = tt
bare-wk (TLMax _ _) _ = tt
bare-wk (TPrimTy _) _ = tt
bare-wk (TLit _) _ = tt
bare-wk (TAnn _ _) _ = tt
bare-wk (TLet _ _ _) _ = tt

data Visible (e : Environment α β) (f : Environment α γ) (σ : β ⇒ γ) : Term β → Set where
  bare : ∀ {u} → Bare u → Visible e f σ u
  sync : ∀ {@0 w} {k : w ∈ β} (j : w ∈ γ) → lookupSubst σ w k ≡ TVar (⟨ w ⟩ j) →
    lookupEnvironment f j ≡ mapRight (substTerm σ) (lookupEnvironment e k) →
    Visible e f σ (TVar (⟨ w ⟩ k))

data Walk (e : Environment α β) (f : Environment α γ) (σ : β ⇒ γ) : Term β → Set where
  stop : ∀ {u} → Visible e f σ u → Walk e f σ u
  follow : ∀ {@0 w} {k : w ∈ β} {u} → lookupEnvironment e k ≡ Right u →
    lookupSubst σ w k ≡ substTerm σ u → Walk e f σ u → Walk e f σ (TVar (⟨ w ⟩ k))

@0 older : ∀ {e : Environment α β} {v : Term β} (k : w ∈ β) →
  lookupEnvironment (EnvCons e x v) (inThere k) ≡
  mapRight (weakenTerm (subBindDrop {y = x} subRefl)) (lookupEnvironment e k)
older {e = e} k = inBindCase-there k (λ j → mapRight (weakenTerm (subBindDrop subRefl)) (lookupEnvironment e j)) _

@0 wk : Term β → Term (β ▸ x)
wk = weakenTerm (subBindDrop subRefl)

@0 wk-var : (k : w ∈ β) → wk {x = x} (TVar (⟨ w ⟩ k)) ≡ TVar (⟨ w ⟩ inThere k)
wk-var {w = w} k = cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subBindDrop-subRefl k)

-- Lift a chain of silent lookups through one extra source binding.
module Lift {@0 e : Environment α β} {@0 f : Environment α γ} {@0 σ : β ⇒ γ}
  (v : Term β) {@0 δ : Scope Name} {@0 g : Environment α δ} {@0 τ : (β ▸ x) ⇒ δ}
  (@0 end : ∀ {u} → Visible e f σ u → Visible (EnvCons e x v) g τ (wk u))
  (@0 equal : ∀ {u t} → substTerm σ u ≡ substTerm σ t → substTerm τ (wk u) ≡ substTerm τ (wk t)) where
  @0 walk : ∀ {u} → Walk e f σ u → Walk (EnvCons e x v) g τ (wk u)
  walk (stop p) = stop (end p)
  walk (follow {w} {k} {u} h l p) rewrite wk-var {x = x} k =
    follow (trans (older {e = e} {v} k) (cong (mapRight wk) h))
      (trans (sym (cong (substTerm τ) (wk-var {x = x} k))) (equal {TVar (⟨ w ⟩ k)} {u} l)) (walk p)

-- Inlining a binding can expose another lookup in the older environment.
module Base (r : Singleton α) (e : Environment α β) (v : Term β) (@0 x : Name) where
  σ′ = envToSubst r e
  τ′ = σ′ ▹ x ↦ substTerm σ′ v
  @0 drop-eq : (u : Term β) → substTerm τ′ (wk u) ≡ substTerm σ′ u
  drop-eq = substTerm-cons-weaken σ′ (substTerm σ′ v)

  @0 end : ∀ {u} → Visible e EnvNil σ′ u → Visible (EnvCons e x v) EnvNil τ′ (wk u)
  end (bare {u} p) = bare (bare-wk u p)
  end (sync {w} {k} j h l) rewrite wk-var {x = x} k =
    sync j (trans (lookupSubst-cons-there-c σ′ (substTerm σ′ v) w k) h)
      (trans l (trans (go (lookupEnvironment e k))
        (sym (cong (mapRight (substTerm τ′)) (older {e = e} {v} k)))))
    where
    @0 go : (m : Either (w ∈ α) (Term β)) →
      mapRight (substTerm σ′) m ≡ mapRight (substTerm τ′) (mapRight wk m)
    go (Left _) = refl
    go (Right t) = cong Right (sym (drop-eq t))

  open Lift {x = x} {e = e} {EnvNil} {σ′} v {g = EnvNil} {τ′} end
    (λ {u} {t} h → trans (drop-eq u) (trans h (sym (drop-eq t)))) public

-- Later bindings are present in both machines.
module Kept (e : Environment α β) (f : Environment α γ) (σ : β ⇒ γ) (v : Term β) (@0 x : Name) where
  τ′ = liftBindSubst {x = x} {y = x} σ
  @0 keep-eq : (u : Term β) → substTerm τ′ (wk u) ≡ wk (substTerm σ u)
  keep-eq = substTerm-weaken-lift σ

  @0 end : ∀ {u} → Visible e f σ u → Visible (EnvCons e x v) (EnvCons f x (substTerm σ v)) τ′ (wk u)
  end (bare {u} p) = bare (bare-wk u p)
  end (sync {w} {k} j h l) rewrite wk-var {x = x} k =
    sync (inThere j) (trans (sym (cong (substTerm τ′) (wk-var {x = x} k)))
      (trans (keep-eq (TVar (⟨ w ⟩ k))) (trans (cong wk h) (wk-var j))))
      (trans (older {e = f} {substTerm σ v} j)
        (trans (cong (mapRight wk) l) (trans (go (lookupEnvironment e k))
          (sym (cong (mapRight (substTerm τ′)) (older {e = e} {v} k))))))
    where
    @0 go : (m : Either (w ∈ α) (Term β)) →
      mapRight wk (mapRight (substTerm σ) m) ≡ mapRight (substTerm τ′) (mapRight wk m)
    go (Left _) = refl
    go (Right t) = cong Right (sym (keep-eq t))

  open Lift {x = x} {e = e} {f} {σ} v {g = EnvCons f x (substTerm σ v)} {τ′} end
    (λ {u} {t} h → trans (keep-eq u) (trans (cong wk h) (sym (keep-eq t)))) public

opaque
  unfolding ScopeThings
  @0 resolve : ∀ {r : Singleton α} {e : Environment α β} {f : Environment α γ} {σ} →
    Mirror r e f σ → (u : Term β) → Walk e f σ u
  @0 variable-walk : ∀ {r : Singleton α} {e : Environment α β} {f : Environment α γ} {σ} →
    Mirror r e f σ → (k : w ∈ β) → Walk e f σ (TVar (⟨ w ⟩ k))
  resolve m (TVar (⟨ _ ⟩ k)) = variable-walk m k
  resolve m (TDef _) = stop (bare tt)
  resolve m (TData _ _ _) = stop (bare tt)
  resolve m (TRec _ _) = stop (bare tt)
  resolve m (TDataCon _ _) = stop (bare tt)
  resolve m (TRecCon _ _) = stop (bare tt)
  resolve m (TLam _ _) = stop (bare tt)
  resolve m (TApp _ _) = stop (bare tt)
  resolve m (TCase _ _ _ _ _) = stop (bare tt)
  resolve m (TProj _ _) = stop (bare tt)
  resolve m (TPi _ _ _ _) = stop (bare tt)
  resolve m (TSort _) = stop (bare tt)
  resolve m TLevel = stop (bare tt)
  resolve m TLZero = stop (bare tt)
  resolve m (TLSuc _) = stop (bare tt)
  resolve m (TLMax _ _) = stop (bare tt)
  resolve m (TPrimTy _) = stop (bare tt)
  resolve m (TLit _) = stop (bare tt)
  resolve m (TAnn _ _) = stop (bare tt)
  resolve m (TLet _ _ _) = stop (bare tt)

  variable-walk {w = w} {r = r} (start EnvNil) k = stop (sync k (lookup-idSubst r w k) refl)
  variable-walk {r = r} (start (EnvCons e x v)) (Zero ⟨ IsZero refl ⟩) =
    follow refl (sym (Base.drop-eq r e v x v)) (Base.walk r e v x (resolve (start e) v))
  variable-walk {r = r} (start (EnvCons e x v)) (Suc n ⟨ IsSuc k ⟩) =
    transport (Walk _ _ _) (wk-var {x = x} (n ⟨ k ⟩))
      (Base.walk r e v x (variable-walk (start e) (n ⟨ k ⟩)))
  variable-walk (keep {σ = σ} m x v) (Zero ⟨ IsZero refl ⟩) =
    stop (sync inHere refl (cong Right (sym (substTerm-weaken-lift {x = x} σ v))))
  variable-walk (keep {e = e} {f} {σ} m x v) (Suc n ⟨ IsSuc k ⟩) =
    transport (Walk _ _ _) (wk-var {x = x} (n ⟨ k ⟩))
      (Kept.walk e f σ v x (variable-walk m (n ⟨ k ⟩)))
