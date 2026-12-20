{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerTransfer using (infer-worker; check-worker; ann-eq; map-ok)
open import Agda.Core.Metatheory.CheckerCoverage using (Coerces)
open import Agda.Core.Metatheory.Regularity using (check-valid; infer-valid)

open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)

module Agda.Core.Metatheory.CheckerAgreement
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α

@0 Ordinary : Term α → Set
Ordinary (TLet _ _ _) = ⊥
Ordinary (TLam _ _) = ⊥
Ordinary (TDataCon _ _) = ⊥
Ordinary (TRecCon _ _) = ⊥
Ordinary _ = ⊤

-- A trace records the converter calls and identifies both returned
-- derivations. Checking a let pushes the target under the binder first.
data Trace (ρ : TCEnv) : ∀ {@0 α} {Γ : Context α} {u a b}
    → Γ ⊢ u ∶ a → Γ ⊢ u ∶ b → Set where
  one : ∀ {Γ : Context α} {u a b} {d : Γ ⊢ u ∶ a} {cv : Γ ⊢ a ≅ᵀ b}
    → Ordinary u → runTCM (convertType Γ a b) ρ ≡ Right cv
    → Trace ρ d (TyConv d cv)
  under : ∀ {Γ : Context α} {x : Name} {u a b} {v : Term (α ▸ x)} {c : Type (α ▸ x)}
    {t : Γ ⊢ u ∶ a} {d : CtxLet Γ x u a ⊢ v ∶ c}
    {e : CtxLet Γ x u a ⊢ v ∶ weakenType (subBindDrop subRefl) b}
    {cv : Γ ⊢ substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) b) ≅ᵀ b}
    → WfType Γ a → WfType (CtxLet Γ x u a) c → Trace ρ d e
    → runTCM (convertType Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) b)) b) ρ ≡ Right cv
    → Trace ρ (TyLet t d) (TyConv (TyLet t e) cv)

@0 factor : (Γ : Context α) (u : Term α) → Ordinary u → Coerces Γ u
factor Γ (TVar x) _ _ _ _ = refl
factor Γ (TDef d) _ _ _ _ = refl
factor Γ (TData d ps is) _ _ _ _ = refl
factor Γ (TRec rn pars) _ _ _ _ = refl
factor Γ (TDataCon c x) ()
factor Γ (TRecCon recname argsTermS) ()
factor Γ (TLam x te) ()
factor Γ (TApp u e) _ _ _ _ = refl
factor Γ (TCase d r u bs rt) _ _ _ _ = refl
factor Γ (TProj rt projFunc) _ _ _ _ = refl
factor Γ (TPi q x a b) _ _ _ _ = refl
factor Γ (TSort s) _ _ _ _ = refl
factor Γ TLevel _ _ _ _ = refl
factor Γ TLZero _ _ _ _ = refl
factor Γ (TLSuc u) _ _ _ _ = refl
factor Γ (TLMax u v) _ _ _ _ = refl
factor Γ (TPrimTy pt) _ _ _ _ = refl
factor Γ (TLit lit) _ _ _ _ = refl
factor Γ (TLet _ _ _) ()
factor Γ (TAnn u a) _ fl ρ b = ann-eq {Γ = Γ} {u} {a} b ρ
  (runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) ρ)
  (runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ)
  (runTCM (checkTypeF {{fl = fl}} Γ u a) ρ)

@0 ordinary : ∀ {Γ : Context α} {u a b} (fl : Fuel) (ρ : TCEnv) {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → Ordinary u
  → runTCM (inferTypeF {{fl = More {{fl}}}} Γ u) ρ ≡ Right (a , d)
  → runTCM (checkTypeF {{fl = More {{fl}}}} Γ u b) ρ ≡ Right e
  → Trace ρ d e
ordinary {Γ = Γ} {u} {a} {b} fl ρ {d} {e} p i j =
  map-ok (runTCM (convertType Γ a b) ρ) (TyConv d)
    (trans (sym (cong (either Left (λ r → runTCM (checkCoerce Γ u r b) ρ)) i))
      (trans (sym (factor Γ u p fl ρ b)) j))
    λ cv h k → transport (Trace ρ d) k (one p h)

@0 worker : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (u : Term α)
  {a b} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right (a , d)
  → runTCM (checkTypeF {{fl = fl}} Γ u b) ρ ≡ Right e
  → Trace ρ d e
worker None ρ Γ u ()
worker (More {{fl}}) ρ Γ (TVar x) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TDef d) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TData d ps is) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TRec rn pars) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TDataCon c x) ()
worker (More {{fl}}) ρ Γ (TRecCon recname argsTermS) ()
worker (More {{fl}}) ρ Γ (TLam x te) ()
worker (More {{fl}}) ρ Γ (TApp u e) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TCase d r u bs rt) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TProj rt projFunc) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TPi q x a b) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TSort s) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ TLevel = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ TLZero = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TLSuc u) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TLMax u v) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TPrimTy pt) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TLit lit) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TAnn u t) = ordinary fl ρ tt
worker (More {{fl}}) ρ Γ (TLet x u v) {b = b} i j
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ
... | Left _ = case i of λ ()
... | Right (a , t) with runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ
...   | Left _ = case i of λ ()
...   | Right w with runTCM (inferTypeF {{fl = fl}} (CtxLet Γ x u a) v) ρ in iv
...     | Left _ = case i of λ ()
...     | Right (c , d) with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u a) (unType c) (sortType (typeSort c))) ρ
...       | Left _ = case i of λ ()
...       | Right z with i
...         | refl with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u a) v (weakenType (subBindDrop subRefl) b)) ρ in jv
...           | Left _ = case j of λ ()
...           | Right e =
  map-ok (runTCM (convertType Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) b)) b) ρ)
    (TyConv (TyLet t e)) j λ cv h k → transport (Trace ρ (TyLet t d)) k
      (under w z (worker fl ρ (CtxLet Γ x u a) v iv jv) h)

-- Conversely, replay precisely these casts against a successful inference.
-- The body run is recovered from inference, not supplied by the caller.
@0 replay : ∀ (fl : Fuel) (ρ : TCEnv) {Γ : Context α} {u a b}
  {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → Trace ρ d e → runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right (a , d)
  → runTCM (checkTypeF {{fl = fl}} Γ u b) ρ ≡ Right e
replay None ρ _ ()
replay (More {{fl}}) ρ {Γ = Γ} {u} {a} {b} {d} (one p h) i =
  trans (factor Γ u p fl ρ b)
    (trans (cong (either Left (λ r → runTCM (checkCoerce Γ u r b) ρ)) i)
      (cong (λ m → TyConv d <$> m) h))
replay (More {{fl}}) ρ {Γ = Γ} {b = b} (under {x = x} {u} {v = v} {e = e} w z tr h) i
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ
... | Left _ = case i of λ ()
... | Right (a , t) with runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ
...   | Left _ = case i of λ ()
...   | Right _ with runTCM (inferTypeF {{fl = fl}} (CtxLet Γ x u a) v) ρ in iv
...     | Left _ = case i of λ ()
...     | Right (c , s) with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u a) (unType c) (sortType (typeSort c))) ρ
...       | Left _ = case i of λ ()
...       | Right _ with i
...         | refl rewrite replay fl ρ tr iv = cong (λ m → TyConv (TyLet t e) <$> m) h

-- Public checking also validates the requested type at the same fuel.
@0 FormationRun : TCEnv → (Γ : Context α) → Type α → Set
FormationRun ρ Γ b = Σ[ w ∈ WfType Γ b ]
  runTCM (checkTypeF {{fl = tcFuel ρ}} Γ (unType b) (sortType (typeSort b))) ρ ≡ Right w

@0 explain : ∀ (ρ : TCEnv) {Γ : Context α} {u a b} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → runTCM (inferType Γ u) ρ ≡ Right (a , d)
  → runTCM (checkType Γ u b) ρ ≡ Right e
  → FormationRun ρ Γ b × Trace ρ d e
explain ρ {Γ = Γ} {u} {a} {b} {d} {e} i j =
  form j , worker (tcFuel ρ) ρ Γ u (infer-worker {Γ = Γ} {u} ρ i) (check-worker ρ j)
  where
  @0 form : runTCM (checkType Γ u b) ρ ≡ Right e → FormationRun ρ Γ b
  form h with runTCM (checkTypeF {{fl = tcFuel ρ}} Γ (unType b) (sortType (typeSort b))) ρ
  ... | Left _ = case h of λ ()
  ... | Right w = w , refl

@0 reconstruct : ∀ (ρ : TCEnv) {Γ : Context α} {u a b} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → runTCM (inferType Γ u) ρ ≡ Right (a , d)
  → FormationRun ρ Γ b × Trace ρ d e
  → runTCM (checkType Γ u b) ρ ≡ Right e
reconstruct ρ {Γ = Γ} {u} i ((w , h) , tr)
  rewrite h | replay (tcFuel ρ) ρ tr (infer-worker {Γ = Γ} {u} ρ i) = refl

@0 NonLet : Term α → Set
NonLet (TLet _ _ _) = ⊥
NonLet _ = ⊤

@0 conversion : ∀ {ρ} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → NonLet u → Trace ρ d e → Γ ⊢ a ≅ᵀ b
conversion _ (one {cv = cv} _ _) = cv
conversion () (under _ _ _ _)

-- No conversion algebra or fragment evidence is needed for non-let heads.
@0 public-conversion : ∀ (ρ : TCEnv) {Γ : Context α} {u a b}
  {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → NonLet u → runTCM (inferType Γ u) ρ ≡ Right (a , d)
  → runTCM (checkType Γ u b) ρ ≡ Right e
  → WfType Γ a × ((Γ ⊢ a ≅ᵀ b) × WfType Γ b)
public-conversion ρ {Γ = Γ} {u} {a} {b} {d} {e} p i j =
  infer-valid {env = ρ} {d = d} i ,
  conversion p (snd (explain ρ {Γ = Γ} {u} {a} {b} {d} {e} i j)) ,
  check-valid {env = ρ} {d = e} j

-- For all non-let heads the only additional intrinsic obligation at
-- checking time is recursive formation of the target type.
@0 split : ∀ {ρ} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → NonLet u → Trace ρ d e → Certified e → Certified d × Formed Γ b
split _ (one _ _) (suc n , w , t) = (n , t) , n , w
split () (under _ _ _ _)

@0 combine : ∀ {ρ} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → NonLet u → Trace ρ d e → Certified d × Formed Γ b → Certified e
combine {d = d} _ (one {cv = cv} _ _) ((n , t) , w) = attach (TyConv d cv) w n t
combine () (under _ _ _ _)
