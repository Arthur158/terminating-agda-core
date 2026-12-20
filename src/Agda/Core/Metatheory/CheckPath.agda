{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck

open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CheckerCoverage using (attach; join)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substType-id)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-weaken-drop)
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary; factor)
open import Agda.Core.Metatheory.CheckerTransfer using (check-worker; map-ok; bind-ok)
open import Agda.Core.Metatheory.CheckerIntroductions
open import Agda.Core.Metatheory.IntroductionCoverage using (cast)
open import Agda.Core.Metatheory.WorkerFormation using (Supports; target)
import Agda.Core.Metatheory.IntrinsicDepth as H
import Agda.Core.Metatheory.IntrinsicChecker as I

module Agda.Core.Metatheory.CheckPath
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

-- A checking run may terminate at a constructor or pass through a
-- lambda. Neither requires that the term also admit inference.
@0 Terminal : Term α → Set
Terminal (TDataCon _ _) = ⊤
Terminal (TRecCon _ _) = ⊤
Terminal u = Ordinary u

data Path : ∀ {@0 α} {Γ : Context α} {u a} → Γ ⊢ u ∶ a → Set where
  stop : ∀ {Γ : Context α} {u a b} {d : Γ ⊢ u ∶ a} {cv : Γ ⊢ a ≅ᵀ b} →
    Terminal u → Path (TyConv d cv)
  binding : ∀ {Γ : Context α} {x u a b} {v : Term (α ▸ x)}
    {t : Γ ⊢ u ∶ a} {e : CtxLet Γ x u a ⊢ v ∶ weakenType (subBindDrop subRefl) b}
    {cv : Γ ⊢ substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) b) ≅ᵀ b} →
    Path e → Path (TyConv (TyLet t e) cv)
  abstraction : ∀ {Γ : Context α} {x q a b} {v : Term (α ▸ x)} {c : Type (α ▸ x)}
    {t : (Γ , x ∶ a) ⊢ v ∶ c}
    {cv : Γ ⊢ El (piSort (typeSort a) (typeSort c)) (TPi q x a c) ≅ᵀ b} →
    Path t → Path (TyConv (TyLam {q = q} t) cv)

private
  @0 ordinary : ∀ (fl : Fuel) (ρ : TCEnv) {Γ : Context α} {u a} {d : Γ ⊢ u ∶ a} →
    Ordinary u → Terminal u →
    runTCM (checkTypeF {{fl = More {{fl}}}} Γ u a) ρ ≡ Right d → Path d
  ordinary fl ρ {Γ = Γ} {u} {a} h p eq =
    bind-ok (runTCM (inferTypeF {{fl = More {{fl}}}} Γ u) ρ)
      {f = λ r → runTCM (checkCoerce Γ u r a) ρ}
      (trans (sym (factor Γ u h fl ρ a)) eq) λ r _ ec →
    map-ok (runTCM (convertType Γ (fst r) a) ρ) (TyConv (snd r)) ec λ cv _ ed →
      transport Path ed (stop p)

@0 follow : (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (u : Term α) (a : Type α) {d : Γ ⊢ u ∶ a} →
  runTCM (checkTypeF {{fl = fl}} Γ u a) ρ ≡ Right d → Path d
follow None ρ Γ u a ()
follow (More {{fl}}) ρ Γ (TVar x) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TDef d) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TData d ps is) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TRec rn pars) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TApp u e) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TCase d r u bs rt) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TProj rt projFunc) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TPi q x dom b) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TSort s) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ TLevel a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ TLZero a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TLSuc u) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TLMax u v) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TPrimTy pt) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TLit lit) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TAnn u t) a = ordinary fl ρ tt tt
follow (More {{fl}}) ρ Γ (TDataCon c us) a eq with data-success fl ρ Γ c us a eq
... | data-intro _ _ _ _ _ _ = stop tt
follow (More {{fl}}) ρ Γ (TRecCon r us) a eq with record-success fl ρ Γ r us a eq
... | record-intro _ _ _ _ _ _ = stop tt
follow (More {{fl}}) ρ Γ (TLam x v) a eq with lambda-success fl ρ Γ x v a eq
... | lambda-intro _ _ _ _ _ t et _ = abstraction (follow fl ρ _ v _ et)
follow (More {{fl}}) ρ Γ (TLet x u v) a eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ
... | Left _ = case eq of λ ()
... | Right (b , t) with runTCM (checkTypeF {{fl = fl}} Γ (unType b) (sortType (typeSort b))) ρ
...   | Left _ = case eq of λ ()
...   | Right _ with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) a)) ρ in es
...     | Left _ = case eq of λ ()
...     | Right s =
  map-ok (runTCM (convertType Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) a)) a) ρ)
    (TyConv (TyLet t s)) eq λ cv _ h →
      transport Path h (binding (follow fl ρ (CtxLet Γ x u b) v _ es))

@0 path : (ρ : TCEnv) {d : Γ ⊢ u ∶ a} →
  runTCM (checkType Γ u a) ρ ≡ Right d → Path d
path {Γ = Γ} {u} {a} ρ eq = follow (tcFuel ρ) ρ Γ u a (check-worker ρ eq)

-- The target at a let is sufficient for its pre-conversion result:
-- substituting the bound value cancels the weakening. At a lambda
-- the domain and actual Pi before the cast must both be formed.
@0 Below : {d : Γ ⊢ u ∶ a} → Path d → Set
Below (stop {d = t} _) = Certified t
Below {Γ = Γ} {a = b} (binding {x = x} {u = v} {a = a} {t = t} p) =
  Certified t × (Formed (CtxLet Γ x v a) (weakenType (subBindDrop subRefl) b) × Below p)
Below {Γ = Γ} (abstraction {x = x} {q} {a} {c = c} p) =
  Formed Γ (El (piSort (typeSort a) (typeSort c)) (TPi q x a c)) ×
  (Formed Γ a × (Formed (Γ , x ∶ a) c × Below p))

@0 necessary : {d : Γ ⊢ u ∶ a} (p : Path d) → Certified d → Formed Γ a × Below p
necessary (stop _) (suc n , w , t) = (n , w) , n , t
necessary (binding p) (suc (suc n) , w , _ , t , h) =
  (suc n , w) , (n , t) , necessary p (n , h)
necessary (abstraction p) (suc (suc n) , w , f , g , h) =
  (suc n , w) , (n , f) , (n , g) , necessary p (n , h)

@0 sufficient : {d : Γ ⊢ u ∶ a} (p : Path d) → Formed Γ a → Below p → Certified d
sufficient (stop {d = t} {cv} _) w h = cast {t = t} cv w h
sufficient {Γ = Γ} {a = b} (binding {x = x} {u = v} {t = t} {e = e} {cv = cv} p) w (h , z , r) =
  let n , pair = join t e h (sufficient p z r)
      eq = trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) v b) (substType-id (singScope Γ) b)
  in cast {t = TyLet t e} cv w (attach (TyLet t e) (transport (Formed Γ) (sym eq) w) n pair)
sufficient {Γ = Γ} (abstraction {q = q} {a} {t = t} {cv} p) w (f , (m , g) , z , r) =
  let n , h = sufficient p z r
      j , l , k = H.merge m n
  in cast {t = TyLam {q = q} t} cv w
    (attach (TyLam t) f j (H.form l Γ a g , H.inspect k t h))

@0 assemble : (ρ : TCEnv) {d : Γ ⊢ u ∶ a} (eq : runTCM (checkType Γ u a) ρ ≡ Right d) →
  Supports Γ a → Below (path ρ eq) → Certified d
assemble ρ eq h = sufficient (path ρ eq) (target ρ h eq)

-- Search depth applies only to the individual obligations. Binder
-- descent is structural and never spends a unit of that budget.
@0 solve : {d : Γ ⊢ u ∶ a} (p : Path d) → Nat → TCM (Below p)
solve (stop {d = t} _) n = I.certify n t
solve {Γ = Γ} {a = b} (binding {x = x} {u = v} {a = a} {t = t} p) n = do
  h ← I.certify n t
  f ← I.formed n (CtxLet Γ x v a) (weakenType (subBindDrop subRefl) b)
  r ← solve p n
  return (h , f , r)
solve {Γ = Γ} (abstraction {x = x} {q} {a} {c = c} p) n = do
  f ← I.formed n Γ (El (piSort (typeSort a) (typeSort c)) (TPi q x a c))
  g ← I.formed n Γ a
  z ← I.formed n (Γ , x ∶ a) c
  r ← solve p n
  return (f , g , z , r)

@0 certify : (ρ : TCEnv) {d : Γ ⊢ u ∶ a} → runTCM (checkType Γ u a) ρ ≡ Right d →
  Nat → TCM (Certified d)
certify {Γ = Γ} {a = a} ρ eq n = do
  w ← I.formed n Γ a
  h ← solve (path ρ eq) n
  return (sufficient (path ρ eq) w h)

-- One entry point for arbitrary public checks. Success preserves both
-- the original run equation and the exact recursive certificate.
@0 Accepted : TCEnv → (Γ : Context α) → Term α → Type α → Set
Accepted ρ Γ u a = Σ[ d ∈ (Γ ⊢ u ∶ a) ]
  ((runTCM (checkType Γ u a) ρ ≡ Right d) × Certified d)

@0 check : (ρ : TCEnv) (Γ : Context α) (u : Term α) (a : Type α) →
  Nat → Either TCError (Accepted ρ Γ u a)
check ρ Γ u a n with runTCM (checkType Γ u a) ρ in eq
... | Left err = Left err
... | Right d with runTCM (certify ρ {d = d} eq n) ρ
...   | Left err = Left err
...   | Right h = Right (d , refl , h)
