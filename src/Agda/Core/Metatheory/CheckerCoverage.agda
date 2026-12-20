{-# OPTIONS --erasure #-}

-- Build evidence from checker success itself. No input typing
-- derivation, normalization oracle or second checker run is needed.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (convertType)
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.IntrinsicUniverses
open import Agda.Core.Metatheory.CheckerTransfer using (check-worker; infer-worker; bind-ok; map-ok; ann-eq)
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.CheckerCoverage
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α

@0 Synthesizes : (Γ : Context α) → Term α → Set
Synthesizes Γ u = (fl : Fuel) (env : TCEnv) → ∀ {r} →
  runTCM (inferTypeF {{fl = More {{fl}}}} Γ u) env ≡ Right r → Certified (snd r)

@0 Coerces : (Γ : Context α) → Term α → Set
Coerces {α = α} Γ u = (fl : Fuel) (env : TCEnv) (a : Type α) →
  runTCM (checkTypeF {{fl = More {{fl}}}} Γ u a) env ≡
  runTCM (inferTypeF {{fl = More {{fl}}}} Γ u >>= λ r → checkCoerce Γ u r a) env

@0 Covered : (Γ : Context α) → Term α → Set
Covered Γ u = Synthesizes Γ u × Coerces Γ u

@0 Checks : (Γ : Context α) → Term α → Type α → Set
Checks Γ u a = (fl : Fuel) (env : TCEnv) → ∀ {d} →
  runTCM (checkTypeF {{fl = fl}} Γ u a) env ≡ Right d → Certified d

@0 attach : ∀ {Γ : Context α} {u a} (d : Γ ⊢ u ∶ a)
  → Formed Γ a → (n : Nat) → Children n d → Certified d
attach {Γ = Γ} {a = a} d (m , w) n h with H.merge m n
... | k , l , r = suc k , H.form l Γ a w , H.children r d h

@0 check-at : Covered Γ u → Formed Γ a → Checks Γ u a
check-at h w None env ()
check-at {Γ = Γ} {u} {a} (syn , coerce) w (More {{fl}}) env {d} eq =
  bind-ok (runTCM (inferTypeF {{fl = More {{fl}}}} Γ u) env)
    {f = λ r → runTCM (checkCoerce Γ u r a) env}
    (trans (sym (coerce fl env a)) eq) λ r er ec →
  map-ok (runTCM (convertType Γ (fst r) a) env) (TyConv (snd r)) ec λ cv _ ed →
    let n , h = syn fl env er
    in transport Certified ed (attach (TyConv (snd r) cv) w n h)

@0 public-check : Checks Γ u a → (env : TCEnv) → ∀ {d} →
  runTCM (checkType Γ u a) env ≡ Right d → Certified d
public-check h env eq = h (tcFuel env) env (check-worker env eq)

@0 public-infer : Covered Γ u → (env : TCEnv) → ∀ {r} →
  runTCM (inferType Γ u) env ≡ Right r → Certified (snd r)
public-infer {Γ = Γ} {u} (h , _) env@(MkTCEnv _ None) eq =
  case infer-worker {Γ = Γ} {u} env eq of λ ()
public-infer {Γ = Γ} {u} (h , _) env@(MkTCEnv _ (More {{fl}})) eq =
  h fl env (infer-worker {Γ = Γ} {u} env eq)

@0 var : ∀ {Γ : Context α} (x : NameIn α) → Formed Γ (lookupVar Γ x) → Covered Γ (TVar x)
var x w = (λ where _ _ refl → attach TyTVar w 0 tt) , (λ _ _ _ → refl)

@0 def : ∀ {Γ : Context α} (f : NameIn defScope) → Formed Γ (getType sig f) → Covered Γ (TDef f)
def f w = (λ where _ (MkTCEnv (sing sig) _) refl → attach TyDef w 0 tt) , (λ _ _ _ → refl)

@0 level : Covered Γ TLevel
level = (λ where _ _ refl → attach TyLevel (sort-formed {s = levelSort} level-kind) 0 tt) , (λ _ _ _ → refl)

@0 prim-term : (pt : PrimType) → Covered Γ (TPrimTy pt)
prim-term pt = (λ where _ _ refl → attach (TyPrimTy pt) (sort-formed {s = levelSort} level-kind) 0 tt) , (λ _ _ _ → refl)

@0 primitive-type : (pt : PrimType) → Formed Γ (El levelSort (TPrimTy pt))
primitive-type {Γ = Γ} pt =
  let n , h = attach {Γ = Γ} (TyPrimTy pt) (sort-formed {s = levelSort} level-kind) 0 tt
  in n , TyPrimTy pt , h

@0 literal : (l : Literal) → Covered Γ (TLit l)
literal l = (λ where _ _ refl → attach (TyLit l) (primitive-type (litType l)) 0 tt) , (λ _ _ _ → refl)

@0 lzero : Covered Γ TLZero
lzero = (λ where _ _ refl → 1 , (TyLevel , tt) , tt) , (λ _ _ _ → refl)

@0 finish : ∀ {Γ : Context α} {u a} {r : Σ[ b ∈ Type α ] Γ ⊢ u ∶ b}
  (d : Γ ⊢ u ∶ a) → Right {a = TCError} (a , d) ≡ Right r → Certified d → Certified (snd r)
finish d refl h = h

@0 join : ∀ {Γ : Context α} {@0 β : Scope Name} {Δ : Context β} {u a v b}
  (t : Γ ⊢ u ∶ a) (s : Δ ⊢ v ∶ b) → Certified t → Certified s →
  Σ[ n ∈ Nat ] (Tree n t × Tree n s)
join t s (n , p) (m , q) with H.merge n m
... | k , f , g = k , H.inspect f t p , H.inspect g s q

@0 lsuc : Covered Γ u → Covered Γ (TLSuc u)
lsuc {Γ = Γ} {u} h = (λ fl env eq →
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ u levelType) env)
    {f = λ t → Right (levelType , TyLSuc t)} eq λ t et er →
    let n , p = check-at h level-type fl env et
    in finish (TyLSuc t) er (suc n , (TyLevel , tt) , p)) , (λ _ _ _ → refl)

@0 lmax : Covered Γ u → Covered Γ v → Covered Γ (TLMax u v)
lmax {Γ = Γ} {u} {v} h k = (λ fl env eq →
  let right = runTCM (checkTypeF {{fl = fl}} Γ v levelType) env
  in bind-ok (runTCM (checkTypeF {{fl = fl}} Γ u levelType) env)
    {f = λ t → either Left (λ s → Right (levelType , TyLMax t s)) right} eq λ t et e₁ →
  bind-ok right {f = λ s → Right (levelType , TyLMax t s)} e₁ λ s es e₂ →
  let n , p , q = join t s (check-at h level-type fl env et) (check-at k level-type fl env es)
  in finish (TyLMax t s) e₂ (suc n , (TyLevel , tt) , p , q)) , (λ _ _ _ → refl)

@0 set-term : Covered Γ u → Covered Γ (TSort (STyp u))
set-term {Γ = Γ} {u} h = (λ fl env eq →
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ u levelType) env)
    {f = λ t → Right (_ , TyType t)} eq λ t et er →
  let n , p = check-at h level-type fl env et
      w = next-kind {Γ = Γ} {s = STyp u} (n , t , p)
  in finish (TyType t) er (attach (TyType t) (sort-formed {s = sucSort (STyp u)} w) n p)) ,
  (λ _ _ _ → refl)

@0 prop-term : Covered Γ u → Covered Γ (TSort (SProp u))
prop-term {Γ = Γ} {u} h = (λ fl env eq →
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ u levelType) env)
    {f = λ t → Right (_ , TyProp t)} eq λ t et er →
  let n , p = check-at h level-type fl env et
      w = next-kind {Γ = Γ} {s = SProp u} (n , t , p)
  in finish (TyProp t) er (attach (TyProp t) (sort-formed {s = sucSort (SProp u)} w) n p)) ,
  (λ _ _ _ → refl)

@0 strict-term : Covered Γ u → Covered Γ (TSort (SSSet u))
strict-term {Γ = Γ} {u} h = (λ fl env eq →
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ u levelType) env)
    {f = λ t → Right (_ , TySSet t)} eq λ t et er →
  let n , p = check-at h level-type fl env et
      w = next-kind {Γ = Γ} {s = SSSet u} (n , t , p)
  in finish (TySSet t) er (attach (TySSet t) (sort-formed {s = sucSort (SSSet u)} w) n p)) ,
  (λ _ _ _ → refl)

@0 set-inf : (i : Nat) → Covered Γ (TSort (SInf i))
set-inf i = (λ where _ _ refl → attach TyInf (sort-formed {s = sucSort (SInf i)} (0 , tt)) 0 tt) , (λ _ _ _ → refl)

@0 prop-inf : (i : Nat) → Covered Γ (TSort (SPropInf i))
prop-inf i = (λ where _ _ refl → attach TyPropInf (sort-formed {s = sucSort (SPropInf i)} (0 , tt)) 0 tt) , (λ _ _ _ → refl)

@0 strict-inf : (i : Nat) → Covered Γ (TSort (SSSetInf i))
strict-inf i = (λ where _ _ refl → attach TySSetInf (sort-formed {s = sucSort (SSSetInf i)} (0 , tt)) 0 tt) , (λ _ _ _ → refl)

-- For type expressions the successful formation premise supplies both
-- a typed term and a certificate that can be used as a cast target.
@0 TypeCovered : (Γ : Context α) → Type α → Set
TypeCovered Γ a = (fl : Fuel) (env : TCEnv) → ∀ {w} →
  runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) env ≡ Right w →
  Formed Γ a × Certified w

@0 ordinary : ∀ {Γ : Context α} {s u} →
  boundary (El s u) ≡ descend → Kind Γ s → Covered Γ u → TypeCovered Γ (El s u)
ordinary {Γ = Γ} {s} {u} e k h fl env {w} eq =
  let n , t = check-at h (sort-formed {s = s} k) fl env eq
  in (n , w , transport (λ z → Extra z n Γ (El s u) w) (sym e) t) , n , t

@0 level-domain : TypeCovered Γ levelType
level-domain fl env eq = level-type , check-at level (sort-formed {s = levelSort} level-kind) fl env eq

@0 universe-domain : ∀ {Γ : Context α} {s} → Kind Γ s → Covered Γ (TSort s) → TypeCovered Γ (sortType s)
universe-domain {s = s} k h fl env eq =
  sort-formed {s = s} k , check-at h (sort-formed {s = sucSort s} (next-kind {s = s} k)) fl env eq

@0 annotated : Covered Γ (annotationLevel (typeSort a)) → TypeCovered Γ a → (Formed Γ a → Checks Γ u a) → Covered Γ (TAnn u a)
annotated {Γ = Γ} {a} {u} lev h k = (λ fl env eq →
  let raw = runTCM (checkTypeF {{fl = fl}} Γ u a) env
  in bind-ok (runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) env)
    {f = λ dl → either Left (λ t → (_,_) a <$> (TyAnn dl t <$> raw))
      (runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) env)} eq λ dl el e₀ →
  bind-ok (runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) env)
    {f = λ t → (_,_) a <$> (TyAnn dl t <$> raw)} e₀ λ t et e₁ →
  map-ok (TyAnn dl t <$> raw) ((_,_) a) e₁ λ r er e₂ →
  map-ok raw (TyAnn dl t) er λ v ev e₃ →
  let wf , p = h fl env et
      n , ht , hv = join t v p (k wf fl env ev)
      m , hl , ht′ = join dl t (check-at lev level-type fl env el) (n , ht)
      k′ , f , g = H.merge m n
  in finish (TyAnn dl t v) (cong Right (trans (cong ((_,_) a) e₃) e₂))
    (attach (TyAnn dl t v) wf k′ (H.inspect f dl hl , H.inspect f t ht′ , H.inspect g v hv))) ,
  (λ fl env b → ann-eq {Γ = Γ} {u} {a} b env
    (runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) env)
    (runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) env)
    (runTCM (checkTypeF {{fl = fl}} Γ u a) env))

@0 annotation : Covered Γ (annotationLevel (typeSort a)) → TypeCovered Γ a → Covered Γ u → Covered Γ (TAnn u a)
annotation l h k = annotated l h (check-at k)

@0 attach-pi : ∀ {Γ : Context α} {x} {q : Qty} {s u} {k : Sort (α ▸ x)} {v}
  (l : Γ ⊢ annotationLevel s ∶ levelType)
  (r : (Γ , x ∶ El s u) ⊢ annotationLevel k ∶ levelType)
  (t : Γ ⊢ u ∶ sortType s) (d : (Γ , x ∶ El s u) ⊢ v ∶ sortType k) →
  Certified l → Certified r → Certified t → Certified d →
  Kind Γ (piSort s k) → Certified (TyPi {q = q} l r t d)
attach-pi {x = x} {q} {s} {k = k} l r t d hl hr ht hd kind
  with join l r hl hr | join t d ht hd
... | m , a , b | n , c , e with H.merge m n
...   | j , i , o = attach (TyPi {q = q} l r t d)
  (sort-formed {s = piSort {x = x} s k} kind) j
  (H.inspect i l a , H.inspect i r b , H.inspect o t c , H.inspect o d e)

@0 pi-term : ∀ {Γ : Context α} {x} (q : Qty) {a} {b : Type (α ▸ x)}
  → Checks Γ (annotationLevel (typeSort a)) levelType
  → Checks (Γ , x ∶ a) (annotationLevel (typeSort b)) levelType
  → TypeCovered Γ a → TypeCovered (Γ , x ∶ a) b
  → Kind Γ (piSort (typeSort a) (typeSort b)) → Covered Γ (TPi q x a b)
pi-term {Γ = Γ} {x} m {El s u} {El k v} lo hi h j kind = syn , (λ _ _ _ → refl)
  where
  @0 syn : Synthesizes Γ (TPi m x (El s u) (El k v))
  syn fl env eq
    with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel s) levelType) env in el
  ... | Left _ = case eq of λ ()
  ... | Right dl with runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ El s u) (annotationLevel k) levelType) env in ek
  ...   | Left _ = case eq of λ ()
  ...   | Right dk =
    let rhs = runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ El s u) v (sortType k)) env
    in bind-ok (runTCM (checkTypeF {{fl = fl}} Γ u (sortType s)) env)
      {f = λ t → either Left (λ r → Right (_ , TyPi {q = m} dl dk t r)) rhs} eq λ t et e₁ →
    bind-ok rhs {f = λ r → Right (_ , TyPi {q = m} dl dk t r)} e₁ λ r er e₂ →
    finish (TyPi dl dk t r) e₂ (attach-pi dl dk t r (lo fl env el) (hi fl env ek)
      (snd (h fl env et)) (snd (j fl env er)) kind)

@0 public-formation : ∀ {Γ : Context α} {u a} (env : TCEnv) {d : Γ ⊢ u ∶ a}
  → TypeCovered Γ a → runTCM (checkType Γ u a) env ≡ Right d → Formed Γ a
public-formation {Γ = Γ} {u} {a} env h eq
  with runTCM (checkTypeF {{fl = tcFuel env}} Γ (annotationLevel (typeSort a)) levelType) env
... | Left _ = case eq of λ ()
... | Right _ with runTCM (checkTypeF {{fl = tcFuel env}} Γ (unType a) (sortType (typeSort a))) env in ew
... | Left _ = case eq of λ ()
... | Right _ = fst (h (tcFuel env) env ew)

@0 public-covered : Covered Γ u → TypeCovered Γ a → (env : TCEnv) → ∀ {d} →
  runTCM (checkType Γ u a) env ≡ Right d → Certified d
public-covered {Γ = Γ} {u} {a} h w env eq = public-check
  (check-at h (public-formation {Γ = Γ} {u} {a} env w eq)) env eq
