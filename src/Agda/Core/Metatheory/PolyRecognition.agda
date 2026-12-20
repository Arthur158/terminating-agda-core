{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter using (synEqType; synEqSort)
open import Agda.Core.Metatheory.LevelFamilies using (Expr; var; z; up; mx)
open import Agda.Core.Metatheory.PolyStrengthening using (locate)
open import Agda.Core.Metatheory.PolyFamilies using (Poly; lev; set-at; ref; arr; original)
open import Agda.Core.Metatheory.PolyChecking hiding (check)
open import Agda.Core.Metatheory.DependentApplication using (public-result)
import Agda.Core.Metatheory.CheckerCoverage as C

module Agda.Core.Metatheory.PolyRecognition
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α

@0 expression : (Γ : Context α) (l : Term α) → Maybe (Expr Γ l)
expression Γ TLZero = Just z
expression Γ (TLSuc l) = up <$> expression Γ l
expression Γ (TLMax l k) = mx <$> expression Γ l <*> expression Γ k
expression Γ (TVar i) = do
  Erased e ← synEqType (lookupVar Γ i) levelType
  Just (var (locate Γ i e))
expression _ _ = Nothing

@0 Family : Context α → Type α → Set
Family Γ a = Σ[ n ∈ Nat ] Poly Γ a n

private
  @0 align : ∀ {s u n} (k : Sort α) → Poly Γ (El s u) n → Maybe (Family Γ (El k u))
  align {s = s} {n = n} k p with synEqSort s k
  ... | Just (Erased refl) = Just (n , p)
  ... | Nothing = Nothing

@0 family : (Γ : Context α) (a : Type α) → Maybe (Family Γ a)
family Γ (El s TLevel) = align s lev
family Γ (El s (TSort (STyp l))) = do
  h ← expression Γ l
  align s (set-at h)
family Γ (El (STyp l) (TVar i)) = do
  h ← expression Γ l
  Erased e ← synEqType (lookupVar Γ i) (sortType (STyp l))
  Just (0 , ref h e)
family Γ (El s (TPi q x a b)) = do
  _ , p ← family Γ a
  _ , r ← family (Γ , x ∶ a) b
  align s (arr p r)
family _ _ = Nothing

@0 code : (Γ : Context α) (v : Term α) (a : Type α) → Maybe (Code Γ v a)
code Γ v (El (STyp TLZero) TLevel) = as-level <$> expression Γ v
code Γ v (El s (TSort (STyp l))) = do
  Erased refl ← synEqSort s (STyp (TLSuc l))
  _ , p ← family Γ (El (STyp l) v)
  Just (as-type p)
code _ _ _ = Nothing

@0 binder : (x y : Name) → Dec (x ≡ y)
binder x y with (x == y) | isEquality x y
... | True | e = True ⟨ e ⟩
... | False | e = False ⟨ e ⟩

-- The core fast equality test skips Pis. Compare their complete syntax
-- here, including quantities, stored sorts and binder names.
@0 same : (a b : Type α) → Maybe (Erase (a ≡ b))
same (El s (TPi q x a b)) (El k (TPi r y c d)) =
  ifDec (binder x y) (λ { {{refl}} →
    ifDec (decQty q r) (λ { {{refl}} → do
      Erased refl ← synEqSort s k
      Erased refl ← same a c
      Erased refl ← same b d
      Just (Erased refl) }) Nothing }) Nothing
same a b = synEqType a b

@0 At : Context α → Term α → Type α → Set
At Γ u a = Σ[ n ∈ Nat ] Body Γ u a n

@0 Found : Context α → Term α → Set
Found Γ u = Σ[ a ∈ Type _ ] At Γ u a

private
  @0 finish : (v : Term α) → Found Γ u →
    ((a : Type α) → Maybe (At Γ v a)) → Maybe (Found Γ (TApp u v))
  finish {Γ = Γ} v (El s (TPi q x a b) , suc m , f) arg
    with synEqSort s (piSort (typeSort a) (typeSort b))
  ... | Nothing = Nothing
  ... | Just (Erased refl) with code Γ v a
  ...   | Just h = Just (_ , _ , call-code f h)
  ...   | Nothing = do
    _ , t ← arg a
    _ , p ← family Γ (substTop (singScope Γ) v b)
    Just (_ , _ , app f t p)
  finish _ _ _ = Nothing

@0 infer-body : (Γ : Context α) (u : Term α) → Maybe (Found Γ u)
@0 check-body : (Γ : Context α) (u : Term α) (a : Type α) → Maybe (At Γ u a)

infer-body Γ (TVar i) = do
  _ , p ← family Γ (lookupVar Γ i)
  Just (_ , _ , use p)
infer-body Γ (TAnn u a) = do
  _ , t ← check-body Γ u a
  Just (_ , _ , annotated-body t)
infer-body Γ (TApp u v) = do
  f ← infer-body Γ u
  finish v f (check-body Γ v)
infer-body _ _ = Nothing

check-body Γ (TLam x u) (El s (TPi q y a b)) =
  ifDec (binder x y) (λ { {{refl}} → do
    Erased refl ← synEqSort s (piSort (typeSort a) (typeSort b))
    _ , p ← family Γ a
    _ , t ← check-body (Γ , x ∶ a) u b
    Just (_ , lam p t) }) Nothing
check-body Γ u a = do
  b , t ← infer-body Γ u
  Erased refl ← same b a
  Just t

open import Agda.Core.Metatheory.CheckPath using (Accepted)
open import Agda.Core.Metatheory.SimpleRecognition using (project)

import Agda.Core.Metatheory.SimpleRecognition as S
import Agda.Core.Metatheory.PolyComputedArguments as A
open import Agda.Core.Metatheory.PolyFamilies using (initial; stop)
open import Agda.Core.Metatheory.TypeSchemes using (pi)
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary)

import Agda.Core.Metatheory.PolyLevels as L
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)

@0 Source : Context α → Term α → Set
Source Γ u = Σ[ a ∈ Type _ ] L.Binding Γ u a

@0 source : (Γ : Context α) (u : Term α) → Maybe (Source Γ u)
@0 calculation : (Γ : Context α) (u : Term α) → Maybe (L.Calculation Γ u)

source Γ u with infer-body Γ u
... | Just (a , _ , p) = Just (a , L.bound p)
... | Nothing = do
  h ← calculation Γ u
  Just (levelType , fst h)

calculation Γ TLZero = Just L.zero′
calculation Γ (TLSuc l) = L.up <$> calculation Γ l
calculation Γ (TLMax l k) = L.maximum′ <$> calculation Γ l <*> calculation Γ k
calculation Γ (TLet x u v) = do
  a , h ← source Γ u
  k ← calculation (CtxLet Γ x u a) v
  Just (L.let-level h k)
calculation Γ u = do
  _ , p ← check-body Γ u levelType
  Just (L.from-body p)

-- Keep the simple route for terms which can only be certified after
-- observing the worker. The second route reconstructs a mobile typing.
@0 level-check : (Γ : Context α) (v : Term α) → Maybe (A.LevelCheck Γ v)
level-check Γ v with S.input Γ v
... | Just p = Just (A.simple-level p)
... | Nothing = do
  (_ , m) , h ← calculation Γ v
  Just (λ fl ρ eq → h fl ρ eq , m)

-- Recognition supplies the argument grammar. The actual conversion and
-- formation proofs are taken from the successful worker and its residual.
private
  @0 plain : (v : Term α) → Maybe (Ordinary v × A.Plain v)
  plain (TVar _) = Just (tt , λ _ _ → refl)
  plain (TDef _) = Just (tt , λ _ _ → refl)
  plain (TApp _ _) = Just (tt , λ _ _ → refl)
  plain (TPi _ _ _ _) = Just (tt , λ _ _ → refl)
  plain TLZero = Just (tt , λ _ _ → refl)
  plain (TLSuc _) = Just (tt , λ _ _ → refl)
  plain (TLMax _ _) = Just (tt , λ _ _ → refl)
  plain (TPrimTy _) = Just (tt , λ _ _ → refl)
  plain (TLit _) = Just (tt , λ _ _ → refl)
  plain (TAnn _ _) = Just (tt , λ _ _ → refl)
  plain _ = Nothing

  @0 simple-offer : (Γ : Context α) (v : Term α) (a : Type α) → Maybe (A.Offer Γ v a)
  simple-offer Γ v (El (STyp TLZero) TLevel) = do
    p ← level-check Γ v
    Just (A.offer-computation p)
  simple-offer Γ TLevel a = Just A.offer-level
  simple-offer Γ (TSort (STyp l)) a = do
    p ← level-check Γ l
    Just (A.offer-set-check p)
  simple-offer Γ v a = do
    o , h ← plain v
    p ← S.input Γ v
    Just (A.ordinary-input p o h)

@0 offer : (Γ : Context α) (v : Term α) (a : Type α) → Maybe (A.Offer Γ v a)
offer Γ v a with simple-offer Γ v a
... | Just h = Just h
... | Nothing = fallback v a
  where
  @0 fallback : (u : Term _) (b : Type _) → Maybe (A.Offer Γ u b)
  fallback u (El s (TPi q x d b)) = do
    Erased refl ← synEqSort s (piSort (typeSort d) (typeSort b))
    _ , h ← check-body Γ u (pi q d b)
    Just (function-arg (intro h))
  fallback _ _ = Nothing

@0 Spine : Context α → Term α → Set
Spine Γ u = Σ[ a ∈ Type _ ] Σ[ n ∈ Nat ] Chain Γ u a n

private
  @0 extend : (v : Term α) → Spine Γ u → Maybe (Spine Γ (TApp u v))
  extend {Γ = Γ} v (El s (TPi q x a b) , suc n , f) = do
    h ← offer Γ v a
    Just (_ , n , A.resume f h)
  extend _ _ = Nothing

  @0 seed : Found Γ u → Spine Γ u
  seed (a , n , t) = a , n , λ fl ρ eq →
    let e , c = synth t fl ρ eq in e , c , initial (shape t)

-- Prefer a complete body witness, which can recover extra arrows
-- introduced by substitution. Otherwise advance the declaration spine.
@0 spine : (Γ : Context α) (u : Term α) → Maybe (Spine Γ u)
spine Γ u with infer-body Γ u
... | Just t = Just (seed t)
spine Γ (TApp u v) | Nothing = do
  f ← spine Γ u
  extend v f
spine Γ u | Nothing = do
  (h , _) , _ ← calculation Γ u
  Just (levelType , 0 , λ fl ρ eq → let e , c = h fl ρ eq in e , c , stop level-type)

@0 Public : (Γ : Context α) → Term α → Type α → Set
Public Γ u a = (ρ : TCEnv) → ∀ {d} → runTCM (checkType Γ u a) ρ ≡ Right d → Certified d

private
  @0 target : (Γ : Context α) (a : Type α) → C.Covered Γ u → Maybe (Public Γ u a)
  target Γ a h with family Γ a
  ... | Just (_ , p) = Just (C.public-covered h (domain p))
  target Γ (El (STyp l) v) h | Nothing = do
    p ← level-check Γ l
    arg ← offer Γ v (sortType (STyp l))
    Just (A.public-target-check p arg h)
  target _ _ _ | Nothing = Nothing

@0 coverage : (Γ : Context α) (u : Term α) (a : Type α) → Maybe (Public Γ u a)
coverage Γ u a with check-body Γ u a
... | Just (_ , h) = Just (C.public-check (intro h (original (shape h))))
coverage Γ (TApp u v) a | Nothing = do
  _ , _ , f ← spine Γ (TApp u v)
  target Γ a ((λ fl ρ eq → snd (exact f (More {{fl}}) ρ eq)) , (λ _ _ _ → refl))
coverage Γ u (El (STyp TLZero) TLevel) | Nothing = do
  h ← level-check Γ u
  Just (C.public-check (λ fl ρ eq → fst (h fl ρ eq)))
coverage _ _ _ | Nothing = Nothing

@0 Inferred : TCEnv → (Γ : Context α) → Term α → Set
Inferred ρ Γ u = Σ[ r ∈ (Σ[ a ∈ Type _ ] Γ ⊢ u ∶ a) ]
  ((runTCM (inferType Γ u) ρ ≡ Right r) × Certified (snd r))

-- A miss is distinct from a checker error, including fuel exhaustion.
private
  @0 certify : ∀ {A H : Set} {B : @0 A → Set} → Maybe H → (r : Either TCError A) →
    (H → ∀ {x} → r ≡ Right x → B x) → Maybe (Either TCError (Σ A B))
  certify Nothing _ _ = Nothing
  certify (Just h) (Left e) _ = Just (Left e)
  certify (Just h) (Right x) f = Just (Right (x , f h refl))

  @0 forget : ∀ {A H : Set} {B : @0 A → Set} (m : Maybe H) (r : Either TCError A)
    (f : H → ∀ {x} → r ≡ Right x → B x) →
    project (certify {B = B} m r f) ≡ (r <$ m)
  forget Nothing _ _ = refl
  forget (Just h) (Left _) _ = refl
  forget (Just h) (Right _) _ = refl

@0 infer : (ρ : TCEnv) (Γ : Context α) (u : Term α) → Maybe (Either TCError (Inferred ρ Γ u))
infer ρ Γ u = certify (spine Γ u) (runTCM (inferType Γ u) ρ)
  (λ h eq → eq , snd (public-result (exact (snd (snd h))) ρ eq))

@0 check : (ρ : TCEnv) (Γ : Context α) (u : Term α) (a : Type α) →
  Maybe (Either TCError (Accepted ρ Γ u a))
check ρ Γ u a = certify (coverage Γ u a) (runTCM (checkType Γ u a) ρ)
  (λ h eq → eq , h ρ eq)

@0 infer-exact : (ρ : TCEnv) (Γ : Context α) (u : Term α) →
  project (infer ρ Γ u) ≡ (runTCM (inferType Γ u) ρ <$ spine Γ u)
infer-exact ρ Γ u = forget (spine Γ u) (runTCM (inferType Γ u) ρ)
  (λ h eq → eq , snd (public-result (exact (snd (snd h))) ρ eq))

@0 check-exact : (ρ : TCEnv) (Γ : Context α) (u : Term α) (a : Type α) →
  project (check ρ Γ u a) ≡ (runTCM (checkType Γ u a) ρ <$ coverage Γ u a)
check-exact ρ Γ u a = forget (coverage Γ u a) (runTCM (checkType Γ u a) ρ)
  (λ h eq → eq , h ρ eq)
