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
infer ρ Γ u = certify (infer-body Γ u) (runTCM (inferType Γ u) ρ)
  (λ h eq → eq , snd (public-result (synth (snd (snd h))) ρ eq))

@0 check : (ρ : TCEnv) (Γ : Context α) (u : Term α) (a : Type α) →
  Maybe (Either TCError (Accepted ρ Γ u a))
check ρ Γ u a = certify (check-body Γ u a) (runTCM (checkType Γ u a) ρ)
  (λ h eq → eq , C.public-check (intro (snd h) (original (shape (snd h)))) ρ eq)

@0 infer-exact : (ρ : TCEnv) (Γ : Context α) (u : Term α) →
  project (infer ρ Γ u) ≡ (runTCM (inferType Γ u) ρ <$ infer-body Γ u)
infer-exact ρ Γ u = forget (infer-body Γ u) (runTCM (inferType Γ u) ρ)
  (λ h eq → eq , snd (public-result (synth (snd (snd h))) ρ eq))

@0 check-exact : (ρ : TCEnv) (Γ : Context α) (u : Term α) (a : Type α) →
  project (check ρ Γ u a) ≡ (runTCM (checkType Γ u a) ρ <$ check-body Γ u a)
check-exact ρ Γ u a = forget (check-body Γ u a) (runTCM (checkType Γ u a) ρ)
  (λ h eq → eq , C.public-check (intro (snd h) (original (shape (snd h)))) ρ eq)
