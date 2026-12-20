{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter using (synEqSort; synEqTerm)
open import Agda.Core.Metatheory.SimpleFormation
import Agda.Core.Metatheory.SimpleAccess as A
import Agda.Core.Metatheory.SimpleValidity as V
import Agda.Core.Metatheory.CheckPath as P

module Agda.Core.Metatheory.SimpleRecognition
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name

@0 number : (u : Term α) → Maybe (Height u)
number TLZero = Just z
number (TLSuc l) = s′ <$> number l
number (TLMax l k) = m <$> number l <*> number k
number _ = Nothing

-- Only accept the stored sort of a canonical simple type. A convertible
-- but syntactically different sort is outside this recognition rule.
private
  @0 same-sort : ∀ {s u} (k : Sort α) → Simple (El s u) → Maybe (Simple (El k u))
  same-sort {s = s} k p with synEqSort s k
  ... | Nothing = Nothing
  ... | Just (Erased refl) = Just p

@0 shape : (a : Type α) → Maybe (Simple a)
shape (El k TLevel) = same-sort k lev
shape (El k (TPrimTy t)) = same-sort k prim
shape (El k (TSort (STyp l))) = do
  h ← number l
  same-sort k (sort h)
shape (El k (TPi q x a b)) = do
  p ← shape a
  r ← shape b
  same-sort k (arr p r)
shape _ = Nothing

@0 context : (Γ : Context α) → Maybe (Local Γ)
context CtxEmpty = Just empty
context (CtxExtend Γ x a) = extend <$> context Γ <*> shape a
context (CtxLet Γ x u a) = define <$> context Γ <*> shape a

@0 term : (u : Term α) → Maybe (Fragment u)
term (TVar x) = Just var
term (TDef f) = def <$> shape (getType sig f)
term TLZero = Just base
term (TLSuc l) = rise <$> term l
term (TLMax l k) = join <$> term l <*> term k
term (TLit _) = Just literal
term TLevel = Just level
term (TPrimTy _) = Just prim-term
term (TSort (STyp l)) = universe <$> number l
term (TPi q x a b) = pi <$> shape a <*> shape b
term (TLam x u) = lam <$> term u
term (TApp u v) = app <$> term u <*> term v
term (TAnn u a) = ann <$> term u <*> shape a
term (TLet x u v) = let-in <$> term u <*> term v
term _ = Nothing

-- Inspect only the free variables of the recognized fragment.
@0 input : (Γ : Context α) (u : Term α) → Maybe (A.Input Γ u)
input Γ u = do
  h ← term u
  r ← A.scan {P = A.Entry Γ} (λ i → shape (lookupVar Γ i)) h
  Just (h , r)

@0 Inferred : TCEnv → (Γ : Context α) → Term α → Set
Inferred ρ Γ u = Σ[ r ∈ (Σ[ a ∈ Type _ ] Γ ⊢ u ∶ a) ]
  ((runTCM (inferType Γ u) ρ ≡ Right r) × V.Result r)

-- Nothing means the fragment did not apply. Within the fragment the
-- only failure is the original checker error. No certificate search.
private
  @0 enrich : ∀ {A : Set} {B : @0 A → Set} (r : Either TCError A) →
    (∀ {x} → r ≡ Right x → B x) → Either TCError (Σ A B)
  enrich (Left err) _ = Left err
  enrich (Right x) f = Right (x , f refl)

  @0 check-known : (ρ : TCEnv) (Γ : Context α) (u : Term α) (a : Type α) →
    A.Input Γ u → Simple a → Either TCError (P.Accepted ρ Γ u a)
  check-known ρ Γ u a h p =
    enrich (runTCM (checkType Γ u a) ρ) (λ eq → eq , V.checked-input ρ h p eq)

  @0 infer-known : (ρ : TCEnv) (Γ : Context α) (u : Term α) →
    A.Input Γ u → Either TCError (Inferred ρ Γ u)
  infer-known ρ Γ u h =
    enrich (runTCM (inferType Γ u) ρ) (λ eq → eq , V.inferred-input {Γ = Γ} ρ h eq)

@0 check : (ρ : TCEnv) (Γ : Context α) (u : Term α) (a : Type α) →
  Maybe (Either TCError (P.Accepted ρ Γ u a))
check ρ Γ u a = check-known ρ Γ u a <$> input Γ u <*> shape a

@0 infer : (ρ : TCEnv) (Γ : Context α) (u : Term α) → Maybe (Either TCError (Inferred ρ Γ u))
infer ρ Γ u = infer-known ρ Γ u <$> input Γ u

-- Recognition is complete for the stated syntax, independently of
-- whether type checking will succeed.
private
  @0 number-ok : ∀ {l : Term α} (h : Height l) → number l ≡ Just h
  number-ok z = refl
  number-ok (s′ h) rewrite number-ok h = refl
  number-ok (m h k) rewrite number-ok h | number-ok k = refl

  @0 identical : ∀ {l : Term α} → Height l → synEqTerm l l ≡ Just (Erased refl)
  identical z = refl
  identical (s′ h) rewrite identical h = refl
  identical (m h k) rewrite identical h | identical k = refl

  @0 same-ok : ∀ {s : Sort α} {u} (h : Simple (El s u)) →
    same-sort s h ≡ Just h
  same-ok h with finite h
  ... | at p rewrite identical p = refl

@0 shape-ok : ∀ {a : Type α} (p : Simple a) → shape a ≡ Just p
shape-ok lev = refl
shape-ok prim = refl
shape-ok (sort p) rewrite number-ok p = same-ok (sort p)
shape-ok (arr p r) rewrite shape-ok p | shape-ok r = same-ok (arr p r)

@0 context-ok : ∀ {Γ : Context α} (g : Local Γ) → context Γ ≡ Just g
context-ok empty = refl
context-ok (extend g p) rewrite context-ok g | shape-ok p = refl
context-ok (define g p) rewrite context-ok g | shape-ok p = refl

@0 term-ok : ∀ {u : Term α} (h : Fragment u) → term u ≡ Just h
term-ok var = refl
term-ok (def p) rewrite shape-ok p = refl
term-ok base = refl
term-ok (rise h) rewrite term-ok h = refl
term-ok (join h k) rewrite term-ok h | term-ok k = refl
term-ok literal = refl
term-ok level = refl
term-ok prim-term = refl
term-ok (universe h) rewrite number-ok h = refl
term-ok (pi p r) rewrite shape-ok p | shape-ok r = refl
term-ok (lam h) rewrite term-ok h = refl
term-ok (app h k) rewrite term-ok h | term-ok k = refl
term-ok (ann h p) rewrite term-ok h | shape-ok p = refl
term-ok (let-in h k) rewrite term-ok h | term-ok k = refl

@0 input-ok : ∀ {Γ : Context α} {u} (p : A.Input Γ u) → input Γ u ≡ Just p
input-ok {Γ = Γ} (h , r) rewrite term-ok h
  | A.scan-ok {P = A.Entry Γ} {f = λ i → shape (lookupVar Γ i)} (λ _ → shape-ok) h r = refl

-- Drop only the extra evidence. This preserves even the checker error
-- or the exact derivation, with the original budget and environment.
@0 project : ∀ {A : Set} {B : @0 A → Set} →
  Maybe (Either TCError (Σ A B)) → Maybe (Either TCError A)
project Nothing = Nothing
project (Just (Left err)) = Just (Left err)
project (Just (Right (x , _))) = Just (Right x)

private
  @0 project-enrich : ∀ {A : Set} {B : @0 A → Set} (r : Either TCError A)
    (f : ∀ {x} → r ≡ Right x → B x) → project (Just (enrich {B = B} r f)) ≡ Just r
  project-enrich (Left _) f = refl
  project-enrich (Right _) f = refl

@0 check-input-exact : ∀ {Γ : Context α} {u a} (ρ : TCEnv) → A.Input Γ u → Simple a →
  project (check ρ Γ u a) ≡ Just (runTCM (checkType Γ u a) ρ)
check-input-exact {Γ = Γ} {u} {a} ρ h p rewrite input-ok {Γ = Γ} h | shape-ok p
  = project-enrich (runTCM (checkType Γ u a) ρ) (λ eq → eq , V.checked-input ρ h p eq)

@0 infer-input-exact : ∀ {Γ : Context α} {u} (ρ : TCEnv) → A.Input Γ u →
  project (infer ρ Γ u) ≡ Just (runTCM (inferType Γ u) ρ)
infer-input-exact {Γ = Γ} {u} ρ h rewrite input-ok {Γ = Γ} h
  = project-enrich (runTCM (inferType Γ u) ρ) (λ eq → eq , V.inferred-input {Γ = Γ} ρ h eq)

@0 check-exact : ∀ {Γ : Context α} {u a} (ρ : TCEnv) → Local Γ → Fragment u → Simple a →
  project (check ρ Γ u a) ≡ Just (runTCM (checkType Γ u a) ρ)
check-exact {Γ = Γ} ρ g h = check-input-exact {Γ = Γ} ρ (A.local-input g h)

@0 infer-exact : ∀ {Γ : Context α} {u} (ρ : TCEnv) → Local Γ → Fragment u →
  project (infer ρ Γ u) ≡ Just (runTCM (inferType Γ u) ρ)
infer-exact {Γ = Γ} ρ g h = infer-input-exact {Γ = Γ} ρ (A.local-input g h)
