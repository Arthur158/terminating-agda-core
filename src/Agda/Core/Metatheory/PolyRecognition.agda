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
open import Agda.Core.Metatheory.DependentApplication using (public-result; Exact)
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
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary; factor)

import Agda.Core.Metatheory.PolyLevels as L
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)

@0 Source : Context α → Term α → Set
Source Γ u = Σ[ a ∈ Type _ ] L.Binding Γ u a

private
  @0 level-code : Exact Γ TLevel (sortType levelSort)
  level-code None ρ ()
  level-code (More {{fl}}) ρ refl = refl , C.attach TyLevel (original (set-at z)) 0 tt

  open import Agda.Core.Metatheory.LevelFamilies using (covered; index; kind)
  open import Agda.Core.Metatheory.PolyFamilies using (sort-of; pi-kind)

  @0 pi-code : ∀ {Γ : Context α} {x q a n} {b : Type (α ▸ x)} →
    Poly Γ (pi q a b) n → Exact Γ (TPi q x a b) (sortType (piSort (typeSort a) (typeSort b)))
  pi-code _ None ρ ()
  pi-code {Γ = Γ} {x} {q} {a@(El _ _)} {b = b@(El _ _)} (arr p r) (More {{fl}}) ρ eq =
    pi-result eq , fst pi-covered fl ρ eq
    where
    @0 pi-covered : C.Covered Γ (TPi q x a b)
    pi-covered = C.pi-term q (C.check-at (covered (index (sort-of p))) level-type)
      (C.check-at (covered (index (sort-of r))) level-type) (domain p) (domain r)
      (kind (pi-kind (sort-of p) (sort-of r)))

    @0 pi-result : ∀ {t} → runTCM (inferTypeF {{fl = More {{fl}}}} Γ (TPi q x a b)) ρ ≡ Right t →
      fst t ≡ sortType (piSort (typeSort a) (typeSort b))
    pi-result e with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) ρ
    ... | Left _ = case e of λ ()
    ... | Right _ with runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ a) (annotationLevel (typeSort b)) levelType) ρ
    ...   | Left _ = case e of λ ()
    ...   | Right _ with runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ
    ...     | Left _ = case e of λ ()
    ...     | Right _ with runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ a) (unType b) (sortType (typeSort b))) ρ
    ...       | Left _ = case e of λ ()
    ...       | Right _ = case e of λ where refl → refl

open import Agda.Core.Metatheory.PolyMobility using (mobile; mobile-code; mobile-type)

import Agda.Core.Metatheory.PolyResidual as R
import Agda.Core.Metatheory.PolyImages as Images
open import Agda.Core.Metatheory.PolyFamilies using (valid)

@0 Results : Context α → Type α → Set
Results Γ a = Σ[ n ∈ Nat ] R.Stable Γ a n

-- Prefer recounting the result, since substituting a function type
-- can expose more arrows than were present in the declaration.
@0 close-result : (Γ : Context α) (x : Name) (u : Term α) (a : Type α)
  (b : Type (α ▸ x)) → Maybe (Images.Image Γ u a) →
  Maybe (Results Γ (substTop (singScope Γ) u b))
close-result Γ x u a b im with family Γ (substTop (singScope Γ) u b)
... | Just (n , p) = Just (n , R.start-stable p)
... | Nothing = do
  h ← im
  n , p ← family (CtxLet Γ x u a) b
  Just (n , R.close-let h p)

private
  @0 bound-image : L.Binding Γ u a → Maybe (Images.Image Γ u a)
  bound-image {a = El (STyp TLZero) TLevel} h = Just (Images.level (snd h))
  bound-image _ = Nothing

  @0 prefer : ∀ {A : Set} → Maybe A → Maybe A → Maybe A
  prefer (Just t) _ = Just t
  prefer Nothing t = t

  @0 computed-call : (v : Term α) → Source Γ u → Maybe (L.Argument Γ v levelType) →
    Maybe (Source Γ (TApp u v))
  computed-call {Γ = Γ} v (ty@(El s (TPi q x (El (STyp TLZero) TLevel) b)) , f) calc = do
    suc n , p ← family Γ ty
    h , m ← calc
    Just (_ , L.call-stable f (h , m) (R.apply-stable (R.start-stable p) (Images.level m)))
  computed-call _ _ _ = Nothing

@0 source : (Γ : Context α) (u : Term α) → Maybe (Source Γ u)
@0 calculation : (Γ : Context α) (u : Term α) → Maybe (L.Calculation Γ u)

-- Unlike a worker certificate alone, this result can be used again
-- under binders in the type of the enclosing computation.
@0 moving : (Γ : Context α) (u : Term α) → Maybe (Source Γ u)
@0 argument : (Γ : Context α) (v : Term α) (a : Type α) → Maybe (L.Argument Γ v a)

private
  @0 advance : (v : Term α) → Source Γ u → ((a : Type α) → Maybe (L.Argument Γ v a)) → Maybe (Source Γ (TApp u v))
  advance {Γ = Γ} v (El s (TPi q x a b) , f) arg = do
    r ← arg a
    _ , p ← family Γ (substTop (singScope Γ) v b)
    Just (_ , L.bind-app f r p)
  advance _ _ _ = Nothing

argument Γ v a with code Γ v a
... | Just p = Just (code-checks p , mobile-code p)
... | Nothing with check-body Γ v a
...   | Just (_ , t) = Just (intro t (original (shape t)) , mobile t)
argument Γ (TLet x u v) a | Nothing | Nothing = do
  b , h ← moving Γ u
  _ , p ← family Γ a
  r ← argument (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) a)
  Just (L.let-argument h r p)
argument _ _ _ | Nothing | Nothing = Nothing

moving Γ u with infer-body Γ u
... | Just (a , _ , p) = Just (a , L.bound p)
moving Γ TLZero | Nothing = Just (_ , fst L.zero′)
moving Γ TLevel | Nothing = Just (_ , level-code , mobile-type lev)
moving Γ (TPi q x a b) | Nothing = do
  _ , p ← family Γ (pi q a b)
  Just (_ , pi-code p , mobile-type p)
moving Γ (TLet x u v) | Nothing = do
  a , f ← moving Γ u
  b , g ← moving (CtxLet Γ x u a) v
  _ , p ← close-result Γ x u a b (bound-image f)
  Just (_ , L.close-stable f g p)
moving Γ (TApp u v) | Nothing = do
  f ← moving Γ u
  prefer (advance v f (argument Γ v)) (computed-call v f (argument Γ v levelType))
moving _ _ | Nothing = Nothing

source Γ u with infer-body Γ u
... | Just (a , _ , p) = Just (a , L.bound p)
... | Nothing with calculation Γ u
...   | Just h = Just (levelType , fst h)
...   | Nothing = moving Γ u

calculation Γ TLZero = Just L.zero′
calculation Γ (TLSuc l) = L.up <$> calculation Γ l
calculation Γ (TLMax l k) = L.maximum′ <$> calculation Γ l <*> calculation Γ k
calculation Γ (TLet x u v) = do
  a , h ← source Γ u
  k ← calculation (CtxLet Γ x u a) v
  Just (L.let-level h k)
calculation Γ (TApp u v) with check-body Γ (TApp u v) levelType
... | Just (_ , p) = Just (L.from-body p)
... | Nothing = do
  a , f ← moving Γ (TApp u v)
  Erased refl ← same a levelType
  Just (L.app-level f)
calculation Γ u = do
  _ , p ← check-body Γ u levelType
  Just (L.from-body p)

-- Keep the simple route for terms which can only be certified after
-- observing the worker. The second route reconstructs a mobile typing.
@0 basic : (Γ : Context α) (v : Term α) → Maybe (A.LevelCheck Γ v)
basic Γ v with S.input Γ v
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

import Agda.Core.Metatheory.PolyMobileChain as M

@0 Route : Context α → Term α → Set
Route Γ u = Σ[ a ∈ Type _ ] Σ[ n ∈ Nat ] M.Run Γ u a n

private
  @0 from-binding : (Γ : Context α) (u : Term α) → Maybe (Route Γ u)
  from-binding Γ (TLet x u v) = do
    a , f ← moving Γ u
    b , g ← moving (CtxLet Γ x u a) v
    n , p ← close-result Γ x u a b (bound-image f)
    Just (_ , n , M.begin-run (L.close-stable f g p) p)
  from-binding Γ u = do
    a , f ← moving Γ u
    n , p ← family Γ a
    Just (a , n , M.begin-run f (R.start-stable p))

  @0 final-level : (v : Term α) → Maybe (Route Γ v) → Maybe (A.LevelCheck Γ v)
  final-level (TApp _ _) (Just (_ , _ , h)) = Just (M.as-level tt h)
  final-level (TLSuc _) (Just (_ , _ , h)) = Just (M.as-level tt h)
  final-level (TLMax _ _) (Just (_ , _ , h)) = Just (M.as-level tt h)
  final-level _ _ = Nothing

  @0 as-input : (Γ : Context α) (v : Term α) (a : Type α) → Maybe (M.Supply Γ v a)
  as-input Γ TLevel a = do
    p ← S.input Γ TLevel
    Just (M.ordinary p tt A.offer-level)
  as-input Γ v a = do
    o , h ← plain v
    p ← S.input Γ v
    Just (M.ordinary p o (A.ordinary-input p o h))

  @0 continue-run : (v : Term α) → Maybe (Route Γ u) →
    ((a : Type α) → Maybe (M.Supply Γ v a)) → Maybe (Route Γ (TApp u v))
  continue-run v (Just (El s (TPi q x a b) , suc n , f)) arg = do
    h ← arg a
    Just (_ , n , M.consume f h)
  continue-run _ _ _ = Nothing

import Agda.Core.Metatheory.PolyRunLet as D
open import Agda.Core.Checkers.Converter using (synEqTerm)

import Agda.Core.Metatheory.PolyEscape as E
import Agda.Core.Metatheory.PolyReplay as B
open import Agda.Core.Metatheory.AuditSupport using (fuel)

-- This search runs in the outer context and never recurses on
-- substituted syntax. Its fuel is independent of the worker being
-- certified. Exhaustion here is a recognition miss.
private
  @0 outer-code : (Γ : Context α) (v : Term α) (a : Type α) → Maybe (A.Offer Γ v a)
  outer-code Γ TLevel _ = Just A.offer-level
  outer-code Γ (TSort (STyp k)) _ = A.offer-set-check <$> basic Γ k
  outer-code Γ v _ = do
    o , p ← plain v
    t ← S.input Γ v
    Just (A.ordinary-input t o p)

  @0 outer-result : (ρ : TCEnv) (Γ : Context α) (a : Type α) → Maybe (Results Γ a)
  outer-result ρ Γ (El (STyp l) v) = do
    h ← basic Γ l
    k ← outer-code Γ v (sortType (STyp l))
    p ← E.recheck ρ h k
    Just (0 , p)
  outer-result _ _ _ = Nothing

open import Agda.Core.Metatheory.SimpleWeakening using (Mobile)

@0 Closing : (Γ : Context α) (u : Term α) → Type α → Type α → Set
Closing Γ u a b = Σ[ n ∈ Nat ] (Mobile Γ u a → R.Stable Γ b n)

private
  @0 from-source : (Γ : Context α) (x : Name) (u : Term α) (a : Type α)
    (b : Type (α ▸ x)) → Maybe (Closing Γ u a (substTop (singScope Γ) u b))
  from-source Γ x u (El (STyp TLZero) TLevel) b = do
    n , p ← family (CtxLet Γ x u levelType) b
    Just (n , λ m → R.close-let (Images.level m) p)
  from-source _ _ _ _ _ = Nothing

-- Count fresh arrows first, then try the source telescope before
-- falling back to a check that proves formation only.
@0 escape-result : (ρ : TCEnv) (Γ : Context α) (x : Name) (u : Term α)
  (a : Type α) (b : Type (α ▸ x)) → Maybe (Closing Γ u a (substTop (singScope Γ) u b))
escape-result ρ Γ x u a b with family Γ (substTop (singScope Γ) u b)
... | Just (n , p) = Just (n , λ _ → R.start-stable p)
... | Nothing = prefer (from-source Γ x u a b) (do
  n , p ← outer-result ρ Γ (substTop (singScope Γ) u b)
  Just (n , λ _ → p))

@0 search-env : TCEnv
search-env = MkTCEnv (sing sig) (fuel 48)

-- Under a let the type of the new variable can be outside Poly.
-- Keep the source evidence as a parameter until the binding succeeds.
@0 Using : Set → Context α → Term α → Set
Using P Γ v = Σ[ a ∈ Type _ ] Σ[ n ∈ Nat ] (P → M.Run Γ v a n)

private
  @0 lift-route : ∀ {P : Set} → Maybe (Route Γ v) → Maybe (Using P Γ v)
  lift-route Nothing = Nothing
  lift-route (Just (a , i , h)) = Just (a , i , λ _ → h)

  @0 delayed : (Γ : Context α) (x : Name) (u : Term α) (v : Term (α ▸ x)) →
    Route Γ u → ((a : Type α) (i : Nat) → Maybe (Using (R.Stable Γ a i) (CtxLet Γ x u a) v)) →
    Maybe (Route Γ (TLet x u v))
  delayed Γ x u v (a , i , h) body with synEqTerm v (TVar (⟨ x ⟩ inHere))
  ... | Just (Erased refl) = Just (a , i , D.rebound h)
  ... | Nothing = do
    b , _ , g ← body a i
    n , p ← escape-result search-env Γ x u a b
    Just (_ , n , D.let-run h g (λ m _ → p m))

  @0 via-run : (Γ : Context α) (v : Term α) (a : Type α) →
    Maybe (Route Γ v) → Maybe (M.Supply Γ v a)
  via-run Γ v a r = do
    o , p ← plain v
    _ , _ , h ← r
    Just (D.run-supply o p h)

private
  @0 local-apply : ∀ {P : Set} (v : Term α) → Using P Γ u →
    ((a : Type α) → Maybe (M.Supply Γ v a)) → Maybe (Using P Γ (TApp u v))
  local-apply v (El s (TPi q x a b) , suc n , f) arg = do
    h ← arg a
    Just (_ , n , λ p → M.consume (f p) h)
  local-apply _ _ _ = Nothing

  @0 independent : ∀ {P : Set} → Maybe (A.LevelCheck Γ v) →
    Maybe (P → A.LevelCheck Γ v)
  independent Nothing = Nothing
  independent (Just h) = Just (λ _ → h)

-- Keep the remaining telescope when the substituted result falls
-- outside the grammar. Only the bound variable can start this path.
@0 Replay : (Γ : Context α) (x : Name) (u : Term α) → Type α → Nat → Term (α ▸ x) → Set
Replay Γ x u a i v = Σ[ b ∈ Type _ ] Σ[ n ∈ Nat ] B.Local Γ x u a i v b n

@0 pending : (Γ : Context α) (v : Term α) (a : Type α) → Maybe (B.Pending Γ v a)
pending Γ v (El (STyp TLZero) TLevel) = do
  h ← basic Γ v
  B.replay search-env (A.offer-computation h)
pending Γ v (El _ (TPi _ _ _ _)) = Just (λ _ cw → (λ ()) , (λ l ()))
pending Γ v a = do
  h ← outer-code Γ v a
  B.replay search-env h

private
  @0 replay-step : ∀ {Γ : Context α} {x u a i} {f : Term (α ▸ x)}
    (v : Term (α ▸ x)) → Replay Γ x u a i f →
    ((d : Type (α ▸ x)) → Maybe (M.Supply (CtxLet Γ x u a) v d)) →
    Maybe (Replay Γ x u a i (TApp f v))
  replay-step {Γ = Γ} {x} {u} v (El s (TPi q y d b) , suc n , h) arg = do
    k ← arg d
    let σ = idSubst (singScope Γ) ▹ x ↦ u
    m ← pending Γ (substTerm σ v) (substType σ d)
    Just (_ , n , B.advance {σ = σ} h k m)
  replay-step _ _ _ = Nothing

@0 replay-body : (Γ : Context α) (x : Name) (u : Term α) (a : Type α) (i : Nat)
  (v : Term (α ▸ x)) → Maybe (Replay Γ x u a i v)
@0 local-run : ∀ {P : Set} {n} (Γ : Context α) (i : NameIn α) →
  (P → R.Stable Γ (lookupVar Γ i) n) → (v : Term α) → Maybe (Using P Γ v)
@0 local-level : ∀ {P : Set} {n} (Γ : Context α) (i : NameIn α) →
  (P → R.Stable Γ (lookupVar Γ i) n) → (v : Term α) → Maybe (P → A.LevelCheck Γ v)
@0 route : (Γ : Context α) (u : Term α) → Maybe (Route Γ u)
@0 level-check : (Γ : Context α) (v : Term α) → Maybe (A.LevelCheck Γ v)
@0 supply : (Γ : Context α) (v : Term α) (a : Type α) → Maybe (M.Supply Γ v a)

@0 delayed-level : (Γ : Context α) (v : Term α) → Maybe (A.LevelCheck Γ v)

-- Infer the binding before choosing the context for the body.
route Γ (TLet x u v) = prefer (from-binding Γ (TLet x u v)) (do
  f@(a , i , h) ← route Γ u
  prefer (delayed Γ x u v f (λ b j →
    let Δ = CtxLet Γ x u b
    in prefer (lift-route (route Δ v)) (local-run Δ (⟨ x ⟩ inHere) (D.top Γ x u b j) v)))
    (do
      b , n , g ← replay-body Γ x u a i v
      Just (_ , n , B.close h g)))
route Γ (TApp u v) = prefer (continue-run v (route Γ u) (supply Γ v))
  (from-binding Γ (TApp u v))
route Γ (TLSuc l) = do
  h ← level-check Γ l
  Just (_ , 0 , M.successor h)
route Γ (TLMax l k) = do
  h ← level-check Γ l
  j ← level-check Γ k
  Just (_ , 0 , M.maximum′ h j)
route Γ u = from-binding Γ u

level-check Γ v = prefer (basic Γ v) (delayed-level Γ v)

delayed-level Γ (TLet x u v) = do
  a , n , f ← route Γ u
  let Δ = CtxLet Γ x u a
  k ← prefer (independent (level-check Δ v))
    (local-level Δ (⟨ x ⟩ inHere) (D.top Γ x u a n) v)
  Just (D.let-level f k)
delayed-level Γ v = final-level v (route Γ v)

supply Γ v (El (STyp TLZero) TLevel) = M.computed <$> level-check Γ v
supply Γ v a@(El s (TPi q x d b)) = do
  h , m ← argument Γ v a
  Just (λ _ _ fl ρ eq → h fl ρ eq , m , (λ cw → (λ ()) , (λ l ())))
supply Γ (TSort (STyp l)) a = do
  h ← level-check Γ l
  Just (M.supply-set h)
supply Γ v a = prefer (as-input Γ v a) (via-run Γ v a (route Γ v))

replay-body Γ x u a i (TVar j) = do
  Erased refl ← synEqTerm (TVar j) (TVar (⟨ x ⟩ inHere))
  Just (_ , i , B.start Γ x u a i)
replay-body Γ x u a i (TApp f v) = do
  g ← replay-body Γ x u a i f
  replay-step v g (supply (CtxLet Γ x u a) v)
replay-body _ _ _ _ _ _ = Nothing

local-run Γ i h (TVar j) = do
  Erased refl ← synEqTerm (TVar j) (TVar i)
  Just (_ , _ , λ p → D.variable-run (h p))
local-run Γ i h (TApp f v) = do
  g ← local-run Γ i h f
  local-apply v g (supply Γ v)
local-run _ _ _ _ = Nothing

local-level Γ i h (TLSuc l) = do
  k ← prefer (independent (level-check Γ l)) (local-level Γ i h l)
  Just (λ p → M.as-level tt (M.successor (k p)))
local-level Γ i h (TLMax l r) = do
  k ← prefer (independent (level-check Γ l)) (local-level Γ i h l)
  j ← prefer (independent (level-check Γ r)) (local-level Γ i h r)
  Just (λ p → M.as-level tt (M.maximum′ (k p) (j p)))
local-level Γ i h v = do
  o , _ ← plain v
  _ , _ , r ← local-run Γ i h v
  Just (λ p → M.as-level o (r p))

private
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

@0 Spine : Context α → Term α → Set
Spine Γ u = Σ[ a ∈ Type _ ] Σ[ n ∈ Nat ] Chain Γ u a n

private
  @0 extend : (v : Term α) → Spine Γ u → ((a : Type α) → Maybe (A.Offer Γ v a)) → Maybe (Spine Γ (TApp u v))
  extend {Γ = Γ} v (El s (TPi q x a b) , suc n , f) arg = do
    h ← arg a
    Just (_ , n , A.resume f h)
  extend _ _ _ = Nothing

  @0 inferred-image : (Γ : Context α) (u : Term α) (a : Type α) → Maybe (Images.Image Γ u a)
  inferred-image Γ u (El (STyp TLZero) TLevel) = do
    (_ , m) , _ ← calculation Γ u
    Just (Images.level m)
  inferred-image _ _ _ = Nothing

  @0 seed : Found Γ u → Spine Γ u
  seed (a , n , t) = a , n , λ fl ρ eq →
    let e , c = synth t fl ρ eq in e , c , initial (shape t)

  -- Recount the arrows of the substituted result. A type variable in
  -- the body can be replaced by a function type when the let closes.
  @0 restart : ∀ {Γ : Context α} {u a n} →
    Exact Γ u a → Poly Γ a n → Chain Γ u a n
  restart h p fl ρ eq = let e , c = h fl ρ eq in e , c , initial p

open import Agda.Core.Metatheory.CoreTypingMetatheory using (ctxWk-let)
open import Agda.Core.Metatheory.PolySubstitution using (wk-poly)

-- Checking a let can succeed even if its body is a bare lambda.
@0 check-result : ∀ {n} (Γ : Context α) (u : Term α) (a : Type α) →
  Poly Γ a n → Maybe (C.Checks Γ u a)
@0 offer : (Γ : Context α) (v : Term α) (a : Type α) → Maybe (A.Offer Γ v a)
-- Prefer a complete body witness, which can recover extra arrows
-- introduced by substitution. Otherwise advance the declaration spine.
@0 spine : (Γ : Context α) (u : Term α) → Maybe (Spine Γ u)

offer Γ v a with simple-offer Γ v a
... | Just h = Just h
... | Nothing = fallback v a
  where
  @0 fallback : (u : Term _) (b : Type _) → Maybe (A.Offer Γ u b)
  fallback u (El s (TPi q x d b)) = do
    Erased refl ← synEqSort s (piSort (typeSort d) (typeSort b))
    _ , p ← family Γ (pi q d b)
    h ← check-result Γ u (pi q d b) p
    Just (function-arg (λ _ → h))
  fallback u a = do
    o , p ← plain u
    _ , _ , h ← route Γ u
    Just (D.run-offer o p h)

spine Γ u with infer-body Γ u
... | Just t = Just (seed t)
spine Γ TLevel | Nothing = Just (_ , 0 , restart level-code (set-at z))
spine Γ (TPi q x a b) | Nothing = do
  _ , h ← family Γ (pi q a b)
  _ , p ← family Γ (sortType (piSort (typeSort a) (typeSort b)))
  Just (_ , _ , restart (pi-code h) p)
spine Γ (TLet x u v) | Nothing = prefer direct recovered
  where
  @0 direct : Maybe (Spine Γ (TLet x u v))
  direct = do
    a , _ , h ← spine Γ u
    b , _ , k ← spine (CtxLet Γ x u a) v
    n , p ← close-result Γ x u a b (inferred-image Γ u a)
    let r = R.current p
    Just (_ , n , λ fl ρ eq →
      let e , c = L.infer-let (exact h) (exact k) (valid r) fl ρ eq in e , c , r)
  @0 recovered : Maybe (Spine Γ (TLet x u v))
  recovered = do
    a , n , h ← route Γ (TLet x u v)
    Just (a , n , λ fl ρ eq →
      let e , c , _ , p = h fl ρ eq in e , c , R.current p)
spine Γ (TApp u v) | Nothing = do
  f ← spine Γ u
  extend v f (offer Γ v)
spine Γ u | Nothing = do
  (h , _) , _ ← calculation Γ u
  Just (levelType , 0 , λ fl ρ eq → let e , c = h fl ρ eq in e , c , stop level-type)

check-result Γ (TLet x u v) a p = do
  b , _ , h ← spine Γ u
  k ← check-result (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) a)
    (wk-poly (ctxWk-let Γ u b) p)
  Just (L.check-let (exact h) k (original p))
check-result Γ (TLam x v) a p = do
  _ , h ← check-body Γ (TLam x v) a
  Just (intro h (original p))
check-result Γ u a p = do
  o ← ordinary-head u
  _ , _ , f ← spine Γ u
  Just (C.check-at ((λ fl ρ eq → snd (exact f (More {{fl}}) ρ eq)) , factor Γ u o) (original p))
  where
  @0 ordinary-head : (v : Term _) → Maybe (Ordinary v)
  ordinary-head (TVar _) = Just tt
  ordinary-head (TAnn _ _) = Just tt
  ordinary-head (TApp _ _) = Just tt
  ordinary-head TLevel = Just tt
  ordinary-head (TPi _ _ _ _) = Just tt
  ordinary-head TLZero = Just tt
  ordinary-head (TLSuc _) = Just tt
  ordinary-head (TLMax _ _) = Just tt
  ordinary-head _ = Nothing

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
coverage Γ u (El (STyp TLZero) TLevel) | Nothing with level-check Γ u
... | Just h = Just (C.public-check (λ fl ρ eq → fst (h fl ρ eq)))
... | Nothing = C.public-check <$> check-result Γ u levelType lev
coverage Γ (TLet x u v) a | Nothing = do
  _ , p ← family Γ a
  h ← check-result Γ (TLet x u v) a p
  Just (C.public-check h)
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
