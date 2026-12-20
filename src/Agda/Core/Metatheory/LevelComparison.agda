{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Metatheory.CheckerCompleteness

open import Agda.Core.Metatheory.ConversionReduction
module Agda.Core.Metatheory.LevelComparison
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- Right-hand paths choose a branch of a maximum and count successors.
-- The other branch need not be normalized.
@0 same-name : (x : NameIn α) → decNamesIn x x ≡ (True ⟨ refl ⟩)
same-name x with decNamesIn x x
... | True ⟨ refl ⟩ = refl
... | False ⟨ bad ⟩ = case bad refl of λ ()

@0 var-result : (Γ : Context α) (x : NameIn α) (m : Maybe (Term α))
  (e : lookupLet Γ (proj₂ x) ≡ m) → m ≡ Nothing → ∀ env →
  Σ[ d ∈ (Γ ⊢ TVar x ~ TVar x ∶ lookupVar Γ x) ]
    runTCM (neutralLookup Γ x m e) env ≡ Right (lookupVar Γ x , d)
var-result Γ x .Nothing e refl env = CNVar e , refl

@0 neutral-var : (Γ : Context α) (x : NameIn α) → lookupLet Γ (proj₂ x) ≡ Nothing
  → ∀ fl env → Σ[ d ∈ (Γ ⊢ TVar x ~ TVar x ∶ lookupVar Γ x) ]
    runTCM (convertNeutral {{fl = More {{fl}}}} Γ (TVar x) (TVar x)) env ≡ Right (lookupVar Γ x , d)
neutral-var Γ x e fl env rewrite same-name x = var-result Γ x _ refl e env

data Path (Γ : Context α) : Term α → Index → Term α → Set where
  at-zero : ∀ {v} → ReducesTo Γ v TLZero → Path Γ TLZero Zero v
  at-suc : ∀ {v w} → ReducesTo Γ v (TLSuc w) → Path Γ TLZero Zero v
  at-var : ∀ {v x} → ReducesTo Γ v (TVar x) → Path Γ TLZero Zero v
  at-self : ∀ {v x} → ReducesTo Γ v (TVar x) → lookupLet Γ (proj₂ x) ≡ Nothing →
    Path Γ (TVar x) Zero v
  under-suc : ∀ {x v w} → ReducesTo Γ v (TLSuc w) → Path Γ (TVar x) Zero w →
    Path Γ (TVar x) Zero v
  consume : ∀ {k v w} → ReducesTo Γ v (TLSuc w) → Path Γ TLZero k w → Path Γ TLZero (Suc k) v
  consume-var : ∀ {x k v w} → ReducesTo Γ v (TLSuc w) → Path Γ (TVar x) k w → Path Γ (TVar x) (Suc k) v
  left-max : ∀ {u k v l r} → ReducesTo Γ v (TLMax l r) → Path Γ u k l → Path Γ u k v
  right-max : ∀ {u k v l r} → ReducesTo Γ v (TLMax l r) → Path Γ u k r → Path Γ u k v

@0 Reaches : Context α → Index → Term α → Set
Reaches Γ = Path Γ TLZero

data Below (Γ : Context α) : Term α → Index → Term α → Set where
  free : ∀ {u x k v} → ReducesTo Γ u (TVar x) → Path Γ (TVar x) k v → Below Γ u k v
  bottom : ∀ {u k v} → ReducesTo Γ u TLZero → Reaches Γ k v → Below Γ u k v
  successor : ∀ {u w k v} → ReducesTo Γ u (TLSuc w) → Below Γ w (Suc k) v → Below Γ u k v
  maximum-of : ∀ {u l r k v} → ReducesTo Γ u (TLMax l r)
    → Below Γ l k v → Below Γ r k v → Below Γ u k v

@0 first-ok : ∀ {A : Set} (env : TCEnv) (m n : TCM A) → TCMOk env m → TCMOk env (tryTCM m n)
first-ok env m n (x , e) rewrite e = x , refl

@0 mapped : ∀ {A B : Set} (env : TCEnv) (f : A → B) (m : TCM A)
  → TCMOk env m → TCMOk env (f <$> m)
mapped env f m (x , e) = f x , map-right f e

@0 atom-step : (rs : Singleton sig) (Γ : Context α) (u : Term α) (k : Index) (v w : Term α)
  → ReducesTo Γ v w
  → EventuallyOkGen rs (λ fl → checkLevelLeqAtomWhnf {{fl = fl}} Γ u k w)
  → EventuallyOkGen rs (λ fl → checkLevelLeqAtom {{fl = fl}} Γ u k v)
atom-step (sing sig) Γ u k v w (⟨ sing sig ⟩ (f ⟨ p ⟩)) (n , h) =
  More {{maxFuel f n}} , λ where
    fe (More {{fl}}) le (FLeMore lr) →
      let m = fLe-trans (fLe-step (maxFuel f n)) le
          pv = more-state Γ (sing sig) (makeState v) (fLe-trans (fLe-maxL f n) m) p
          ev = succeeds Γ (sing sig) fe v w pv
          cv , ec = h fe fl (fLe-trans (fLe-maxR f n) m) (fLe-trans (fLe-maxR f n) lr)
      in _ , either-right ev (map-right _ ec)

@0 reach-ok : (rs : Singleton sig) (Γ : Context α) → ∀ {u k v} → Path Γ u k v
  → EventuallyOkGen rs (λ fl → checkLevelLeqAtom {{fl = fl}} Γ u k v)
reach-ok rs Γ (at-zero p) = atom-step rs Γ TLZero Zero _ TLZero p (None , λ _ _ _ _ → LLZero , refl)
reach-ok rs Γ (at-suc p) = atom-step rs Γ TLZero Zero _ (TLSuc _) p (None , λ _ _ _ _ → LLZero , refl)
reach-ok rs Γ (at-var {x = x} p) = atom-step rs Γ TLZero Zero _ (TVar x) p (None , λ _ _ _ _ → LLZero , refl)
reach-ok rs Γ (at-self {x = x} p no) = atom-step rs Γ (TVar x) Zero _ (TVar x) p
  (More {{None}} , λ where
    fe (More {{fl}}) _ (FLeMore _) →
      let d , e = neutral-var Γ x no fl (MkTCEnv rs fe)
      in LLNeu d , either-right e refl)
reach-ok rs Γ (under-suc {x} {v} {w} p a) =
  let n , h = reach-ok rs Γ a
  in atom-step rs Γ (TVar x) Zero v (TLSuc w) p (n , λ fe fr le lr →
    mapped _ LLSucR (checkLevelLeqAtom {{fl = fr}} Γ (TVar x) Zero w) (h fe fr le lr))
reach-ok rs Γ (consume {k} {v} {w} p a) =
  let n , h = reach-ok rs Γ a
  in atom-step rs Γ TLZero (Suc k) v (TLSuc w) p (n , λ fe fr le lr →
    mapped _ LLSucBoth (checkLevelLeqAtom {{fl = fr}} Γ TLZero k w) (h fe fr le lr))
reach-ok rs Γ (consume-var {x} {k} {v} {w} p a) =
  let n , h = reach-ok rs Γ a
  in atom-step rs Γ (TVar x) (Suc k) v (TLSuc w) p (n , λ fe fr le lr →
    mapped _ LLSucBoth (checkLevelLeqAtom {{fl = fr}} Γ (TVar x) k w) (h fe fr le lr))
reach-ok rs Γ (left-max {u} {k} {v} {l} {r} p a) =
  let n , h = reach-ok rs Γ a
  in atom-step rs Γ u k v (TLMax l r) p (n , λ fe fr le lr →
    first-ok (MkTCEnv rs fe) (LLMaxR1 <$> checkLevelLeqAtom {{fl = fr}} Γ u k l)
      (LLMaxR2 <$> checkLevelLeqAtom {{fl = fr}} Γ u k r)
      (mapped _ LLMaxR1 (checkLevelLeqAtom {{fl = fr}} Γ u k l) (h fe fr le lr)))
reach-ok rs Γ (right-max {u} {k} {v} {l} {r} p a) =
  let n , h = reach-ok rs Γ a
  in atom-step rs Γ u k v (TLMax l r) p (n , λ fe fr le lr →
    second-ok (MkTCEnv rs fe) (LLMaxR1 <$> checkLevelLeqAtom {{fl = fr}} Γ u k l)
      (LLMaxR2 <$> checkLevelLeqAtom {{fl = fr}} Γ u k r)
      (mapped _ LLMaxR2 (checkLevelLeqAtom {{fl = fr}} Γ u k r) (h fe fr le lr)))

@0 level-fallback : (Γ : Context α) (u : Term α) (k : Index) (v : Term α) (fl : Fuel) →
  TCM (Γ ⊢ u +[ k ]≤ˡ v)
level-fallback Γ u k v fl = do
  u' ⟨ ru ⟩ ← reduceTo Γ u
  LLRedL ru <$> checkLevelLeqWhnfL {{fl = fl}} Γ u' k v

@0 level-choice : (Γ : Context α) (u : Term α) (k : Index) (v : Term α) (fl : Fuel) (env : TCEnv)
  → TCMOk env (level-fallback Γ u k v fl)
  → TCMOk env (checkLevelLeqF {{fl = More {{fl}}}} Γ u k v)
level-choice Γ u (Suc k) v fl env h = h
level-choice Γ u Zero v fl env h with synEqTerm u v
... | Just (Erased refl) = LLRefl , refl
... | Nothing = h

@0 level-step : (rs : Singleton sig) (Γ : Context α) (u w : Term α) (k : Index) (v : Term α)
  → ReducesTo Γ u w
  → EventuallyOkGen rs (λ fl → checkLevelLeqWhnfL {{fl = fl}} Γ w k v)
  → EventuallyOkGen rs (λ fl → checkLevelLeqF {{fl = fl}} Γ u k v)
level-step (sing sig) Γ u w k v (⟨ sing sig ⟩ (f ⟨ p ⟩)) (n , h) =
  More {{maxFuel f n}} , λ where
    fe (More {{fl}}) le (FLeMore lr) →
      let m = fLe-trans (fLe-step (maxFuel f n)) le
          pu = more-state Γ (sing sig) (makeState u) (fLe-trans (fLe-maxL f n) m) p
          eu = succeeds Γ (sing sig) fe u w pu
          cv , ec = h fe fl (fLe-trans (fLe-maxR f n) m) (fLe-trans (fLe-maxR f n) lr)
      in level-choice Γ u k v fl _ (_ , either-right eu (map-right _ ec))

@0 both : ∀ {A B C : Set} (env : TCEnv) (f : A → B → C) (m : TCM A) (n : TCM B)
  → TCMOk env m → TCMOk env n → TCMOk env (f <$> m <*> n)
both env f m n (x , ex) (y , ey) rewrite ex | ey = f x y , refl

@0 below-ok : (rs : Singleton sig) (Γ : Context α) → ∀ {u k v} → Below Γ u k v
  → EventuallyOkGen rs (λ fl → checkLevelLeqF {{fl = fl}} Γ u k v)
below-ok rs Γ (free {u} {x} {k} {v} p a) = level-step rs Γ u (TVar x) k v p (reach-ok rs Γ a)
below-ok rs Γ (bottom {u} {k} {v} p a) = level-step rs Γ u TLZero k v p (reach-ok rs Γ a)
below-ok rs Γ (successor {u} {w} {k} {v} p a) =
  let n , h = below-ok rs Γ a
  in level-step rs Γ u (TLSuc w) k v p (n , λ fe fr le lr →
    mapped _ LLSucL (checkLevelLeqF {{fl = fr}} Γ w (Suc k) v) (h fe fr le lr))
below-ok rs Γ (maximum-of {u} {l} {r} {k} {v} p a b) =
  let n , h = below-ok rs Γ a
      m , g = below-ok rs Γ b
      i = fLe-maxL n m
      j = fLe-maxR n m
  in level-step rs Γ u (TLMax l r) k v p (maxFuel n m , λ fe fr le lr →
    both _ LLMaxL (checkLevelLeqF {{fl = fr}} Γ l k v) (checkLevelLeqF {{fl = fr}} Γ r k v)
      (h fe fr (fLe-trans i le) (fLe-trans i lr)) (g fe fr (fLe-trans j le) (fLe-trans j lr)))

-- Both directions are required and both sorts must belong to the same
-- family. Matching numeric heights alone never changes Prop into Set.
data SortPath (Γ : Context α) : Sort α → Sort α → Set where
  equal-sort : ∀ {s} → synEqSort s s ≡ Just (Erased refl) → SortPath Γ s s
  types : ∀ {u v} → Below Γ u Zero v → Below Γ v Zero u → SortPath Γ (STyp u) (STyp v)
  props : ∀ {u v} → Below Γ u Zero v → Below Γ v Zero u → SortPath Γ (SProp u) (SProp v)
  strict : ∀ {u v} → Below Γ u Zero v → Below Γ v Zero u → SortPath Γ (SSSet u) (SSSet v)

@0 sort-choice : (Γ : Context α) (s t : Sort α) (env : TCEnv) (fl : Fuel)
  → TCMOk env (convSortsSlow {{fl = fl}} Γ s t)
  → TCMOk env (convSortsF {{fl = fl}} Γ s t)
sort-choice Γ s t env fl h with synEqSort s t
... | Just (Erased refl) = CSortRefl , refl
... | Nothing = h

@0 dual : (rs : Singleton sig) (Γ : Context α) (u v : Term α) (s t : Sort α)
  → Below Γ u Zero v → Below Γ v Zero u
  → (∀ env fl → TCMOk env (checkLevelLeqF {{fl = fl}} Γ u Zero v)
      → TCMOk env (checkLevelLeqF {{fl = fl}} Γ v Zero u)
      → TCMOk env (convSortsSlow {{fl = fl}} Γ s t))
  → EventuallyOkGen rs (λ fl → convSortsF {{fl = fl}} Γ s t)
dual rs Γ u v s t p q k =
  let n , h = below-ok rs Γ p
      m , g = below-ok rs Γ q
      i = fLe-maxL n m
      j = fLe-maxR n m
  in maxFuel n m , λ fe fr le lr → sort-choice Γ s t _ fr
      (k (MkTCEnv rs fe) fr (h fe fr (fLe-trans i le) (fLe-trans i lr))
                           (g fe fr (fLe-trans j le) (fLe-trans j lr)))

@0 sorts : (rs : Singleton sig) (Γ : Context α) → ∀ {s t} → SortPath Γ s t
  → EventuallyOkGen rs (λ fl → convSortsF {{fl = fl}} Γ s t)
sorts rs Γ (equal-sort {s} e) = None , λ fe fr _ _ → go s s refl e (MkTCEnv rs fe) fr
  where
    @0 go : ∀ s t (eq : s ≡ t) → synEqSort s t ≡ Just (Erased eq)
      → ∀ env fl → TCMOk env (convSortsF {{fl = fl}} Γ s t)
    go s t eq h env fl with synEqSort s t | h
    ... | Just (Erased refl) | _ = CSortRefl , refl
    ... | Nothing | ()
sorts rs Γ (types {u} {v} p q) = dual rs Γ u v (STyp u) (STyp v) p q λ env fl →
  both env CSortTyp (checkLevelLeqF {{fl = fl}} Γ u Zero v) (checkLevelLeqF {{fl = fl}} Γ v Zero u)
sorts rs Γ (props {u} {v} p q) = dual rs Γ u v (SProp u) (SProp v) p q λ env fl →
  both env CSortProp (checkLevelLeqF {{fl = fl}} Γ u Zero v) (checkLevelLeqF {{fl = fl}} Γ v Zero u)
sorts rs Γ (strict {u} {v} p q) = dual rs Γ u v (SSSet u) (SSSet v) p q λ env fl →
  both env CSortSSet (checkLevelLeqF {{fl = fl}} Γ u Zero v) (checkLevelLeqF {{fl = fl}} Γ v Zero u)
