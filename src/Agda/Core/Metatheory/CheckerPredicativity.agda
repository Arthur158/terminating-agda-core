{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Metatheory.LevelDepth
open import Agda.Core.Metatheory.CheckerCompleteness using (TCMOk)
open import Agda.Core.Metatheory.CheckerTransfer using (map-ok; check-worker)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-LSuc)

module Agda.Core.Metatheory.CheckerPredicativity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α

@0 Finite : Context α → Term α → Set
Finite Γ u = Σ[ i ∈ Index ] Depth Γ u i

private
  @0 both : ∀ {A B C P : Set} (env : TCEnv) (f : A → B → C) (m : TCM A) (n : TCM B)
    → TCMOk env (f <$> m <*> n) → (TCMOk env m → TCMOk env n → P) → P
  both env f m n (d , h) k with runTCM m env | runTCM n env
  ... | Left _ | _ = case h of λ ()
  ... | Right _ | Left _ = case h of λ ()
  ... | Right a | Right b = k (a , refl) (b , refl)

  @0 descend : (Γ : Context α) (u v : Term α) (k : Index) (fl : Fuel) (env : TCEnv)
    → TCMOk env (checkLevelLeqF {{fl = More {{fl}}}} Γ u (Suc k) v)
    → Σ[ w ∈ Term α ] ReducesTo Γ u w × TCMOk env (checkLevelLeqWhnfL {{fl = fl}} Γ w (Suc k) v)
  descend Γ u v k fl env (d , h) with runTCM (reduceTo Γ u) env
  ... | Left _ = case h of λ ()
  ... | Right (w ⟨ p ⟩) =
    map-ok (runTCM (checkLevelLeqWhnfL {{fl = fl}} Γ w (Suc k) v) env)
      (LLRedL p) h λ e q _ → w , p , e , q

-- A positive offset disables the syntactic shortcut at every descendant.
-- Successful comparison therefore visits the entire left level tree.
@0 finite : (Γ : Context α) (u v : Term α) (k : Index) (fl : Fuel) (env : TCEnv)
  → TCMOk env (checkLevelLeqF {{fl = fl}} Γ u (Suc k) v) → Finite Γ u
finite Γ u v k None env (_ , ())
finite Γ u v k (More {{fl}}) env ok with descend Γ u v k fl env ok
... | TLSuc a , p , d , h = map-ok
  (runTCM (checkLevelLeqF {{fl = fl}} Γ a (Suc (Suc k)) v) env) LLSucL h λ e q _ →
  let i , l = finite Γ a v (Suc k) fl env (e , q)
  in _ , rise p l
... | TLMax a b , p , h = both env LLMaxL
  (checkLevelLeqF {{fl = fl}} Γ a (Suc k) v)
  (checkLevelLeqF {{fl = fl}} Γ b (Suc k) v) h λ x y →
  let i , l = finite Γ a v k fl env x
      j , r = finite Γ b v k fl env y
  in _ , join p l r
... | TVar _ , p , _ = Zero , leaf p refl
... | TDef _ , p , _ = Zero , leaf p refl
... | TData _ _ _ , p , _ = Zero , leaf p refl
... | TRec _ _ , p , _ = Zero , leaf p refl
... | TDataCon _ _ , p , _ = Zero , leaf p refl
... | TRecCon _ _ , p , _ = Zero , leaf p refl
... | TLam _ _ , p , _ = Zero , leaf p refl
... | TApp _ _ , p , _ = Zero , leaf p refl
... | TProj _ _ , p , _ = Zero , leaf p refl
... | TCase _ _ _ _ _ , p , _ = Zero , leaf p refl
... | TPi _ _ _ _ , p , _ = Zero , leaf p refl
... | TSort _ , p , _ = Zero , leaf p refl
... | TLevel , p , _ = Zero , leaf p refl
... | TLZero , p , _ = Zero , leaf p refl
... | TPrimTy _ , p , _ = Zero , leaf p refl
... | TLit _ , p , _ = Zero , leaf p refl
... | TLet _ _ _ , p , _ = Zero , leaf p refl
... | TAnn _ _ , p , _ = Zero , leaf p refl

@0 strict-left : (Γ : Context α) (u v : Term α) (fl : Fuel) (env : TCEnv)
  → (TLSuc u ≡ v → ⊥)
  → TCMOk env (checkLevelLeqF {{fl = fl}} Γ (TLSuc u) Zero v)
  → Finite Γ u
strict-left Γ u v None env neq (_ , ())
strict-left Γ u v (More {{fl}}) env neq (d , h) with synEqTerm (TLSuc u) v
... | Just (Erased e) = case neq e of λ ()
... | Nothing with runTCM (reduceTo Γ (TLSuc u)) env
...   | Left _ = case h of λ ()
...   | Right (w ⟨ p ⟩) with ReducesTo-det ReducesTo-refl-LSuc p
...     | refl = map-ok
  (runTCM (checkLevelLeqWhnfL {{fl = fl}} Γ (TLSuc u) Zero v) env) (LLRedL p) h λ e q _ →
  map-ok (runTCM (checkLevelLeqF {{fl = fl}} Γ u (Suc Zero) v) env) LLSucL q λ a r _ →
  finite Γ u v Zero fl env (a , r)

@0 distinct : TLSuc u ≡ u → ⊥
distinct ()

@0 reject-cycle : (Γ : Context α) (u : Term α) (fl : Fuel) (env : TCEnv)
  → TCMOk env (checkLevelLeqF {{fl = fl}} Γ (TLSuc u) Zero u) → ⊥
reject-cycle Γ u fl env ok = no-cycle (snd (strict-left Γ u u fl env distinct ok)) (fst ok)

@0 reject-set-sort : (Γ : Context α) (u : Term α) (fl : Fuel) (env : TCEnv)
  → TCMOk env (convSortsF {{fl = fl}} Γ (STyp (TLSuc u)) (STyp u)) → ⊥
reject-set-sort Γ u fl env ok with synEqSort (STyp (TLSuc u)) (STyp u)
... | Just (Erased ())
... | Nothing = both env CSortTyp
  (checkLevelLeqF {{fl = fl}} Γ (TLSuc u) Zero u)
  (checkLevelLeqF {{fl = fl}} Γ u Zero (TLSuc u)) ok λ h _ → reject-cycle Γ u fl env h

@0 reject-strict-sort : (Γ : Context α) (u : Term α) (fl : Fuel) (env : TCEnv)
  → TCMOk env (convSortsF {{fl = fl}} Γ (SSSet (TLSuc u)) (SSSet u)) → ⊥
reject-strict-sort Γ u fl env ok with synEqSort (SSSet (TLSuc u)) (SSSet u)
... | Just (Erased ())
... | Nothing = both env CSortSSet
  (checkLevelLeqF {{fl = fl}} Γ (TLSuc u) Zero u)
  (checkLevelLeqF {{fl = fl}} Γ u Zero (TLSuc u)) ok λ h _ → reject-cycle Γ u fl env h

open import Agda.Core.Metatheory.SymbolicLevels using (predicative; inf; sinf)
open import Agda.Core.Metatheory.CoreMetatheory using (ConvSort-to-SortLeq)

@0 reject-sort : (Γ : Context α) (s : Sort α) (fl : Fuel) (env : TCEnv)
  → TCMOk env (convSortsF {{fl = fl}} Γ (sucSort s) s) → ⊥
reject-sort Γ (STyp u) = reject-set-sort Γ u
reject-sort Γ (SProp u) fl env (() , _)
reject-sort Γ (SSSet u) = reject-strict-sort Γ u
reject-sort Γ (SInf n) fl env (d , _) = predicative (inf n) (ConvSort-to-SortLeq d)
reject-sort Γ (SPropInf n) fl env (() , _)
reject-sort Γ (SSSetInf n) fl env (d , _) = predicative (sinf n) (ConvSort-to-SortLeq d)

@0 different : (s : Sort α) → sortType (sucSort s) ≡ sortType s → ⊥
different (STyp _) ()
different (SProp _) ()
different (SSSet _) ()
different (SInf _) ()
different (SPropInf _) ()
different (SSSetInf _) ()

-- The outer sort check compares the successor of sucSort s to sucSort s.
-- Its failure is enough, independently of conversion of the inner terms.
@0 reject-convert : (Γ : Context α) (s : Sort α) (fl : Fuel) (env : TCEnv)
  → TCMOk env (convertTypeCheck {{fl = fl}} Γ (sortType (sucSort s)) (sortType s)) → ⊥
reject-convert Γ s fl env ok with synEqType (sortType (sucSort s)) (sortType s)
... | Just (Erased e) = different s e
... | Nothing = both env CType
  (convSortsF {{fl = fl}} Γ (sucSort (sucSort s)) (sucSort s))
  (convertTypeTermCheck {{fl = fl}} Γ (TSort (sucSort s)) (TSort s))
  ok λ h _ → reject-sort Γ (sucSort s) fl env h

open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.TypeCheck

private
  @0 cast : (Γ : Context α) (s : Sort α) (env : TCEnv)
    → (t : Γ ⊢ TSort s ∶ sortType (sucSort s)) → ∀ {d}
    → runTCM (checkCoerce Γ (TSort s) (sortType (sucSort s) , t) (sortType s)) env ≡ Right d → ⊥
  cast Γ s env t h =
    map-ok (runTCM (convertType Γ (sortType (sucSort s)) (sortType s)) env)
      (TyConv t) h λ cv eq _ → reject-convert Γ s (tcFuel env) env (cv , eq)

  @0 worker : (Γ : Context α) (s : Sort α) (fl : Fuel) (env : TCEnv) → ∀ {d}
    → runTCM (checkTypeF {{fl = fl}} Γ (TSort s) (sortType s)) env ≡ Right d → ⊥
  worker Γ s None env ()
  worker Γ (STyp u) (More {{fl}}) env h with runTCM (checkTypeF {{fl = fl}} Γ u levelType) env
  ... | Left _ = case h of λ ()
  ... | Right t = cast Γ (STyp u) env (TyType t) h
  worker Γ (SProp u) (More {{fl}}) env h with runTCM (checkTypeF {{fl = fl}} Γ u levelType) env
  ... | Left _ = case h of λ ()
  ... | Right t = cast Γ (SProp u) env (TyProp t) h
  worker Γ (SSSet u) (More {{fl}}) env h with runTCM (checkTypeF {{fl = fl}} Γ u levelType) env
  ... | Left _ = case h of λ ()
  ... | Right t = cast Γ (SSSet u) env (TySSet t) h
  worker Γ (SInf n) (More {{fl}}) env = cast Γ (SInf n) env TyInf
  worker Γ (SPropInf n) (More {{fl}}) env = cast Γ (SPropInf n) env TyPropInf
  worker Γ (SSSetInf n) (More {{fl}}) env = cast Γ (SSSetInf n) env TySSetInf

@0 reject-self : (Γ : Context α) (s : Sort α) (env : TCEnv)
  → TCMOk env (checkType Γ (TSort s) (sortType s)) → ⊥
reject-self Γ s env (d , h) = worker Γ s (tcFuel env) env (check-worker env h)

-- Even a positive offset larger than one cannot compare a term to itself.
open import Agda.Core.Metatheory.NumericLevels using
  (offset-suc; offset-zero; offset; Fits; impossible; lift-right; self; through)

@0 reject-offset : (Γ : Context α) (u : Term α) (k : Index) (fl : Fuel) (env : TCEnv)
  → TCMOk env (checkLevelLeqF {{fl = fl}} Γ u (Suc k) u) → ⊥
reject-offset Γ u k fl env ok =
  let i , h = finite Γ u u k fl env ok
  in impossible i (through (lower i k) (sound (fst ok) h h))
  where
    lower : ∀ i k → Fits (Suc i) (offset i (Suc k))
    lower i Zero rewrite offset-suc i Zero | offset-zero i = self _
    lower i (Suc k) rewrite offset-suc i (Suc k) = lift-right (lower i k)
