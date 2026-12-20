{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Valid)
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.Metatheory.LevelComparison using (SortPath)
import Agda.Core.Metatheory.DependentCompleteness as D
import Agda.Core.Metatheory.InferencePrincipality as P
import Agda.Core.Metatheory.CrossFuelAgreement as X
open import Agda.Core.Metatheory.CheckerAgreement using (NonLet; conversion)

module Agda.Core.Metatheory.DependentFragment
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- These rules contain no checker calls, budgets or success predicates.
-- The two judgments describe the different paths taken for a let.
data Synth : ∀ {@0 α} → Context α → Term α → Type α → Set
data Check : ∀ {@0 α} → Context α → Term α → Type α → Set

@0 Form : Context α → Type α → Set
Form Γ a = Check Γ (unType a) (sortType (typeSort a))

data Synth where
  certified : Valid Γ → (d : Γ ⊢ u ∶ a) → BidirComplete d → Certified d →
    Subsites Fragment d → Synth Γ u (synthesis d)
  var : ∀ {Γ : Context α} {x} → Synth Γ (TVar x) (lookupVar Γ x)
  level : Synth Γ TLevel (sortType levelSort)
  lzero : Synth Γ TLZero levelType
  lsuc : Check Γ u levelType → Synth Γ (TLSuc u) levelType
  universe : Check Γ u levelType → Synth Γ (TSort (STyp u)) (sortType (STyp (TLSuc u)))
  pi : ∀ {Γ : Context α} {q x a} {b : Type (α ▸ x)} →
    Form Γ a → Form (Γ , x ∶ a) b →
    Synth Γ (TPi q x a b) (sortType (piSort (typeSort a) (typeSort b)))
  ann : Form Γ a → Check Γ u a → Synth Γ (TAnn u a) a
  app : ∀ {Γ : Context α} {u v s t q x a b} →
    Synth Γ u (El s t) → ReducesTo Γ t (TPi q x a b) →
    Check Γ (TPi q x a b) (sortType s) → Check Γ v a →
    Synth Γ (TApp u v) (substTop (singScope Γ) v b)
  let-infer : ∀ {Γ : Context α} {x : Name} {u a} {v : Term (α ▸ x)} {b} →
    Synth Γ u a → Form Γ a → Synth (CtxLet Γ x u a) v b → Form (CtxLet Γ x u a) b →
    Synth Γ (TLet x u v) (substTop (singScope Γ) u b)

data Check where
  via : Ordinary u → Synth Γ u a → Fragment Γ a b → Check Γ u b
  lam : ∀ {Γ : Context α} {x y : Name} {s t q a} {b : Type (α ▸ y)}
    {u : Term (α ▸ x)} → ReducesTo Γ t (TPi q y a b) → Form Γ a →
    (let c = renameTopType {x = y} {y = x} (singScope Γ) b) →
    Form (Γ , x ∶ a) c → Check (Γ , x ∶ a) u c →
    SortPath Γ (piSort (typeSort a) (typeSort c)) s →
    Check Γ (TLam x u) (El s t)
  let-at : ∀ {Γ : Context α} {x : Name} {u a b} {v : Term (α ▸ x)} →
    Synth Γ u a → Form Γ a →
    Check (CtxLet Γ x u a) v (weakenType (subBindDrop subRefl) b) →
    Fragment Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) b)) b →
    Check Γ (TLet x u v) b

module @0 Solve (rs : Singleton sig) where
  @0 syn : Synth Γ u a → D.Infers rs Γ u a
  @0 chk : Check Γ u a → D.Checks rs Γ u a
  syn (certified g d p t h) = D.seed g d p t h
  syn {Γ = Γ} var = inferTypeF-complete-gen Γ TyTVar tt
  syn {Γ = Γ} level = inferTypeF-complete-gen Γ TyLevel tt
  syn {Γ = Γ} lzero = inferTypeF-complete-gen Γ TyLZero tt
  syn (lsuc p) = D.successor (chk p)
  syn (universe p) = D.universe (chk p)
  syn (pi p q) = D.function (chk p) (chk q)
  syn (ann w t) = D.annotate (chk w) (chk t)
  syn (app f red w t) = D.application (syn f) red (chk w) (chk t)
  syn (let-infer t w d z) = D.binding (syn t) (chk w) (syn d) (chk z)
  chk (via p d c) = D.check-at p (syn d) c
  chk (lam r w z d p) = D.abstraction r (chk w) (chk z) (chk d) p
  chk (let-at t w d c) = D.check-binding (syn t) (chk w) (chk d) c

  @0 inference : Synth Γ u a → Form Γ a →
    Σ[ n ∈ Fuel ] (∀ i → n ≤F i → Σ[ d ∈ (Γ ⊢ u ∶ a) ]
      runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (a , d))
  inference d w = D.infer (syn d) (chk w)

  @0 checking : Check Γ u a → Form Γ a → EventuallyOk rs (λ _ → checkType Γ u a)
  checking d w = D.check (chk d) (chk w)

-- Soundness needs only a single budget selected by the proof.
@0 principal : Synth Γ u a → Σ[ d ∈ (Γ ⊢ u ∶ a) ] P.Principal d
principal {Γ = Γ} {u} p =
  let n , h = Solve.syn (sing sig) p
      d , i = h n n (fLe-refl n) (fLe-refl n)
  in d , P.worker n (MkTCEnv (sing sig) n) Γ u i

-- Compare at the worker level, so no additional endpoint formation
-- hypothesis is needed to show that synthesis is functional.
@0 unique : Synth Γ u a → Synth Γ u b → a ≡ b
unique p q =
  let d , h = principal p
      e , k = principal q
  in P.compare-results d e h k

@0 sound : Check Γ u a → Γ ⊢ u ∶ a
sound p =
  let n , h = Solve.chk (sing sig) p
  in fst (h n n (fLe-refl n) (fLe-refl n))

@0 validity : Form Γ a → WfType Γ a
validity = sound

@0 compatible : NonLet u → Synth Γ u a → Check Γ u b → Γ ⊢ a ≅ᵀ b
compatible {u = u} {Γ = Γ} h p q =
  let rs = sing sig
      n , hp = Solve.syn rs p
      m , hq = Solve.chk rs q
      d , i = hp n n (fLe-refl n) (fLe-refl n)
      e , j = hq m m (fLe-refl m) (fLe-refl m)
      _ , _ , tr = X.across n m (MkTCEnv rs n) (MkTCEnv rs m) Γ u i j
  in conversion h tr
