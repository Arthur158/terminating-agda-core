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
open import Agda.Core.Metatheory.CheckerTransfer using (infer-worker; check-worker; bind-ok; map-ok)
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary; NonLet; Trace; under; factor; ordinary; conversion)
open import Agda.Core.Metatheory.InferencePrincipality using (Principal; compare-results; worker)
open import Agda.Core.Metatheory.Regularity using (check-valid; infer-valid)
import Agda.Core.Metatheory.TraceConversion as C
open import Agda.Core.Metatheory.CoreSubjectReduction using (CastStable)

module Agda.Core.Metatheory.CrossFuelAgreement
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name

-- The checking run may construct different proof objects. Recover a
-- principal derivation at exactly the inferred type, retaining every
-- converter call in the checking environment.
@0 Witness : ∀ (τ : TCEnv) {Γ : Context α} {u b} → Type α → Γ ⊢ u ∶ b → Set
Witness τ {Γ = Γ} {u} a e = Σ[ d ∈ (Γ ⊢ u ∶ a) ] (Principal d × Trace τ d e)

private
  @0 direct : ∀ (i j : Fuel) (ρ τ : TCEnv) (Γ : Context α) (u : Term α)
    {r b} {e : Γ ⊢ u ∶ b} → Ordinary u
    → runTCM (inferTypeF {{fl = i}} Γ u) ρ ≡ Right r
    → runTCM (checkTypeF {{fl = More {{j}}}} Γ u b) τ ≡ Right e
    → Witness τ (fst r) e
  direct i j ρ τ Γ u {r} {b} {e} p h k =
    bind-ok (runTCM (inferTypeF {{fl = More {{j}}}} Γ u) τ)
      {f = λ s → runTCM (checkCoerce Γ u s b) τ}
      (trans (sym (factor Γ u p j τ b)) k) λ s g _ →
      let q = worker (More {{j}}) τ Γ u g
          eq = compare-results (snd s) (snd r) q (worker i ρ Γ u h)
      in transport (λ a → Witness τ a e) eq
        (snd s , q , ordinary j τ p g k)

@0 across : ∀ (i j : Fuel) (ρ τ : TCEnv) (Γ : Context α) (u : Term α)
  {r b} {e : Γ ⊢ u ∶ b}
  → runTCM (inferTypeF {{fl = i}} Γ u) ρ ≡ Right r
  → runTCM (checkTypeF {{fl = j}} Γ u b) τ ≡ Right e
  → Witness τ (fst r) e
across None _ ρ τ Γ u ()
across (More {{i}}) None ρ τ Γ u _ ()
across (More {{i}}) (More {{j}}) ρ τ Γ (TVar x) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TDef d) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TData d ps is) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TRec rn pars) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TDataCon c x) ()
across (More {{i}}) (More {{j}}) ρ τ Γ (TRecCon recname argsTermS) ()
across (More {{i}}) (More {{j}}) ρ τ Γ (TLam x te) ()
across (More {{i}}) (More {{j}}) ρ τ Γ (TApp u e) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TCase d r u bs rt) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TProj rt projFunc) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TPi q x a b) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TSort s) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ TLevel = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ TLZero = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TLSuc u) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TLMax u v) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TPrimTy pt) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TLit lit) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TAnn u t) = direct (More {{i}}) j ρ τ Γ _ tt
across (More {{i}}) (More {{j}}) ρ τ Γ (TLet x u v) {r} {b} h k
  with runTCM (inferTypeF {{fl = i}} Γ u) ρ in hu
... | Left _ = case h of λ ()
... | Right (a , t) with runTCM (inferTypeF {{fl = j}} Γ u) τ in ku
...   | Left _ = case k of λ ()
...   | Right (a′ , t′) with compare-results t t′ (worker i ρ Γ u hu) (worker j τ Γ u ku)
...     | refl with runTCM (checkTypeF {{fl = i}} Γ (unType a) (sortType (typeSort a))) ρ
...       | Left _ = case h of λ ()
...       | Right _ with runTCM (checkTypeF {{fl = j}} Γ (unType a) (sortType (typeSort a))) τ
...         | Left _ = case k of λ ()
...         | Right w with runTCM (inferTypeF {{fl = i}} (CtxLet Γ x u a) v) ρ in hv
...           | Left _ = case h of λ ()
...           | Right (c , d) with runTCM (checkTypeF {{fl = i}} (CtxLet Γ x u a) (unType c) (sortType (typeSort c))) ρ
...             | Left _ = case h of λ ()
...             | Right z with h
...               | refl with runTCM (checkTypeF {{fl = j}} (CtxLet Γ x u a) v (weakenType (subBindDrop subRefl) b)) τ in kv
...                 | Left _ = case k of λ ()
...                 | Right e =
  let d′ , p , tr = across i j ρ τ (CtxLet Γ x u a) v hv kv
  in map-ok (runTCM (convertType Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) b)) b) τ)
    (TyConv (TyLet t′ e)) k λ cv eq l →
      TyLet t′ d′ , ((worker j τ Γ u ku , p) , refl) ,
      transport (Trace τ (TyLet t′ d′)) l (under w z tr eq)

@0 explain : ∀ (ρ τ : TCEnv) (Γ : Context α) (u : Term α) {r b} {e : Γ ⊢ u ∶ b}
  → runTCM (inferType Γ u) ρ ≡ Right r
  → runTCM (checkType Γ u b) τ ≡ Right e
  → Witness τ (fst r) e
explain ρ τ Γ u h k = across (tcFuel ρ) (tcFuel τ) ρ τ Γ u
  (infer-worker {Γ = Γ} {u} ρ h) (check-worker τ k)

@0 agreement : ∀ (ρ τ : TCEnv) (Γ : Context α) (u : Term α) {r b} {e : Γ ⊢ u ∶ b}
  → NonLet u → runTCM (inferType Γ u) ρ ≡ Right r
  → runTCM (checkType Γ u b) τ ≡ Right e
  → WfType Γ (fst r) × ((Γ ⊢ fst r ≅ᵀ b) × WfType Γ b)
agreement ρ τ Γ u {r} {b} {e} p h k =
  let _ , _ , tr = explain ρ τ Γ u h k
  in infer-valid {env = ρ} {d = snd r} h , conversion p tr , check-valid {env = τ} {d = e} k

-- A trace below a let may need conversion under substitution. Only
-- claim the stronger result when the inner proof passes inspection.
@0 certify : ∀ (ρ τ : TCEnv) (Γ : Context α) (u : Term α) {r b} {e : Γ ⊢ u ∶ b}
  → runTCM (inferType Γ u) ρ ≡ Right r
  → runTCM (checkType Γ u b) τ ≡ Right e
  → Maybe ((Γ ⊢ fst r ≅ᵀ b) × CastStable Γ (fst r) b)
certify ρ τ Γ u h k = let _ , _ , tr = explain ρ τ Γ u h k in C.certify tr
