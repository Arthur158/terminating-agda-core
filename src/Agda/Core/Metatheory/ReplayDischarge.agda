{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CheckerCompleteness using (_≤F_)
open import Agda.Core.Metatheory.ConversionReduction using (more-state)
open import Agda.Core.Metatheory.ReductionSubst using (IsStableWHNF)
open import Agda.Core.Metatheory.StableConversion using (canonical)
open import Agda.Core.Metatheory.UniformReplay using (Under; recover; discharge; specialize)
import Agda.Core.Metatheory.IntrinsicLets as L
import Agda.Core.Metatheory.ResumedConversion as R
import Agda.Core.Metatheory.DeclarationFamilies as D

module Agda.Core.Metatheory.ReplayDischarge
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 t u v : Term α
  @0 a : Type α

-- A neutral result is insufficient. The next environment could
-- replace its head with a computation for which we have no run.
@0 accept : (f : Fuel) (Γ : Context α) (t : Term α) →
  Under Γ t u a → (r : Maybe (Term α)) → reduce Γ (sing sig) t {{f}} ≡ r →
  Maybe (D.Persistent Γ u a)
accept f Γ t h Nothing _ = Nothing
accept {u = u} {a} f Γ t h (Just w) eq = do
  k ← canonical w
  Just (D.persistent (discharge {Γ = Γ} {t = t} {a = u} {b = a} h
    (R.ready {Γ = Γ} {u = t} {w} (⟨ sing sig ⟩ (f ⟨ eq ⟩)) k)))

@0 finish : (f : Fuel) (Γ : Context α) (t : Term α) →
  Under Γ t u a → Maybe (D.Persistent Γ u a)
finish f Γ t h = accept f Γ t h _ refl

-- Carry the open obligation across the substitution before spending
-- any fuel. A variable in the source can now expose a stable head.
@0 after : (f : Fuel) (σ : α ⇒ β) {Γ : Context α} (Δ : Context β) →
  L.Law σ Γ Δ → L.Persistent σ Γ Δ → Γ ⊢ u ∶ a →
  Maybe (D.Persistent Δ (substTerm σ u) (substType σ a))
after {u = u} {a} f σ {Γ} Δ law im d with D.structural d
... | Just (D.persistent h) = Just (D.persistent (L.specialize {σ = σ} {Γ} {Δ} {u} {a} law im h))
... | Nothing = do
  t , _ , h ← recover d
  finish f Δ (substTerm σ t) (specialize {σ = σ} {Γ} {Δ} {t} {u} {a} law im h)

@0 solve : Fuel → Γ ⊢ u ∶ a → Maybe (D.Persistent Γ u a)
solve {Γ = Γ} f d with D.structural d
... | Just h = Just h
... | Nothing = do
  t , _ , h ← recover d
  finish f Γ t h

-- Exhaustiveness ties the executable classifier to the predicate.
@0 recognizes : (v : Term α) (h : IsStableWHNF v) → canonical v ≡ Just h
recognizes (TVar _) ()
recognizes (TDef _) ()
recognizes (TApp _ _) ()
recognizes (TProj _ _) ()
recognizes (TCase _ _ _ _ _) ()
recognizes (TLet _ _ _) ()
recognizes (TAnn _ _) ()
recognizes (TData _ _ _) tt = refl
recognizes (TRec _ _) tt = refl
recognizes (TDataCon _ _) tt = refl
recognizes (TRecCon _ _) tt = refl
recognizes (TLam _ _) tt = refl
recognizes (TPi _ _ _ _) tt = refl
recognizes (TSort _) tt = refl
recognizes TLevel tt = refl
recognizes TLZero tt = refl
recognizes (TLSuc _) tt = refl
recognizes (TLMax _ _) tt = refl
recognizes (TPrimTy _) tt = refl
recognizes (TLit _) tt = refl

private
  @0 succeeds : (h : Under Γ t u a) (f : Fuel) (r : Maybe (Term _))
    (eq : reduce Γ (sing sig) t {{f}} ≡ r) → r ≡ Just v → IsStableWHNF v →
    Σ[ p ∈ D.Persistent Γ u a ] accept f Γ t h r eq ≡ Just p
  succeeds {v = v} h f .(Just v) eq refl k rewrite recognizes v k = _ , refl

@0 complete : (h : Under Γ t u a) → ReducesTo Γ t v → IsStableWHNF v →
  Σ[ n ∈ Fuel ] (∀ f → n ≤F f → Σ[ p ∈ D.Persistent Γ u a ] finish f Γ t h ≡ Just p)
complete {Γ = Γ} {t} {u} {a} {v} h (⟨ sing .sig ⟩ (n ⟨ eq ⟩)) k =
  n , λ f le → succeeds {Γ = Γ} {t} {u} {a} {v} h f _ refl
    (more-state {{globals}} {{sig}} Γ (sing sig) (makeState {{globals}} {{sig}} t) le eq) k
