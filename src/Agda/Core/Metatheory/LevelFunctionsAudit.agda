{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.DependentApplication
open import Agda.Core.Metatheory.LevelFunctions hiding (ok)
import Agda.Core.Metatheory.SimpleFormation as S
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.RecursiveValidity as V

module Agda.Core.Metatheory.LevelFunctionsAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 48)

  @0 witness : ∀ {A B : Set} (e : Either A B) → ok e → Σ[ b ∈ B ] e ≡ Right b
  witness (Right b) _ = b , refl

  @0 run : ∀ {@0 α} {Γ : Context α} {u a} → Exact Γ u a →
    ok (runTCM (inferType Γ u) ρ) →
    Σ[ d ∈ Γ ⊢ u ∶ a ] (runTCM (inferType Γ u) ρ ≡ Right (a , d) × V.Every V.Local d)
  run {Γ = Γ} {u} h pass with witness (runTCM (inferType Γ u) ρ) pass
  ... | (b , d) , eq with public-result h ρ eq
  ...   | refl , c = d , eq , V.necessary d c

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  @0 poly : ∀ {@0 α} → Term (α ▸ "i")
  poly = TLMax (TVar (⟨ "i" ⟩ inHere)) (TLSuc (TVar (⟨ "i" ⟩ inHere)))

  @0 fn : ∀ {@0 α} → Term α
  fn = TAnn (TLam "i" (TSort (STyp poly))) (family QOmega (TLSuc poly))

  @0 computation : Term mempty
  computation = TLet "j" TLZero (TLSuc (TVar (⟨ "j" ⟩ inHere)))

  @0 expected : Type mempty
  expected = sortType (STyp (TLSuc (TLMax computation (TLSuc computation))))

  @0 computed : Exact CtxEmpty (TApp fn computation) expected
  computed = universe-call {i = poly} QOmega S.empty (join′ bound (rise bound))
    (S.let-in S.base (S.rise S.var))

  @0 valid : Σ[ d ∈ CtxEmpty ⊢ TApp fn computation ∶ expected ]
    (runTCM (inferType CtxEmpty (TApp fn computation)) ρ ≡ Right (expected , d) × V.Every V.Local d)
  valid = run computed tt

  @0 checks : Σ[ d ∈ CtxEmpty ⊢ TApp fn computation ∶ expected ] Certified d
  checks with witness (runTCM (checkType CtxEmpty (TApp fn computation) expected) ρ) tt
  ... | d , e = d , C.public-check (check-exact computed) ρ e

  @0 Δ : Context (mempty ▸ "k")
  Δ = CtxExtend CtxEmpty "k" levelType

  @0 k : Term (mempty ▸ "k")
  k = TVar (⟨ "k" ⟩ inHere)

  @0 open-result : Exact Δ (TApp fn k) (sortType (STyp (TLSuc (TLMax k (TLSuc k)))))
  open-result = universe-call {i = poly} QOmega (S.extend S.empty S.lev)
    (join′ bound (rise bound)) S.var

  @0 open-success : ok (runTCM (inferType Δ (TApp fn k)) ρ)
  open-success = tt

  @0 rejected : ok (runTCM (inferType CtxEmpty (TApp fn TLevel)) ρ) → ⊥
  rejected ()

  -- When the binder is unused the product lives in a finite universe.
  @0 constant-fn : Term mempty
  constant-fn = TAnn (TLam "i" (TSort (STyp TLZero))) (family {x = "i"} QOmega (TLSuc TLZero))

  @0 finite : Exact CtxEmpty (TApp constant-fn TLZero) (sortType (STyp (TLSuc TLZero)))
  finite = universe-call {x = "i"} {i = TLZero} QOmega S.empty base S.base

  @0 finite-success : ok (runTCM (inferType CtxEmpty (TApp constant-fn TLZero)) ρ)
  finite-success = tt
