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
open import Agda.Core.Metatheory.LevelFamilies
open import Agda.Core.Metatheory.LevelSpines
import Agda.Core.Metatheory.SimpleFormation as S
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.RecursiveValidity as R

open import Agda.Core.Rules.WellFormed using (WfType)
module Agda.Core.Metatheory.LevelSpinesAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 48)

  @0 witness : ∀ {A B : Set} (e : Either A B) → ok e → Σ[ b ∈ B ] e ≡ Right b
  witness (Right b) _ = b , refl

  @0 accepted : ∀ {@0 α} {Γ : Context α} {u a} → Exact Γ u a →
    ok (runTCM (inferType Γ u) ρ) →
    Σ[ d ∈ Γ ⊢ u ∶ a ] (runTCM (inferType Γ u) ρ ≡ Right (a , d) × R.Every R.Local d)
  accepted {Γ = Γ} {u} h pass with witness (runTCM (inferType Γ u) ρ) pass
  ... | (b , d) , eq with public-result h ρ eq
  ...   | refl , c = d , eq , R.necessary d c
  -- Split the worker result abstractly to avoid normalizing the entire
  -- concrete derivation while matching the type equality.
  @0 regular-results : ∀ {@0 α} {Γ : Context α} {u a} → Ready Γ u a →
    ok (runTCM (inferRegular Γ u) ρ) →
    Σ[ d ∈ Γ ⊢ u ∶ a ] Σ[ w ∈ WfType Γ a ] (Certified d × Certified w)
  regular-results {Γ = Γ} {u} h pass with witness (runTCM (inferRegular Γ u) ρ) pass
  ... | (b , d , w) , e with regular-infer ρ h e
  ...   | refl , c = d , w , c

  @0 checked-results : ∀ {@0 α} {Γ : Context α} {u v a} → Ready Γ (TApp u v) a →
    ok (runTCM (checkRegular Γ (TApp u v) a) ρ) →
    Σ[ d ∈ Γ ⊢ TApp u v ∶ a ] Σ[ w ∈ WfType Γ a ] (Certified d × Certified w)
  checked-results {Γ = Γ} {u} {v} {a} h pass with witness (runTCM (checkRegular Γ (TApp u v) a) ρ) pass
  ... | (d , w) , e = d , w , regular-check ρ h e

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  -- All three entries have the same printed name. The target uses
  -- positions 2, 1 and 0 in different places so capture is detectable.
  @0 Γ : Context (mempty ▸ "i")
  Γ = CtxExtend CtxEmpty "i" levelType

  @0 ambient : Term (mempty ▸ "i")
  ambient = TVar (⟨ "i" ⟩ inHere)

  @0 poly : Term (((mempty ▸ "i") ▸ "i") ▸ "i")
  poly = TLMax (TVar (⟨ "i" ⟩ inThere (inThere inHere)))
    (TLMax (TLSuc (TVar (⟨ "i" ⟩ inThere inHere))) (TVar (⟨ "i" ⟩ inHere)))

  @0 ty : Type (mempty ▸ "i")
  ty = arrow QOmega (arrow QOmega (sortType (STyp (TLSuc poly))))

  @0 fn : Term (mempty ▸ "i")
  fn = TAnn (TLam "i" (TLam "i" (TSort (STyp poly)))) ty

  @0 head-proof : Ready Γ fn ty
  head-proof = start (abstract-level (abstract-level
    (set-at (mx (var (skip (skip top))) (mx (up (var (skip top))) (var top))))))

  @0 partial-term : Term (mempty ▸ "i")
  partial-term = TApp fn (TLSuc ambient)

  @0 residual : Type (mempty ▸ "i")
  residual = arrow QOmega (sortType (STyp (TLSuc (TLMax
    (TVar (⟨ "i" ⟩ inThere inHere)) (TLMax (TLSuc (TLSuc (TVar (⟨ "i" ⟩ inThere inHere))))
      (TVar (⟨ "i" ⟩ inHere)))))))

  @0 partial-proof : Ready Γ partial-term residual
  partial-proof = next head-proof (up (var top))

  @0 partial-success : ok (runTCM (inferType Γ partial-term) ρ)
  partial-success = tt

  @0 arg : Term (mempty ▸ "i")
  arg = TLet "i" TLZero (TLSuc (TVar (⟨ "i" ⟩ inHere)))

  @0 expected : Type (mempty ▸ "i")
  expected = sortType (STyp (TLSuc (TLMax ambient (TLMax (TLSuc (TLSuc ambient)) arg))))

  @0 result-proof : Exact Γ (TApp partial-term arg) expected
  result-proof = finish partial-proof (S.extend S.empty S.lev) (S.let-in S.base (S.rise S.var))

  @0 result : Σ[ d ∈ Γ ⊢ TApp partial-term arg ∶ expected ]
    (runTCM (inferType Γ (TApp partial-term arg)) ρ ≡ Right (expected , d) × R.Every R.Local d)
  result = accepted result-proof tt

  @0 checked : Σ[ d ∈ Γ ⊢ TApp partial-term arg ∶ expected ] Certified d
  checked with witness (runTCM (checkType Γ (TApp partial-term arg) expected) ρ) tt
  ... | d , e = d , C.public-check (check-exact result-proof) ρ e

  @0 rejected : ok (runTCM (inferType Γ (TApp partial-term TLevel)) ρ) → ⊥
  rejected ()

  -- Removing the unused binder must retain an open, finite index.
  @0 unused : Term ((mempty ▸ "i") ▸ "j")
  unused = TVar (⟨ "i" ⟩ inThere inHere)

  @0 finite : Type (mempty ▸ "i")
  finite = arrow QOmega (sortType (STyp (TLSuc unused)))

  @0 finite-sort : typeSort finite ≡ STyp (TLMax TLZero (TLSuc (TLSuc ambient)))
  finite-sort = refl

  @0 const-term : Term (mempty ▸ "i")
  const-term = TAnn (TLam "j" (TSort (STyp unused))) finite

  @0 keep-outer : Ready Γ (TApp const-term TLZero) (sortType (STyp (TLSuc ambient)))
  keep-outer = next (start (abstract-level (set-at (var (skip top))))) z

  @0 finite-success : ok (runTCM (inferType Γ (TApp const-term TLZero)) ρ)
  finite-success = tt

  @0 regular-source : Σ[ d ∈ Γ ⊢ partial-term ∶ residual ] Σ[ w ∈ WfType Γ residual ]
    (Certified d × Certified w)
  regular-source = regular-results partial-proof tt

  @0 regular-target : Σ[ d ∈ Γ ⊢ partial-term ∶ residual ] Σ[ w ∈ WfType Γ residual ]
    (Certified d × Certified w)
  regular-target = checked-results partial-proof tt
