{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk; _≤F_)
open import Agda.Core.Metatheory.CheckerSpecificationBoundary

-- | Part XVI: Adversarial boundary and negative counterexample audit.
--
-- Contains 18 mechanized negative/boundary results demonstrating the exact
-- limits of the production bidirectional checker and proving why unrestricted
-- completeness claims fail, contrasted with annotation recovery.
module Agda.Core.Metatheory.CheckerCompletenessBoundaryAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

-- 1. Unannotated lambda fails worker inference at EVERY fuel budget.
boundary-01-lam-inferF : ∀ fl ρ (Γ : Context α) x u →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TLam x u)) ρ)
boundary-01-lam-inferF = inferTypeF-lam-fails

-- 2. Unannotated lambda fails public inferType at EVERY fuel budget.
boundary-02-lam-infer : ∀ ρ (Γ : Context α) x u →
  IsLeft (runTCM (inferType Γ (TLam x u)) ρ)
boundary-02-lam-infer = inferType-lam-fails

-- 3. Unannotated data constructor fails worker inference at EVERY fuel budget.
boundary-03-datacon-inferF : ∀ fl ρ (Γ : Context α) {d} (c : NameDataCon d) args →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TDataCon c args)) ρ)
boundary-03-datacon-inferF = inferTypeF-datacon-fails

-- 4. Unannotated data constructor fails public inferType at EVERY fuel budget.
boundary-04-datacon-infer : ∀ ρ (Γ : Context α) {d} (c : NameDataCon d) args →
  IsLeft (runTCM (inferType Γ (TDataCon c args)) ρ)
boundary-04-datacon-infer = inferType-datacon-fails

-- 5. Unannotated record constructor fails worker inference at EVERY fuel budget.
boundary-05-reccon-inferF : ∀ fl ρ (Γ : Context α) (r : NameRec) args →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TRecCon r args)) ρ)
boundary-05-reccon-inferF = inferTypeF-reccon-fails

-- 6. Unannotated record constructor fails public inferType at EVERY fuel budget.
boundary-06-reccon-infer : ∀ ρ (Γ : Context α) (r : NameRec) args →
  IsLeft (runTCM (inferType Γ (TRecCon r args)) ρ)
boundary-06-reccon-infer = inferType-reccon-fails

-- 7. Unannotated beta-redex fails worker inference at EVERY fuel budget.
boundary-07-beta-inferF : ∀ fl ρ (Γ : Context α) x u v →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TApp (TLam x u) v)) ρ)
boundary-07-beta-inferF = inferTypeF-app-lam-fails

-- 8. Unannotated beta-redex fails worker CHECKING at EVERY fuel budget.
boundary-08-beta-checkF : ∀ fl ρ (Γ : Context α) x u v ty →
  IsLeft (runTCM (checkTypeF {{fl = fl}} Γ (TApp (TLam x u) v) ty) ρ)
boundary-08-beta-checkF = checkTypeF-app-lam-fails

-- 9. Unannotated beta-redex fails public checkType at EVERY fuel budget.
boundary-09-beta-check : ∀ ρ (Γ : Context α) x u v ty →
  IsLeft (runTCM (checkType Γ (TApp (TLam x u) v) ty) ρ)
boundary-09-beta-check = checkType-app-lam-fails

-- 10. Unannotated let-bound lambda fails worker inference at EVERY fuel budget.
boundary-10-let-lam-inferF : ∀ fl ρ (Γ : Context α) x y u v →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TLet x (TLam y u) v)) ρ)
boundary-10-let-lam-inferF = inferTypeF-let-lam-fails

-- 11. Unannotated let-bound lambda fails worker CHECKING at EVERY fuel budget.
boundary-11-let-lam-checkF : ∀ fl ρ (Γ : Context α) x y u v ty →
  IsLeft (runTCM (checkTypeF {{fl = fl}} Γ (TLet x (TLam y u) v) ty) ρ)
boundary-11-let-lam-checkF = checkTypeF-let-lam-fails

-- 12. Unannotated let-bound lambda fails public checkType at EVERY fuel budget.
boundary-12-let-lam-check : ∀ ρ (Γ : Context α) x y u v ty →
  IsLeft (runTCM (checkType Γ (TLet x (TLam y u) v) ty) ρ)
boundary-12-let-lam-check = checkType-let-lam-fails

-- 13. Data constructor in application head fails checking at EVERY fuel budget.
boundary-13-app-datacon-checkF : ∀ fl ρ (Γ : Context α) {d} (c : NameDataCon d) args v ty →
  IsLeft (runTCM (checkTypeF {{fl = fl}} Γ (TApp (TDataCon c args) v) ty) ρ)
boundary-13-app-datacon-checkF = checkTypeF-app-datacon-fails

-- 14. Data constructor in let-bound position fails checking at EVERY fuel budget.
boundary-14-let-datacon-checkF : ∀ fl ρ (Γ : Context α) x {d} (c : NameDataCon d) args v ty →
  IsLeft (runTCM (checkTypeF {{fl = fl}} Γ (TLet x (TDataCon c args) v) ty) ρ)
boundary-14-let-datacon-checkF = checkTypeF-let-datacon-fails

-- 15. Unannotated record constructor in projection head fails inference & checking at EVERY fuel.
boundary-15-proj-reccon-inferF : ∀ fl ρ (Γ : Context α) (r : NameRec) args (f : NameProj r) →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TProj (TRecCon r args) f)) ρ)
boundary-15-proj-reccon-inferF None         _ _ _ _ _ = tt
boundary-15-proj-reccon-inferF (More {{fl}}) ρ Γ r args f =
  either-bind-left (inferTypeF-reccon-fails fl ρ Γ r args)

boundary-15b-proj-reccon-checkF : ∀ fl ρ (Γ : Context α) (r : NameRec) args (f : NameProj r) ty →
  IsLeft (runTCM (checkTypeF {{fl = fl}} Γ (TProj (TRecCon r args) f) ty) ρ)
boundary-15b-proj-reccon-checkF None         _ _ _ _ _ _ = tt
boundary-15b-proj-reccon-checkF (More {{fl}}) ρ Γ r args f ty =
  either-bind-left (either-bind-left (inferTypeF-reccon-fails fl ρ Γ r args))

-- 16. Zero fuel (fl = None) rejects EVERY term in both inferTypeF and checkTypeF.
boundary-16-zero-fuel-inferF : ∀ ρ (Γ : Context α) (u : Term α) →
  IsLeft (runTCM (inferTypeF {{fl = None}} Γ u) ρ)
boundary-16-zero-fuel-inferF _ _ _ = tt

boundary-16b-zero-fuel-checkF : ∀ ρ (Γ : Context α) (u : Term α) (ty : Type α) →
  IsLeft (runTCM (checkTypeF {{fl = None}} Γ u ty) ρ)
boundary-16b-zero-fuel-checkF _ _ _ _ = tt

-- 17. Unrestricted declarative-to-algorithmic inference completeness is FALSE.
@0 boundary-17-refute-inference :
  (∀ {@0 α} (Γ : Context α) (u : Term α) (a : Type α) →
    Γ ⊢ u ∶ a →
    Σ[ n ∈ Fuel ] (∀ i → n ≤F i → IsRight (runTCM (inferType Γ u) (MkTCEnv (sing sig) i)))) →
  ⊥
boundary-17-refute-inference = refute-unrestricted-inference-completeness

-- 18. Unrestricted declarative-to-algorithmic checking completeness (without annotation) is FALSE.
@0 boundary-18-refute-checking :
  (∀ {@0 α} (Γ : Context α) (u : Term α) (a : Type α) →
    Γ ⊢ u ∶ a →
    Σ[ n ∈ Fuel ] (∀ i → n ≤F i → IsRight (runTCM (checkType Γ u a) (MkTCEnv (sing sig) i)))) →
  ⊥
boundary-18-refute-checking = refute-unrestricted-checking-completeness-beta

-- Positive boundary contrast: checking constLam and inferring annotated beta-redex
-- & annotated let-bound lambda all SUCCEED!
@0 boundary-contrast-constLam-checks : ∀ (Γ : Context α) (x : Name) →
  EventuallyOk (sing sig) (λ _ → checkType Γ (constLam x) (levelIdType x))
boundary-contrast-constLam-checks = constLam-eventually-checks

@0 boundary-contrast-ann-beta-infers : ∀ (Γ : Context α) (x : Name) →
  Σ[ n ∈ Fuel ] (∀ i → n ≤F i →
    Σ[ d ∈ (Γ ⊢ TApp (TAnn (constLam x) (levelIdType x)) TLZero ∶ levelType) ]
      runTCM (inferType Γ (TApp (TAnn (constLam x) (levelIdType x)) TLZero)) (MkTCEnv (sing sig) i)
        ≡ Right (levelType , d))
boundary-contrast-ann-beta-infers = ann-beta-redex-eventually-infers
