{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
import Agda.Core.Metatheory.RecursiveValidity as V
import Agda.Core.Metatheory.RecursiveValidityAudit as A
import Agda.Core.Metatheory.FormationObligations as F
import Agda.Core.Metatheory.IntrinsicChecker as I

module Agda.Core.Metatheory.FormationObligationsAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 24)

-- Arbitrarily many reflexive conversions need no extra formation
-- searches, but all premises of the original derivation are visited.
@0 wrap : Nat → CtxEmpty ⊢ TLet "unused" TLZero TLZero ∶ levelType
wrap zero = A.good
wrap (suc n) = TyConv (wrap n) CTypeRefl

@0 trivial : ∀ n → V.Every F.Required (wrap n)
trivial zero = tt , (tt , tt) , tt , tt
trivial (suc n) = tt , trivial n

@0 unbounded : ∀ n → Certified (wrap n)
unbounded n = F.certify (wrap n) (trivial n)

@0 still-invalid : ∀ n → V.Every F.Required (A.buried n) → ⊥
still-invalid n h = A.impossible n (F.certify (A.buried n) h)

@0 roundtrip : V.Every V.Local A.run-proof
roundtrip = F.restore A.run-proof (F.reduce A.run-proof (V.build-term A.run-proof A.from-run))

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  -- λ i → Set i has a result family whose sort mentions the binder.
  @0 i : Term (mempty ▸ "i")
  i = TVar (⟨ "i" ⟩ inHere)

  @0 family : Type (mempty ▸ "i")
  family = sortType (STyp (TLSuc i))

  @0 dependent : CtxEmpty ⊢ TLam "i" (TSort (STyp i)) ∶
    El (piSort levelSort (typeSort family)) (TPi QOmega "i" levelType family)
  dependent = TyLam {a = levelType} {b = family} (TyType TyTVar)

  @0 reduced : Certified dependent
  reduced = extract (runTCM (F.validate 0 dependent) ρ) tt

  @0 full-depth : ok (runTCM (I.certify 1 dependent) ρ) → ⊥
  full-depth ()

  @0 example : Term mempty
  example = TLet "i" TLZero (TLMax i (TLSuc i))

  @0 checked : F.Verified ρ (checkType CtxEmpty example levelType) Certified
  checked = extract (F.check ρ 0 CtxEmpty example levelType) tt

  @0 inferred : F.Verified ρ (inferType CtxEmpty example) (λ r → Certified (snd r))
  inferred = extract (F.infer ρ 0 CtxEmpty example) tt

  @0 public-dependent : F.Verified ρ
    (checkType CtxEmpty (TLam "i" (TSort (STyp i)))
      (El (piSort levelSort (typeSort family)) (TPi QOmega "i" levelType family))) Certified
  public-dependent = extract (F.check ρ 0 CtxEmpty (TLam "i" (TSort (STyp i)))
    (El (piSort levelSort (typeSort family)) (TPi QOmega "i" levelType family))) tt

@0 same-budget : ∀ n → runTCM (F.search 0 (wrap n)) ρ ≡ Right (trivial n)
same-budget zero = refl
same-budget (suc n) = F.search-refl ρ 0 (wrap n) (trivial n) (same-budget n)

@0 reject : ∀ n depth → ok (runTCM (F.validate depth (A.buried n)) ρ) → ⊥
reject n depth h = A.impossible n (extract (runTCM (F.validate depth (A.buried n)) ρ) h)
