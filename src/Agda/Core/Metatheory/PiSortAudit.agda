{-# OPTIONS --erasure #-}

-- An infinite codomain hides the original domain level from the result sort.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
open import Agda.Core.Metatheory.SortValidityAudit using (malformed; no-index)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.AnnotationValidity using (pi-levels)
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv; TCEnv)

module Agda.Core.Metatheory.PiSortAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals
  @0 env : TCEnv
  env = MkTCEnv (sing sig) (fuel 20)

@0 bad : Term mempty
bad = TPi QOmega "x" malformed (sortType (SInf 0))

@0 no-typing : ∀ {a} → CtxEmpty ⊢ bad ∶ a → ⊥
no-typing d = no-index (fst (pi-levels d))

@0 impossible : ∀ {a} → CtxEmpty ⊢ⁱ bad ∶ a → ⊥
impossible (d , _) = no-typing d

@0 rejected : ∀ (ρ : TCEnv) (a : Type mempty) →
  ok (runTCM (checkType CtxEmpty bad a) ρ) → ⊥
rejected ρ a h = no-typing (extract (runTCM (checkType CtxEmpty bad a) ρ) h)

@0 not-inferred : ∀ (ρ : TCEnv) → ok (runTCM (inferType CtxEmpty bad) ρ) → ⊥
not-inferred ρ h = no-typing (snd (extract (runTCM (inferType CtxEmpty bad) ρ) h))

@0 good : Term mempty
good = TPi QOmega "x" (El (STyp (TLet "unused" TLZero TLZero)) TLevel) (sortType (SInf 0))

@0 accepted : ok (runTCM (inferType CtxEmpty good) env)
accepted = tt

@0 checked : ok (runTCM (checkType CtxEmpty good (sortType (SInf 1))) env)
checked = tt

-- Reverse the roles. The infinite domain now masks a malformed level
-- under the binder. BranchAudit.bad applies in the extended context.
import Agda.Core.Metatheory.BranchAudit as B

private
  @0 omega : Type mempty
  omega = sortType (SInf 0)

  @0 hidden : Term (mempty ▸ "x")
  hidden = TLet "unused" (B.test B.tt') TLZero

  @0 Δ : Context (mempty ▸ "x")
  Δ = CtxExtend CtxEmpty "x" omega

  @0 no-hidden : ∀ {a : Type (mempty ▸ "x")} → Δ ⊢ hidden ∶ a → ⊥
  no-hidden (TyConv t _) = no-hidden t
  no-hidden (TyLet d _) = B.bad d

@0 bad-codomain : Term mempty
bad-codomain = TPi QOmega "x" omega (El (STyp hidden) TLevel)

@0 no-codomain : ∀ {a} → CtxEmpty ⊢ bad-codomain ∶ a → ⊥
no-codomain d = no-hidden (snd (pi-levels d))

@0 codomain-rejected : ∀ (ρ : TCEnv) (a : Type mempty) →
  ok (runTCM (checkType CtxEmpty bad-codomain a) ρ) → ⊥
codomain-rejected ρ a h = no-codomain (extract (runTCM (checkType CtxEmpty bad-codomain a) ρ) h)

@0 codomain-not-inferred : ∀ (ρ : TCEnv) →
  ok (runTCM (inferType CtxEmpty bad-codomain) ρ) → ⊥
codomain-not-inferred ρ h = no-codomain (snd (extract (runTCM (inferType CtxEmpty bad-codomain) ρ) h))

-- A genuinely dependent level still works.
@0 dependent : Term mempty
dependent = TPi QOmega "x" levelType (sortType (STyp (TVar (⟨ "x" ⟩ inHere))))

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  @0 dependent-ok : ok (runTCM (inferType CtxEmpty dependent) env)
  dependent-ok = tt
