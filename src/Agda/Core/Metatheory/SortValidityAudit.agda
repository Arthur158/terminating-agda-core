{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig; result; untypable)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv; TCEnv)

import Agda.Core.Metatheory.AnnotationValidity as A

module Agda.Core.Metatheory.SortValidityAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals

  @0 env : TCEnv
  env = MkTCEnv (sing sig) (fuel 20)

-- Reduction drops the unused value before level comparison. The value
-- has no typing derivation in the checked BranchAudit signature.
@0 index : Term mempty
index = TLet "unused" result TLZero

@0 malformed : Type mempty
malformed = El (STyp index) TLevel

@0 annotated : Term mempty
annotated = TAnn TLZero malformed

@0 no-index : ∀ {a} → CtxEmpty ⊢ index ∶ a → ⊥
no-index (TyConv t _) = no-index t
no-index (TyLet t _) = untypable t

@0 no-sort : ∀ {a} → CtxEmpty ⊢ TSort (STyp index) ∶ a → ⊥
no-sort (TyConv t _) = no-sort t
no-sort (TyType l) = no-index l

-- The annotation rule requires level typing before any conversion.
-- No raw derivation exists, even under arbitrarily many outer casts.
@0 no-typing : ∀ {a} → CtxEmpty ⊢ annotated ∶ a → ⊥
no-typing t = no-index (A.level t)

@0 no-certificate : ∀ {a} → CtxEmpty ⊢ⁱ annotated ∶ a → ⊥
no-certificate (d , _) = no-typing d

@0 rejected : ∀ (ρ : TCEnv) (a : Type mempty) →
  ok (runTCM (checkType CtxEmpty annotated a) ρ) → ⊥
rejected ρ a h = no-typing (extract (runTCM (checkType CtxEmpty annotated a) ρ) h)

@0 not-inferred : ∀ (ρ : TCEnv) → ok (runTCM (inferType CtxEmpty annotated) ρ) → ⊥
not-inferred ρ h = no-typing (snd (extract (runTCM (inferType CtxEmpty annotated) ρ) h))

private
  @0 good : Term mempty
  good = TAnn TLZero (El (STyp (TLet "unused" TLZero TLZero)) TLevel)

@0 good-check : ok (runTCM (checkType CtxEmpty good levelType) env)
good-check = tt

@0 good-infer : ok (runTCM (inferType CtxEmpty good) env)
good-infer = tt
