{-# OPTIONS --erasure #-}

-- An infinite codomain hides the original domain level from the result sort.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
open import Agda.Core.Metatheory.SortValidityAudit using (malformed; no-sort)
open import Agda.Core.Metatheory.RecursiveValidity using (result-type)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.BinderValidity using (expose)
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

@0 accepted : ok (runTCM (inferType CtxEmpty bad) env)
accepted = tt

@0 checked : ok (runTCM (checkType CtxEmpty bad (sortType (SInf 1))) env)
checked = tt

@0 impossible : ∀ {a} → CtxEmpty ⊢ⁱ bad ∶ a → ⊥
impossible h with fst (expose h)
... | w , p = no-sort (fst (result-type w p))
