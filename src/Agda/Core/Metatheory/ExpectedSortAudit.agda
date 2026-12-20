{-# OPTIONS --erasure #-}

-- Distinct from TAnn. Here the malformed type comes from the caller.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
open import Agda.Core.Metatheory.SortValidityAudit using (malformed; no-sort)
open import Agda.Core.Metatheory.RecursiveValidity using (result-type)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)

module Agda.Core.Metatheory.ExpectedSortAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals

@0 direct : ok (runTCM (checkType CtxEmpty TLZero malformed) (MkTCEnv (sing sig) (fuel 20)))
direct = tt

@0 no-intrinsic : ∀ {u} → CtxEmpty ⊢ⁱ u ∶ malformed → ⊥
no-intrinsic (d , h) =
  let w , p = result-type d h
  in no-sort (fst (result-type w p))
