{-# OPTIONS --erasure #-}

-- The caller supplies the malformed type directly, bypassing TAnn.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
open import Agda.Core.Metatheory.SortValidityAudit using (malformed; no-sort; no-index)
open import Agda.Core.Metatheory.RecursiveValidity using (result-type)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv; TCEnv)
open import Agda.Core.Metatheory.Regularity using (check-level; infer-level)

module Agda.Core.Metatheory.ExpectedSortAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals

@0 rejected : ∀ (ρ : TCEnv) {u} → ok (runTCM (checkType CtxEmpty u malformed) ρ) → ⊥
rejected ρ {u} h with runTCM (checkType CtxEmpty u malformed) ρ in eq
... | Left _ = h
... | Right d = no-index (check-level {env = ρ} {d = d} eq)

@0 not-inferred : ∀ (ρ : TCEnv) {u} (d : CtxEmpty ⊢ u ∶ malformed) →
  runTCM (inferType CtxEmpty u) ρ ≡ Right (malformed , d) → ⊥
not-inferred ρ d eq = no-index (infer-level {env = ρ} {d = d} eq)

@0 reducible : ok (runTCM (checkType CtxEmpty TLZero
  (El (STyp (TLet "unused" TLZero TLZero)) TLevel)) (MkTCEnv (sing sig) (fuel 20)))
reducible = tt

@0 no-intrinsic : ∀ {u} → CtxEmpty ⊢ⁱ u ∶ malformed → ⊥
no-intrinsic (d , h) =
  let w , p = result-type d h
  in no-sort (fst (result-type w p))
