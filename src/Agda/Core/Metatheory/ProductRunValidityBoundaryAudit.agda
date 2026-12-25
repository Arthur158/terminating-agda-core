{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
import Agda.Core.Metatheory.SortValidityAudit as Sort
import Agda.Core.Metatheory.ConversionValidityAudit as Cast
open import Agda.Core.Metatheory.IntrinsicSubstitution using (formed)
open import Agda.Core.Metatheory.ProductRunValidityAudit using (nested-casts)

module Agda.Core.Metatheory.ProductRunValidityBoundaryAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 24)

-- A reduct equal to Level cannot repair the invalid syntax in its type.
@0 invalid-cast : Certified Cast.witness → ⊥
invalid-cast h = Cast.invalid (fst (snd (formed (Cast.witness , h))))

@0 invalid-index : ∀ (env : TCEnv) a →
  ok (runTCM (checkType CtxEmpty Sort.annotated a) env) → ⊥
invalid-index = Sort.rejected

-- Keep the very same type code but change its displayed universe.
private
  @0 raised : Term mempty
  raised = TAnn TLZero (El (STyp (TLSuc TLZero)) TLevel)

@0 rejected-check : ok (runTCM (checkType CtxEmpty raised levelType) ρ) → ⊥
rejected-check ()

@0 rejected-infer : ok (runTCM (inferType CtxEmpty raised) ρ) → ⊥
rejected-infer ()

@0 control : ok (runTCM (checkType CtxEmpty (TAnn TLZero levelType) levelType) ρ)
control = tt
