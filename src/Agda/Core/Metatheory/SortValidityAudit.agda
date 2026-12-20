{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig; result; untypable)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.RecursiveValidity using (result-type)
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv; TCEnv)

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

@0 accepted : ok (runTCM (checkType CtxEmpty annotated levelType) env)
accepted = tt

@0 inferred : ok (runTCM (inferType CtxEmpty annotated) env)
inferred = tt

@0 no-index : ∀ {a} → CtxEmpty ⊢ index ∶ a → ⊥
no-index (TyConv t _) = no-index t
no-index (TyLet t _) = untypable t

@0 no-sort : ∀ {a} → CtxEmpty ⊢ TSort (STyp index) ∶ a → ⊥
no-sort (TyConv t _) = no-sort t
no-sort (TyType l) = no-index l

-- Certification of the annotation premise would certify its result
-- type, exposing a typing of the impossible sort even under casts.
@0 no-certificate : ∀ {a} → CtxEmpty ⊢ⁱ annotated ∶ a → ⊥
no-certificate (TyConv t _ , suc n , _ , p) = no-certificate (t , n , p)
no-certificate (TyAnn w _ , suc n , _ , p , _) = no-sort (fst (result-type w (n , p)))
