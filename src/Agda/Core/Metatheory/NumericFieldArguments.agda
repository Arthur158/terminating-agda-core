{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Raw
open import Agda.Core.Metatheory.FiniteCases using (module Family)
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvCAppBeta; EvCDefSome; EvCLam; EvCDataCon; EvCCaseBranch)
open import Agda.Core.Metatheory.TreeFieldAudit
import Agda.Core.Metatheory.BranchingRankAudit as T
import Agda.Core.Checkers.ScopeCheck as SC

module Agda.Core.Metatheory.NumericFieldArguments where

private
  instance
    @0 ig : Globals
    ig = T.audit-globals
    @0 sig : Signature
    sig = T.sig

module @0 N = Family T.N

-- For the unary datatype the generic constructor depth is exactly the
-- represented natural number, including unevaluated predecessor fields.
opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings T.N T.z T.s T.numeral
    T.sig T.grow T.Tree T.leaf-tree T.leafC T.step-tree T.stepC

  @0 literal : ∀ n → N.Tree (T.numeral n) n
  literal zero = N.node EvCDataCon N.nil
  literal (suc n) = N.node EvCDataCon (N.cons (literal n) N.nil)

  @0 grow-rank : ∀ {t n} → N.Tree t n → R.Rank (TApp T.grow t) [] (Just n)
  grow-rank (N.node {⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)} p N.nil) =
    _ , EvCAppBeta (EvCDefSome refl EvCLam) (EvCCaseBranch p refl EvCDataCon) , leaf
  grow-rank (N.node {⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)} p (N.cons q N.nil)) =
    let (_ , e , w) = grow-rank q in
    _ , EvCAppBeta (EvCDefSome refl EvCLam) (EvCCaseBranch p refl EvCDataCon) , step e w

module WithCalls (@0 table : N.Table) where
  module SyntaxOf = N.WithCalls table

  @0 instantiate : ∀ {@0 x} {a : Term (mempty ▸ x)} → SyntaxOf.Expr a → ∀ n →
    N.Value (substTerm (SNil ▹ x ↦ T.numeral n) a)
  instantiate {x} {a} p n = SyntaxOf.close _ (N.extend {θ = SNil} {x = x} N.empty (n , literal n)) a p

open WithCalls (λ _ → Nothing) public
