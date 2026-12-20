{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Raw
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.TypedSubstitution as TS
import Agda.Core.Metatheory.HomogeneousShapes as Shapes
import Agda.Core.Metatheory.BranchingRankAudit as T

module Agda.Core.Metatheory.HomogeneousShapeAudit where

module @0 Numbers = Shapes {{T.audit-globals}} {{T.sig}} T.N
module @0 Trees = Shapes {{T.audit-globals}} {{T.sig}} T.Tree

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope T.sig T.N T.Tree
    TS.run Numbers.collect Globals.AllNameCon rScopeToRScopeNameInR mapRScope

  @0 natural-family : Σ[ p ∈ Numbers.Closed ] Numbers.check ≡ Just p
  natural-family = _ , refl

  -- Step has a recursive field, but limit stores a function. Testing only
  -- the first constructors would lose this distinction.
  @0 function-field : Trees.check ≡ Nothing
  function-field = refl
