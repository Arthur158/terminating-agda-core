{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Reflection.Checked
import Agda.Core.Reflection.Queries as Queries

module Agda.Core.Reflection.Compare where

-- Compare the exact two bodies in the source signature. This is a
-- local conversion judgment, not a simulation between global environments.
Comparison : ∀ {base fl pass entry} → Revision base fl pass entry → Set
Comparison {entry = MkRawDefEntry _ _ _ RAxiomDef} _ = ⊥
Comparison {pass = pass} {MkRawDefEntry _ _ a (RFunctionDef t)} rev =
  Queries.Comparison (Revision.before rev) t (pass t) a

compareBodies : ∀ {base fl pass entry} (rev : Revision base fl pass entry) →
  Either String (Comparison rev)
compareBodies {entry = MkRawDefEntry _ _ _ RAxiomDef} _ = Left (report axiom)
compareBodies {pass = pass} {MkRawDefEntry _ _ a (RFunctionDef t)} rev =
  Queries.convert (Revision.before rev) t (pass t) a

open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.Discover

-- Compare every function at its declaration type in the same source
-- environment. Axioms are fixed by rewriteBody and have no body to compare.
module Group {p fl f} (b : Batch p fl f) where
  private
    module Q = Queries (Batch.before b)

    Evidence : Nat → List RawDefEntry → Set
    Evidence i [] = ⊤
    Evidence i (MkRawDefEntry _ _ _ RAxiomDef ∷ ds) = Evidence (suc i) ds
    Evidence i (MkRawDefEntry _ _ a (RFunctionDef t) ∷ ds) =
      Q.Comparison t (f i t) a × Evidence (suc i) ds

    go : ∀ i ds → Either String (Evidence i ds)
    go i [] = Right tt
    go i (MkRawDefEntry _ _ _ RAxiomDef ∷ ds) = go (suc i) ds
    go i (MkRawDefEntry n _ a (RFunctionDef t) ∷ ds) with Q.convert t (f i t) a
    ... | Left err = Left (n ++ ": " ++ err)
    ... | Right eq = do
      rest ← go (suc i) ds
      Right (eq , rest)

  Comparisons : Set
  Comparisons = Evidence 0 (rawDefs (whole p))

  compareAll : Either String Comparisons
  compareAll = go 0 (rawDefs (whole p))
