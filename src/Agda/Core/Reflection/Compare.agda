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
