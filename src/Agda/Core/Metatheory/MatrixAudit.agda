{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.CoreMetatheory
open import Agda.Core.Metatheory.SizeDomain using (Access; natural)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (≤ℕ-refl)
import Agda.Core.Metatheory.MeasuredCalls as MC

module Agda.Core.Metatheory.MatrixAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

-- f n calls g n. Only g (suc n) calls f n. The unchanged edge on its own
-- has no strict diagonal, so the proof must use both orders of composition.
data State : Set where
  f g : Nat → State

data Step : State → State → Set where
  pass : ∀ n → Step (f n) (g n)
  decrease : ∀ n → Step (g (suc n)) (f n)

@0 name : State → Nat
name (f _) = zero
name (g _) = suc zero

@0 arg : State → Nat
arg (f n) = n
arg (g n) = n

@0 measure : State → VecVal
measure x Zero = zero
measure x (Suc _) = arg x

@0 mat : Order → CallMat
mat o = (OUn ∷ OUn ∷ []) ∷ (OUn ∷ o ∷ []) ∷ []

@0 forward back : CallEdge
forward = MkCallEdge zero (Suc (Suc Zero)) (suc zero) (mat OLe)
back = MkCallEdge (suc zero) (Suc (Suc Zero)) zero (mat OLt)

@0 graph : List CallEdge
graph = forward ∷ back ∷ []

@0 weak-only : hasStrictDiag (mat OLe) ≡ False
weak-only = refl

-- Use the original natural-number API at each edge, and the generalized
-- semantics of the same paths in the accessibility proof.
@0 first : ∀ n → SatCallPath {g = graph} (CPABase forward InHere) (measure (g n)) (measure (f n))
first n = SatCPBase ((tt , tt , tt) , (tt , ≤ℕ-refl , tt) , tt)

@0 second : ∀ n → SatCallPath {g = graph} (CPABase back (InThere InHere))
  (measure (f n)) (measure (g (suc n)))
second n = SatCPBase ((tt , tt , tt) , (tt , ≤ℕ-refl , tt) , tt)

module M = MC natural
module B = M.Blocks Step
module T = B.Tracked graph name (λ _ → Suc Zero) measure

@0 progress : ∀ x y → B.Steps 2 x y → T.Progress x y
progress _ _ (B.next (pass _) (B.next (decrease n) B.idle)) =
  T.path _ (SatCPStep (first (suc n)) (second n)) (M.skip (M.at refl))
progress _ _ (B.next (decrease n) (B.next (pass _) B.idle)) =
  T.path _ (SatCPStep (second n) (first n)) (M.skip (M.at refl))

@0 terminates : ∀ x → Access Step x
terminates = T.accessible 1 progress
