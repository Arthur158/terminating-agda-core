{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.Termination using (closeGraphF)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CoreMetatheory using (VecVal; InHere; InThere)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (≤ℕ-refl)
open import Agda.Core.Metatheory.SizeDomain using (natural; Access)
open import Agda.Core.Metatheory.MatrixProduct
open import Agda.Core.Metatheory.MatrixPowers using (Sized)
open import Agda.Core.Metatheory.GraphWidths using (closure)
import Agda.Core.Metatheory.GraphTermination as GT
import Agda.Core.Metatheory.MeasuredCalls as MC

module Agda.Core.Metatheory.GraphTerminationAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

State = Nat × Nat

@0 measure : State → VecVal
measure x Zero = zero
measure x (Suc Zero) = fst x
measure x (Suc (Suc _)) = snd x

module G = GT natural (λ _ → zero) measure

@0 three : Index
three = Suc (Suc (Suc Zero))

@0 square : ∀ a b c d → CallMat
square a b c d = (OUn ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ a ∷ b ∷ []) ∷ (OUn ∷ c ∷ d ∷ []) ∷ []

@0 size : ∀ a b c d → Columns three (square a b c d)
size a b c d = row (cons (cons (cons nil))) (row (cons (cons (cons nil)))
  (row (cons (cons (cons nil))) empty))

@0 loop : CallMat → CallEdge
loop = MkCallEdge zero three zero

@0 close : List CallEdge → Either String (List CallEdge)
close g = runTCM (closeGraphF {{fl = fuel 6}} g) (MkTCEnv (sing sig) (fuel 6))

-- There is no uniform bound on the number of inner steps between
-- consecutive decreases of the outer argument.
module Countdown where
  data Step : State → State → Set where
    tick : ∀ n k → Step (n , suc k) (n , k)
    reset : ∀ n k → Step (suc n , zero) (n , k)

  module Steps = MC.Blocks natural Step

  @0 arbitrary-gap : ∀ n k → Steps.Steps (suc k) (suc n , zero) (n , zero)
  arbitrary-gap n k = Steps.next (reset n k) (ticks k)
    where
      @0 ticks : ∀ j → Steps.Steps j (n , j) (n , zero)
      ticks zero = Steps.idle
      ticks (suc j) = Steps.next (tick n j) (ticks j)

  @0 inner outer : CallMat
  inner = square OLe OUn OUn OLt
  outer = square OLt OUn OUn OUn

  @0 direct : List CallEdge
  direct = loop inner ∷ loop outer ∷ []

  @0 sized : Sized direct
  sized InHere = size _ _ _ _
  sized (InThere InHere) = size _ _ _ _
  sized (InThere (InThere ()))

  @0 graph : List CallEdge
  graph = extract (close direct) tt

  @0 result : Sized graph
  result = closure (fuel 6) direct (MkTCEnv (sing sig) (fuel 6)) sized refl

  module @0 Proof = G.Certified graph result refl refl

  @0 sim : ∀ x y → Step x y → G.Related graph x y
  sim _ _ (tick n k) = G.realize three inner refl
    ((tt , tt , tt , tt) , (tt , ≤ℕ-refl , tt , tt) , (tt , tt , ≤ℕ-refl , tt) , tt)
  sim _ _ (reset n k) = G.realize three outer refl
    ((tt , tt , tt , tt) , (tt , ≤ℕ-refl , tt , tt) , (tt , tt , tt , tt) , tt)

  @0 terminates : ∀ x → Access Step x
  terminates = Proof.accessible Step sim

-- No strict diagonal in the original loop. Swapping the arguments
-- twice exposes a strict diagonal in the product.
module Swap where
  data Step : State → State → Set where
    swap-step : ∀ n k → Step (suc n , k) (k , n)

  @0 turn : CallMat
  turn = square OUn OLe OLt OUn

  @0 no-diagonal : hasStrictDiag turn ≡ False
  no-diagonal = refl

  @0 missing-product : isClosedGraph (loop turn ∷ []) ≡ False
  missing-product = refl

  @0 direct : List CallEdge
  direct = loop turn ∷ []

  @0 sized : Sized direct
  sized InHere = size _ _ _ _
  sized (InThere ())

  @0 graph : List CallEdge
  graph = extract (close direct) tt

  @0 result : Sized graph
  result = closure (fuel 6) direct (MkTCEnv (sing sig) (fuel 6)) sized refl

  module @0 Proof = G.Certified graph result refl refl

  @0 sim : ∀ x y → Step x y → G.Related graph x y
  sim _ _ (swap-step n k) = G.realize three turn refl
    ((tt , tt , tt , tt) , (tt , tt , ≤ℕ-refl , tt) , (tt , ≤ℕ-refl , tt , tt) , tt)

  @0 terminates : ∀ x → Access Step x
  terminates = Proof.accessible Step sim

-- A weak identity is closed but fails the diagonal criterion.
@0 rejected : isTerminatingGraph (loop (square OLe OUn OUn OLe) ∷ []) ≡ False
rejected = refl
