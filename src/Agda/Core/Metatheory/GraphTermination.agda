{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.CoreMetatheory using
  (module Measures; InList; InHere; InThere; natEq-refl; natEq-sound;
   closedGraph-comp-in; edgeInBool-sound)
open import Agda.Core.Metatheory.SizeDomain using (Domain; Access; enter; pullback; no-chain)
open import Agda.Core.Metatheory.MatrixPowers using (Sized; module Closed)
import Agda.Core.Metatheory.Disjunctive as H
import Agda.Core.Metatheory.MeasuredCalls as MC

-- Semantic soundness of the finite graph criterion. The operational
-- simulation is local: one satisfied graph edge per call suffices.
module Agda.Core.Metatheory.GraphTermination
  {{@0 globals : Globals}} {{@0 sig : Signature}} (D : Domain)
  {State : Set} (@0 name : State → Nat) (@0 measure : State → Measures.VecVal D) where

open Measures D
module B = H {State}
module C = MC D

record Edge (e : CallEdge) (x y : State) : Set where
  constructor edge
  field
    source : callSrc e ≡ name x
    target : callDst e ≡ name y
    satisfied : SatMat (callMat e) (measure y) (measure x)

@0 Related : List CallEdge → State → State → Set
Related g x y = Σ[ e ∈ CallEdge ] InList e g × Edge e x y

@0 realize : ∀ {g x y} ar m →
  edgeInBool (MkCallEdge (name x) ar (name y) m) g ≡ True →
  SatMat m (measure y) (measure x) → Related g x y
realize {g} {x} {y} ar m hit sat with edgeInBool-sound {e = MkCallEdge (name x) ar (name y) m} {g} hit
... | MkCallEdge ._ k ._ ._ , p , refl , refl , refl = _ , p , edge refl refl sat

@0 transitive : ∀ {g} → isClosedGraph g ≡ True → ∀ x y z →
  Related g x y → Related g y z → Related g x z
transitive {g} closed x y z (e , h , edge a b p) (f , k , edge c d q)
  with closedGraph-comp-in closed h k (trans b (sym c))
... | MkCallEdge ._ ar ._ ._ , i , refl , refl , refl =
  _ , i , edge a d (mulMat-sound (callSrcAr e) (callMat f) (callMat e) p q)

-- A non-loop cannot be followed by the same edge. A loop has some
-- positive power with a strict diagonal, possibly at its own coordinate.
module Certified (g : List CallEdge) (@0 sized : Sized g)
  (@0 closed : isClosedGraph g ≡ True) (@0 accepted : isTerminatingGraph g ≡ True) where

  @0 loop : ∀ f ar m → InList (MkCallEdge f ar f m) g → ∀ x → Access (Edge (MkCallEdge f ar f m)) x
  loop f ar m h x with Closed.strict g sized closed accepted f ar m h
  ... | i , strict = E.unpack i x
    (strict-access (E.Steps (suc i)) measure (P.P.power i) strict (chain i) x)
    where
      module @0 P = Closed g sized closed accepted f ar m h
      module E = C.Blocks (Edge (MkCallEdge f ar f m))
      @0 chain : ∀ n y z → E.Steps (suc n) y z → SatMat (P.P.power n) (measure z) (measure y)
      chain zero y z (E.next (edge _ _ p) E.idle) = p
      chain (suc n) y z (E.next (edge _ _ p) rest) =
        mulMat-sound ar (P.P.power n) m p (chain n _ z rest)

  @0 individual : ∀ e → InList e g → ∀ x → Access (Edge e) x
  individual (MkCallEdge f ar d m) h x with f == d in eq
  ... | False = enter (λ where
    y (edge _ end _) → enter λ where
      z (edge start _ _) → case clash (trans start (sym end)) of λ ())
    where
      @0 clash : f ≡ d → ⊥
      clash refl rewrite natEq-refl f = case eq of λ ()
  ... | True with natEq-sound {f} {d} eq
  ...   | refl = loop f ar m h x

  @0 union : ∀ es → (∀ {e} → InList e es → InList e g) → B.Bar (Related es) (λ _ → ⊤)
  union [] inc = B.node λ x _ → B.node λ where _ (_ , _ , () , _)
  union (e ∷ es) inc =
    B.restrict (λ _ _ → tt , tt) (B.transfer split
      (B.combine (B.total (individual e (inc InHere))) (union es (λ p → inc (InThere p)))))
    where
      @0 split : ∀ x y → Related (e ∷ es) x y → Either (Edge e x y) (Related es x y)
      split _ _ (_ , InHere , p) = Left p
      split _ _ (a , InThere i , p) = Right (a , i , p)

  @0 graph-access : ∀ x → Access (Related g) x
  graph-access = B.well-founded (transitive closed) (union g (λ p → p))

  @0 accessible : ∀ (step : State → State → Set) →
    (∀ x y → step x y → Related g x y) → ∀ x → Access step x
  accessible step sim x = pullback (λ y → y) sim x (graph-access x)

  @0 no-run : ∀ (run : Nat → State) → (∀ n → Related g (run n) (run (suc n))) → ⊥
  no-run run = no-chain run (graph-access _)
