{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.SizeDomain
open import Agda.Core.Metatheory.CoreMetatheory using (module Measures; CallPathAr; CPABase; CPAStep; edgeInBool-sound)

-- A tracked argument can occupy different positions in different functions.
-- Each call must realize an emitted matrix with a strict entry between them.
module Agda.Core.Metatheory.MeasuredCalls
  {{@0 globals : Globals}} {{@0 sig : Signature}} (D : Domain) where

open Domain D
open Measures D

data Strict (source : Index) : Index → Index → CallMat → Set where
  at : ∀ {i r rs} → rowNth source r ≡ OLt → Strict source i i (r ∷ rs)
  skip : ∀ {i j r rs} → Strict source (Suc i) j rs → Strict source i j (r ∷ rs)

@0 smaller : ∀ {i j k m} {v w : VecVal} → Strict j i k m → SatMatFrom i m w v → w k ≺ v j
smaller {j = j} {k} {v = v} {w} (at {r = r} eq) (p , _) =
  transport (λ o → SatOrd o (w k) (v j)) eq (rowNth-sound Zero j r p)
smaller (skip h) (_ , q) = smaller h q

module Execution {State : Set} (step : State → State → Set) (@0 graph : List CallEdge)
  (@0 name : State → Nat) (@0 tracked : State → Index) (@0 measure : State → VecVal) where

  data Realizes (x y : State) : Set where
    via : ∀ ar m → edgeInBool (MkCallEdge (name x) ar (name y) m) graph ≡ True
      → Strict (tracked x) Zero (tracked y) m → SatMat m (measure y) (measure x)
      → Realizes x y

  @0 descent : ∀ x y → Realizes x y → measure y (tracked y) ≺ measure x (tracked x)
  descent x y (via _ _ _ h sat) = smaller h sat

  @0 accessible : (∀ x y → step x y → Realizes x y) → ∀ x → Access step x
  accessible run x = pullback (λ y → measure y (tracked y))
    (λ a b p → descent a b (run a b p)) x (well-founded _)

  -- Recover the concrete graph path and its exact endpoint comparison.
  -- Membership tests ignore the candidate source arity, so use the arity
  -- of the edge found in the graph when composing paths.
  record Segment (x y : State) : Set where
    constructor segment
    field
      arity : Index
      matrix : CallMat
      path : CallPathAr graph (name x) arity (name y) matrix
      satisfied : SatCallPath path (measure y) (measure x)

  @0 single : ∀ {x y} → Realizes x y → Segment x y
  single {x} {y} (via ar m hit _ sat)
    with edgeInBool-sound {e = MkCallEdge (name x) ar (name y) m} {g = graph} hit
  ... | MkCallEdge ._ k ._ ._ , i , refl , refl , refl =
    segment k m (CPABase _ i) (SatCPBase sat)

  @0 append : ∀ {x y z} → Segment x y → Segment y z → Segment x z
  append (segment _ _ p hp) (segment _ _ q hq) =
    segment _ _ (CPAStep p q) (SatCPStep hp hq)

  @0 endpoints : ∀ {x y} (s : Segment x y) → SatMat (Segment.matrix s) (measure y) (measure x)
  endpoints s = CallPathAr-sound (Segment.satisfied s)

-- A fixed positive number of steps can expose a decrease that is absent
-- on some individual edges. Shorter paths may simply stop.
module Blocks {State : Set} (step : State → State → Set) where
  data Steps : Nat → State → State → Set where
    idle : ∀ {x} → Steps zero x x
    next : ∀ {n x y z} → step x y → Steps n y z → Steps (suc n) x z

  @0 build : ∀ k x → (∀ y → Steps k x y → Access step y) → Access step x
  build zero x f = f x idle
  build (suc k) x f = enter λ y p → build k y (λ z q → f z (next p q))

  @0 unpack : ∀ n x → Access (Steps (suc n)) x → Access step x
  unpack n x (enter rec) = build (suc n) x (λ y p → unpack n y (rec y p))

  -- A path certificate checks every component matrix against the two
  -- adjacent runtime states. Strictness is required only of the product.
  module Tracked (@0 graph : List CallEdge) (@0 name : State → Nat)
    (@0 tracked : State → Index) (@0 measure : State → VecVal) where
    data Progress (x y : State) : Set where
      path : ∀ {ar m} (p : CallPathAr graph (name x) ar (name y) m)
        → SatCallPath p (measure y) (measure x)
        → Strict (tracked x) Zero (tracked y) m → Progress x y

    @0 descent : ∀ x y → Progress x y → measure y (tracked y) ≺ measure x (tracked x)
    descent x y (path _ h k) = smaller k (CallPathAr-sound h)

    @0 accessible : ∀ n → (∀ x y → Steps (suc n) x y → Progress x y) → ∀ x → Access step x
    accessible n proof x = unpack n x
      (pullback (λ y → measure y (tracked y))
        (λ a b p → descent a b (proof a b p)) x (well-founded _))
