{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck using (buildGlobals)
open import Agda.Core.Metatheory.SizeDomain using (natural)
open import Agda.Core.Metatheory.CoreMetatheory using (VecVal; SatOrd)
import Agda.Core.Metatheory.ConstructorRanks as H
import Agda.Core.Metatheory.ClosedCalls as CC

module Agda.Core.Metatheory.FiniteCalls (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs

module Run {{@0 sig : Signature}} {State : Set} (@0 name : State → Nat)
    (@0 measure : State → VecVal) (@0 term : State → Term mempty) where
  module @0 I = CC.Calls.Interpret rs {{sig}} natural name measure term H.Rank

  module At (g : List CallEdge) (x y : State) (ar : Index) where
    module @0 E = I.Edge g x y ar

    -- The selected site fixes the environment, pattern equations, guard,
    -- argument list and closing substitution. Generate support for its
    -- entire tracked prefix, including matched constructors.
    data Site {target : Term mempty} : E.V.Closed target → Set where
      direct : ∀ {α gd} {env : SizeEnv α} {ps θ t h b def args sp hit rest eq} →
        H.Frame env ps θ (measure x) → SatOrd gd (measure y Zero) (measure x Zero) →
        Site (E.V.close {gd = gd} {env} {ps} {t} (TCFunCall h b def args sp hit rest) θ eq)

    @0 realize : ∀ {target} (c : E.V.Closed target) → Site c → E.Site c
    realize (E.V.close {gd = gd} {env} {ps} (TCFunCall _ b _ args _ _ _) θ _) (direct f guard) =
      I.Local.direct (H.Frame.sizes f) guard (supported (funArity b) args)
      where
        module @0 L = I.Local g x y ar gd env ps θ
        @0 supported : ∀ k es → L.Supports k es
        supported Zero _ = tt
        supported (Suc _) [] = tt
        supported (Suc k) (e ∷ es) =
          H.At.support ar env ps θ (measure x) f e , supported k es

    @0 connect : ∀ {target} (c : E.V.Closed target) →
      target ≡ term y → I.Ready y → Site c → I.R.G.Related g x y
    connect c eq ready h = E.connect c eq ready (realize c h)
