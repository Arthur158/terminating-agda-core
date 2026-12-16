{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SizeDomain using (Domain; Access)
open import Agda.Core.Metatheory.CoreMetatheory using (module Measures)
open import Agda.Core.Metatheory.GraphWidths using (sized?; sized-ok)
import Agda.Core.Metatheory.CertificateWidths as CW
open import Agda.Core.Metatheory.MatrixPowers using (Sized)
import Agda.Core.Metatheory.GraphTermination as GT
import Agda.Core.Metatheory.MeasuredArguments as MA

module Agda.Core.Metatheory.SignatureTermination (rs : RawSignature) where

open SC.Scoped rs
private
  instance
    @0 ig : Globals
    ig = buildGlobals rs

module Run {{@0 sig : Signature}} (D : Domain) {State : Set}
  (@0 name : State → Nat) (@0 measure : State → Measures.VecVal D) where
  module G = GT D name measure
  open Measures D

  module T = CW.Table rs {{sig}}
  open T public using (graph; certificate)

  private
    @0 sized-termination : ∀ (t : WfTermination sig) → Sized (graph t) →
      ∀ (step : State → State → Set) → (∀ x y → step x y → G.Related (graph t) x y) →
      ∀ x → Access step x
    sized-termination (MkWfTermination g _ cl ok) sizes =
      G.Certified.accessible g sizes cl ok

  @0 from-termination-check : ∀ fl {t} → checkWfTermination sig fl ≡ Right t →
    ∀ (step : State → State → Set) → (∀ x y → step x y → G.Related (graph t) x y) →
    ∀ x → Access step x
  from-termination-check fl {t} ok = sized-termination t (T.termination fl ok)

  @0 from-raw : ∀ fl (s : WfFullSignature sig) → checkRawSignature fl ≡ Right (sig , s) →
    ∀ (step : State → State → Set) → (∀ x y → step x y → G.Related (graph (certificate s)) x y) →
    ∀ x → Access step x
  from-raw fl s ok = sized-termination (certificate s) (CW.raw-widths rs fl {out = sig , s} ok)

  -- Independently constructed certificates still need width evidence.
  @0 from-termination : ∀ (t : WfTermination sig) → sized? (graph t) ≡ True →
    ∀ (step : State → State → Set) → (∀ x y → step x y → G.Related (graph t) x y) →
    ∀ x → Access step x
  from-termination t sizes = sized-termination t (sized-ok (graph t) sizes)

  @0 from-signature : ∀ (s : WfFullSignature sig) → sized? (graph (certificate s)) ≡ True →
    ∀ (step : State → State → Set) → (∀ x y → step x y → G.Related (graph (certificate s)) x y) →
    ∀ x → Access step x
  from-signature s = from-termination (certificate s)

  -- The direct-call rule supplies membership. No local strictness test
  -- is needed, even for calls to the very same definition.
  module At (Rank : Term mempty → List (Term mempty) → Domain.Carrier D → Set)
    (g : List CallEdge) (x y : State) {@0 α : Scope Name} (ar : Index) (gd : Order)
    (env : SizeEnv α) (ps : List (PatEq α)) (θ : Subst α mempty) where
    module O = MA.Observe D Rank
    module @0 S = O.InScope ar env ps θ (measure x)

    data Site {t : Term α} : TermCallsCovered g (name x) ar gd env ps t → Set where
      direct : ∀ {h body def args spine hit rest} →
        nameInNat h ≡ name y → S.Arguments (measure y) (Suc Zero) (funArity body) args →
        Site (TCFunCall h body def args spine hit rest)

    @0 realize : ∀ {t} (p : TermCallsCovered g (name x) ar gd env ps t) →
      O.Env (measure x) env θ → SatOrd gd (measure y Zero) (measure x Zero) →
      Site p → G.Related g x y
    realize (TCFunCall h body _ args _ hit _) ρ guard (direct dest ranked) =
      let m = buildCallMat gd ar (funArity body) env ps args
      in G.realize (Suc ar) m
        (transport (λ k → edgeInBool (MkCallEdge (name x) (Suc ar) k m) g ≡ True) dest hit)
        (S.matrix-sound gd ρ guard ranked)
