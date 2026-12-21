{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicApplicationAudit using (ctx; fn; cod; ok)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (step; start; Chain)
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.TypedCastHeads as H

import Agda.Core.Metatheory.ApplyCastPath as A
import Agda.Core.Metatheory.WeakeningImages as W
import Agda.Core.Metatheory.LocalSearch as Search
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)

module Agda.Core.Metatheory.TypedCastHeadsAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

-- The family returned by f mentions the input level. The middle type
-- is hidden by an annotation, so both adjacent casts involve reduction.
opaque
  unfolding ScopeThings RScope ctx fn cod ok extScope subExtScope subToSubst

  @0 original : I.Formed ctx fn
  original = ok (⟨ "f" ⟩ inHere)

  @0 middle : Type (mempty ▸ "f")
  middle = El (SInf 0) (TAnn (unType fn) (sortType (SInf 0)))

  @0 wrapped : I.Formed ctx middle
  wrapped =
    let (n , d , h) = original
        (t , m , p) = I.annotate {Γ = ctx} {a = sortType (SInf 0)}
          I.zero-level (TyInf , 1 , (TyInf , tt , tt , tt) , tt) (d , n , h)
    in m , t , p

  @0 red : ReducesTo ctx (unType middle) (unType fn)
  red = ⟨ sing sig ⟩ (More {{More {{None}}}} ⟨ refl ⟩)

  @0 route : Chain ctx fn fn
  route = step (step (start original) (CType CSortRefl (CTRedR red CTRefl)) wrapped)
               (CType CSortRefl (CTRedL red CTRefl)) original

  module @0 P = H.Pi ctx QOmega

  @0 recovered : P.Result fn fn
  recovered = P.observe route (⟨ "l" ⟩ (levelType , cod , ReducesTo-refl-Pi))

  @0 steps-in : ∀ {@0 x} {d} {e : Type ((mempty ▸ "f") ▸ x)} {b} →
    P.Path fn d e b → Nat
  steps-in (P.first _) = 0
  steps-in (P.extend p _ _ _) = suc (steps-in p)

  @0 count : P.Result fn fn → Nat
  count (⟨ _ ⟩ (_ , _ , _ , p)) = steps-in p

  @0 both-steps : count recovered ≡ 2
  both-steps = refl

  -- At level zero the codomain is Set zero and contains Level.
  module @0 Use = A.At ctx QOmega TLZero TLevel

  @0 renamed : Type (mempty ▸ "f" ▸ "k")
  renamed = sortType (STyp (TVar (⟨ "k" ⟩ inHere)))

  @0 target : Type (mempty ▸ "f")
  target = El (SInf 0) (TPi QOmega "k" levelType renamed)

  @0 edge : P.Path fn levelType renamed target
  edge = P.extend {x = "l"} {d = levelType} {e = cod}
    (P.first ReducesTo-refl-Pi) ReducesTo-refl-Pi CTypeRefl CTypeRefl

  @0 applied-at-zero : Use.Pair levelType renamed
  applied-at-zero = Use.apply edge (W.direct TyLZero tt , TyLevel)
    (extract (runTCM (Use.solve Search.solver edge) (MkTCEnv (sing sig) (fuel 0))) tt)
