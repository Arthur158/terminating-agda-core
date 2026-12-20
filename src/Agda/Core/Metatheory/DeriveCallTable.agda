{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.FiniteCases using (module Family)
open import Agda.Core.Metatheory.CheckedReduction using (lookup-result)
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvCAppBeta; EvCDefSome; EvCLam)
import Agda.Core.Metatheory.CallTableExtension as Ext

module Agda.Core.Metatheory.DeriveCallTable
  {{@0 globals : Globals}} {{@0 sig : Signature}} (d : Globals.NameData globals) where

private
  open module @0 G = Globals globals
  module F = Family d
  module E = Ext d

-- Inspect the stored body against the previous table only. A recursive
-- definition cannot introduce its own evidence by looking itself up.
@0 from-body : ∀ (old : F.Table) (f : NameIn defScope) {@0 x} {b : Term (mempty ▸ x)} →
  getBody sig f ≡ Just (TLam x b) → F.WithCalls.Expr old b → F.Action f
from-body old f {x} {b} hit p u v with F.WithCalls.close old (SNil ▹ x ↦ u)
  (F.extend {θ = SNil} {x = x} F.empty v) b p
... | n , F.node e kids = n , F.node (EvCAppBeta (EvCDefSome hit EvCLam) e) kids

@0 derive : F.Table → F.Table
derive old f with lookup-result (getBody sig f)
... | Just (TLam x b) , hit = from-body old f hit <$> F.WithCalls.inspect old b
... | _ = Nothing

@0 advance : F.Table → F.Table
advance old f with old f
... | Just p = Just p
... | Nothing = derive old f

@0 retains : ∀ old → E.Includes old (advance old)
retains old f hit with old f
... | Just _ = hit
... | Nothing with hit
...   | ()

@0 stages : Nat → F.Table → F.Table
stages zero old = old
stages (suc n) old = advance (stages n old)

@0 extends : ∀ n old → E.Includes old (stages n old)
extends zero old f p = p
extends (suc n) old f p = retains (stages n old) f (extends n old f p)
