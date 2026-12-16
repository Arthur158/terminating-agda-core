{-# OPTIONS --erasure #-}

-- Translate between the guard list of an open equation and a typed
-- comparison of its two instantiated spines. The tail uses the left
-- prefix on both sides, including under nontrivial substitutions.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTel-substTop)
import Agda.Core.Metatheory.DependentTransport as DT
import Agda.Core.Metatheory.GuardedCase as GC
import Agda.Core.Metatheory.UnificationReplay as UR

module Agda.Core.Metatheory.GuardSpine
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 r : RScope Name

@0 Compared : α ⇒ mempty → TelescopicEq α r → Set
Compared σ (TelEq us vs tel) =
  DT.Spine CtxEmpty (substTermS σ us) (substTermS σ vs) (substTelescope σ tel)

opaque
  unfolding ScopeThings RScope telescopeDrop UR.guards

  @0 to-guards : (a : Singleton α) (σ : α ⇒ mempty) (eq : TelescopicEq α r)
    → Compared σ eq → GC.Satisfied σ (UR.guards a eq)
  to-guards a σ (TelEq TSNil TSNil EmptyTel) DT.end = tt
  to-guards a σ (TelEq (TSCons u us) (TSCons v vs) tel@(ExtendTel _ x _ tail)) (DT.next p ps) =
    p , to-guards a σ (TelEq us vs (telescopeDrop a tel u))
      (transport (DT.Spine CtxEmpty (substTermS σ us) (substTermS σ vs))
        (sym (substTel-substTop {x = x} σ a (singScope CtxEmpty) u tail)) ps)

  @0 from-guards : (a : Singleton α) (σ : α ⇒ mempty) (eq : TelescopicEq α r)
    → GC.Satisfied σ (UR.guards a eq) → Compared σ eq
  from-guards a σ (TelEq TSNil TSNil EmptyTel) _ = DT.end
  from-guards a σ (TelEq (TSCons u us) (TSCons v vs) tel@(ExtendTel _ x _ tail)) (p , ps) =
    DT.next p (transport (DT.Spine CtxEmpty (substTermS σ us) (substTermS σ vs))
      (substTel-substTop {x = x} σ a (singScope CtxEmpty) u tail)
      (from-guards a σ (TelEq us vs (telescopeDrop a tel u)) ps))
