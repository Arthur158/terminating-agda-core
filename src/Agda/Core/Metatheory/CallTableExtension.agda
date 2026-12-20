{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.FiniteCases using (module Family)
import Agda.Core.Metatheory.ConstructorRanks as H

module Agda.Core.Metatheory.CallTableExtension
  {{@0 globals : Globals}} {{@0 sig : Signature}} (d : Globals.NameData globals) where

private
  open module @0 G = Globals globals
  module F = Family d
  variable
    @0 α : Scope Name
    @0 β : RScope Name

-- Inclusion concerns availability only. Implementations need not use
-- the same proof or compute their depth by the same method.
@0 Includes : F.Table → F.Table → Set
Includes old new = ∀ f → F.Registered (old f) → F.Registered (new f)

@0 empty-included : ∀ new → Includes (λ _ → Nothing) new
empty-included new f ()

module Extend (@0 old new : F.Table) (@0 sub : Includes old new) where
  private
    module A = F.WithCalls old
    module B = F.WithCalls new

  mutual
    @0 lift : ∀ {e : Term α} → A.Expr e → B.Expr e
    lift (A.var i) = B.var i
    lift (A.con ps) = B.con (fields ps)
    lift (A.ann p) = B.ann (lift p)
    lift (A.local-bind p q) = B.local-bind (lift p) (lift q)
    lift (A.app p q) = B.app (lift p) (lift q)
    lift (A.invoke {f} hit p) = B.invoke (sub f hit) (lift p)
    lift (A.match p ps) = B.match (lift p) (arms ps)

    @0 fields : ∀ {us : TermS α β} → A.Fields us → B.Fields us
    fields A.none = B.none
    fields (A.more p ps) = B.more (lift p) (fields ps)

    @0 arms : ∀ {cs : RScope (NameDataCon d)} {bs : Branches α d cs} →
      A.Arms bs → B.Arms bs
    arms A.end = B.end
    arms (A.arm p ps) = B.arm (lift p) (arms ps)

  @0 preserved : ∀ {e : Term α} {p} → A.inspect e ≡ Just p → B.inspect e ≡ Just (lift p)
  preserved {p = p} _ = B.complete (lift p)

-- Agreement also holds for incomparable tables on their shared inputs.
@0 agree : ∀ (old new : F.Table) (θ : Subst α mempty) (ρ : F.Inputs θ) (e : Term α)
  (p : F.WithCalls.Expr old e) (q : F.WithCalls.Expr new e) →
  fst (F.WithCalls.close old θ ρ e p) ≡ fst (F.WithCalls.close new θ ρ e q)
agree old new θ ρ e p q = H.unique
  (F.finite (snd (F.WithCalls.close old θ ρ e p)))
  (F.finite (snd (F.WithCalls.close new θ ρ e q)))
