{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.DeclarativeConversion
open import Agda.Core.Metatheory.ParallelReduction using (parRed-refl; parRedS-refl)
open import Agda.Core.Metatheory.ConfluenceBridge using (reducesTo-closed-parRed*)
open import Agda.Core.Metatheory.PatternReplay

module Agda.Core.Metatheory.PatternReduction
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 β : RScope Name
  @0 x : Name
  t u : Term mempty
  ts us : TermS mempty β

Common : Term mempty → Term mempty → Set
Common t u = Σ[ v ∈ Term mempty ] (t ⇒ᵖ* v) × (u ⇒ᵖ* v)

module P = Semantics Common

@0 same : ∀ t → Common t t
same t = t , PR*Refl , PR*Refl

@0 strip : ∀ t A u → Common t u → Common (TAnn t A) u
strip t A u (v , p , q) = v , PR*Step (PRAnnDrop (parRed-refl t)) p , q

-- Each field may take a different number of steps to reach the common
-- reduct. Lift one field at a time, keeping the others reflexive.
data Steps {@0 β : RScope Name} : TermS mempty β → TermS mempty β → Set where
  stop : ∀ {ts} → Steps ts ts
  more : ∀ {ts us vs} → ParRedS ts us → Steps us vs → Steps ts vs

@0 tails : ∀ t → Steps ts us → Steps (TSCons {x = x} t ts) (TSCons t us)
tails t stop = stop
tails t (more h hs) = more (PRSCons (parRed-refl t) h) (tails t hs)

@0 both : t ⇒ᵖ* u → Steps ts us → Steps (TSCons {x = x} t ts) (TSCons u us)
both PR*Refl hs = tails _ hs
both (PR*Step p ps) hs = more (PRSCons p (parRedS-refl _)) (both ps hs)

opaque
  unfolding ScopeThings RScope
  @0 together : ∀ (ts us : TermS mempty β) → P.Fields ts (flatten us) →
    Σ[ vs ∈ TermS mempty β ] Steps ts vs × Steps us vs
  together TSNil TSNil P.nil = TSNil , stop , stop
  together (TSCons t ts) (TSCons u us) (P.cons (v , p , q) hs) with together ts us hs
  ... | vs , ps , qs = TSCons v vs , both p ps , both q qs

@0 lift-con : ∀ {d} (c : NameDataCon d) {ts us} → Steps ts us →
  TDataCon {d = d} c ts ⇒ᵖ* TDataCon c us
lift-con c stop = PR*Refl
lift-con c (more p ps) = PR*Step (PRDataCon p) (lift-con c ps)

-- A real reduction of the scrutinee is enough to validate a new equation.
@0 enter : ∀ d (c : NameDataCon d) r ts (θ : Subst α mempty) i ps →
  P.Valid θ ps → ReducesTo CtxEmpty (valueOf θ i) (TDataCon {d = d} c ts) →
  P.Valid (extSubst θ ts) (branchPatEqs d c r (Just i) ps)
enter d c r ts θ i ps valid red = P.branch d c r ts θ (Just i) ps valid observed
  where
    @0 observed : P.Observed c ts θ (Just i)
    observed us h with together us ts h
    ... | vs , p , q = TDataCon {d = d} c vs , lift-con c p ,
      parRed*-trans (reducesTo-closed-parRed* red) (lift-con c q)

@0 replay : ∀ (θ : Subst α mempty) ps → P.Valid θ ps → ∀ e {i} →
  evalTermVar ps e ≡ Just i → Common (substTerm θ e) (valueOf θ i)
replay θ ps valid = P.Replay.term same strip θ ps valid
