{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; Steps; end; step; nested; discovered)
open import Agda.Core.Reflection.Install
import Agda.Core.Reflection.Queries as Queries

module Agda.Core.Reflection.PolyAudit where
open LiveMetaAgdaDemo using (isRightM)

budget : Fuel
budget = metaFuel 96

open import Agda.Core.Reflection.ParameterAudit using (Option; present; absent)

defaultTo : (A : Set) → A → Option A → A
defaultTo A x absent = x
defaultTo A x (present y) = y

poly : Program
poly = quoteProgram 64 defaultTo

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  poly-check : Revision (dependencies poly) budget id (entry poly)
  poly-check = require (recheck (dependencies poly) budget id (entry poly)) tt

unquoteDecl defaultCopy = install poly poly-check defaultCopy

missing : ∀ (A : Set) (x : A) → defaultCopy A x absent ≡ x
missing A x = refl

found : ∀ (A : Set) (x y : A) → defaultCopy A x (present y) ≡ y
found A x y = refl

applyAt : Bit
applyAt = defaultTo Bit low (present high)

concrete = quoteProgram 96 applyAt

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  concrete-check : Revision (dependencies concrete) budget id (entry concrete)
  concrete-check = require (recheck (dependencies concrete) budget id (entry concrete)) tt

unquoteDecl applyCopy = install concrete concrete-check applyCopy

concrete-ok : applyCopy ≡ high
concrete-ok = refl

module C = Queries (Revision.before concrete-check)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope concrete-check
  concrete-core : isRightM (C.convert (RDef 1) (RDataCon 1 1 []) (rawDefType (entry concrete)))
  concrete-core = tt

  -- Set cannot be passed to a function expecting a type in Set.
  bad-universe : isRightM (C.infer (RApp (RDef 0) (RSort (RSTyp RLZero)))) → ⊥
  bad-universe ()

mapOpt : (A B : Set) → (A → B) → Option A → Option B
mapOpt A B f absent = absent
mapOpt A B f (present x) = present (f x)

mapped = quoteProgram 96 mapOpt

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  map-check : Revision (dependencies mapped) budget id (entry mapped)
  map-check = require (recheck (dependencies mapped) budget id (entry mapped)) tt

unquoteDecl mapCopy = install mapped map-check mapCopy

maps : ∀ (A B : Set) (f : A → B) (x : A) → mapCopy A B f (present x) ≡ present (f x)
maps A B f x = refl
