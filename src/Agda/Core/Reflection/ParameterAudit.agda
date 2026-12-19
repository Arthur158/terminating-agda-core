{-# OPTIONS --erasure #-}

import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; Steps; end; step; discovered)
open import Agda.Core.Reflection.Install
import Agda.Core.Reflection.Queries as Queries

module Agda.Core.Reflection.ParameterAudit where

open LiveMetaAgdaDemo using (isRightM)

data Option (A : Set) : Set where
  absent : Option A
  present : A → Option A

toggle : Option Bit → Option Bit
toggle (present x) = absent
toggle absent = present high

options : Program
options = quoteProgram 64 toggle

-- The parameter belongs in the datatype telescope, not in either branch.
private
  s = RSTyp RLZero
  setTy = REl (RSTyp (RLSuc RLZero)) (RSort s)
  bit = RData 0 [] []
  opt = REl s (RData 1 (bit ∷ []) [])
  emptyOpt = RDataCon 1 0 []
  fullOpt = RDataCon 1 1 (RDataCon 0 1 [] ∷ [])

option-type : rawDefType (entry options) ≡ REl s (RPi QOmega opt opt)
option-type = refl

branch-order : rawDefBody (entry options) ≡ RFunctionDef
  (RLam (RCase 1 (RVar 0) (RBBranch 0 fullOpt ∷ RBBranch 1 emptyOpt ∷ []) opt))
branch-order = refl

budget : Fuel
budget = metaFuel 64

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  checked : Revision (dependencies options) budget id (entry options)
  checked = require (recheck (dependencies options) budget id (entry options)) tt

unquoteDecl toggleCopy = install options checked toggleCopy

fills : toggleCopy absent ≡ present high
fills = refl

clears : toggleCopy (present low) ≡ absent
clears = refl

module Q = Queries (Revision.before checked)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope checked
  core-fills : isRightM (Q.convert (RApp (RDef 0) emptyOpt) fullOpt opt)
  core-fills = tt

  core-clears : isRightM (Q.convert (RApp (RDef 0) fullOpt) emptyOpt opt)
  core-clears = tt

  extra-param : isRightM (Q.check (RDataCon 1 1 (bit ∷ RDataCon 0 1 [] ∷ [])) opt) → ⊥
  extra-param ()

data Both (A B : Set) : Set where
  both : A → B → Both A B

exchange : Both Bit Steps → Both Steps Bit
exchange (both x n) = both n x

two : Program
two = quoteProgram 64 exchange

-- In the first field A is one binder away. After adding that field,
-- B is also one binder away. The result parameters are in reverse order.
parameter-layout : (ds : List RawDataEntry) → Set
parameter-layout (_ ∷ _ ∷ d ∷ []) =
  (rawDataPars d ≡ (QOmega , setTy) ∷ (QOmega , setTy) ∷ []) ×
  (map rawConFields (rawDataCons d) ≡
    ((QOmega , REl s (RVar 1)) ∷ (QOmega , REl s (RVar 1)) ∷ []) ∷ [])
parameter-layout _ = ⊥

two-layout : parameter-layout (rawDatas (dependencies two))
two-layout = refl , refl

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  two-checked : Revision (dependencies two) budget id (entry two)
  two-checked = require (recheck (dependencies two) budget id (entry two)) tt

unquoteDecl exchanged = install two two-checked exchanged

two-ok : exchanged (both low (step end)) ≡ both (step end) low
two-ok = refl

module B = Queries (Revision.before two-checked)

private
  stepTy = RData 0 [] []
  bitTy = RData 1 [] []
  resultTy = REl s (RData 2 (stepTy ∷ bitTy ∷ []) [])
  b = RDataCon 1 0 []
  n = RDataCon 0 1 (RDataCon 0 0 [] ∷ [])
  input = RDataCon 2 0 (b ∷ n ∷ [])
  output = RDataCon 2 0 (n ∷ b ∷ [])

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope two-checked
  two-core : isRightM (B.convert (RApp (RDef 0) input) output resultTy)
  two-core = tt

  wrong-order : isRightM (B.check input resultTy) → ⊥
  wrong-order ()

  missing-parameter : isRightM (B.check output (REl s (RData 2 (stepTy ∷ []) []))) → ⊥
  missing-parameter ()

data Chain (A : Set) : Set where
  nil : Chain A
  cons : A → Chain A → Chain A

size : Chain Bit → Steps
size nil = end
size (cons _ xs) = step (size xs)

recursive : Program
recursive = quoteProgram 64 size

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  recursive-checked : Revision (dependencies recursive) budget id (entry recursive)
  recursive-checked = require (recheck (dependencies recursive) budget id (entry recursive)) tt

unquoteDecl sizeCopy = install recursive recursive-checked sizeCopy

size-ok : sizeCopy (cons high (cons low nil)) ≡ step (step end)
size-ok = refl

data Indexed (A : Set) : Bit → Set where
  single : A → Indexed A high

indexed-example : Indexed Bit high
indexed-example = single low

-- An index after the parameter prefix must not become another parameter.
no-indices : discovered 64 indexed-example ≡ False
no-indices = refl

requoted : Program
requoted = quoteProgram 64 sizeCopy

same-recursion : rawDefBody (entry requoted) ≡ rawDefBody (entry recursive)
same-recursion = refl

-- A hidden parameter placeholder can occur inside a record pattern body.
record Cell : Set where
  constructor cell
  field contents : Bit

asOption : Cell → Option Bit
asOption (cell x) = present x

combined : Program
combined = quoteProgram 64 asOption

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  combined-checked : Revision (dependencies combined) budget id (entry combined)
  combined-checked = require (recheck (dependencies combined) budget id (entry combined)) tt

unquoteDecl wrapCell = install combined combined-checked wrapCell

wrap-ok : wrapCell (cell high) ≡ present high
wrap-ok = refl

private
  hiddenType : R.Arg R.Term
  hiddenType = R.arg (R.arg-info R.hidden (R.modality R.relevant R.quantity-0)) R.unknown
  payload = vArg (R.con (quote high) [])

in-program : reflectIn options (R.con (quote present) (hiddenType ∷ payload ∷ [])) ≡ Right fullOpt
in-program = refl

-- A visible field cannot silently stand in for the missing prefix.
missing-prefix : isRightM (reflectIn options (R.con (quote present) (payload ∷ []))) → ⊥
missing-prefix ()

unknown-field : isRightM
  (reflectIn options (R.con (quote present) (hiddenType ∷ vArg R.unknown ∷ []))) → ⊥
unknown-field ()

-- Even a hidden argument cannot be dropped if it contains concrete syntax.
unexpected-prefix : isRightM (reflectIn options (R.con (quote present)
  (R.arg (R.arg-info R.hidden (R.modality R.relevant R.quantity-0)) (R.def (quote Steps) []) ∷ payload ∷ []))) → ⊥
unexpected-prefix ()

module Size = Queries (Revision.before recursive-checked)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope recursive-checked

  -- Discovery visits Chain, then Bit, then Steps. Tables are numbered
  -- in reverse discovery order.
  recursive-core : isRightM (Size.convert
    (RApp (RDef 0) (RDataCon 2 1 (RDataCon 1 1 [] ∷ RDataCon 2 0 [] ∷ [])))
    (RDataCon 0 1 (RDataCon 0 0 [] ∷ [])) (REl s (RData 0 [] [])))
  recursive-core = tt
