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
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; Steps; end; step)
open import Agda.Core.Reflection.ParameterAudit using (Indexed; single; indexed-example)
open import Agda.Core.Reflection.Install
import Agda.Core.Reflection.Queries as Queries

module Agda.Core.Reflection.IndexAudit where
open LiveMetaAgdaDemo using (isRightM)

budget : Fuel
budget = metaFuel 96

tagged : Program
tagged = quoteProgram 96 indexed-example

private
  s = RSTyp RLZero
  bit = RData 0 [] []
  lo = RDataCon 0 0 []
  hi = RDataCon 0 1 []
  atBit : RawTerm → RawType
  atBit i = REl s (RData 1 (bit ∷ []) (i ∷ []))

separate : rawDefType (entry tagged) ≡ atBit hi
separate = refl

restore : unquoteRawTerm (backward tagged) (rawUnType (atBit hi)) ≡
  Right (R.def (quote Indexed) (vArg (R.def (quote Bit) []) ∷ vArg (R.con (quote high) []) ∷ []))
restore = refl

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  tagCheck : Revision (dependencies tagged) budget id (entry tagged)
  tagCheck = require (recheck (dependencies tagged) budget id (entry tagged)) tt

module T = Queries (Revision.before tagCheck)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope tagCheck
  right-index : isRightM (T.check (RDataCon 1 0 (lo ∷ [])) (atBit hi))
  right-index = tt
  wrong-index : isRightM (T.check (RDataCon 1 0 (lo ∷ [])) (atBit lo)) → ⊥
  wrong-index ()
  missing-index : isRightM (T.check (RDef 0) (REl s (RData 1 (bit ∷ []) []))) → ⊥
  missing-index ()

unquoteDecl taggedCopy = install tagged tagCheck taggedCopy

copy-ok : taggedCopy ≡ single low
copy-ok = refl

data Witness : Bit → Set where
  onLow : Witness low
  onHigh : Witness high

choose : (b : Bit) → Witness b
choose low = onLow
choose high = onHigh

dependent : Program
dependent = quoteProgram 64 choose

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  choice : Revision (dependencies dependent) budget id (entry dependent)
  choice = require (recheck (dependencies dependent) budget id (entry dependent)) tt

unquoteDecl chooseCopy = install dependent choice chooseCopy

left-ok : chooseCopy low ≡ onLow
left-ok = refl
right-ok : chooseCopy high ≡ onHigh
right-ok = refl

module Choice = Queries (Revision.before choice)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope choice
  low-result : isRightM (Choice.convert (RApp (RDef 0) (RDataCon 1 0 []))
    (RDataCon 0 0 []) (REl s (RData 0 [] (RDataCon 1 0 [] ∷ []))))
  low-result = tt

  bad-motive-result : isRightM (Choice.check (RApp (RDef 0) (RDataCon 1 1 []))
    (REl s (RData 0 [] (RDataCon 1 0 [] ∷ [])))) → ⊥
  bad-motive-result ()

data Box : Steps → Set where
  pack : (n : Steps) → Box n

makeBox : (n : Steps) → Box n
makeBox n = pack n

boxes : Program
boxes = quoteProgram 64 makeBox

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  box-check : Revision (dependencies boxes) budget id (entry boxes)
  box-check = require (recheck (dependencies boxes) budget id (entry boxes)) tt

unquoteDecl makeBoxCopy = install boxes box-check makeBoxCopy

variable-ok : ∀ n → makeBoxCopy n ≡ pack n
variable-ok n = refl
