{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude hiding (const)
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; flipBit)
open import Agda.Core.Reflection.ParameterAudit using (Option; present; absent)
open import Agda.Core.Reflection.Install
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws
open import Agda.Core.Reflection.CheckedPipeline
open import Agda.Core.Reflection.Compare using (module Group)
import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (primStringFromList)

module Agda.Core.Reflection.ImplicitAudit where
open LiveMetaAgdaDemo using (isRightM)

budget : Fuel
budget = metaFuel 96

IsLeft : ∀ {A B : Set} → Either A B → Set
IsLeft (Left _) = ⊤
IsLeft (Right _) = ⊥

------------------------------------------------------------------------
-- 1. Core polymorphic examples with implicit arguments

identity : {A : Set} → A → A
identity x = x

const : {A B : Set} → A → B → A
const x y = x

compose : {A B C : Set} → (B → C) → (A → B) → A → C
compose f g x = f (g x)

mapOption : {A B : Set} → (A → B) → Option A → Option B
mapOption f absent = absent
mapOption f (present x) = present (f x)

identityProg : Program
identityProg = quoteProgram 64 identity

constProg : Program
constProg = quoteProgram 64 const

composeProg : Program
composeProg = quoteProgram 64 compose

mapOptionProg : Program
mapOptionProg = quoteProgram 96 mapOption

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  identity-check : Revision (dependencies identityProg) budget id (entry identityProg)
  identity-check = require (recheck (dependencies identityProg) budget id (entry identityProg)) tt

  const-check : Revision (dependencies constProg) budget id (entry constProg)
  const-check = require (recheck (dependencies constProg) budget id (entry constProg)) tt

  compose-check : Revision (dependencies composeProg) budget id (entry composeProg)
  compose-check = require (recheck (dependencies composeProg) budget id (entry composeProg)) tt

  mapOption-check : Revision (dependencies mapOptionProg) budget id (entry mapOptionProg)
  mapOption-check = require (recheck (dependencies mapOptionProg) budget id (entry mapOptionProg)) tt

unquoteDecl identityCopy = install identityProg identity-check identityCopy
unquoteDecl constCopy = install constProg const-check constCopy
unquoteDecl composeCopy = install composeProg compose-check composeCopy
unquoteDecl mapOptionCopy = install mapOptionProg mapOption-check mapOptionCopy

-- Observable correctness: implicit arguments can be omitted or supplied explicitly.
identity-ok : ∀ {A : Set} (x : A) → identityCopy x ≡ x
identity-ok x = refl

identity-explicit-ok : identityCopy {Bit} high ≡ high
identity-explicit-ok = refl

const-ok : ∀ {A B : Set} (x : A) (y : B) → constCopy x y ≡ x
const-ok x y = refl

const-explicit-ok : constCopy {Bit} {Option Bit} low absent ≡ low
const-explicit-ok = refl

compose-ok : ∀ {A B C : Set} (f : B → C) (g : A → B) (x : A) → composeCopy f g x ≡ f (g x)
compose-ok f g x = refl

compose-bit-ok : composeCopy flipBit flipBit low ≡ low
compose-bit-ok = refl

mapOption-absent-ok : ∀ {A B : Set} (f : A → B) → mapOptionCopy f absent ≡ absent
mapOption-absent-ok f = refl

mapOption-present-ok : ∀ {A B : Set} (f : A → B) (x : A) → mapOptionCopy f (present x) ≡ present (f x)
mapOption-present-ok f x = refl

mapOption-bit-ok : mapOptionCopy flipBit (present low) ≡ present high
mapOption-bit-ok = refl

------------------------------------------------------------------------
-- 2. Nested implicit applications

nestedImplicit : Option Bit
nestedImplicit = mapOption (compose identity (const high)) (present low)

nestedProg : Program
nestedProg = quoteProgram 128 nestedImplicit

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  nested-check : Revision (dependencies nestedProg) budget id (entry nestedProg)
  nested-check = require (recheck (dependencies nestedProg) budget id (entry nestedProg)) tt

unquoteDecl nestedCopy = install nestedProg nested-check nestedCopy

nested-ok : nestedCopy ≡ present high
nested-ok = refl

------------------------------------------------------------------------
-- 3. Partially applied polymorphic functions

idBit : Bit → Bit
idBit = identity {Bit}

constHigh : Bit → Bit
constHigh = const high

idBitProg : Program
idBitProg = quoteProgram 96 idBit

constHighProg : Program
constHighProg = quoteProgram 96 constHigh

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  idBit-check : Revision (dependencies idBitProg) budget id (entry idBitProg)
  idBit-check = require (recheck (dependencies idBitProg) budget id (entry idBitProg)) tt

  constHigh-check : Revision (dependencies constHighProg) budget id (entry constHighProg)
  constHigh-check = require (recheck (dependencies constHighProg) budget id (entry constHighProg)) tt

unquoteDecl idBitCopy = install idBitProg idBit-check idBitCopy
unquoteDecl constHighCopy = install constHighProg constHigh-check constHighCopy

idBit-ok : ∀ b → idBitCopy b ≡ b
idBit-ok b = refl

constHigh-ok : ∀ b → constHighCopy b ≡ high
constHigh-ok b = refl

------------------------------------------------------------------------
-- 4. Higher-order implicit arguments

applyPoly : ({A : Set} → A → A) → Bit → Bit
applyPoly f x = f x

useApplyPoly : Bit
useApplyPoly = applyPoly identity high

applyPolyProg : Program
applyPolyProg = quoteProgram 96 applyPoly

useApplyPolyProg : Program
useApplyPolyProg = quoteProgram 96 useApplyPoly

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  applyPoly-check : Revision (dependencies applyPolyProg) budget id (entry applyPolyProg)
  applyPoly-check = require (recheck (dependencies applyPolyProg) budget id (entry applyPolyProg)) tt

  useApplyPoly-check : Revision (dependencies useApplyPolyProg) budget id (entry useApplyPolyProg)
  useApplyPoly-check = require (recheck (dependencies useApplyPolyProg) budget id (entry useApplyPolyProg)) tt

unquoteDecl applyPolyCopy = install applyPolyProg applyPoly-check applyPolyCopy
unquoteDecl useApplyPolyCopy = install useApplyPolyProg useApplyPoly-check useApplyPolyCopy

applyPoly-ok : ∀ (f : {A : Set} → A → A) (b : Bit) → applyPolyCopy f b ≡ f b
applyPoly-ok f b = refl

useApplyPoly-ok : useApplyPolyCopy ≡ high
useApplyPoly-ok = refl

------------------------------------------------------------------------
-- 5. Mixed visibility binders

pickMixed : {A : Set} → (B : Set) → A → {y : B} → A
pickMixed B x {y} = x

pickMixedProg : Program
pickMixedProg = quoteProgram 96 pickMixed

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  pickMixed-check : Revision (dependencies pickMixedProg) budget id (entry pickMixedProg)
  pickMixed-check = require (recheck (dependencies pickMixedProg) budget id (entry pickMixedProg)) tt

unquoteDecl pickMixedCopy = install pickMixedProg pickMixed-check pickMixedCopy

pickMixed-ok : ∀ {A : Set} (B : Set) (x : A) {y : B} → pickMixedCopy B x {y} ≡ x
pickMixed-ok B x {y} = refl

pickMixed-bit-ok : pickMixedCopy Bit low {high} ≡ low
pickMixed-bit-ok = refl

------------------------------------------------------------------------
-- 6. Parameterized datatype with a genuine implicit constructor field
--    (distinguishing erased parameter placeholder `{A : Set}` from
--    genuine implicit field `{x : A}`).

data Box (A : Set) : Set where
  mkBox : {x : A} → Box A

unbox : {A : Set} → Box A → A
unbox (mkBox {x}) = x

boxHigh : Box Bit
boxHigh = mkBox {x = high}

unboxHigh : Bit
unboxHigh = unbox boxHigh

unboxProg : Program
unboxProg = quoteProgram 96 unbox

unboxHighProg : Program
unboxHighProg = quoteProgram 128 unboxHigh

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  unbox-check : Revision (dependencies unboxProg) budget id (entry unboxProg)
  unbox-check = require (recheck (dependencies unboxProg) budget id (entry unboxProg)) tt

  unboxHigh-check : Revision (dependencies unboxHighProg) budget id (entry unboxHighProg)
  unboxHigh-check = require (recheck (dependencies unboxHighProg) budget id (entry unboxHighProg)) tt

unquoteDecl unboxCopy = install unboxProg unbox-check unboxCopy
unquoteDecl unboxHighCopy = install unboxHighProg unboxHigh-check unboxHighCopy

unbox-ok : ∀ {A : Set} (x : A) → unboxCopy (mkBox {x = x}) ≡ x
unbox-ok x = refl

unboxHigh-ok : unboxHighCopy ≡ high
unboxHigh-ok = refl

------------------------------------------------------------------------
-- 7. Mutually dependent group installation (`installAll`) + `CheckedPipeline`

groupHelper : Bit
groupHelper = identity low

groupRoot : Bit
groupRoot = const high groupHelper

groupProg : Program
groupProg = quoteProgram 128 groupRoot

-- Discover order: `identity`, `groupHelper`, `const`, `groupRoot`.
group-order : ueDefs (backward groupProg)
            ≡ (quote identity) ∷ (quote groupHelper) ∷ (quote const) ∷ (quote groupRoot) ∷ []
group-order = refl

-- Fold `groupHelper` (slot 1) to `low` (`RDataCon 0 0 []`) and `groupRoot` (slot 3) to `high` (`RDataCon 0 1 []`).
foldGroupPipe : Pipeline
foldGroupPipe = atSlot 1 (λ _ → RDataCon 0 0 []) ∷ atSlot 3 (λ _ → RDataCon 0 1 []) ∷ []

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  groupChecked : CheckedPipeline (whole groupProg) budget foldGroupPipe
  groupChecked = requirePipeline (checkProgramPipeline groupProg budget foldGroupPipe) tt

groupBatch : Batch groupProg budget (fuse foldGroupPipe)
groupBatch = toBatch groupChecked

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope groupChecked
  groupAgree : isRightM (Group.compareAll groupBatch)
  groupAgree = tt

unquoteDecl idGroupCopy helperGroupCopy constGroupCopy rootGroupCopy =
  installAll groupProg groupBatch
    (idGroupCopy ∷ helperGroupCopy ∷ constGroupCopy ∷ rootGroupCopy ∷ [])

group-id-ok : ∀ {A : Set} (x : A) → idGroupCopy x ≡ x
group-id-ok x = refl

group-helper-ok : helperGroupCopy ≡ low
group-helper-ok = refl

group-const-ok : ∀ {A B : Set} (x : A) (y : B) → constGroupCopy x y ≡ x
group-const-ok x y = refl

group-root-ok : rootGroupCopy ≡ high
group-root-ok = refl

------------------------------------------------------------------------
-- 8. Negative examples: malformed arguments and unsupported constructs

private
  instInfo : R.ArgInfo
  instInfo = R.arg-info R.instance′ (R.modality R.relevant R.quantity-ω)

  irrelInfo : R.ArgInfo
  irrelInfo = R.arg-info R.visible (R.modality R.irrelevant R.quantity-ω)

  visOmega : R.ArgInfo
  visOmega = R.arg-info R.visible (R.modality R.relevant R.quantity-ω)

  hidOmega : R.ArgInfo
  hidOmega = R.arg-info R.hidden (R.modality R.relevant R.quantity-ω)

  boxEnv : QuoteEnv
  boxEnv = MkQuoteEnv [] ((quote Box , 0) ∷ []) ((quote mkBox , (0 , 0)) ∷ []) [] []

  emptyUE : UnquoteEnv
  emptyUE = MkUnquoteEnv [] [] []

  reflectBox : R.Term → Either String RawTerm
  reflectBox = Quotation.reflectTerm (λ _ → 1) boxEnv

  bname : Agda.Builtin.String.String
  bname = primStringFromList "x"

-- Instance argument in application, lambda, and pi are rejected.
neg-inst-app : IsLeft (reflectBox (R.var 0 (R.arg instInfo (R.var 0 []) ∷ [])))
neg-inst-app = tt

neg-inst-lam : IsLeft (reflectBox (R.lam R.instance′ (R.abs bname (R.var 0 []))))
neg-inst-lam = tt

neg-inst-pi : IsLeft (reflectBox (R.pi (R.arg instInfo (R.agda-sort (R.lit 0))) (R.abs bname (R.var 0 []))))
neg-inst-pi = tt

-- Irrelevant argument in application and pi are rejected.
neg-irrel-app : IsLeft (reflectBox (R.var 0 (R.arg irrelInfo (R.var 0 []) ∷ [])))
neg-irrel-app = tt

neg-irrel-pi : IsLeft (reflectBox (R.pi (R.arg irrelInfo (R.agda-sort (R.lit 0))) (R.abs bname (R.var 0 []))))
neg-irrel-pi = tt

-- Missing erased constructor parameter placeholder is rejected.
neg-con-missing-placeholder : IsLeft (reflectBox (R.con (quote mkBox) []))
neg-con-missing-placeholder = tt

-- Visible argument where an erased constructor parameter placeholder is required is rejected.
neg-con-visible-placeholder : IsLeft (reflectBox (R.con (quote mkBox) (R.arg visOmega R.unknown ∷ [])))
neg-con-visible-placeholder = tt

-- Relevant (quantity-ω) hidden argument where a quantity-0 placeholder is required is rejected.
neg-con-omega-placeholder : IsLeft (reflectBox (R.con (quote mkBox) (R.arg hidOmega R.unknown ∷ [])))
neg-con-omega-placeholder = tt

-- Non-placeholder `R.unknown` in term position is rejected.
neg-unknown-term : IsLeft (reflectBox R.unknown)
neg-unknown-term = tt

-- Visibility mismatch during unquoting: lambda against `vAtom` is rejected.
neg-unquote-lam-atom : IsLeft (unquoteWithVis emptyUE emptyVisEnv [] vAtom (RLam (RVar 0)))
neg-unquote-lam-atom = tt

-- Visibility mismatch during unquoting: applying a non-function (`vAtom`) is rejected.
neg-unquote-app-atom : IsLeft (unquoteWithVis emptyUE emptyVisEnv (vAtom ∷ []) vAtom (RApp (RVar 0) (RVar 0)))
neg-unquote-app-atom = tt

-- The bare API returns the fields alone. Installation and quotation both
-- reserve the erased parameter slot before the genuine hidden field.
private
  boxNames = MkUnquoteEnv [] (quote Box ∷ []) ((quote mkBox ∷ []) ∷ [])
  boxVis = MkVisEnv [] ((vis ∷ []) ∷ []) ([] ∷ [])
             ((((hid , vAtom) ∷ []) ∷ []) ∷ []) [] []
  boxTerm = RDataCon 0 0 (RVar 0 ∷ [])
  boxFields = visArg hid (R.var 0 []) ∷ []

box-bare-fields :
  unquoteWithVis boxNames boxVis (vAtom ∷ []) vAtom boxTerm
    ≡ Right (R.con (quote mkBox) boxFields)
box-bare-fields = refl

box-quoted-fields :
  Rebuild.unquoteWithVis (λ _ → 1) boxNames boxVis (vAtom ∷ []) vAtom boxTerm
    ≡ Right (R.con (quote mkBox) (placeholderArg ∷ boxFields))
box-quoted-fields = refl

box-reflect-fields :
  reflectBox (R.con (quote mkBox) (placeholderArg ∷ boxFields)) ≡ Right boxTerm
box-reflect-fields = refl

box-install-fields :
  unquoteForInstall boxNames boxVis (vAtom ∷ []) vAtom boxTerm
    ≡ Right (R.con (quote mkBox) (placeholderArg ∷ boxFields))
box-install-fields = refl
