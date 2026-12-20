{-# OPTIONS --erasure #-}

-- End-to-end audit for R07: automatic discovery (`quoteProgram`), Core
-- verification (`recheck` / `checkProgramPipeline`), checked transformations,
-- native installation (`install` / `installAll`), and observable equality
-- for universe-polymorphic Agda programs and datatypes.
-- Includes 26 positive examples and 16 negative regression examples.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_; Setω)
import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude hiding (const)
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.UniverseRaw
open import Agda.Core.Reflection.UniverseFidelity
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; flipBit)
open import Agda.Core.Reflection.Install
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws
open import Agda.Core.Reflection.CheckedPipeline
open import Agda.Core.Reflection.Compare using (module Group)
open import Agda.Core.Reflection.Universe.Syntax
open import Agda.Core.Reflection.Universe.Translation using (levelToRaw)

module Agda.Core.Reflection.UniverseIntegrationAudit where
open LiveMetaAgdaDemo using (isRightM)

budget : Fuel
budget = metaFuel 128

IsLeft : ∀ {A B : Set} → Either A B → Set
IsLeft (Left _)  = ⊤
IsLeft (Right _) = ⊥

------------------------------------------------------------------------
-- 1. Universe-polymorphic functions and datatypes under test

-- Pos 1: Polymorphic identity
identity : ∀ {ℓ} {A : Set ℓ} → A → A
identity x = x

-- Pos 2: Polymorphic constant
const : ∀ {a b} {A : Set a} {B : Set b} → A → B → A
const x y = x

-- Pos 3: Polymorphic composition
compose : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → (B → C) → (A → B) → A → C
compose f g x = f (g x)

-- Pos 4: Explicit universe arguments
identityExp : (ℓ : Level) (A : Set ℓ) → A → A
identityExp ℓ A x = x

-- Pos 5: Multiple independent universes (flip)
flipPoly : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → (A → B → C) → B → A → C
flipPoly f y x = f x y

-- Pos 6 & 7: Higher universes Set₁ and Set₂
idSet1 : Set₁ → Set₁
idSet1 X = X

idSet2 : Set₂ → Set₂
idSet2 X = X

-- Pos 8: Function returning Set ℓ
liftSet : (ℓ : Level) → Set (lsuc ℓ)
liftSet ℓ = Set ℓ

-- Pos 9: Nested lsuc
liftSet2 : (ℓ : Level) → Set (lsuc (lsuc ℓ))
liftSet2 ℓ = Set (lsuc ℓ)

-- Pos 10: Nested _⊔_
maxSet3 : (a b c : Level) → Set (lsuc (a ⊔ b ⊔ c))
maxSet3 a b c = Set (a ⊔ b ⊔ c)

-- Pos 11: Mixed lsuc and _⊔_
mixedSucMax : (a b : Level) → Set (lsuc (lsuc a ⊔ b))
mixedSucMax a b = Set (lsuc a ⊔ b)

-- Pos 12: Returning a level expression
levelOp : (a b : Level) → Level
levelOp a b = lsuc (a ⊔ b)

-- Pos 13: Higher-order polymorphic argument
applyPolyId : (∀ {ℓ} {A : Set ℓ} → A → A) → Bit → Bit
applyPolyId f x = f x

-- Pos 14–16: Universe-polymorphic Option
data Option {ℓ} (A : Set ℓ) : Set ℓ where
  absent  : Option A
  present : A → Option A

wrapOption : ∀ {ℓ} {A : Set ℓ} → A → Option A
wrapOption x = present x

mapOption : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → Option A → Option B
mapOption f absent      = absent
mapOption f (present x) = present (f x)

fromOption : ∀ {ℓ} {A : Set ℓ} → A → Option A → A
fromOption d absent      = d
fromOption _ (present x) = x

-- Pos 17–19: Universe-polymorphic Pair
data Pair {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  pair : A → B → Pair A B

mkPair : ∀ {a b} {A : Set a} {B : Set b} → A → B → Pair A B
mkPair x y = pair x y

fstPair : ∀ {a b} {A : Set a} {B : Set b} → Pair A B → A
fstPair (pair x _) = x

swapPair : ∀ {a b} {A : Set a} {B : Set b} → Pair A B → Pair B A
swapPair (pair x y) = pair y x

-- Pos 20: Nested polymorphic datatypes
wrapPairOpt : ∀ {a b} {A : Set a} {B : Set b} → A → B → Option (Pair A B)
wrapPairOpt x y = present (pair x y)

-- Pos 21: Function over different universe levels (Set : Set₁ and Bit : Set₀)
pairSetBit : Pair Set Bit
pairSetBit = pair Bit high

-- Pos 22: Nested polymorphic applications
nestedPolyApp : Option Bit
nestedPolyApp = mapOption (compose identity (const high)) (present low)

-- Pos 23: Group for CheckedPipeline + installAll
polyHelper : Bit
polyHelper = identity low

polyRoot : Bit
polyRoot = const high polyHelper

------------------------------------------------------------------------
-- 2. Automatic discovery (`quoteProgram`) — ZERO handwritten metadata!

p-identity      = quoteProgram 64 identity
p-const         = quoteProgram 64 const
p-compose       = quoteProgram 64 compose
p-identityExp   = quoteProgram 64 identityExp
p-flipPoly      = quoteProgram 64 flipPoly
p-idSet1        = quoteProgram 64 idSet1
p-idSet2        = quoteProgram 64 idSet2
p-liftSet       = quoteProgram 64 liftSet
p-liftSet2      = quoteProgram 64 liftSet2
p-maxSet3       = quoteProgram 64 maxSet3
p-mixedSucMax   = quoteProgram 64 mixedSucMax
p-levelOp       = quoteProgram 64 levelOp
p-applyPolyId   = quoteProgram 64 applyPolyId
p-wrapOption    = quoteProgram 96 wrapOption
p-mapOption     = quoteProgram 96 mapOption
p-fromOption    = quoteProgram 96 fromOption
p-mkPair        = quoteProgram 96 mkPair
p-fstPair       = quoteProgram 96 fstPair
p-swapPair      = quoteProgram 96 swapPair
p-wrapPairOpt   = quoteProgram 96 wrapPairOpt
p-pairSetBit    = quoteProgram 96 pairSetBit
p-nestedPolyApp = quoteProgram 128 nestedPolyApp
p-polyGroup     = quoteProgram 128 polyRoot

------------------------------------------------------------------------
-- 3. Core verification (`recheck`) on all 22 single-entry programs

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  c-identity      : Revision (dependencies p-identity) budget id (entry p-identity)
  c-identity      = require (recheck (dependencies p-identity) budget id (entry p-identity)) tt

  c-const         : Revision (dependencies p-const) budget id (entry p-const)
  c-const         = require (recheck (dependencies p-const) budget id (entry p-const)) tt

  c-compose       : Revision (dependencies p-compose) budget id (entry p-compose)
  c-compose       = require (recheck (dependencies p-compose) budget id (entry p-compose)) tt

  c-identityExp   : Revision (dependencies p-identityExp) budget id (entry p-identityExp)
  c-identityExp   = require (recheck (dependencies p-identityExp) budget id (entry p-identityExp)) tt

  c-flipPoly      : Revision (dependencies p-flipPoly) budget id (entry p-flipPoly)
  c-flipPoly      = require (recheck (dependencies p-flipPoly) budget id (entry p-flipPoly)) tt

  c-idSet1        : Revision (dependencies p-idSet1) budget id (entry p-idSet1)
  c-idSet1        = require (recheck (dependencies p-idSet1) budget id (entry p-idSet1)) tt

  c-idSet2        : Revision (dependencies p-idSet2) budget id (entry p-idSet2)
  c-idSet2        = require (recheck (dependencies p-idSet2) budget id (entry p-idSet2)) tt

  c-liftSet       : Revision (dependencies p-liftSet) budget id (entry p-liftSet)
  c-liftSet       = require (recheck (dependencies p-liftSet) budget id (entry p-liftSet)) tt

  c-liftSet2      : Revision (dependencies p-liftSet2) budget id (entry p-liftSet2)
  c-liftSet2      = require (recheck (dependencies p-liftSet2) budget id (entry p-liftSet2)) tt

  c-maxSet3       : Revision (dependencies p-maxSet3) budget id (entry p-maxSet3)
  c-maxSet3       = require (recheck (dependencies p-maxSet3) budget id (entry p-maxSet3)) tt

  c-mixedSucMax   : Revision (dependencies p-mixedSucMax) budget id (entry p-mixedSucMax)
  c-mixedSucMax   = require (recheck (dependencies p-mixedSucMax) budget id (entry p-mixedSucMax)) tt

  c-levelOp       : Revision (dependencies p-levelOp) budget id (entry p-levelOp)
  c-levelOp       = require (recheck (dependencies p-levelOp) budget id (entry p-levelOp)) tt

  c-applyPolyId   : Revision (dependencies p-applyPolyId) budget id (entry p-applyPolyId)
  c-applyPolyId   = require (recheck (dependencies p-applyPolyId) budget id (entry p-applyPolyId)) tt

  c-wrapOption    : Revision (dependencies p-wrapOption) budget id (entry p-wrapOption)
  c-wrapOption    = require (recheck (dependencies p-wrapOption) budget id (entry p-wrapOption)) tt

  c-mapOption     : Revision (dependencies p-mapOption) budget id (entry p-mapOption)
  c-mapOption     = require (recheck (dependencies p-mapOption) budget id (entry p-mapOption)) tt

  c-fromOption    : Revision (dependencies p-fromOption) budget id (entry p-fromOption)
  c-fromOption    = require (recheck (dependencies p-fromOption) budget id (entry p-fromOption)) tt

  c-mkPair        : Revision (dependencies p-mkPair) budget id (entry p-mkPair)
  c-mkPair        = require (recheck (dependencies p-mkPair) budget id (entry p-mkPair)) tt

  c-fstPair       : Revision (dependencies p-fstPair) budget id (entry p-fstPair)
  c-fstPair       = require (recheck (dependencies p-fstPair) budget id (entry p-fstPair)) tt

  c-swapPair      : Revision (dependencies p-swapPair) budget id (entry p-swapPair)
  c-swapPair      = require (recheck (dependencies p-swapPair) budget id (entry p-swapPair)) tt

  c-wrapPairOpt   : Revision (dependencies p-wrapPairOpt) budget id (entry p-wrapPairOpt)
  c-wrapPairOpt   = require (recheck (dependencies p-wrapPairOpt) budget id (entry p-wrapPairOpt)) tt

  c-pairSetBit    : Revision (dependencies p-pairSetBit) budget id (entry p-pairSetBit)
  c-pairSetBit    = require (recheck (dependencies p-pairSetBit) budget id (entry p-pairSetBit)) tt

  c-nestedPolyApp : Revision (dependencies p-nestedPolyApp) budget id (entry p-nestedPolyApp)
  c-nestedPolyApp = require (recheck (dependencies p-nestedPolyApp) budget id (entry p-nestedPolyApp)) tt

------------------------------------------------------------------------
-- 4. Native installation (`install`) & observable equality (`refl`)

unquoteDecl identityCopy      = install p-identity      c-identity      identityCopy
unquoteDecl constCopy         = install p-const         c-const         constCopy
unquoteDecl composeCopy       = install p-compose       c-compose       composeCopy
unquoteDecl identityExpCopy   = install p-identityExp   c-identityExp   identityExpCopy
unquoteDecl flipPolyCopy      = install p-flipPoly      c-flipPoly      flipPolyCopy
unquoteDecl idSet1Copy        = install p-idSet1        c-idSet1        idSet1Copy
unquoteDecl idSet2Copy        = install p-idSet2        c-idSet2        idSet2Copy
unquoteDecl liftSetCopy       = install p-liftSet       c-liftSet       liftSetCopy
unquoteDecl liftSet2Copy      = install p-liftSet2      c-liftSet2      liftSet2Copy
unquoteDecl maxSet3Copy       = install p-maxSet3       c-maxSet3       maxSet3Copy
unquoteDecl mixedSucMaxCopy   = install p-mixedSucMax   c-mixedSucMax   mixedSucMaxCopy
unquoteDecl levelOpCopy       = install p-levelOp       c-levelOp       levelOpCopy
unquoteDecl applyPolyIdCopy   = install p-applyPolyId   c-applyPolyId   applyPolyIdCopy
unquoteDecl wrapOptionCopy    = install p-wrapOption    c-wrapOption    wrapOptionCopy
unquoteDecl mapOptionCopy     = install p-mapOption     c-mapOption     mapOptionCopy
unquoteDecl fromOptionCopy    = install p-fromOption    c-fromOption    fromOptionCopy
unquoteDecl mkPairCopy        = install p-mkPair        c-mkPair        mkPairCopy
unquoteDecl fstPairCopy       = install p-fstPair       c-fstPair       fstPairCopy
unquoteDecl swapPairCopy      = install p-swapPair      c-swapPair      swapPairCopy
unquoteDecl wrapPairOptCopy   = install p-wrapPairOpt   c-wrapPairOpt   wrapPairOptCopy
unquoteDecl pairSetBitCopy    = install p-pairSetBit    c-pairSetBit    pairSetBitCopy
unquoteDecl nestedPolyAppCopy = install p-nestedPolyApp c-nestedPolyApp nestedPolyAppCopy

-- Observable behavioral equality for all 22 installed universe-polymorphic programs:
pos01-identity : ∀ {ℓ} {A : Set ℓ} (x : A) → identityCopy x ≡ x
pos01-identity _ = refl

pos02-const : ∀ {a b} {A : Set a} {B : Set b} (x : A) (y : B) → constCopy x y ≡ x
pos02-const _ _ = refl

pos03-compose : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} (f : B → C) (g : A → B) (x : A)
              → composeCopy f g x ≡ f (g x)
pos03-compose _ _ _ = refl

pos04-identityExp : ∀ ℓ (A : Set ℓ) (x : A) → identityExpCopy ℓ A x ≡ x
pos04-identityExp _ _ _ = refl

pos05-flipPoly : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} (f : A → B → C) (y : B) (x : A)
               → flipPolyCopy f y x ≡ f x y
pos05-flipPoly _ _ _ = refl

pos06-idSet1 : (X : Set₁) → idSet1Copy X ≡ X
pos06-idSet1 _ = refl

pos07-idSet2 : (X : Set₂) → idSet2Copy X ≡ X
pos07-idSet2 _ = refl

pos08-liftSet : (ℓ : Level) → liftSetCopy ℓ ≡ Set ℓ
pos08-liftSet _ = refl

pos09-liftSet2 : (ℓ : Level) → liftSet2Copy ℓ ≡ Set (lsuc ℓ)
pos09-liftSet2 _ = refl

pos10-maxSet3 : (a b c : Level) → maxSet3Copy a b c ≡ Set (a ⊔ b ⊔ c)
pos10-maxSet3 _ _ _ = refl

pos11-mixedSucMax : (a b : Level) → mixedSucMaxCopy a b ≡ Set (lsuc a ⊔ b)
pos11-mixedSucMax _ _ = refl

pos12-levelOp : (a b : Level) → levelOpCopy a b ≡ lsuc (a ⊔ b)
pos12-levelOp _ _ = refl

pos13-applyPolyId : applyPolyIdCopy identity high ≡ high
pos13-applyPolyId = refl

pos14-wrapOption : ∀ {ℓ} {A : Set ℓ} (x : A) → wrapOptionCopy x ≡ present x
pos14-wrapOption _ = refl

pos15-mapOption : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) (x : A)
                → mapOptionCopy f (present x) ≡ present (f x)
pos15-mapOption _ _ = refl

pos16-fromOption : ∀ {ℓ} {A : Set ℓ} (d x : A) → fromOptionCopy d (present x) ≡ x
pos16-fromOption _ _ = refl

pos17-mkPair : ∀ {a b} {A : Set a} {B : Set b} (x : A) (y : B) → mkPairCopy x y ≡ pair x y
pos17-mkPair _ _ = refl

pos18-fstPair : ∀ {a b} {A : Set a} {B : Set b} (x : A) (y : B) → fstPairCopy (pair x y) ≡ x
pos18-fstPair _ _ = refl

pos19-swapPair : ∀ {a b} {A : Set a} {B : Set b} (x : A) (y : B) → swapPairCopy (pair x y) ≡ pair y x
pos19-swapPair _ _ = refl

pos20-wrapPairOpt : ∀ {a b} {A : Set a} {B : Set b} (x : A) (y : B)
                  → wrapPairOptCopy x y ≡ present (pair x y)
pos20-wrapPairOpt _ _ = refl

pos21-pairSetBit : pairSetBitCopy ≡ pair Bit high
pos21-pairSetBit = refl

pos22-nestedPolyApp : nestedPolyAppCopy ≡ present high
pos22-nestedPolyApp = refl

------------------------------------------------------------------------
-- 5. Pos 23: Nontrivial CheckedPipeline + Group.compareAll + installAll

polyGroupOrder : ueDefs (backward p-polyGroup)
               ≡ (quote identity) ∷ (quote polyHelper) ∷ (quote const) ∷ (quote polyRoot) ∷ []
polyGroupOrder = refl

foldPolyPipe : Pipeline
foldPolyPipe = atSlot 1 (λ _ → RDataCon 0 0 []) ∷ atSlot 3 (λ _ → RDataCon 0 1 []) ∷ []

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope
  polyGroupChecked : CheckedPipeline (whole p-polyGroup) budget foldPolyPipe
  polyGroupChecked = requirePipeline (checkProgramPipeline p-polyGroup budget foldPolyPipe) tt

polyGroupBatch : Batch p-polyGroup budget (fuse foldPolyPipe)
polyGroupBatch = toBatch polyGroupChecked

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope polyGroupChecked
  pos23-pipeline-agrees : isRightM (Group.compareAll polyGroupBatch)
  pos23-pipeline-agrees = tt

unquoteDecl idGrpCopy helperGrpCopy constGrpCopy rootGrpCopy =
  installAll p-polyGroup polyGroupBatch
    (idGrpCopy ∷ helperGrpCopy ∷ constGrpCopy ∷ rootGrpCopy ∷ [])

pos23-group-id : ∀ {ℓ} {A : Set ℓ} (x : A) → idGrpCopy x ≡ x
pos23-group-id _ = refl

pos23-group-helper : helperGrpCopy ≡ low
pos23-group-helper = refl

pos23-group-root : rootGrpCopy ≡ high
pos23-group-root = refl

------------------------------------------------------------------------
-- 6. Pos 24–26: Instantiations of R07 mechanized theorems

pos24-universe-roundtrip :
  let t = RLam (RSort (RSTyp (RLMax (RLSuc (RVar 0)) (RVar 1))))
      emptyQ = MkQuoteEnv [] [] [] [] []
      emptyU = MkUnquoteEnv [] [] []
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis (λ _ → 0) emptyU emptyVisEnv (vAtom ∷ []) (vPi hid vAtom vAtom) t ≡ Right r
        × Quotation.reflectTerm (λ _ → 0) emptyQ r ≡ Right t)
pos24-universe-roundtrip =
  unquoteWithVis-universe-roundtrip (λ _ → 0) (λ d → splitData d 0)
    (MkQuoteEnv [] [] [] [] []) (MkUnquoteEnv [] [] []) emptyVisEnv
    {ctx = vAtom ∷ []} {vt = vPi hid vAtom vAtom}
    primsUnshadowed-empty
    (utLam (utTyp (utMax (utSuc (utVar refl)) (utVar refl))))

pos25-unquoteRawTerm-level :
  let l : ULevel 1
      l = uMax (uSuc (uVar iz)) (uSuc uZero)
      emptyQ = MkQuoteEnv [] [] [] [] []
      emptyU = MkUnquoteEnv [] [] []
  in Σ[ r ∈ R.Term ]
       (unquoteRawTerm emptyU (levelToRaw l) ≡ Right r
        × Quotation.reflectTerm (λ _ → 0) emptyQ r ≡ Right (levelToRaw l))
pos25-unquoteRawTerm-level =
  unquoteRawTerm-level-roundtrip (λ _ → 0) (λ d → splitData d 0)
    (MkQuoteEnv [] [] [] [] []) (MkUnquoteEnv [] [] [])
    {n = 1} primsUnshadowed-empty (uMax (uSuc (uVar iz)) (uSuc uZero))

pos26-pair-sort-inst :
  instantiateDataSort (rbLevel ∷ rbLevel ∷ [])
    (RVar 1 ∷ RVar 0 ∷ RSort (RSTyp (RVar 1)) ∷ RSort (RSTyp (RVar 0)) ∷ [])
    (RSTyp (RLMax (RVar 3) (RVar 2)))
    ≡ Right (RSTyp (RLMax (RVar 1) (RVar 0)))
pos26-pair-sort-inst = refl

------------------------------------------------------------------------
-- 7. 16 Negative regression examples (rejection at each layer)

private
  instInfo : R.ArgInfo
  instInfo = R.arg-info R.instance′ (R.modality R.relevant R.quantity-ω)

  irrelInfo : R.ArgInfo
  irrelInfo = R.arg-info R.visible (R.modality R.irrelevant R.quantity-ω)

  visOmega : R.ArgInfo
  visOmega = R.arg-info R.visible (R.modality R.relevant R.quantity-ω)

  emptyQ : QuoteEnv
  emptyQ = MkQuoteEnv [] [] [] [] []

-- Neg 1: Unknown sort rejected (never defaulted to Set₀)
neg01-unknown-sort : IsLeft (quoteRawSort [] R.unknown)
neg01-unknown-sort = tt

-- Neg 2: Unknown level rejected
neg02-unknown-level : IsLeft (quoteRawLevel [] R.unknown)
neg02-unknown-level = tt

-- Neg 3: `lsuc` with 0 arguments rejected
neg03-lsuc-0 : IsLeft (quoteRawLevel [] (R.def (quote lsuc) []))
neg03-lsuc-0 = tt

-- Neg 4: `lsuc` with 2 arguments rejected
neg04-lsuc-2 :
  IsLeft (quoteRawLevel [] (R.def (quote lsuc) (vArg (R.def (quote lzero) []) ∷ vArg (R.def (quote lzero) []) ∷ [])))
neg04-lsuc-2 = tt

-- Neg 5: `_⊔_` with 1 argument rejected
neg05-max-1 : IsLeft (quoteRawLevel [] (R.def (quote _⊔_) (vArg (R.def (quote lzero) []) ∷ [])))
neg05-max-1 = tt

-- Neg 6: `Level` applied to argument rejected in `reflectTerm`
neg06-level-applied : IsLeft (Quotation.reflectTerm (λ _ → 0) emptyQ (R.def (quote Level) (vArg (R.def (quote lzero) []) ∷ [])))
neg06-level-applied = tt

-- Neg 7: Out-of-scope level variable rejected
neg07-oob-level : IsLeft (checkRawLevel [] (RVar 0))
neg07-oob-level = tt

-- Neg 8: Term variable used as level rejected
neg08-term-as-level : IsLeft (checkRawLevel (rbOther ∷ []) (RVar 0))
neg08-term-as-level = tt

-- Neg 9: Type variable used as level rejected
neg09-type-as-level : IsLeft (checkRawLevel (rbType (RSTyp RLZero) ∷ []) (RVar 0))
neg09-type-as-level = tt

-- Neg 10: Unsupported instance argument in level expression rejected
neg10-inst-level : IsLeft (quoteRawLevel [] (R.def (quote lsuc) (R.arg instInfo (R.def (quote lzero) []) ∷ [])))
neg10-inst-level = tt

-- Neg 11: Unsupported irrelevant argument in level expression rejected
neg11-irrel-level : IsLeft (quoteRawLevel [] (R.def (quote lsuc) (R.arg irrelInfo (R.def (quote lzero) []) ∷ [])))
neg11-irrel-level = tt

-- Neg 12: Malformed erased constructor parameter placeholder rejected
neg12-bad-placeholder :
  IsLeft (QuoteWith.reflectFields (λ _ → 1) (λ d → splitData d 1) 1 emptyQ (R.arg visOmega R.unknown ∷ []))
neg12-bad-placeholder = tt

-- Neg 13: Incorrectly instantiated datatype sort (missing parameter argument) rejected
neg13-bad-data-sort-inst : IsLeft (instantiateDataSort [] [] (RSTyp (RVar 0)))
neg13-bad-data-sort-inst = tt

-- Neg 14: Unsupported strict sort rejected in `checkRawSort`
neg14-unsupported-strict-sort : IsLeft (checkRawSort [] (RSSSet RLZero))
neg14-unsupported-strict-sort = tt

-- Neg 15: Core checker rejects invalid universe self-typing (`(ℓ : Level) → Set ℓ` returning `Set ℓ`)
badSelfTypingSig : RawSignature
badSelfTypingSig = MkRawSignature
  ( MkRawDefEntry "badSelf" QOmega
      (REl (RSInf 0) (RPi QOmega (REl (RSTyp RLZero) RLevel)
                                 (REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0))))))
      (RFunctionDef (RLam (RSort (RSTyp (RVar 0)))))
  ∷ [] )
  [] []

-- Neg 16: Core checker rejects Pair declared in `Set a` instead of `Set (a ⊔ b)`
badPairSortSig : RawSignature
badPairSortSig = MkRawSignature
  []
  ( MkRawDataEntry "BadPair" (RSTyp (RVar 3))
      ( (QOmega , REl (RSTyp RLZero) RLevel)
      ∷ (QOmega , REl (RSTyp RLZero) RLevel)
      ∷ (QOmega , REl (RSTyp (RLSuc (RVar 1))) (RSort (RSTyp (RVar 1))))
      ∷ (QOmega , REl (RSTyp (RLSuc (RVar 1))) (RSort (RSTyp (RVar 1))))
      ∷ [] )
      []
      ( MkRawConEntry "mkBadPair"
          ( (QOmega , REl (RSTyp (RVar 3)) (RVar 1))
          ∷ (QOmega , REl (RSTyp (RVar 3)) (RVar 1))
          ∷ [] )
          []
      ∷ [] )
  ∷ [] )
  []

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  neg15-core-rejects-self-typing : isRightM (verify badSelfTypingSig budget) → ⊥
  neg15-core-rejects-self-typing ()

  neg16-core-rejects-bad-pair-sort : isRightM (verify badPairSortSig budget) → ⊥
  neg16-core-rejects-bad-pair-sort ()
