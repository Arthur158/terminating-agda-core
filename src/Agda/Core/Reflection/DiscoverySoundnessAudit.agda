{-# OPTIONS --erasure #-}

-- R08 Regression & Non-Vacuity Audit (Part 1):
-- Discovery soundness, primitive non-shadowing, `StrongVisAligned`,
-- `certifyProgram`, and `CheckedPipeline` coherence preservation.
--
-- Contains 16 positive and 13 negative mechanized examples, plus concrete
-- non-vacuity witnesses for every conditional theorem in `DiscoverySoundness`.
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.MetadataConsistency
open import Agda.Core.Reflection.UniverseFidelity using (PrimsUnshadowed; primsUnshadowed)
open import Agda.Core.Reflection.DiscoverySoundness
open import Agda.Core.Reflection.UnifiedFidelity
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws using (Pipeline; fuse)
open import Agda.Core.Reflection.CheckedPipeline using (CheckedPipeline; checkPipeline; checkProgramPipeline; requirePipeline)
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; flipBit)

module Agda.Core.Reflection.DiscoverySoundnessAudit where

------------------------------------------------------------------------
-- Sample native Agda programs discovered via `quoteProgram`

private
  data MyOption {ℓ : Level} (A : Set ℓ) : Set ℓ where
    myNone : MyOption A
    mySome : A → MyOption A

  data MyPair {a b : Level} (A : Set a) (B : Set b) : Set (a ⊔ b) where
    myPair : A → B → MyPair A B

  data MyBit : Set where
    bit0 bit1 : MyBit

  record MyBox : Set where
    constructor mkMyBox
    field
      myUnbox : MyBit

  idPoly : ∀ {ℓ} {A : Set ℓ} → A → A
  idPoly x = x

  constPoly : ∀ {a b} {A : Set a} {B : Set b} → A → B → A
  constPoly x _ = x

  composePoly : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c}
              → (B → C) → (A → B) → A → C
  composePoly g f x = g (f x)

  wrapOpt : ∀ {ℓ} {A : Set ℓ} → A → MyOption A
  wrapOpt x = mySome x

  swapPr : ∀ {a b} {A : Set a} {B : Set b} → MyPair A B → MyPair B A
  swapPr (myPair x y) = myPair y x

  unboxFn : MyBox → MyBit
  unboxFn b = MyBox.myUnbox b

  progId      : Program
  progId      = quoteProgram 40 idPoly

  progConst   : Program
  progConst   = quoteProgram 40 constPoly

  progCompose : Program
  progCompose = quoteProgram 40 composePoly

  progWrap    : Program
  progWrap    = quoteProgram 40 wrapOpt

  progSwap    : Program
  progSwap    = quoteProgram 40 swapPr

  progUnbox   : Program
  progUnbox   = quoteProgram 40 unboxFn

  isRight : ∀ {A B : Set} → Either A B → Bool
  isRight (Right _) = True
  isRight (Left _)  = False

  isLeft : ∀ {A B : Set} → Either A B → Bool
  isLeft (Left _)  = True
  isLeft (Right _) = False

------------------------------------------------------------------------
-- POSITIVE EXAMPLES (P01–P16)

-- P01: `certifyProgram` succeeds on automatically discovered `idPoly`.
p01-certify-id : isRight (certifyProgram progId) ≡ True
p01-certify-id = refl

-- P02: `certifyProgram` succeeds on automatically discovered `constPoly`.
p02-certify-const : isRight (certifyProgram progConst) ≡ True
p02-certify-const = refl

-- P03: `certifyProgram` succeeds on automatically discovered `composePoly`.
p03-certify-compose : isRight (certifyProgram progCompose) ≡ True
p03-certify-compose = refl

-- P04: `certifyProgram` succeeds on automatically discovered `wrapOpt` (universe-poly datatype).
p04-certify-wrap : isRight (certifyProgram progWrap) ≡ True
p04-certify-wrap = refl

-- P05: `certifyProgram` succeeds on automatically discovered `swapPr` (2-level datatype + pattern matching).
p05-certify-swap : isRight (certifyProgram progSwap) ≡ True
p05-certify-swap = refl

-- P06: `certifyProgram` succeeds on automatically discovered `unboxFn` (record + projection).
p06-certify-unbox : isRight (certifyProgram progUnbox) ≡ True
p06-certify-unbox = refl

-- P07: Concrete non-vacuity witness for `DiscoveryNamesValid` and `buildEnv-EnvAligned`
-- across all 6 namespaces (defs, datas, cons, recs, recCons, projs).
private
  sampleDefs     = quote idPoly ∷ quote constPoly ∷ []
  sampleDatas    = quote MyOption ∷ quote MyPair ∷ []
  sampleCons     = (quote myNone ∷ quote mySome ∷ []) ∷ (quote myPair ∷ []) ∷ []
  sampleRecs     = quote MyBox ∷ []
  sampleRecCons  = quote mkMyBox ∷ []
  sampleProjs    = (quote MyBox.myUnbox ∷ []) ∷ []

  sampleValid : DiscoveryNamesValid sampleDefs sampleDatas sampleCons sampleRecs sampleRecCons sampleProjs
  sampleValid = checkDiscoveryNamesValid-sound sampleDefs sampleDatas sampleCons sampleRecs sampleRecCons sampleProjs refl

p07-buildEnv-EnvAligned-witness :
  EnvAligned
    (buildQuoteEnv sampleDefs sampleDatas sampleCons sampleRecs sampleRecCons sampleProjs)
    (buildUnquoteEnv sampleDefs sampleDatas sampleCons sampleRecs sampleRecCons sampleProjs)
p07-buildEnv-EnvAligned-witness =
  buildEnv-EnvAligned sampleDefs sampleDatas sampleCons sampleRecs sampleRecCons sampleProjs sampleValid

-- P08: Concrete non-vacuity witness for `buildEnv-PrimsUnshadowed`.
p08-buildEnv-PrimsUnshadowed-witness :
  PrimsUnshadowed (buildQuoteEnv sampleDefs sampleDatas sampleCons sampleRecs sampleRecCons sampleProjs)
p08-buildEnv-PrimsUnshadowed-witness =
  buildEnv-PrimsUnshadowed sampleDefs sampleDatas sampleCons sampleRecs sampleRecCons sampleProjs sampleValid

-- P09: `checkPrimsUnshadowed-sound` succeeds on discovered `progSwap`.
p09-prims-sound-swap : PrimsUnshadowed (forward progSwap)
p09-prims-sound-swap = checkPrimsUnshadowed-sound (forward progSwap) refl

-- P10: `checkPrimsUnshadowed-complete` holds on `p09-prims-sound-swap`.
p10-prims-complete-swap : checkPrimsUnshadowed (forward progSwap) ≡ True
p10-prims-complete-swap = checkPrimsUnshadowed-complete (forward progSwap) p09-prims-sound-swap

-- P11: `primsUnshadowed-extDef` and `primsUnshadowed-extData` preserve `PrimsUnshadowed`.
p11-prims-extDef-extData :
  PrimsUnshadowed
    (WithRecordConstructors
       ((quote idPoly , 0) ∷ [])
       ((quote MyOption , 0) ∷ [])
       [] [] [] [])
p11-prims-extDef-extData =
  primsUnshadowed-extDef (quote idPoly) 0
    (WithRecordConstructors [] ((quote MyOption , 0) ∷ []) [] [] [] [])
    (refl , refl , refl , refl)
    (primsUnshadowed-extData (quote MyOption) 0
      (MkQuoteEnv [] [] [] [] [])
      (refl , refl , refl , refl)
      (checkPrimsUnshadowed-sound (MkQuoteEnv [] [] [] [] []) refl))

-- P12: `primsUnshadowed-extRec`, `extProj`, `extCon`, `extRecCon` preserve `PrimsUnshadowed`.
p12-prims-extAll :
  PrimsUnshadowed
    (WithRecordConstructors
       [] []
       ((quote myNone , (0 , 0)) ∷ [])
       ((quote MyBox , 0) ∷ [])
       ((quote MyBox.myUnbox , (0 , 0)) ∷ [])
       ((quote mkMyBox , 0) ∷ []))
p12-prims-extAll =
  primsUnshadowed-extCon (quote myNone) (0 , 0) _
    (primsUnshadowed-extRecCon (quote mkMyBox) 0 _
      (primsUnshadowed-extProj (quote MyBox.myUnbox) (0 , 0) _ (refl , refl , refl , refl)
        (primsUnshadowed-extRec (quote MyBox) 0 _ (refl , refl , refl , refl)
          (checkPrimsUnshadowed-sound (MkQuoteEnv [] [] [] [] []) refl))))

-- P13: `StrongVisAligned` holds on discovered `progSwap` (2-parameter datatype + 2-field constructor).
p13-strongVis-swap : StrongVisAligned (whole progSwap) (backward progSwap) (visibilities progSwap)
p13-strongVis-swap = checkStrongVisAligned-sound (whole progSwap) (backward progSwap) (visibilities progSwap) refl

-- P14: Concrete non-vacuity witness for `buildVis-map-VisAligned`.
private
  optPC : Nat → Nat
  optPC zero    = 2
  optPC (suc _) = zero

p14-buildVis-map-witness :
  VisAligned optPC
    (buildUnquoteEnv (quote idPoly ∷ []) (quote MyOption ∷ []) ((quote myNone ∷ quote mySome ∷ []) ∷ []) [] [] [])
    (MkVisEnv (vAtom ∷ []) ((hid ∷ vis ∷ []) ∷ []) ([] ∷ []) (([] ∷ ((vis , vAtom) ∷ []) ∷ []) ∷ []) [] [])
p14-buildVis-map-witness =
  buildVis-map-VisAligned {R' = ⊤}
    (tt ∷ []) (tt ∷ []) []
    (λ _ → quote idPoly) (λ _ → quote MyOption) (λ _ → quote myNone ∷ quote mySome ∷ [])
    (λ _ → quote MyBox) (λ _ → quote mkMyBox) (λ _ → [])
    (λ _ → vAtom) (λ _ → hid ∷ vis ∷ []) (λ _ → [])
    (λ _ → [] ∷ ((vis , vAtom) ∷ []) ∷ []) (λ _ → []) (λ _ → [])
    optPC
    (λ { zero _ refl → refl })
    (λ _ → refl)

-- P15: `transform-preserves-defCount` and `transform-preserves-StrongVisAligned` on `progId`.
p15-transform-preserves :
  listLen (rawDefs (transform (λ _ t → t) (whole progId))) ≡ listLen (rawDefs (whole progId))
  × StrongVisAligned (transform (λ _ t → t) (whole progId)) (backward progId) (visibilities progId)
p15-transform-preserves =
  transform-preserves-defCount (λ _ t → t) (whole progId)
  , transform-preserves-StrongVisAligned (λ _ t → t) (whole progId) (backward progId) (visibilities progId)
      (checkStrongVisAligned-sound (whole progId) (backward progId) (visibilities progId) refl)

-- P16: `checkedPipeline-preserves-coherence` exercised on an actual `CheckedPipeline` for `progId`.
private
  progFlip    : Program
  progFlip    = quoteProgram 40 flipBit

  idPipeline : Pipeline
  idPipeline = (λ _ t → t) ∷ (λ _ t → t) ∷ []

  flipCoh : ProgramCoherent progFlip
  flipCoh =
    programCoherent
      (checkEnvAligned-sound (forward progFlip) (backward progFlip) refl)
      (checkStrongVisAligned-sound (whole progFlip) (backward progFlip) (visibilities progFlip) refl)
      (checkPrimsUnshadowed-sound (forward progFlip) refl)

  opaque
    unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

    flipPipeWitness : CheckedPipeline (whole progFlip) (metaFuel 96) idPipeline
    flipPipeWitness = requirePipeline (checkProgramPipeline progFlip (metaFuel 96) idPipeline) tt

p16-checkedPipeline-coherence :
  EnvAligned (forward progFlip) (backward progFlip)
  × (StrongVisAligned (transform (fuse idPipeline) (whole progFlip)) (backward progFlip) (visibilities progFlip)
  × PrimsUnshadowed (forward progFlip))
p16-checkedPipeline-coherence =
  checkedPipeline-preserves-coherence {p = progFlip} {ps = idPipeline} flipPipeWitness flipCoh

------------------------------------------------------------------------
-- NEGATIVE EXAMPLES (N01–N12)

-- N01: Duplicate definition name rejected by `checkDiscoveryNamesValid`.
n01-dup-def :
  checkDiscoveryNamesValid (quote idPoly ∷ quote idPoly ∷ []) [] [] [] [] [] ≡ False
n01-dup-def = refl

-- N02: Duplicate datatype name rejected by `checkDiscoveryNamesValid`.
n02-dup-data :
  checkDiscoveryNamesValid [] (quote MyOption ∷ quote MyOption ∷ []) [] [] [] [] ≡ False
n02-dup-data = refl

-- N03: Duplicate constructor across different datatypes rejected by `checkDiscoveryNamesValid`.
n03-dup-con-across-datas :
  checkDiscoveryNamesValid [] (quote MyOption ∷ quote MyPair ∷ [])
    ((quote myNone ∷ []) ∷ (quote myNone ∷ []) ∷ []) [] [] [] ≡ False
n03-dup-con-across-datas = refl

-- N04: Overlapping definition & datatype name rejected by `checkDiscoveryNamesValid`.
n04-overlap-def-data :
  checkDiscoveryNamesValid (quote MyOption ∷ []) (quote MyOption ∷ []) [] [] [] [] ≡ False
n04-overlap-def-data = refl

-- N05: Overlapping record constructor & datatype constructor rejected by `checkDiscoveryNamesValid`.
n05-overlap-recCon-dataCon :
  checkDiscoveryNamesValid [] (quote MyOption ∷ []) ((quote myNone ∷ []) ∷ [])
    (quote MyBox ∷ []) (quote myNone ∷ []) [] ≡ False
n05-overlap-recCon-dataCon = refl

-- N06: Shadowed `Level` in `qeDefs` rejected by `checkPrimsUnshadowed` AND `certifyProgram`.
private
  shadowLevelEnv : QuoteEnv
  shadowLevelEnv = WithRecordConstructors ((quote Level , 0) ∷ []) [] [] [] [] []

  shadowLevelProg : Program
  shadowLevelProg =
    program (dependencies progId) (Program.entry progId)
      (WithRecordConstructors ((quote Level , 0) ∷ qeDefs (forward progId))
         (qeDatas (forward progId)) (qeCons (forward progId))
         (qeRecs (forward progId)) (qeProjs (forward progId)) (qeRecCons (forward progId)))
      (backward progId)
      (visibilities progId)

n06-shadow-Level :
  checkPrimsUnshadowed shadowLevelEnv ≡ False
  × certifyProgram shadowLevelProg ≡ Left "certifyProgram: universe primitive shadowed in QuoteEnv"
n06-shadow-Level = refl , refl

-- N07: Shadowed `lzero` in `qeDatas` rejected by `checkPrimsUnshadowed`.
n07-shadow-lzero :
  checkPrimsUnshadowed (WithRecordConstructors [] ((quote lzero , 0) ∷ []) [] [] [] []) ≡ False
n07-shadow-lzero = refl

-- N08: Shadowed `lsuc` in `qeRecs` rejected by `checkPrimsUnshadowed`.
n08-shadow-lsuc :
  checkPrimsUnshadowed (WithRecordConstructors [] [] [] ((quote lsuc , 0) ∷ []) [] []) ≡ False
n08-shadow-lsuc = refl

-- N09: Shadowed `_⊔_` in `qeProjs` rejected by `checkPrimsUnshadowed`.
n09-shadow-max :
  checkPrimsUnshadowed (WithRecordConstructors [] [] [] [] ((quote _⊔_ , (0 , 0)) ∷ []) []) ≡ False
n09-shadow-max = refl

-- N10: Forward/backward `EnvAligned` mismatch rejected by `certifyProgram` with exact error.
private
  badEnvProg : Program
  badEnvProg =
    program (dependencies progId) (Program.entry progId)
      (MkQuoteEnv [] [] [] [] [])
      (backward progId)
      (visibilities progId)

n10-misaligned-env :
  certifyProgram badEnvProg ≡ Left "certifyProgram: forward/backward environment misalignment"
n10-misaligned-env = refl

-- N11: Datatype parameter visibility count mismatch rejected by `checkStrongVisAligned` & `certifyProgram`.
private
  badParVis : VisEnv
  badParVis =
    MkVisEnv
      (veDefs (visibilities progWrap))
      ([] ∷ [])  -- wrong: `MyOption` has 2 parameters (`{ℓ}` and `A`), not 0!
      (veDataIxs (visibilities progWrap))
      (veCons (visibilities progWrap))
      (veRecPars (visibilities progWrap))
      (veRecCons (visibilities progWrap))

  badParProg : Program
  badParProg =
    program (dependencies progWrap) (Program.entry progWrap)
      (forward progWrap) (backward progWrap) badParVis

n11-bad-data-par-count :
  checkStrongVisAligned (whole progWrap) (backward progWrap) badParVis ≡ False
  × certifyProgram badParProg ≡ Left "certifyProgram: visibility/signature arity misalignment"
n11-bad-data-par-count = refl , refl

-- N12: Constructor field visibility count mismatch rejected by `checkStrongVisAligned`.
private
  badConVis : VisEnv
  badConVis =
    MkVisEnv
      (veDefs (visibilities progWrap))
      (veDataPars (visibilities progWrap))
      (veDataIxs (visibilities progWrap))
      (([] ∷ [] ∷ []) ∷ [])  -- wrong: `mySome` has 1 field, not 0!
      (veRecPars (visibilities progWrap))
      (veRecCons (visibilities progWrap))

n12-bad-con-field-count :
  checkStrongVisAligned (whole progWrap) (backward progWrap) badConVis ≡ False
n12-bad-con-field-count = refl

-- The extra definition has no corresponding name or visibility slot.
private
  extraDefinition : Program
  extraDefinition = program (whole progId) (Program.entry progId)
    (forward progId) (backward progId) (visibilities progId)

n23-extra-definition :
  checkProgramMetadata extraDefinition ≡ True
  × certifyProgram extraDefinition ≡ Left "certifyProgram: visibility/signature arity misalignment"
n23-extra-definition = refl , refl
