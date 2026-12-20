{-# OPTIONS --erasure #-}

-- End-to-end mechanized audit for R06: generalized reflection fidelity for
-- parameterized and indexed dependent datatypes, automatic metadata consistency,
-- dependent `RPi` round-trip, and negative regression tests.
import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.MetadataConsistency
open import Agda.Core.Reflection.VisibilityFidelity
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.DiscoverAudit using (Bit; low; high; flipBit; Steps; end; step)
open import Agda.Core.Reflection.ParameterAudit using (Option; present; absent)
open import Agda.Core.Reflection.Install

module Agda.Core.Reflection.DependentFidelityAudit where

budget : Fuel
budget = metaFuel 96

IsLeft : ∀ {A B : Set} → Either A B → Set
IsLeft (Left _)  = ⊤
IsLeft (Right _) = ⊥

------------------------------------------------------------------------
-- 1. Datatypes and functions under audit

-- 3-parameter datatype
data Triple (A B C : Set) : Set where
  mkTriple : A → B → C → Triple A B C

firstTriple : {A B C : Set} → Triple A B C → A
firstTriple (mkTriple a _ _) = a

-- Vector-like indexed datatype (1 parameter, 1 index)
data Vec (A : Set) : Steps → Set where
  vnil  : Vec A end
  vcons : {n : Steps} → A → Vec A n → Vec A (step n)

vhead : {A : Set} {n : Steps} → Vec A (step n) → A
vhead (vcons x _) = x

-- Finite-index datatype (0 parameters, 1 index)
data Fin : Steps → Set where
  fz : ∀ {n} → Fin (step n)
  fs : ∀ {n} → Fin n → Fin (step n)

isZeroFin : ∀ {n} → Fin (step n) → Bit
isZeroFin fz     = high
isZeroFin (fs _) = low

-- Nested parameterized datatype usage
nestedOptTriple : Option (Triple Bit Bit Bit)
nestedOptTriple = present (mkTriple low high low)

-- Mixed implicit and explicit parameters
data MixedData {A : Set} (B : Set) {C : Set} : Set where
  mkMixed : A → B → C → MixedData {A} B {C}

getMixedB : {A : Set} (B : Set) {C : Set} → MixedData {A} B {C} → B
getMixedB B (mkMixed _ b _) = b

-- Parameterized datatype with genuine implicit constructor field
data Box (A : Set) : Set where
  mkBox : {x : A} → Box A

unbox : {A : Set} → Box A → A
unbox (mkBox {x}) = x

-- Helper function on `Steps` for index expressions
bumpSteps : Steps → Steps
bumpSteps n = step n

useVecWithApp : Vec (Option Bit) (bumpSteps end)
useVecWithApp = vcons {n = end} (present high) vnil

------------------------------------------------------------------------
-- 2. Discovery, automatic metadata consistency, Core checking, and installation

idOption : {A : Set} → Option A → Option A
idOption x = x

optionProg : Program
optionProg = quoteProgram 96 idOption

firstTripleProg : Program
firstTripleProg = quoteProgram 96 firstTriple

vheadProg : Program
vheadProg = quoteProgram 96 vhead

isZeroFinProg : Program
isZeroFinProg = quoteProgram 96 isZeroFin

nestedProg : Program
nestedProg = quoteProgram 128 nestedOptTriple

mixedProg : Program
mixedProg = quoteProgram 96 getMixedB

unboxProg : Program
unboxProg = quoteProgram 96 unbox

vecAppProg : Program
vecAppProg = quoteProgram 128 useVecWithApp

-- Automatic decidable metadata consistency checks (all discharge by `refl`!)
meta-ok-triple : checkProgramMetadata firstTripleProg ≡ True
meta-ok-triple = refl

meta-ok-vhead : checkProgramMetadata vheadProg ≡ True
meta-ok-vhead = refl

meta-ok-fin : checkProgramMetadata isZeroFinProg ≡ True
meta-ok-fin = refl

meta-ok-nested : checkProgramMetadata nestedProg ≡ True
meta-ok-nested = refl

meta-ok-mixed : checkProgramMetadata mixedProg ≡ True
meta-ok-mixed = refl

meta-ok-unbox : checkProgramMetadata unboxProg ≡ True
meta-ok-unbox = refl

meta-ok-vecApp : checkProgramMetadata vecAppProg ≡ True
meta-ok-vecApp = refl

-- Core kernel acceptance (`recheck`) and native installation (`install`)
opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  triple-check : Revision (dependencies firstTripleProg) budget id (entry firstTripleProg)
  triple-check = require (recheck (dependencies firstTripleProg) budget id (entry firstTripleProg)) tt

  vhead-check : Revision (dependencies vheadProg) budget id (entry vheadProg)
  vhead-check = require (recheck (dependencies vheadProg) budget id (entry vheadProg)) tt

  fin-check : Revision (dependencies isZeroFinProg) budget id (entry isZeroFinProg)
  fin-check = require (recheck (dependencies isZeroFinProg) budget id (entry isZeroFinProg)) tt

  nested-check : Revision (dependencies nestedProg) budget id (entry nestedProg)
  nested-check = require (recheck (dependencies nestedProg) budget id (entry nestedProg)) tt

  mixed-check : Revision (dependencies mixedProg) budget id (entry mixedProg)
  mixed-check = require (recheck (dependencies mixedProg) budget id (entry mixedProg)) tt

  unbox-check : Revision (dependencies unboxProg) budget id (entry unboxProg)
  unbox-check = require (recheck (dependencies unboxProg) budget id (entry unboxProg)) tt

  vecApp-check : Revision (dependencies vecAppProg) budget id (entry vecAppProg)
  vecApp-check = require (recheck (dependencies vecAppProg) budget id (entry vecAppProg)) tt

unquoteDecl firstTripleCopy = install firstTripleProg triple-check firstTripleCopy
unquoteDecl vheadCopy       = install vheadProg       vhead-check  vheadCopy
unquoteDecl isZeroFinCopy   = install isZeroFinProg   fin-check    isZeroFinCopy
unquoteDecl nestedCopy      = install nestedProg      nested-check nestedCopy
unquoteDecl getMixedBCopy   = install mixedProg       mixed-check  getMixedBCopy
unquoteDecl unboxCopy       = install unboxProg       unbox-check  unboxCopy
unquoteDecl vecAppCopy      = install vecAppProg      vecApp-check vecAppCopy

-- Observable behavioral agreement of installed functions
obs-triple : ∀ {A B C : Set} (a : A) (b : B) (c : C) → firstTripleCopy (mkTriple a b c) ≡ a
obs-triple _ _ _ = refl

obs-vhead : ∀ {A : Set} {n : Steps} (x : A) (xs : Vec A n) → vheadCopy (vcons {n = n} x xs) ≡ x
obs-vhead _ _ = refl

obs-fin-fz : ∀ {n : Steps} → isZeroFinCopy (fz {n}) ≡ high
obs-fin-fz = refl

obs-fin-fs : ∀ {n : Steps} (i : Fin n) → isZeroFinCopy (fs i) ≡ low
obs-fin-fs _ = refl

obs-nested : nestedCopy ≡ present (mkTriple low high low)
obs-nested = refl

obs-mixed : ∀ {A : Set} (B : Set) {C : Set} (a : A) (b : B) (c : C) → getMixedBCopy B (mkMixed a b c) ≡ b
obs-mixed _ _ _ _ = refl

obs-unbox : ∀ {A : Set} (x : A) → unboxCopy (mkBox {x = x}) ≡ x
obs-unbox _ = refl

obs-vecApp : vecAppCopy ≡ vcons {n = end} (present high) vnil
obs-vecApp = refl

------------------------------------------------------------------------
-- 3. 16 Positive generalized round-trip fidelity proofs using
--    `unquoteWithVis-roundtrip-checked` and `splitData-append`

-- Rich aligned environment containing:
--   def  0: `bumpSteps : Steps → Steps`
--   data 0: `Bit`       (0 params, 0 ixs)
--   data 1: `Steps`     (0 params, 0 ixs)
--   data 2: `Option`    (1 param [vis], 0 ixs)
--   data 3: `Triple`    (3 params [vis, vis, vis], 0 ixs)
--   data 4: `Vec`       (1 param [vis], 1 ix [vis])
--   data 5: `Fin`       (0 params, 1 ix [vis])
--   data 6: `MixedData` (3 params [hid, vis, hid], 0 ixs)
--   data 7: `Box`       (1 param [vis], 0 ixs; con 0 `mkBox` has 1 genuine hidden field)
richPC : Nat → Nat
richPC 0 = 0
richPC 1 = 0
richPC 2 = 1
richPC 3 = 3
richPC 4 = 1
richPC 5 = 0
richPC 6 = 3
richPC 7 = 1
richPC _ = 0

richQEnv : QuoteEnv
richQEnv = MkQuoteEnv
  ((quote bumpSteps , 0) ∷ [])
  ( (quote Bit , 0) ∷ (quote Steps , 1) ∷ (quote Option , 2) ∷ (quote Triple , 3)
  ∷ (quote Vec , 4) ∷ (quote Fin , 5) ∷ (quote MixedData , 6) ∷ (quote Box , 7) ∷ [] )
  ( (quote low , (0 , 0)) ∷ (quote high , (0 , 1))
  ∷ (quote end , (1 , 0)) ∷ (quote step , (1 , 1))
  ∷ (quote absent , (2 , 0)) ∷ (quote present , (2 , 1))
  ∷ (quote mkTriple , (3 , 0))
  ∷ (quote vnil , (4 , 0)) ∷ (quote vcons , (4 , 1))
  ∷ (quote fz , (5 , 0)) ∷ (quote fs , (5 , 1))
  ∷ (quote mkMixed , (6 , 0))
  ∷ (quote mkBox , (7 , 0)) ∷ [] )
  [] []

richUEnv : UnquoteEnv
richUEnv = MkUnquoteEnv
  (quote bumpSteps ∷ [])
  ( quote Bit ∷ quote Steps ∷ quote Option ∷ quote Triple
  ∷ quote Vec ∷ quote Fin ∷ quote MixedData ∷ quote Box ∷ [] )
  ( (quote low ∷ quote high ∷ [])
  ∷ (quote end ∷ quote step ∷ [])
  ∷ (quote absent ∷ quote present ∷ [])
  ∷ (quote mkTriple ∷ [])
  ∷ (quote vnil ∷ quote vcons ∷ [])
  ∷ (quote fz ∷ quote fs ∷ [])
  ∷ (quote mkMixed ∷ [])
  ∷ (quote mkBox ∷ [])
  ∷ [] )

richVEnv : VisEnv
richVEnv = MkVisEnv
  (vPi vis vAtom vAtom ∷ [])
  ( [] ∷ [] ∷ (vis ∷ []) ∷ (vis ∷ vis ∷ vis ∷ [])
  ∷ (vis ∷ []) ∷ [] ∷ (hid ∷ vis ∷ hid ∷ []) ∷ (vis ∷ []) ∷ [] )
  ( [] ∷ [] ∷ [] ∷ [] ∷ (vis ∷ []) ∷ (vis ∷ []) ∷ [] ∷ [] ∷ [] )
  ( ([] ∷ [] ∷ [])
  ∷ ([] ∷ ((vis , vAtom) ∷ []) ∷ [])
  ∷ ([] ∷ ((vis , vAtom) ∷ []) ∷ [])
  ∷ (((vis , vAtom) ∷ (vis , vAtom) ∷ (vis , vAtom) ∷ []) ∷ [])
  ∷ ([] ∷ ((hid , vAtom) ∷ (vis , vAtom) ∷ (vis , vAtom) ∷ []) ∷ [])
  ∷ (((hid , vAtom) ∷ []) ∷ ((hid , vAtom) ∷ (vis , vAtom) ∷ []) ∷ [])
  ∷ (((vis , vAtom) ∷ (vis , vAtom) ∷ (vis , vAtom) ∷ []) ∷ [])
  ∷ (((hid , vAtom) ∷ []) ∷ [])
  ∷ [] )
  [] []

rich-metadata-consistent : checkMetadataConsistent richPC richQEnv richUEnv richVEnv ≡ True
rich-metadata-consistent = refl

private
  rBit   = RData 0 [] []
  rSteps = RData 1 [] []
  rEnd   = RDataCon 1 0 []
  rLow   = RDataCon 0 0 []
  rHigh  = RDataCon 0 1 []

  stBit   : ∀ {ctx vt} → SupportedTerm richUEnv richVEnv ctx vt rBit
  stBit   = stData refl refl refl saNil saNil

  stSteps : ∀ {ctx vt} → SupportedTerm richUEnv richVEnv ctx vt rSteps
  stSteps = stData refl refl refl saNil saNil

  stEnd   : ∀ {ctx vt} → SupportedTerm richUEnv richVEnv ctx vt rEnd
  stEnd   = stDataCon refl refl sfaNil

  stLow   : ∀ {ctx vt} → SupportedTerm richUEnv richVEnv ctx vt rLow
  stLow   = stDataCon refl refl sfaNil

  stHigh  : ∀ {ctx vt} → SupportedTerm richUEnv richVEnv ctx vt rHigh
  stHigh  = stDataCon refl refl sfaNil

richRoundtrip :
  (ctx : List VisType) (vt : VisType) → ∀ {t} →
  SupportedTerm richUEnv richVEnv ctx vt t →
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis richPC richUEnv richVEnv ctx vt t ≡ Right r
     × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
richRoundtrip ctx vt =
  unquoteWithVis-roundtrip-checked richPC
    {qEnv = richQEnv} {uEnv = richUEnv} {vEnv = richVEnv} {ctx = ctx} {vt = vt}
    rich-metadata-consistent

-- Positive 1: `Option Bit` (1 parameter)
pos01-option :
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom (RData 2 (rBit ∷ []) []) ≡ Right r
     × Quotation.reflectTerm richPC richQEnv r ≡ Right (RData 2 (rBit ∷ []) []))
pos01-option = richRoundtrip [] vAtom
  (stData refl refl refl (saCons stBit saNil) saNil)

-- Positive 2: `Triple Bit Steps Bit` (3 parameters)
pos02-triple :
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom (RData 3 (rBit ∷ rSteps ∷ rBit ∷ []) []) ≡ Right r
     × Quotation.reflectTerm richPC richQEnv r ≡ Right (RData 3 (rBit ∷ rSteps ∷ rBit ∷ []) []))
pos02-triple = richRoundtrip [] vAtom
  (stData refl refl refl (saCons stBit (saCons stSteps (saCons stBit saNil))) saNil)

-- Positive 3: `Vec Bit end` (1 parameter, 1 constructor index)
pos03-vec :
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom (RData 4 (rBit ∷ []) (rEnd ∷ [])) ≡ Right r
     × Quotation.reflectTerm richPC richQEnv r ≡ Right (RData 4 (rBit ∷ []) (rEnd ∷ [])))
pos03-vec = richRoundtrip [] vAtom
  (stData refl refl refl (saCons stBit saNil) (saCons stEnd saNil))

-- Positive 4: `Fin (step end)` (0 parameters, 1 nested constructor index)
pos04-fin :
  let idx = RDataCon 1 1 (rEnd ∷ [])
      t   = RData 5 [] (idx ∷ [])
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom t ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
pos04-fin = richRoundtrip [] vAtom
  (stData refl refl refl saNil (saCons (stDataCon refl refl (sfaCons stEnd sfaNil)) saNil))

-- Positive 5: Nested parameterized datatype `Option (Option Bit)`
pos05-nested-option :
  let inner = RData 2 (rBit ∷ []) []
      outer = RData 2 (inner ∷ []) []
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom outer ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right outer)
pos05-nested-option = richRoundtrip [] vAtom
  (stData refl refl refl (saCons (stData refl refl refl (saCons stBit saNil) saNil) saNil) saNil)

-- Positive 6: Nested parameterized + indexed datatype `Vec (Option Bit) (bumpSteps end)`
pos06-nested-vec-app :
  let inner = RData 2 (rBit ∷ []) []
      idx   = RApp (RDef 0) rEnd
      t     = RData 4 (inner ∷ []) (idx ∷ [])
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom t ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
pos06-nested-vec-app = richRoundtrip [] vAtom
  (stData refl refl refl
    (saCons (stData refl refl refl (saCons stBit saNil) saNil) saNil)
    (saCons (stSpine (ssApp (ssDef refl refl) stEnd)) saNil))

-- Positive 7: Mixed implicit and explicit parameters `MixedData {Bit} Steps {Bit}`
pos07-mixed-data :
  let t = RData 6 (rBit ∷ rSteps ∷ rBit ∷ []) []
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom t ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
pos07-mixed-data = richRoundtrip [] vAtom
  (stData refl refl refl (saCons stBit (saCons stSteps (saCons stBit saNil))) saNil)

-- Positive 8: Constructor with genuine implicit field `mkBox {high}` (with erased parameter placeholder)
pos08-implicit-field-con :
  let t = RDataCon 7 0 (rHigh ∷ [])
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom t ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
pos08-implicit-field-con = richRoundtrip [] vAtom
  (stDataCon refl refl (sfaCons stHigh sfaNil))

-- Positive 9: Datatype application containing variables beneath a lambda `λ A → Vec A n`
pos09-data-under-lam :
  let t = RLam (RData 4 (RVar 0 ∷ []) (RVar 1 ∷ []))
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv (vAtom ∷ []) (vPi hid vAtom vAtom) t ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
pos09-data-under-lam = richRoundtrip (vAtom ∷ []) (vPi hid vAtom vAtom)
  (stLam (stData refl refl refl (saCons (stSpine (ssVar refl)) saNil) (saCons (stSpine (ssVar refl)) saNil)))

-- Positive 10: Explicit dependent function type `(n : Steps) → Vec Bit n`
pos10-explicit-dep-pi :
  let t = RPi QOmega (REl (RSTyp RLZero) rSteps)
                     (REl (RSTyp RLZero) (RData 4 (rBit ∷ []) (RVar 0 ∷ [])))
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] (vPi vis vAtom vAtom) t ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
pos10-explicit-dep-pi = richRoundtrip [] (vPi vis vAtom vAtom)
  (stPiVis stSteps (stData refl refl refl (saCons stBit saNil) (saCons (stSpine (ssVar refl)) saNil)))

-- Positive 11: Implicit dependent function type `{n : Steps} → Fin n`
pos11-implicit-dep-pi :
  let t = RPi QOmega (REl (RSTyp RLZero) rSteps)
                     (REl (RSTyp RLZero) (RData 5 [] (RVar 0 ∷ [])))
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] (vPi hid vAtom vAtom) t ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
pos11-implicit-dep-pi = richRoundtrip [] (vPi hid vAtom vAtom)
  (stPiVis stSteps (stData refl refl refl saNil (saCons (stSpine (ssVar refl)) saNil)))

-- Positive 12: Multiple dependent binders `{n : Steps} → (i : Fin n) → Vec Bit n`
pos12-multi-dep-pi :
  let inner = RPi QOmega (REl (RSTyp RLZero) (RData 5 [] (RVar 0 ∷ [])))
                         (REl (RSTyp RLZero) (RData 4 (rBit ∷ []) (RVar 1 ∷ [])))
      t     = RPi QOmega (REl (RSTyp RLZero) rSteps) (REl (RSTyp RLZero) inner)
      vt    = vPi hid vAtom (vPi vis vAtom vAtom)
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vt t ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
pos12-multi-dep-pi = richRoundtrip [] (vPi hid vAtom (vPi vis vAtom vAtom))
  (stPiVis stSteps
    (stPiVis (stData refl refl refl saNil (saCons (stSpine (ssVar refl)) saNil))
             (stData refl refl refl (saCons stBit saNil) (saCons (stSpine (ssVar refl)) saNil))))

-- Positive 13: Higher-order dependent function `(f : Steps → Steps) → Vec Bit (f end)`
pos13-ho-dep-pi :
  let domTy = RPi QOmega (REl (RSTyp RLZero) rSteps) (REl (RSTyp RLZero) rSteps)
      codTy = RData 4 (rBit ∷ []) (RApp (RVar 0) rEnd ∷ [])
      t     = RPi QOmega (REl (RSTyp RLZero) domTy) (REl (RSTyp RLZero) codTy)
      vt    = vPi vis (vPi vis vAtom vAtom) vAtom
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vt t ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
pos13-ho-dep-pi = richRoundtrip [] (vPi vis (vPi vis vAtom vAtom) vAtom)
  (stPiVis (stPiAtom stSteps stSteps)
    (stData refl refl refl (saCons stBit saNil) (saCons (stSpine (ssApp (ssVar refl) stEnd)) saNil)))

-- Positive 14: Erased (@0) dependent function binder `@0 (n : Steps) → Vec Bit n`
pos14-erased-dep-pi :
  let t = RPi Q0 (REl (RSTyp RLZero) rSteps)
                 (REl (RSTyp RLZero) (RData 4 (rBit ∷ []) (RVar 0 ∷ [])))
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] (vPi hid vAtom vAtom) t ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
pos14-erased-dep-pi = richRoundtrip [] (vPi hid vAtom vAtom)
  (stPiVis stSteps (stData refl refl refl (saCons stBit saNil) (saCons (stSpine (ssVar refl)) saNil)))

-- Positive 15: General `splitData-append` on a 4-parameter + 2-index datatype application
pos15-splitData-4-2 :
  splitData 9 4 (rBit ∷ rSteps ∷ rBit ∷ rSteps ∷ rEnd ∷ rLow ∷ [])
    ≡ Right (RData 9 (rBit ∷ rSteps ∷ rBit ∷ rSteps ∷ []) (rEnd ∷ rLow ∷ []))
pos15-splitData-4-2 = splitData-append 9 (rBit ∷ rSteps ∷ rBit ∷ rSteps ∷ []) (rEnd ∷ rLow ∷ [])

-- Positive 16: `vcons` constructor with implicit index + explicit head + explicit tail
pos16-vcons-roundtrip :
  let t = RDataCon 4 1 (rEnd ∷ rHigh ∷ RDataCon 4 0 [] ∷ [])
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom t ≡ Right r
        × Quotation.reflectTerm richPC richQEnv r ≡ Right t)
pos16-vcons-roundtrip = richRoundtrip [] vAtom
  (stDataCon refl refl (sfaCons stEnd (sfaCons stHigh (sfaCons (stDataCon refl refl sfaNil) sfaNil))))

------------------------------------------------------------------------
-- 4. 12 Negative regression examples (malformed metadata, short args,
--    mismatched counts, and `RPi` sort-loss counterexample)

-- Negative 1: `splitData` rejects 0 arguments when 1 parameter is required
neg01-splitData-0-for-1 : splitData 2 1 [] ≡ Left "missing datatype parameter"
neg01-splitData-0-for-1 = splitData-short 2 1 [] z<s

-- Negative 2: `splitData` rejects 2 arguments when 3 parameters are required
neg02-splitData-2-for-3 : splitData 3 3 (rBit ∷ rSteps ∷ []) ≡ Left "missing datatype parameter"
neg02-splitData-2-for-3 = splitData-short 3 3 (rBit ∷ rSteps ∷ []) (s<s (s<s z<s))

-- Negative 3: `checkVisAligned` rejects wrong parameter count function `pc`
badPC : Nat → Nat
badPC 3 = 2  -- Triple actually has 3 params, not 2
badPC d = richPC d

neg03-bad-param-count : checkVisAligned badPC richUEnv richVEnv ≡ False
neg03-bad-param-count = refl

-- Negative 4: `checkVisAligned` rejects truncated `veDataPars`
neg04-short-dataPars :
  checkVisAligned richPC richUEnv (record richVEnv { veDataPars = [] }) ≡ False
neg04-short-dataPars = refl

-- Negative 5: `checkVisAligned` rejects truncated `veDataIxs`
neg05-short-dataIxs :
  checkVisAligned richPC richUEnv (record richVEnv { veDataIxs = [] }) ≡ False
neg05-short-dataIxs = refl

-- Negative 6: `checkVisAligned` rejects mismatched constructor visibility count
neg06-bad-con-arity :
  checkVisAligned richPC richUEnv (record richVEnv { veCons = [] ∷ [] }) ≡ False
neg06-bad-con-arity = refl

-- Negative 7: `checkEnvAligned` rejects missing datatype entry in `qeDatas`
neg07-missing-qdata :
  checkEnvAligned (MkQuoteEnv ((quote bumpSteps , 0) ∷ []) [] [] [] []) richUEnv ≡ False
neg07-missing-qdata = refl

-- Negative 8: `checkEnvAligned` rejects def/data name collision in `qeDefs`
neg08-def-data-collision :
  checkEnvAligned
    (MkQuoteEnv ((quote Bit , 0) ∷ (quote bumpSteps , 0) ∷ []) (qeDatas richQEnv) (qeCons richQEnv) [] [])
    richUEnv ≡ False
neg08-def-data-collision = refl

-- Negative 9: `checkEnvAligned` rejects wrong datatype slot index in `qeDatas`
neg09-wrong-data-slot :
  checkEnvAligned
    (MkQuoteEnv (qeDefs richQEnv) ((quote Bit , 99) ∷ []) (qeCons richQEnv) [] [])
    richUEnv ≡ False
neg09-wrong-data-slot = refl

-- Negative 10: `unquoteWithVis` rejects `RData` with too few parameters
neg10-unquote-missing-param :
  IsLeft (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom (RData 3 (rBit ∷ rSteps ∷ []) []))
neg10-unquote-missing-param = tt

-- Negative 11: `unquoteWithVis` rejects `RData` with excess indices
neg11-unquote-excess-index :
  IsLeft (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom (RData 4 (rBit ∷ []) (rEnd ∷ rEnd ∷ [])))
neg11-unquote-excess-index = tt

-- Negative 12: `RPi` with non-`Set₀` domain sort does not round-trip (mechanized counterexample)
neg12-rpi-sort-loss :
  Σ[ r ∈ R.Term ] Σ[ t' ∈ RawTerm ]
    (Rebuild.unquoteWithVis richPC (MkUnquoteEnv [] [] []) emptyVisEnv [] (vPi vis vAtom vAtom) rpiSortLossTerm ≡ Right r
     × (Quotation.reflectTerm richPC (MkQuoteEnv [] [] [] [] []) r ≡ Right t'
        × (t' ≡ rpiSortLossTerm → ⊥)))
neg12-rpi-sort-loss = rpi-sort-loss-counterexample richPC
