{-# OPTIONS --erasure #-}

-- | Part II of C05: Parameterized Datatype Completeness.
--
-- Develops an independently meaningful structural characterization of
-- parameterized (non-indexed) datatypes and their constructors, covering:
--   - `Maybe (A : Set₀) : Set₀`
--   - `Either (A B : Set₀) : Set₀`
--   - `Pair (A B : Set₀) : Set₀`
--   - `List (A : Set₀) : Set₀`
--   - `Tree (A : Set₀) : Set₀`
--   - `Rose (A : Set₀) : Set₀` (nested strictly positive via `List`!)
--   - Universe-polymorphic parameterized datatypes `(ℓ : Level) (A : Set ℓ) : Set ℓ`
--
-- Composes Part I (`StructuralTel`, `StructuralBoundedTel`) and Part III
-- (`NestedSPStructTel`) into `CoveredDatatype` and `CoveredDataConstructor`
-- without requiring `CoveredDatatype` or `CoveredDataConstructor` as input!
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.WellFormed

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC
open import Agda.Core.Metatheory.ConstructorIndexCompleteness
open import Agda.Core.Metatheory.DependentTelescopeCompleteness
open import Agda.Core.Metatheory.ParameterizedPositivityCompleteness

module Agda.Core.Metatheory.ParameterizedDatatypeCompleteness
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals
open InSig {{globals}} {{sig}}

------------------------------------------------------------------------
-- 1. Structural Characterization of Parameterized (Unindexed) Datatypes

record StructuralParDatatype (rs : Singleton sig) (d : NameData) : Set where
  constructor structuralParDatatype
  field
    spdNoIx   : dataIxScope d ≡ mempty
    spdIxTel  : transport (λ r → Telescope (mempty ◂▸ dataParScope d) r) spdNoIx (dataIxTel (sigData sig d)) ≡ EmptyTel
    spdParTel : StructuralTel rs CtxEmpty (dataParTel (sigData sig d))
    spdSort   : CoveredSort rs (addContextTel CtxEmpty (dataParTel (sigData sig d)))
                               (dataSort (sigData sig d))
open StructuralParDatatype public

@0 structuralParDatatype-to-covered :
  ∀ {rs : Singleton sig} {d : NameData} →
  StructuralParDatatype rs d →
  CoveredDatatype rs d
structuralParDatatype-to-covered {rs = rs} {d = d} spd =
  coveredDatatype
    (structuralTel-to-covered (spdParTel spd))
    (spdSort spd)
    (go (dataIxScope d) (spdNoIx spd) (dataIxTel (sigData sig d)) (spdIxTel spd))
  where
    @0 go : ∀ (@0 r : RScope Name) (er : r ≡ mempty)
            (tel : Telescope (mempty ◂▸ dataParScope d) r) →
            transport (λ r' → Telescope (mempty ◂▸ dataParScope d) r') er tel ≡ EmptyTel →
            CoveredTelescope rs (addContextTel CtxEmpty (dataParTel (sigData sig d))) tel
    go _ refl EmptyTel refl = covTelEmpty

@0 checkWfDatatype-par-complete :
  ∀ {rs : Singleton sig} {d : NameData} →
  StructuralParDatatype rs d →
  EvTCM rs (checkWfDatatype d)
checkWfDatatype-par-complete {d = d} spd =
  checkWfDatatype-complete d (structuralParDatatype-to-covered spd)

------------------------------------------------------------------------
-- 2. Structural Characterization of Parameterized Datatype Constructors

record StructuralParCon (pr : PosRanks) (d : NameData) (c : NameDataCon d) : Set where
  constructor structuralParCon
  field
    spcNoIx   : dataIxScope d ≡ mempty
    spcIxTel  : transport (λ r → Telescope (mempty ◂▸ dataParScope d) r) spcNoIx (dataIxTel (sigData sig d)) ≡ EmptyTel
    spcConIx  : transport (λ r → TermS (mempty ◂▸ dataParScope d ◂▸ dataFieldScope c) r) spcNoIx (conIx (sigCons sig d c)) ≡ TSNil
    spcFields : StructuralBoundedTel (sing sig)
                  (addContextTel CtxEmpty (dataParTel (sigData sig d)))
                  (dataSort (sigData sig d))
                  False
                  (conIndTel (sigCons sig d c))
    spcSP     : NestedSPStructTel pr (dataRank pr d)
                  (addContextTel CtxEmpty (dataParTel (sigData sig d)))
                  (conIndTel (sigCons sig d c))
open StructuralParCon public

@0 structuralParCon-to-covered :
  ∀ {pr : PosRanks} {d : NameData} {c : NameDataCon d} →
  StructuralParCon pr d c →
  CoveredDataConstructor (sing sig) pr d c
structuralParCon-to-covered {pr = pr} {d = d} {c = c} spc =
  coveredDataConstructor
    (structuralBoundedTel-to-covered (spcFields spc))
    (nestedSPStructTel-to-covered (spcSP spc))
    (go (dataIxScope d) (spcNoIx spc) (dataIxTel (sigData sig d)) (spcIxTel spc) (conIx (sigCons sig d c)) (spcConIx spc))
  where
    @0 go : ∀ (@0 r : RScope Name) (er : r ≡ mempty)
            (tel : Telescope (mempty ◂▸ dataParScope d) r) →
            transport (λ r' → Telescope (mempty ◂▸ dataParScope d) r') er tel ≡ EmptyTel →
            (ix : TermS (mempty ◂▸ dataParScope d ◂▸ dataFieldScope c) r) →
            transport (λ r' → TermS (mempty ◂▸ dataParScope d ◂▸ dataFieldScope c) r') er ix ≡ TSNil →
            ConC.Spine (sing sig)
              (addContextTel (addContextTel CtxEmpty (dataParTel (sigData sig d))) (conIndTel (sigCons sig d c)))
              ix
              (weakenTel (subExtScope (singTel (conIndTel (sigCons sig d c))) subRefl) tel)
    go _ refl EmptyTel refl TSNil refl =
      coveredConIndices-to-spine {rs = sing sig} ixEmpty

@0 checkWfDataConstructor-par-complete :
  ∀ {pr : PosRanks} {d : NameData} {c : NameDataCon d} →
  StructuralParCon pr d c →
  EvTCM (sing sig) (checkWfDataConstructor pr d c)
checkWfDataConstructor-par-complete {pr = pr} {d = d} {c = c} spc =
  checkWfDataConstructor-complete pr d c (structuralParCon-to-covered spc)
