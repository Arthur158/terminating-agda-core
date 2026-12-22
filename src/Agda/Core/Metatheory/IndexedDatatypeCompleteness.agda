{-# OPTIONS --erasure #-}

-- | Part IV of C05: Indexed Datatype & Return-Index Completeness.
--
-- Generalizes `ParameterizedDatatypeCompleteness` to arbitrary indexed
-- datatype families and their constructors, covering:
--   - `Fin : Nat → Set₀` (`fzero`, `fsuc`)
--   - `Vec (A : Set₀) : Nat → Set₀` (`vnil`, `vcons`)
--   - `Eq (A : Set₀) (x : A) : A → Set₀` (`refl`)
--   - Multi-index families (e.g. `Rel : Nat → Nat → Set₀`)
--   - Dependent-index families (later index depending on earlier index,
--     e.g. `DepIx (A : Set₀) : (n : Nat) → Vec A n → Set₀`)
--   - Families with distinct or nested constructor-headed return indices.
--
-- Reuses `DependentTelescopeCompleteness`, `ParameterizedPositivityCompleteness`,
-- and C02's `ConstructorIndexCompleteness` (`CoveredConIndices`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.WellFormed

open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.DependentCompleteness as DC
open import Agda.Core.Metatheory.ConstructorCompleteness as ConC
open import Agda.Core.Metatheory.ConstructorIndexCompleteness
open import Agda.Core.Metatheory.ConversionFragment as CF
open import Agda.Core.Metatheory.DependentTelescopeCompleteness
open import Agda.Core.Metatheory.ParameterizedPositivityCompleteness

module Agda.Core.Metatheory.IndexedDatatypeCompleteness
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals
open InSig {{globals}} {{sig}}

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. General Structural Characterization of Indexed Datatypes

record StructuralIndexedDatatype (rs : Singleton sig) (d : NameData) : Set where
  constructor structuralIndexedDatatype
  field
    sidParTel : StructuralTel rs CtxEmpty (dataParTel (sigData sig d))
    sidSort   : CoveredSort rs (addContextTel CtxEmpty (dataParTel (sigData sig d)))
                               (dataSort (sigData sig d))
    sidIxTel  : StructuralTel rs (addContextTel CtxEmpty (dataParTel (sigData sig d)))
                                 (dataIxTel (sigData sig d))
open StructuralIndexedDatatype public

@0 structuralIndexedDatatype-to-covered :
  ∀ {rs : Singleton sig} {d : NameData} →
  StructuralIndexedDatatype rs d →
  CoveredDatatype rs d
structuralIndexedDatatype-to-covered sid =
  coveredDatatype
    (structuralTel-to-covered (sidParTel sid))
    (sidSort sid)
    (structuralTel-to-covered (sidIxTel sid))

@0 checkWfDatatype-indexed-complete :
  ∀ {rs : Singleton sig} {d : NameData} →
  StructuralIndexedDatatype rs d →
  EvTCM rs (checkWfDatatype d)
checkWfDatatype-indexed-complete {d = d} sid =
  checkWfDatatype-complete d (structuralIndexedDatatype-to-covered sid)

------------------------------------------------------------------------
-- 2. Structural Return-Index Combinators (`CoveredConIndices`)

-- Variable return index (e.g. `Eq A x x`, `vcons`'s `n`, etc.)
@0 ixStep-var :
  ∀ {rs : Singleton sig} {Γ : Context α} {q x a} {us : TermS α rβ}
    {tel : Telescope (α ▸ x) rβ} (v : NameIn α) →
  lookupVar Γ v ≡ a →
  synEqType a a ≡ Just (Erased refl) →
  CoveredConIndices rs Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ TVar v) tel) →
  CoveredConIndices rs Γ (TSCons {x = x} (TVar v) us) (ExtendTel q x a tel)
ixStep-var v eq seq rest = ixStep (chkVarFast v eq seq) rest

-- Constructor-headed return index (e.g. `zero`, `suc n`, `suc (suc n)`, `vnil`, `vcons ...`)
@0 ixStep-dataCon :
  ∀ {rs : Singleton sig} {Γ : Context α} {q x} {d : NameData} {c : NameDataCon d}
    {cargs : TermS α (dataFieldScope c)} {ps : TermS α (dataParScope d)}
    {ix : TermS α (dataIxScope d)} {s : Sort α}
    {us : TermS α rβ} {tel : Telescope (α ▸ x) rβ} →
  ConC.Spine rs Γ ps (instDataParTel (sigData sig d)) →
  ConC.Spine rs Γ cargs (instConIndTel (sigCons sig d c) ps) →
  CF.Fragment Γ (dataConstructorType (sigData sig d) (sigCons sig d c) ps cargs) (El s (TData d ps ix)) →
  CoveredConIndices rs Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ TDataCon c cargs) tel) →
  CoveredConIndices rs Γ (TSCons {x = x} (TDataCon c cargs) us) (ExtendTel q x (El s (TData d ps ix)) tel)
ixStep-dataCon {rs = rs} {Γ = Γ} {d = d} {ps = ps} {ix = ix} hps hargs frag rest =
  ixStep (ConC.construct (⟨ rs ⟩ (More {{None}} ⟨ cong Just (substTerm-id (singScope Γ) (TData d ps ix)) ⟩)) hps hargs frag) rest

-- Literal return index
@0 ixStep-lit :
  ∀ {rs : Singleton sig} {Γ : Context α} {q x} (lit : Literal)
    {us : TermS α rβ} {tel : Telescope (α ▸ x) rβ} →
  CoveredConIndices rs Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ TLit lit) tel) →
  CoveredConIndices rs Γ (TSCons {x = x} (TLit lit) us)
                         (ExtendTel q x (El levelSort (TPrimTy (litType lit))) tel)
ixStep-lit lit rest = ixStep (chkLit lit) rest

-- Two-index convenience combinator (independent or dependent!)
@0 two-conIndices-covered :
  ∀ {rs : Singleton sig} {Γ : Context α} {q1 q2 x1 x2 a1} {a2 : Type (α ▸ x1)}
    {u1 u2 : Term α} →
  DC.Checks rs Γ u1 a1 →
  DC.Checks rs Γ u2 (substType (idSubst (singScope Γ) ▹ x1 ↦ u1) a2) →
  CoveredConIndices rs Γ (TSCons {x = x1} u1 (TSCons {x = x2} u2 TSNil))
                         (ExtendTel q1 x1 a1 (ExtendTel q2 x2 a2 EmptyTel))
two-conIndices-covered c1 c2 = ixStep c1 (ixStep c2 ixEmpty)

------------------------------------------------------------------------
-- 3. General Structural Characterization of Indexed Datatype Constructors

record StructuralIndexedCon (pr : PosRanks) (d : NameData) (c : NameDataCon d) : Set where
  constructor structuralIndexedCon
  field
    sicFields : StructuralBoundedTel (sing sig)
                  (addContextTel CtxEmpty (dataParTel (sigData sig d)))
                  (dataSort (sigData sig d))
                  False
                  (conIndTel (sigCons sig d c))
    sicSP     : NestedSPStructTel pr (dataRank pr d)
                  (addContextTel CtxEmpty (dataParTel (sigData sig d)))
                  (conIndTel (sigCons sig d c))
    sicReturn : let dt      = sigData sig d
                    con     = sigCons sig d c
                    ctxPars = addContextTel CtxEmpty (dataParTel dt)
                    ctxCon  = addContextTel ctxPars (conIndTel con)
                    rFields = singTel (conIndTel con)
                    ixTel'  = weakenTel (subExtScope rFields subRefl) (dataIxTel dt)
                in CoveredConIndices (sing sig) ctxCon (conIx con) ixTel'
open StructuralIndexedCon public

@0 structuralIndexedCon-to-covered :
  ∀ {pr : PosRanks} {d : NameData} {c : NameDataCon d} →
  StructuralIndexedCon pr d c →
  CoveredDataConstructor (sing sig) pr d c
structuralIndexedCon-to-covered sic =
  coveredDataConstructor
    (structuralBoundedTel-to-covered (sicFields sic))
    (nestedSPStructTel-to-covered (sicSP sic))
    (coveredConIndices-to-spine (sicReturn sic))

@0 checkWfDataConstructor-indexed-complete :
  ∀ {pr : PosRanks} {d : NameData} {c : NameDataCon d} →
  StructuralIndexedCon pr d c →
  EvTCM (sing sig) (checkWfDataConstructor pr d c)
checkWfDataConstructor-indexed-complete {pr = pr} {d = d} {c = c} sic =
  checkWfDataConstructor-complete pr d c (structuralIndexedCon-to-covered sic)
