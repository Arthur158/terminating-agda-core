{-# OPTIONS --erasure #-}

-- | Part VII of C05: Parameterized & Dependent Record Completeness.
--
-- Extends structural signature coverage to parameterized and dependent
-- records, their constructors, and their projections:
--   - `Wrap (A : Set₀) : Set₀` (`val : A`)
--   - `Product (A B : Set₀) : Set₀` (`fst : A`, `snd : B`)
--   - `Sigma (A : Set₀) (B : A → Set₀) : Set₀` (`fst : A`, `snd : B fst`)
--   - Records referencing indexed datatypes, multiple dependent fields,
--     and function-valued fields.
--
-- Reuses `DependentTelescopeCompleteness`, `ParameterizedPositivityCompleteness`,
-- `DependentConstructorCompleteness`, and `EliminationCompleteness.projection`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.WellFormed

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.DependentCompleteness as DC
open import Agda.Core.Metatheory.EliminationCompleteness as EC
open import Agda.Core.Metatheory.ConversionFragment as CF
open import Agda.Core.Metatheory.DependentTelescopeCompleteness
open import Agda.Core.Metatheory.ParameterizedPositivityCompleteness

module Agda.Core.Metatheory.DependentRecordCompleteness
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals
open InSig {{globals}} {{sig}}

private variable
  @0 α : Scope Name

------------------------------------------------------------------------
-- 1. Structural Characterization of Parameterized & Dependent Records

record StructuralRecord (pr : PosRanks) (rn : NameRec) : Set where
  constructor structuralRecord
  field
    srCoindEta : not (recCoinductive (sigRecs sig rn) && recEta (sigRecs sig rn)) ≡ True
    srParTel   : StructuralTel (sing sig) CtxEmpty (recParTel (sigRecs sig rn))
    srSort     : CoveredSort (sing sig) (addContextTel CtxEmpty (recParTel (sigRecs sig rn)))
                                        (recSort (sigRecs sig rn))
    srFields   : StructuralBoundedTel (sing sig)
                   (addContextTel CtxEmpty (recParTel (sigRecs sig rn)))
                   (recSort (sigRecs sig rn))
                   True
                   (recConArgTel (sigRecs sig rn))
    srSP       : NestedSPStructTel pr (recRank pr rn)
                   (addContextTel CtxEmpty (recParTel (sigRecs sig rn)))
                   (recConArgTel (sigRecs sig rn))
open StructuralRecord public

@0 structuralRecord-to-covered :
  ∀ {pr : PosRanks} {rn : NameRec} →
  StructuralRecord pr rn →
  CoveredRecord (sing sig) pr rn
structuralRecord-to-covered sr =
  coveredRecord
    (srCoindEta sr)
    (structuralTel-to-covered (srParTel sr))
    (srSort sr)
    (structuralBoundedTel-to-covered (srFields sr))
    (nestedSPStructTel-to-covered (srSP sr))

@0 checkWfRecord-structural-complete :
  ∀ {pr : PosRanks} {rn : NameRec} →
  StructuralRecord pr rn →
  EvTCM (sing sig) (checkWfRecord pr rn)
checkWfRecord-structural-complete {pr = pr} {rn = rn} sr =
  checkWfRecord-complete pr rn (structuralRecord-to-covered sr)

------------------------------------------------------------------------
-- 2. Dependent Projection Completeness (`TProj u f`)

@0 checkProj-same :
  ∀ {rs : Singleton sig} {Γ : Context α} {r : NameRec} {u : Term α}
    {s : Sort α} {t : Term α} {ps : TermS α (recParScope r)} {f : NameProj r}
    {expected : Type α} →
  DC.Infers rs Γ u (El s t) →
  ReducesTo Γ t (TRec r ps) →
  DC.Checks rs Γ (TRec r ps) (sortType s) →
  propProjOk s (typeSort (EC.field-type Γ u ps f)) ≡ True →
  EC.field-type Γ u ps f ≡ expected →
  synEqType expected expected ≡ Just (Erased refl) →
  DC.Checks rs Γ (TProj u f) expected
checkProj-same {rs = rs} {Γ = Γ} {u = u} {f = f} infU red wfRec pok eqTy seq =
  DC.check-at tt
    (transport (λ ty → DC.Infers rs Γ (TProj u f) ty) eqTy (EC.projection infU red wfRec pok))
    (CF.same seq)
