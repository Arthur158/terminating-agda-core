{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked using (verify)
open import Agda.Core.Metatheory.SignatureEventual using (EventuallyEither)
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped; AllL)
open import Agda.Core.Metatheory.DefinitionRankCompleteness using (StructurallyBoundedDef)
open import Agda.Core.Metatheory.IndexedDatatypeCompleteness
  using (StructuralIndexedDatatype; StructuralIndexedCon)
open import Agda.Core.Metatheory.DependentRecordCompleteness using (StructuralRecord)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
open import Agda.Core.Metatheory.DependentSignatureCompleteness
  using (PosRankEvidence; posRankOf; GeneralTermEvidence)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.DeclarativeSignatureBridge
open import Agda.Core.Metatheory.ConversionElaboration using (ecTerm; ecCheck)
open import Agda.Core.Metatheory.AnnotationDiscovery using (AnnotationPlan; applyPlan)
open import Agda.Core.Metatheory.SignatureElaboration
open import Agda.Core.Metatheory.GeneralDerivationElaboration
open import Agda.Core.Metatheory.AnnotationPlanConstruction
open import Agda.Core.Metatheory.HintDirectedElaboration
open import Agda.Core.Metatheory.RawElaborationCorrespondence

-- | Parts XV & XVI: Constructive Source-Directed Signature Elaboration.
--
-- Directly resolves C08 Limitation D:
--   In C08, `ElaboratedRawSignature rs` required the caller to supply BOTH
--   the target signature `ersTarget` AND a complete pre-built
--   `GenDependentSignature ersTarget`.
--
--   Here, `SourceElaboratedSignature rs` starts from:
--     * the source raw signature `rs`,
--     * executable raw annotation plans `sesPlans : List RawAnnotationPlan`,
--     * source well-scopedness `RawSignatureScoped rs`,
--     * plan well-scopedness `AllL (RawPlanScoped rs 0) sesPlans`,
--     * definition-level elaboration evidence (`SourceDefElab`, supporting
--       26-rule `GeneralElabCond`, Level P1 `PlanCond`, and Level P3
--       `ElabHints`),
--   and CONSTRUCTIVELY builds:
--     1. `rs' = applyRawSigPlan sesPlans rs`
--     2. `AnnotatedRawSignature rs rs'` (via `applyRawSigPlan-annotated`)
--     3. `RawSignatureScoped rs'` (via `applyRawSigPlan-scoped`)
--     4. `GenDependentSignature rs'` (constructing every field!)
--     5. `ElaboratedRawSignature rs`
--     6. `EventuallyEither (SC.Scoped.checkRawSignature rs')`
--     7. `EventuallyDep (verify rs')`!
module Agda.Core.Metatheory.ConstructiveSignatureElaboration where

-- =========================================================================
-- 1. Constructive Definition Elaboration (`SourceDefElab` → `GenDef`)
-- =========================================================================

module DefElab {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private open module @0 G = Globals globals

  -- Four ways to constructively justify an elaborated definition body `body'`
  -- of type `ty` in `CtxEmpty`:
  --   1. `sdbGeneral`: from a source term `u`, a declarative typing derivation
  --      `d : CtxEmpty ⊢ u ∶ ty`, a 26-rule `GeneralElabCond d`, and equality
  --      `ecTerm (elaborate-general-check d c) ≡ body'`.
  --   2. `sdbPlan`: from a source term `u`, `d : CtxEmpty ⊢ u ∶ ty`,
  --      `PlanCond d`, and `applyPlan (pecPlan (construct-plan-check d c)) u ≡ body'`.
  --   3. `sdbHints`: from a source term `u`, executable `ElabHints`,
  --      `ValidHints CtxEmpty h u ty`, and `elaborateWithHints h u ≡ body'`.
  --   4. `sdbDirect`: directly from `GenCheck CtxEmpty body' ty` (zero-annotation
  --      definitions or already-elaborated bodies).
  data SourceDefBodyElab (ty : Type mempty) : SigDefinition → Set where
    sdbAxiom   : SourceDefBodyElab ty AxiomDef
    sdbGeneral : ∀ {u body' : Term mempty} (d : CtxEmpty ⊢ u ∶ ty)
                   (c : GeneralElabCond d) →
                   ecTerm (elaborate-general-check d c) ≡ body' →
                   SourceDefBodyElab ty (FunctionDef body')
    sdbPlan    : ∀ {u body' : Term mempty} (d : CtxEmpty ⊢ u ∶ ty)
                   (c : PlanCond d) →
                   applyPlan (pecPlan (construct-plan-check d c)) u ≡ body' →
                   SourceDefBodyElab ty (FunctionDef body')
    sdbHints   : ∀ {u body' : Term mempty} (h : ElabHints {α = mempty}) →
                   ValidHints CtxEmpty h u ty →
                   elaborateWithHints h u ≡ body' →
                   SourceDefBodyElab ty (FunctionDef body')
    sdbDirect  : ∀ {body' : Term mempty} →
                   GenCheck CtxEmpty body' ty →
                   SourceDefBodyElab ty (FunctionDef body')

  @0 sourceDefBody-to-gen : ∀ {ty : Type mempty} {def : SigDefinition} →
    SourceDefBodyElab ty def → GenInSig.GenDefBody {{globals}} {{sig}} ty def
  sourceDefBody-to-gen sdbAxiom = tt
  sourceDefBody-to-gen {ty = ty} (sdbGeneral d c eq) =
    subst0 (λ t → GenCheck CtxEmpty t ty) eq (ecCheck (elaborate-general-check d c))
  sourceDefBody-to-gen {ty = ty} (sdbPlan d c eq) =
    subst0 (λ t → GenCheck CtxEmpty t ty) eq (pecValid (construct-plan-check d c))
  sourceDefBody-to-gen {ty = ty} (sdbHints _ vh eq) =
    subst0 (λ t → GenCheck CtxEmpty t ty) eq vh
  sourceDefBody-to-gen (sdbDirect chk) = chk

  record SourceDefElab (f : NameIn defScope) : Set where
    constructor mkSourceDefElab
    field
      sdeTypeForm     : GenForm CtxEmpty (getType sig f)
      sdeTypeSortForm : GenForm CtxEmpty (sortType (typeSort (getType sig f)))
      sdeTypeLevel    : GenLevel CtxEmpty (typeSort (getType sig f))
      sdeTypeSucLevel : GenLevel CtxEmpty (sucSort (typeSort (getType sig f)))
      sdeBody         : SourceDefBodyElab (getType sig f) (getDefinition sig f)

  open SourceDefElab public

  @0 sourceDefElab-to-genDef : (f : NameIn defScope) →
    SourceDefElab f → GenInSig.GenDef {{globals}} {{sig}} f
  sourceDefElab-to-genDef f sde =
    GenInSig.mkGenDef
      (sdeTypeForm sde)
      (sdeTypeSortForm sde)
      (sdeTypeLevel sde)
      (sdeTypeSucLevel sde)
      (sourceDefBody-to-gen (sdeBody sde))

-- =========================================================================
-- 2. Constructive Source-Directed Whole-Signature Elaboration
-- =========================================================================

record SourceElaboratedSignature (rs : RawSignature) : Set where
  constructor mkSourceElabSig
  field
    sesPlans     : List RawAnnotationPlan
    @0 sesScoped : RawSignatureScoped rs
    @0 sesPlanOk : AllL (RawPlanScoped rs 0) sesPlans
    -- All fields below refer to the CONSTRUCTED target signature
    -- `rs' = applyRawSigPlan sesPlans rs` and its CONSTRUCTED scoped witness
    -- `sc' = applyRawSigPlan-scoped sesPlans sesScoped sesPlanOk`!
    @0 sesPos    : let rs' = applyRawSigPlan sesPlans rs
                       sc' = applyRawSigPlan-scoped sesPlans sesScoped sesPlanOk
                   in PosRankEvidence rs' (scopedSigOf sc')
    @0 sesDatas  : let rs' = applyRawSigPlan sesPlans rs
                       sc' = applyRawSigPlan-scoped sesPlans sesScoped sesPlanOk
                       sig' = scopedSigOf sc'
                   in ∀ (d : Globals.NameData (SC.buildGlobals rs')) →
                      StructuralIndexedDatatype {{SC.buildGlobals rs'}} {{sig'}} (sing sig') d
    @0 sesDefRanks : let rs' = applyRawSigPlan sesPlans rs
                         sc' = applyRawSigPlan-scoped sesPlans sesScoped sesPlanOk
                         sig' = scopedSigOf sc'
                         pr = posRankOf sesPos
                     in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs'))) →
                        StructurallyBoundedDef {{SC.buildGlobals rs'}} {{sig'}} pr f
    @0 sesCons   : let rs' = applyRawSigPlan sesPlans rs
                       sc' = applyRawSigPlan-scoped sesPlans sesScoped sesPlanOk
                       sig' = scopedSigOf sc'
                       pr = posRankOf sesPos
                   in ∀ (d : Globals.NameData (SC.buildGlobals rs'))
                        (c : Globals.NameDataCon (SC.buildGlobals rs') d) →
                      StructuralIndexedCon {{SC.buildGlobals rs'}} {{sig'}} pr d c
    @0 sesRecs   : let rs' = applyRawSigPlan sesPlans rs
                       sc' = applyRawSigPlan-scoped sesPlans sesScoped sesPlanOk
                       sig' = scopedSigOf sc'
                       pr = posRankOf sesPos
                   in ∀ (r : Globals.NameRec (SC.buildGlobals rs')) →
                      StructuralRecord {{SC.buildGlobals rs'}} {{sig'}} pr r
    @0 sesDefs   : let rs' = applyRawSigPlan sesPlans rs
                       sc' = applyRawSigPlan-scoped sesPlans sesScoped sesPlanOk
                       sig' = scopedSigOf sc'
                   in ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs'))) →
                      DefElab.SourceDefElab {{SC.buildGlobals rs'}} {{sig'}} f
    @0 sesTerm   : let rs' = applyRawSigPlan sesPlans rs
                       sc' = applyRawSigPlan-scoped sesPlans sesScoped sesPlanOk
                   in GeneralTermEvidence rs' (scopedSigOf sc')

open SourceElaboratedSignature public

-- CONSTRUCTIVE TARGET SIGNATURE & `GenDependentSignature` BUILDER!
-- (No pre-supplied `ersTarget` and NO pre-supplied `GenDependentSignature`!)
sesTarget : ∀ {rs : RawSignature} → SourceElaboratedSignature rs → RawSignature
sesTarget {rs = rs} ses = applyRawSigPlan (sesPlans ses) rs

@0 constructive-build-genDependent : ∀ {rs : RawSignature}
  (ses : SourceElaboratedSignature rs) →
  GenDependentSignature (sesTarget ses)
constructive-build-genDependent {rs = rs} ses =
  let ps  = sesPlans ses
      sc' = applyRawSigPlan-scoped ps (sesScoped ses) (sesPlanOk ses)
      rs' = applyRawSigPlan ps rs
      sig' = scopedSigOf sc'
  in mkGenDependentSignature
       sc'
       (sesPos ses)
       (sesDatas ses)
       (sesDefRanks ses)
       (sesCons ses)
       (sesRecs ses)
       (λ f → DefElab.sourceDefElab-to-genDef {{SC.buildGlobals rs'}} {{sig'}} f (sesDefs ses f))
       (sesTerm ses)

@0 constructive-to-elaboratedRawSig : ∀ {rs : RawSignature} →
  SourceElaboratedSignature rs → ElaboratedRawSignature rs
constructive-to-elaboratedRawSig {rs = rs} ses =
  mkElabRawSig
    (sesTarget ses)
    (applyRawSigPlan-annotated (sesPlans ses) rs)
    (constructive-build-genDependent ses)

-- MAIN CONSTRUCTIVE WHOLE-SIGNATURE ELABORATION + PUBLIC `verify` THEOREMS!
@0 constructive-signature-checkRaw : ∀ {rs : RawSignature} →
  (ses : SourceElaboratedSignature rs) →
  AnnotatedRawSignature rs (sesTarget ses) ×
  EventuallyEither (SC.Scoped.checkRawSignature (sesTarget ses))
constructive-signature-checkRaw {rs = rs} ses =
  applyRawSigPlan-annotated (sesPlans ses) rs ,
  genDependent-signature-complete (constructive-build-genDependent ses)

@0 constructive-signature-verify : ∀ {rs : RawSignature} →
  (ses : SourceElaboratedSignature rs) →
  AnnotatedRawSignature rs (sesTarget ses) ×
  EventuallyDep (verify (sesTarget ses))
constructive-signature-verify {rs = rs} ses =
  applyRawSigPlan-annotated (sesPlans ses) rs ,
  genDependent-verify-complete (constructive-build-genDependent ses)

-- =========================================================================
-- 3. Zero-Boilerplate Specialization for Definition-Only Signatures
--    (`MkRawSignature defs [] []`) — automatically discharges datas/cons/recs!
-- =========================================================================

opaque
  unfolding SC.listToScope

  @0 emptyData-elim : ∀ {defs : List RawDefEntry} {A : Set} →
    Globals.NameData (SC.buildGlobals (MkRawSignature defs [] [])) → A
  emptyData-elim (⟨ _ ⟩ ())

  @0 emptyRec-elim : ∀ {defs : List RawDefEntry} {A : Set} →
    Globals.NameRec (SC.buildGlobals (MkRawSignature defs [] [])) → A
  emptyRec-elim (⟨ _ ⟩ ())

@0 mkDefOnlySourceElabSig :
  ∀ {defs : List RawDefEntry}
  (let rs = MkRawSignature defs [] [])
  (ps : List RawAnnotationPlan)
  (sc : RawSignatureScoped rs)
  (pok : AllL (RawPlanScoped rs 0) ps)
  (let rs'  = applyRawSigPlan ps rs
       sc'  = applyRawSigPlan-scoped ps sc pok
       sig' = scopedSigOf sc')
  (pos : PosRankEvidence rs' sig')
  (dr  : ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs'))) →
           StructurallyBoundedDef {{SC.buildGlobals rs'}} {{sig'}} (posRankOf pos) f)
  (df  : ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rs'))) →
           DefElab.SourceDefElab {{SC.buildGlobals rs'}} {{sig'}} f)
  (tm  : GeneralTermEvidence rs' sig') →
  SourceElaboratedSignature rs
mkDefOnlySourceElabSig {defs = defs} ps sc pok pos dr df tm =
  mkSourceElabSig ps sc pok pos
    (λ d → emptyData-elim {defs = applyRawDefsPlan ps defs} d)
    dr
    (λ d _ → emptyData-elim {defs = applyRawDefsPlan ps defs} d)
    (λ r → emptyRec-elim {defs = applyRawDefsPlan ps defs} r)
    df
    tm
