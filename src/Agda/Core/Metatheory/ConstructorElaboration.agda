{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.EliminationCompleteness as E
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.ConversionElaboration

-- | Part IX: General Datatype, Record, Constructor, Argument-Spine, and
-- Record-Projection Elaboration.
--
-- Covers all 5 remaining type/introduction/elimination constructors:
--   - `TData` (`elaborate-data-synth`)
--   - `TRec` (`elaborate-rec-synth`)
--   - `TDataCon` (`elaborate-dataCon-check`, `elaborate-dataCon-synth`)
--   - `TRecCon` (`elaborate-recCon-check`, `elaborate-recCon-synth`)
--   - `TProj` (`elaborate-proj-from-synth`, `elaborate-proj-from-check`,
--              automatically annotating check-only `TRecCon` targets!)
-- plus compositional argument-spine elaboration (`ElaboratedArgs`).
module Agda.Core.Metatheory.ConstructorElaboration
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α : Scope Name
  @0 rγ : RScope Name
  @0 Γ : Context α

-- =========================================================================
-- 1. Compositional Argument-Spine Elaboration
-- =========================================================================

record ElaboratedArgs (Γ : Context α) {r : RScope Name} (us : TermS α r) (tel : Telescope α r) : Set where
  constructor mkElabArgs
  field
    eaTermS : TermS α r
    @0 eaAnn  : AnnotatedTermS us eaTermS
    @0 eaArgs : GenArgs Γ eaTermS tel

open ElaboratedArgs public

@0 elabArgs-nil : ElaboratedArgs Γ TSNil EmptyTel
elabArgs-nil = mkElabArgs TSNil atsNil GenArgs.nil

@0 elabArgs-cons : ∀ {Γ : Context α} {@0 r : RScope Name} {@0 x : Name} {q : Qty}
  {a : Type α} {u : Term α} {us : TermS α r} {tel : Telescope (α ▸ x) r} →
  (eu : ElaboratedCheck Γ u a) →
  ElaboratedArgs Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ ecTerm eu) tel) →
  ElaboratedArgs Γ (TSCons {x = x} u us) (ExtendTel q x a tel)
elabArgs-cons eu eus =
  mkElabArgs (TSCons (ecTerm eu) (eaTermS eus))
             (atsCons (ecAnn eu) (eaAnn eus))
             (GenArgs.cons (ecCheck eu) (eaArgs eus))

@0 elabArgs-preserved : ∀ {Γ : Context α} {r : RScope Name} {us : TermS α r} {tel : Telescope α r} →
  GenArgs Γ us tel → ElaboratedArgs Γ us tel
elabArgs-preserved {us = us} ga = mkElabArgs us (annTermS-refl us) ga

-- =========================================================================
-- 2. Datatype & Record type-former elaboration
-- =========================================================================

@0 elaborate-data-synth : ∀ {Γ : Context α} (d : NameData)
  {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)} →
  (let dt = sigData sig d) →
  (eps : ElaboratedArgs Γ ps (instDataParTel dt)) →
  ElaboratedArgs Γ ix (instDataIxTel dt (eaTermS eps)) →
  ElaboratedSynth Γ (TData d ps ix) (sortType (instDataSort dt (eaTermS eps)))
elaborate-data-synth d eps eix =
  mkElabSynth (TData d (eaTermS eps) (eaTermS eix))
              (atData d (eaAnn eps) (eaAnn eix))
              (GenSynth.family (eaArgs eps) (eaArgs eix))

@0 elaborate-rec-synth : ∀ {Γ : Context α} (r : NameRec)
  {ps : TermS α (recParScope r)} →
  (let rt = sigRecs sig r) →
  (eps : ElaboratedArgs Γ ps (instRecParTel rt)) →
  ElaboratedSynth Γ (TRec r ps) (sortType (instRecSort rt (eaTermS eps)))
elaborate-rec-synth r eps =
  mkElabSynth (TRec r (eaTermS eps))
              (atRec r (eaAnn eps))
              (GenSynth.record-type (eaArgs eps))

-- =========================================================================
-- 3. Data Constructor & Record Constructor elaboration (check & synth!)
-- =========================================================================

@0 elaborate-dataCon-check : ∀ {Γ : Context α} {d : NameData} (c : NameDataCon d)
  {us : TermS α (dataFieldScope c)} {s t ps ix} →
  (let dt  = sigData sig d
       con = sigCons sig d c) →
  ReducesTo Γ t (TData d ps ix) →
  GenArgs Γ ps (instDataParTel dt) →
  (eus : ElaboratedArgs Γ us (instConIndTel con ps)) →
  Fragment Γ (dataConstructorType dt con ps (eaTermS eus)) (El s t) →
  ElaboratedCheck Γ (TDataCon c us) (El s t)
elaborate-dataCon-check c red gps eus frag =
  mkElabCheck (TDataCon c (eaTermS eus))
              (atDataCon c (eaAnn eus))
              (GenCheck.construct red gps (eaArgs eus) frag)

-- Promotes check-only data constructor to synthesis via `TAnn`!
@0 elaborate-dataCon-synth : ∀ {Γ : Context α} {d : NameData} (c : NameDataCon d)
  {us : TermS α (dataFieldScope c)} {s t ps ix} →
  (let dt  = sigData sig d
       con = sigCons sig d c) →
  ReducesTo Γ t (TData d ps ix) →
  GenArgs Γ ps (instDataParTel dt) →
  (eus : ElaboratedArgs Γ us (instConIndTel con ps)) →
  Fragment Γ (dataConstructorType dt con ps (eaTermS eus)) (El s t) →
  GenForm Γ (El s t) → GenLevel Γ s →
  ElaboratedSynth Γ (TDataCon c us) (El s t)
elaborate-dataCon-synth c red gps eus frag formT levT =
  elabCheck-to-synth (elaborate-dataCon-check c red gps eus frag) formT levT

@0 elaborate-recCon-check : ∀ {Γ : Context α} (r : NameRec)
  {us : TermS α (recFieldScope r)} {s t ps} →
  (let rt = sigRecs sig r) →
  ReducesTo Γ t (TRec r ps) →
  GenArgs Γ ps (instRecParTel rt) →
  (eus : ElaboratedArgs Γ us (instRecConArgTel rt ps)) →
  Fragment Γ (recordConstructorType rt ps) (El s t) →
  ElaboratedCheck Γ (TRecCon r us) (El s t)
elaborate-recCon-check r red gps eus frag =
  mkElabCheck (TRecCon r (eaTermS eus))
              (atRecCon r (eaAnn eus))
              (GenCheck.build-record red gps (eaArgs eus) frag)

-- Promotes check-only record constructor to synthesis via `TAnn`!
@0 elaborate-recCon-synth : ∀ {Γ : Context α} (r : NameRec)
  {us : TermS α (recFieldScope r)} {s t ps} →
  (let rt = sigRecs sig r) →
  ReducesTo Γ t (TRec r ps) →
  GenArgs Γ ps (instRecParTel rt) →
  (eus : ElaboratedArgs Γ us (instRecConArgTel rt ps)) →
  Fragment Γ (recordConstructorType rt ps) (El s t) →
  GenForm Γ (El s t) → GenLevel Γ s →
  ElaboratedSynth Γ (TRecCon r us) (El s t)
elaborate-recCon-synth r red gps eus frag formT levT =
  elabCheck-to-synth (elaborate-recCon-check r red gps eus frag) formT levT

-- =========================================================================
-- 4. Record Projection elaboration (including check-only TRecCon targets!)
-- =========================================================================

@0 elaborate-proj-from-synth : ∀ {Γ : Context α} {r : NameRec} {u : Term α}
  {s t ps} (f : NameProj r) →
  (esu : ElaboratedSynth Γ u (El s t)) →
  ReducesTo Γ t (TRec r ps) →
  GenCheck Γ (TRec r ps) (sortType s) →
  propProjOk s (typeSort (E.field-type Γ (esTerm esu) ps f)) ≡ True →
  ElaboratedSynth Γ (TProj u f) (E.field-type Γ (esTerm esu) ps f)
elaborate-proj-from-synth f esu red formRec pok =
  mkElabSynth (TProj (esTerm esu) f)
              (atProj f (esAnn esu))
              (GenSynth.project (esSynth esu) red formRec pok)

-- Automatically annotates a check-only record term `u` (e.g. `TRecCon r args`)
-- so `TProj (TAnn u' (El s t)) f` synthesizes its field type!
@0 elaborate-proj-from-check : ∀ {Γ : Context α} {r : NameRec} {u : Term α}
  {s t ps} (f : NameProj r) →
  (ecu : ElaboratedCheck Γ u (El s t)) →
  GenForm Γ (El s t) → GenLevel Γ s →
  ReducesTo Γ t (TRec r ps) →
  GenCheck Γ (TRec r ps) (sortType s) →
  propProjOk s (typeSort (E.field-type Γ (TAnn (ecTerm ecu) (El s t)) ps f)) ≡ True →
  ElaboratedSynth Γ (TProj u f) (E.field-type Γ (TAnn (ecTerm ecu) (El s t)) ps f)
elaborate-proj-from-check f ecu formT levT red formRec pok =
  elaborate-proj-from-synth f (elabCheck-to-synth ecu formT levT) red formRec pok
