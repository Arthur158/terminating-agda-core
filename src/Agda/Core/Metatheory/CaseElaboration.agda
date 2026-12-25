{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Unification using (branchIndexEq)
open import Agda.Core.Checkers.TypeCheck using (isEmptyTermS)
import Agda.Core.Metatheory.IndexOutcome as I
import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.AnnotationCompleteness using (tann-reduces-to)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.ConversionElaboration

-- | Part X: Dependent Case and Branch Elaboration.
--
-- Proves:
--   1. `allBranchesAbsurd-annotated` & `propElimOk-annotated`: inserting
--      annotations in branch bodies NEVER changes `allBranchesAbsurd` or
--      `propElimOk` (preserving Prop-to-Set large-elimination soundness!).
--   2. Compositional branch elaborators (`ElaboratedArms`) covering all 7
--      `GenArms` modes: unindexed, index-stuck, index-match, index-refine,
--      index-clash, selected, and excluded.
--   3. `elaborate-case-from-synth` & `elaborate-case-from-check` (automatically
--      annotating check-only scrutinees like `TDataCon c args`, with
--      `tann-reduces-to` preserving constructor-reduction witnesses!).
module Agda.Core.Metatheory.CaseElaboration
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α : Scope Name
  @0 Γ : Context α

-- =========================================================================
-- 1. Invariance of allBranchesAbsurd and propElimOk under AnnotatedBranches
-- =========================================================================

@0 allBranchesAbsurd-annotated : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)}
  {bs bs' : Branches α d cs} →
  AnnotatedBranches bs bs' →
  allBranchesAbsurd bs' ≡ allBranchesAbsurd bs
allBranchesAbsurd-annotated absNil = refl
allBranchesAbsurd-annotated (absCons (abBranch _ _ _) rest) = refl
allBranchesAbsurd-annotated (absCons (abAbsurd _ _) rest)   = allBranchesAbsurd-annotated rest

@0 propElimOk-annotated : ∀ {@0 β : Scope Name} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)}
  (ds : Sort α) (ms : Sort β) {bs bs' : Branches α d cs} →
  AnnotatedBranches bs bs' →
  propElimOk ds ms bs' ≡ propElimOk ds ms bs
propElimOk-annotated ds ms p rewrite allBranchesAbsurd-annotated p = refl

-- =========================================================================
-- 2. Compositional Branch Elaboration (`ElaboratedArms`)
-- =========================================================================

record ElaboratedArms {α : Scope Name} (Γ : Context α) {d : NameData}
  (ps : TermS α (dataParScope d))
  (ix : TermS α (dataIxScope d))
  (u : Term α) {@0 x : Name} (rt : Type (α ◂▸ dataIxScope d ▸ x))
  {@0 cs : RScope (NameDataCon d)} (bs : Branches α d cs) : Set where
  constructor mkElabArms
  field
    eaBranches : Branches α d cs
    @0 eaBrAnn  : AnnotatedBranches bs eaBranches
    @0 eaGen    : GenArms Γ ps ix u rt eaBranches

open ElaboratedArms public

@0 elabArms-done : ∀ {Γ : Context α} {d : NameData} {ps ix u} {@0 x : Name}
  {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
  ElaboratedArms Γ ps ix u rt BsNil
elabArms-done = mkElabArms BsNil absNil GenArms.done

@0 elabArms-unindexed : ∀ {Γ : Context α} {d : NameData} {cs y} {c : NameDataCon d}
  {ps ix u} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
  (let con = sigCons sig d c) →
  ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ True →
  ElaboratedCheck (branchCtx Γ con ps) rhs (branchReturnType Γ c con (sing (dataFieldScope c)) ps rt) →
  ElaboratedArms Γ ps ix u rt bs →
  ElaboratedArms Γ ps ix u rt (BsCons (BBranch (sing c) (sing (dataFieldScope c)) rhs) bs)
elabArms-unindexed {c = c} red emp erhs rest =
  mkElabArms (BsCons (BBranch (sing c) (sing (dataFieldScope c)) (ecTerm erhs)) (eaBranches rest))
             (absCons (abBranch (sing c) (sing (dataFieldScope c)) (ecAnn erhs)) (eaBrAnn rest))
             (GenArms.unindexed red emp (ecCheck erhs) (eaGen rest))

@0 elabArms-index-stuck : ∀ {Γ : Context α} {d : NameData} {cs y β} {c : NameDataCon d}
  {ps ix u} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {Θ : Context β} {σ : (α ◂▸ dataFieldScope c) ⇒ β}
  {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
  (let con = sigCons sig d c
       r   = sing (dataFieldScope {d = d} c)) →
  ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False →
  V.Plan (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) Θ σ I.stalled →
  ElaboratedCheck (branchCtx Γ con ps) rhs (branchReturnType Γ c con r ps rt) →
  ElaboratedArms Γ ps ix u rt bs →
  ElaboratedArms Γ ps ix u rt (BsCons (BBranch (sing c) r rhs) bs)
elabArms-index-stuck {c = c} red ne plan erhs rest =
  mkElabArms (BsCons (BBranch (sing c) (sing (dataFieldScope c)) (ecTerm erhs)) (eaBranches rest))
             (absCons (abBranch (sing c) (sing (dataFieldScope c)) (ecAnn erhs)) (eaBrAnn rest))
             (GenArms.index-stuck red ne plan (ecCheck erhs) (eaGen rest))

@0 elabArms-index-match : ∀ {Γ : Context α} {d : NameData} {cs y} {c : NameDataCon d}
  {ps ix u} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
  (let con = sigCons sig d c
       r   = sing (dataFieldScope {d = d} c)) →
  ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False →
  I.Match (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) →
  ElaboratedCheck (branchCtx Γ con ps) rhs (branchReturnType Γ c con r ps rt) →
  ElaboratedArms Γ ps ix u rt bs →
  ElaboratedArms Γ ps ix u rt (BsCons (BBranch (sing c) r rhs) bs)
elabArms-index-match {c = c} red ne mt erhs rest =
  mkElabArms (BsCons (BBranch (sing c) (sing (dataFieldScope c)) (ecTerm erhs)) (eaBranches rest))
             (absCons (abBranch (sing c) (sing (dataFieldScope c)) (ecAnn erhs)) (eaBrAnn rest))
             (GenArms.index-match red ne mt (ecCheck erhs) (eaGen rest))

@0 elabArms-index-refine : ∀ {Γ : Context α} {d : NameData} {cs y β} {c : NameDataCon d}
  {ps ix u} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {Θ : Context β} {σ : (α ◂▸ dataFieldScope c) ⇒ β}
  {rhs rhs' : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
  (let con = sigCons sig d c
       r   = sing (dataFieldScope {d = d} c)) →
  ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False →
  V.Refine (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) Θ σ →
  AnnotatedTerm rhs rhs' →
  GenCheck Θ (subst σ rhs') (subst σ (branchReturnType Γ c con r ps rt)) →
  ElaboratedArms Γ ps ix u rt bs →
  ElaboratedArms Γ ps ix u rt (BsCons (BBranch (sing c) r rhs) bs)
elabArms-index-refine {c = c} {rhs' = rhs'} red ne ref annRhs chkRhs rest =
  mkElabArms (BsCons (BBranch (sing c) (sing (dataFieldScope c)) rhs') (eaBranches rest))
             (absCons (abBranch (sing c) (sing (dataFieldScope c)) annRhs) (eaBrAnn rest))
             (GenArms.index-refine red ne ref chkRhs (eaGen rest))

@0 elabArms-index-clash : ∀ {Γ : Context α} {d : NameData} {cs y β} {Θ : Context β}
  {c : NameDataCon d} {σ : (α ◂▸ dataFieldScope c) ⇒ β}
  {ps ix u} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {bs : Branches α d cs} →
  (let con = sigCons sig d c
       r   = sing (dataFieldScope {d = d} c)) →
  ReducesTo Γ u (TVar y) →
  V.Plan (branchCtx Γ con ps) (branchIndexEq Γ (sigData sig d) con r ps ix) Θ σ I.clashing →
  ElaboratedArms Γ ps ix u rt bs →
  ElaboratedArms Γ ps ix u rt (BsCons (BAbsurd (sing c) r) bs)
elabArms-index-clash {c = c} red plan rest =
  mkElabArms (BsCons (BAbsurd (sing c) (sing (dataFieldScope c))) (eaBranches rest))
             (absCons (abAbsurd (sing c) (sing (dataFieldScope c))) (eaBrAnn rest))
             (GenArms.index-clash red plan (eaGen rest))

@0 elabArms-selected : ∀ {Γ : Context α} {d : NameData} {cs} {c : NameDataCon d} {args}
  {ps ix u} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {rhs rhs' : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
  ReducesTo Γ u (TDataCon c args) →
  AnnotatedTerm rhs rhs' →
  GenCheck Γ (subst (extSubst (idSubst (singScope Γ)) args) rhs') (caseReturnType Γ u ix rt) →
  ElaboratedArms Γ ps ix u rt bs →
  ElaboratedArms Γ ps ix u rt (BsCons (BBranch (sing c) (sing (dataFieldScope c)) rhs) bs)
elabArms-selected {c = c} {rhs' = rhs'} red annRhs chkRhs rest =
  mkElabArms (BsCons (BBranch (sing c) (sing (dataFieldScope c)) rhs') (eaBranches rest))
             (absCons (abBranch (sing c) (sing (dataFieldScope c)) annRhs) (eaBrAnn rest))
             (GenArms.selected red chkRhs (eaGen rest))

@0 elabArms-excluded : ∀ {Γ : Context α} {d : NameData} {cs} {c k : NameDataCon d} {args}
  {ps ix u} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {bs : Branches α d cs} →
  ReducesTo Γ u (TDataCon k args) → (k ≡ c → ⊥) →
  ElaboratedArms Γ ps ix u rt bs →
  ElaboratedArms Γ ps ix u rt (BsCons (BAbsurd (sing c) (sing (dataFieldScope c))) bs)
elabArms-excluded {c = c} red neq rest =
  mkElabArms (BsCons (BAbsurd (sing c) (sing (dataFieldScope c))) (eaBranches rest))
             (absCons (abAbsurd (sing c) (sing (dataFieldScope c))) (eaBrAnn rest))
             (GenArms.excluded red neq (eaGen rest))

-- =========================================================================
-- 3. General Case Elaboration (synthesizing & check-only scrutinees)
-- =========================================================================

@0 elaborate-case-from-synth : ∀ {Γ : Context α} {@0 x : Name} (d : NameData)
  {u s t ps ix} {bs : Branches α d (AllNameCon d)}
  {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
  (let dt = sigData sig d
       ds = instDataSort dt ps) →
  (esu : ElaboratedSynth Γ u (El s t)) →
  ReducesTo Γ t (TData d ps ix) →
  propElimOk ds (typeSort rt) bs ≡ True →
  GenCheck Γ (TData d ps ix) (sortType ds) →
  LC.SortPath Γ s ds →
  GenForm (caseMotiveCtx Γ d dt (sing (dataIxScope d)) ps x) rt →
  ElaboratedArms Γ ps ix (esTerm esu) rt bs →
  ElaboratedSynth Γ (TCase {x = x} d (sing (dataIxScope d)) u bs rt)
                    (caseReturnType Γ (esTerm esu) ix rt)
elaborate-case-from-synth {Γ = Γ} d {ps = ps} {rt = rt} esu red pok formData sp formMotive earms =
  let dt   = sigData sig d
      ds   = instDataSort dt ps
      pok' = trans (propElimOk-annotated ds (typeSort rt) (eaBrAnn earms)) pok
  in mkElabSynth (TCase d (sing (dataIxScope d)) (esTerm esu) (eaBranches earms) rt)
                 (atCase d (sing (dataIxScope d)) (esAnn esu) (eaBrAnn earms) (annType-refl rt))
                 (GenSynth.split (esSynth esu) red pok' formData sp formMotive (eaGen earms))

-- Automatically annotates a check-only scrutinee `u` (e.g., `TDataCon c args`)
-- into `TAnn u' (El s t)` so `inferCaseF` succeeds!
@0 elaborate-case-from-check : ∀ {Γ : Context α} {@0 x : Name} (d : NameData)
  {u s t ps ix} {bs : Branches α d (AllNameCon d)}
  {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
  (let dt = sigData sig d
       ds = instDataSort dt ps) →
  (ecu : ElaboratedCheck Γ u (El s t)) →
  GenForm Γ (El s t) → GenLevel Γ s →
  ReducesTo Γ t (TData d ps ix) →
  propElimOk ds (typeSort rt) bs ≡ True →
  GenCheck Γ (TData d ps ix) (sortType ds) →
  LC.SortPath Γ s ds →
  GenForm (caseMotiveCtx Γ d dt (sing (dataIxScope d)) ps x) rt →
  ElaboratedArms Γ ps ix (TAnn (ecTerm ecu) (El s t)) rt bs →
  ElaboratedSynth Γ (TCase {x = x} d (sing (dataIxScope d)) u bs rt)
                    (caseReturnType Γ (TAnn (ecTerm ecu) (El s t)) ix rt)
elaborate-case-from-check d ecu formT levT red pok formData sp formMotive earms =
  elaborate-case-from-synth d (elabCheck-to-synth ecu formT levT) red pok formData sp formMotive earms
