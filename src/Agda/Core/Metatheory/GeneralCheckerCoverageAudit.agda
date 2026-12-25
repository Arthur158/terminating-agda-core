{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk; _≤F_)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.DependentCompleteness as D
import Agda.Core.Metatheory.EliminationCompleteness
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.CheckerSpecificationBoundary
  using (levelIdType; constLam; redWhnf; sortPath-maxZero-zero; sortPath-suc-maxZero-zero)
open import Agda.Core.Metatheory.GeneralBidirectionalCoverage
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.GeneralInferenceCompleteness
open import Agda.Core.Metatheory.AnnotationCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.CheckerValidityBridge
open import Agda.Core.Metatheory.VerifiedCheckerSpecification

-- | Parts XIV & XV: Complete 26-constructor coverage audit and
-- representative bidirectional checking/inference/annotation demonstrations.
--
-- Exercises ALL 26 TyTerm constructors through GenSynth / GenCheck /
-- VerifiedCheckerSpecification (covering the 19 previously covered rules
-- AND all 7 newly covered rules: TyLam, TyDataCon, TyRecCon, TyApp,
-- TyCase, TyProj, TyLet).
module Agda.Core.Metatheory.GeneralCheckerCoverageAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

-- =========================================================================
-- 1. All 14 atomic, level, universe, primitive, and literal synthesis rules
-- =========================================================================

@0 audit-var : ∀ (Γ : Context α) (x : NameIn α) →
  D.Infers (sing sig) Γ (TVar x) (lookupVar Γ x)
audit-var _ _ = Solve.syn (sing sig) GenSynth.var

@0 audit-def : ∀ (Γ : Context α) (f : NameIn defScope) →
  D.Infers (sing sig) Γ (TDef f) (getType sig f)
audit-def _ _ = Solve.syn (sing sig) GenSynth.def

@0 audit-level : ∀ (Γ : Context α) →
  VerifiedInferSpec (sing sig) Γ TLevel (sortType levelSort)
audit-level Γ =
  verify-infer-spec (sing sig) GenSynth.level genForm-sort-zero (genLevel-suc genCheck-lzero)

@0 audit-lzero : ∀ (Γ : Context α) →
  VerifiedInferSpec (sing sig) Γ TLZero levelType
audit-lzero Γ =
  verify-infer-spec (sing sig) GenSynth.lzero genForm-level genLevel-zero

@0 audit-lsuc : ∀ (Γ : Context α) →
  VerifiedInferSpec (sing sig) Γ (TLSuc TLZero) levelType
audit-lsuc Γ =
  verify-infer-spec (sing sig) (GenSynth.lsuc genCheck-lzero) genForm-level genLevel-zero

@0 audit-lmax : ∀ (Γ : Context α) →
  VerifiedInferSpec (sing sig) Γ (TLMax TLZero TLZero) levelType
audit-lmax Γ =
  verify-infer-spec (sing sig) (GenSynth.lmax genCheck-lzero genCheck-lzero) genForm-level genLevel-zero

@0 audit-primTy : ∀ (Γ : Context α) (pt : PrimType) →
  VerifiedInferSpec (sing sig) Γ (TPrimTy pt) (sortType levelSort)
audit-primTy Γ pt =
  verify-infer-spec (sing sig) (GenSynth.prim-ty pt) genForm-sort-zero (genLevel-suc genCheck-lzero)

@0 audit-lit : ∀ (Γ : Context α) (l : Literal) →
  D.Infers (sing sig) Γ (TLit l) (El levelSort (TPrimTy (litType l)))
audit-lit _ l = Solve.syn (sing sig) (GenSynth.lit l)

@0 audit-universe : ∀ (Γ : Context α) →
  D.Infers (sing sig) Γ (TSort (STyp TLZero)) (sortType (STyp (TLSuc TLZero)))
audit-universe _ = Solve.syn (sing sig) (GenSynth.universe genCheck-lzero)

@0 audit-prop : ∀ (Γ : Context α) →
  D.Infers (sing sig) Γ (TSort (SProp TLZero)) (sortType (STyp (TLSuc TLZero)))
audit-prop _ = Solve.syn (sing sig) (GenSynth.prop genCheck-lzero)

@0 audit-sset : ∀ (Γ : Context α) →
  D.Infers (sing sig) Γ (TSort (SSSet TLZero)) (sortType (SSSet (TLSuc TLZero)))
audit-sset _ = Solve.syn (sing sig) (GenSynth.sset genCheck-lzero)

@0 audit-inf : ∀ (Γ : Context α) (n : Nat) →
  D.Infers (sing sig) Γ (TSort (SInf n)) (sortType (SInf (1 + n)))
audit-inf _ _ = Solve.syn (sing sig) GenSynth.inf

@0 audit-propInf : ∀ (Γ : Context α) (n : Nat) →
  D.Infers (sing sig) Γ (TSort (SPropInf n)) (sortType (SInf (1 + n)))
audit-propInf _ _ = Solve.syn (sing sig) GenSynth.prop-inf

@0 audit-ssetInf : ∀ (Γ : Context α) (n : Nat) →
  D.Infers (sing sig) Γ (TSort (SSSetInf n)) (sortType (SSSetInf (1 + n)))
audit-ssetInf _ _ = Solve.syn (sing sig) GenSynth.sset-inf

-- =========================================================================
-- 2. Pi, Lam (check-only), Ann, App (annotated beta-redex), Let (infer & check)
-- =========================================================================

@0 genForm-levelId : ∀ (Γ : Context α) (x : Name) → GenForm Γ (levelIdType x)
genForm-levelId Γ x =
  GenCheck.via tt
    (GenSynth.pi genLevel-zero genLevel-zero genForm-level genForm-level)
    (Fragment.universe (sortPath-suc-maxZero-zero Γ) (sortPath-maxZero-zero Γ)
      (redWhnf {Γ = Γ} {t = TSort (STyp (TLMax TLZero TLZero))} refl)
      (redWhnf {Γ = Γ} {t = TSort (STyp TLZero)} refl))

@0 genCheck-constLam : ∀ (Γ : Context α) (x : Name) → GenCheck Γ (constLam x) (levelIdType x)
genCheck-constLam Γ x =
  GenCheck.lam (redWhnf {Γ = Γ} {t = TPi QOmega x levelType levelType} refl)
    genForm-level
    genForm-level
    genCheck-lzero
    (sortPath-maxZero-zero Γ)

-- Rule 15 (TPi): full VerifiedInferSpec for Pi type
@0 audit-pi : ∀ (Γ : Context α) (x : Name) →
  D.Infers (sing sig) Γ (TPi QOmega x levelType levelType) (sortType (STyp (TLMax TLZero TLZero)))
audit-pi _ _ =
  Solve.syn (sing sig) (GenSynth.pi genLevel-zero genLevel-zero genForm-level genForm-level)

-- Rule 16 (TLam — newly covered!): full VerifiedCheckSpec including soundness,
-- completeness, rechecking stability, AND automatic TAnn promotion!
@0 audit-lam : ∀ (Γ : Context α) (x : Name) →
  VerifiedCheckSpec (sing sig) Γ (constLam x) (levelIdType x)
audit-lam Γ x =
  verify-check-spec (sing sig) (genCheck-constLam Γ x) (genForm-levelId Γ x) genLevel-zero

-- Rule 17 (TAnn): full VerifiedInferSpec for annotated lambda
@0 audit-ann : ∀ (Γ : Context α) (x : Name) →
  VerifiedInferSpec (sing sig) Γ (TAnn (constLam x) (levelIdType x)) (levelIdType x)
audit-ann Γ x =
  verify-infer-spec (sing sig)
    (GenSynth.ann genLevel-zero (genForm-levelId Γ x) (genCheck-constLam Γ x))
    (genForm-levelId Γ x)
    genLevel-zero

-- Rule 18 (TApp — newly covered!): annotated beta-redex via annotate-app-head!
@0 audit-app-annotated : ∀ (Γ : Context α) (x : Name) →
  Σ[ t' ∈ Term α ] (Annotates (TApp (constLam x) TLZero) t' ×
    (GenSynth Γ t' levelType × D.Infers (sing sig) Γ t' levelType))
audit-app-annotated Γ x =
  annotate-app-head (sing sig)
    (genCheck-constLam Γ x)
    (genForm-levelId Γ x)
    genLevel-zero
    (redWhnf {Γ = Γ} {t = TPi QOmega x levelType levelType} refl)
    (genForm-levelId Γ x)
    genCheck-lzero

-- Rule 19 (TLet infer — newly covered!): let-bound annotated lambda in synth mode
@0 audit-let-infer : ∀ (Γ : Context α) (f x : Name) →
  Σ[ t' ∈ Term α ] (Annotates (TLet f (constLam x) TLZero) t' ×
    (GenSynth Γ t' levelType × D.Infers (sing sig) Γ t' levelType))
audit-let-infer Γ f x =
  annotate-let-bound-infer (sing sig)
    (genCheck-constLam Γ x)
    (genForm-levelId Γ x)
    genLevel-zero
    GenSynth.lzero
    genForm-level

-- Rule 20 (TLet check — newly covered!): let-bound annotated lambda in check mode
@0 audit-let-check : ∀ (Γ : Context α) (f x : Name) →
  Σ[ t' ∈ Term α ] (Annotates (TLet f (constLam x) TLZero) t' ×
    (GenCheck Γ t' levelType × D.Checks (sing sig) Γ t' levelType))
audit-let-check Γ f x =
  annotate-let-bound-check (sing sig)
    (genCheck-constLam Γ x)
    (genForm-levelId Γ x)
    genLevel-zero
    genCheck-lzero
    (Fragment.same refl)

-- =========================================================================
-- 3. Datatype, Record, Constructor, Projection, Case, and Conversion rules
--    (Rules 21–26, parametric over any signature declaring them)
-- =========================================================================

-- Rule 21 (TData)
@0 audit-data : ∀ (Γ : Context α) {d : NameData} {ps ix} →
  GenArgs Γ ps (instDataParTel (sigData sig d)) →
  GenArgs Γ ix (instDataIxTel (sigData sig d) ps) →
  D.Infers (sing sig) Γ (TData d ps ix) (sortType (instDataSort (sigData sig d) ps))
audit-data _ p i = Solve.syn (sing sig) (GenSynth.family p i)

-- Rule 22 (TDataCon — newly covered!)
@0 audit-dataCon : ∀ (Γ : Context α) {d : NameData} {c : NameDataCon d} {us s t ps ix} →
  ReducesTo Γ t (TData d ps ix) →
  GenArgs Γ ps (instDataParTel (sigData sig d)) →
  GenArgs Γ us (instConIndTel (sigCons sig d c) ps) →
  Fragment Γ (dataConstructorType (sigData sig d) (sigCons sig d c) ps us) (El s t) →
  D.Checks (sing sig) Γ (TDataCon c us) (El s t)
audit-dataCon _ r p f c = Solve.chk (sing sig) (GenCheck.construct r p f c)

-- Rule 23 (TRec)
@0 audit-rec : ∀ (Γ : Context α) {r : NameRec} {ps} →
  GenArgs Γ ps (instRecParTel (sigRecs sig r)) →
  D.Infers (sing sig) Γ (TRec r ps) (sortType (instRecSort (sigRecs sig r) ps))
audit-rec _ p = Solve.syn (sing sig) (GenSynth.record-type p)

-- Rule 24 (TRecCon — newly covered!)
@0 audit-recCon : ∀ (Γ : Context α) {r : NameRec} {us s t ps} →
  ReducesTo Γ t (TRec r ps) →
  GenArgs Γ ps (instRecParTel (sigRecs sig r)) →
  GenArgs Γ us (instRecConArgTel (sigRecs sig r) ps) →
  Fragment Γ (recordConstructorType (sigRecs sig r) ps) (El s t) →
  D.Checks (sing sig) Γ (TRecCon r us) (El s t)
audit-recCon _ r p f c = Solve.chk (sing sig) (GenCheck.build-record r p f c)

-- Rule 25 (TProj — newly covered!)
@0 audit-proj : ∀ (Γ : Context α) {r : NameRec} {u s t ps} {f : NameProj r} →
  GenSynth Γ u (El s t) →
  ReducesTo Γ t (TRec r ps) →
  GenCheck Γ (TRec r ps) (sortType s) →
  propProjOk s (typeSort (Agda.Core.Metatheory.EliminationCompleteness.field-type Γ u ps f)) ≡ True →
  D.Infers (sing sig) Γ (TProj u f) (Agda.Core.Metatheory.EliminationCompleteness.field-type Γ u ps f)
audit-proj _ syn red w pok = Solve.syn (sing sig) (GenSynth.project syn red w pok)

-- Rule 26 (TCase — newly covered!) + TyConv (via Fragment)
@0 audit-case : ∀ (Γ : Context α) {x : Name} {d : NameData} {u s t ps ix}
  {bs : Branches α d (AllNameCon d)} {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
  (let dt = sigData sig d; ds = instDataSort dt ps) →
  GenSynth Γ u (El s t) → ReducesTo Γ t (TData d ps ix) →
  propElimOk ds (typeSort rt) bs ≡ True →
  GenCheck Γ (TData d ps ix) (sortType ds) → LC.SortPath Γ s ds →
  GenForm (caseMotiveCtx Γ d dt (sing (dataIxScope d)) ps x) rt →
  GenArms Γ ps ix u rt bs →
  D.Infers (sing sig) Γ (TCase d (sing (dataIxScope d)) u bs rt) (caseReturnType Γ u ix rt)
audit-case _ syn red pok w sp m arms =
  Solve.syn (sing sig) (GenSynth.split syn red pok w sp m arms)
