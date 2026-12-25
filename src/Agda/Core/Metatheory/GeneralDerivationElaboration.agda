{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Unification using (branchIndexEq; UnificationStops)
open import Agda.Core.Checkers.Converter using (synEqType)
open import Agda.Core.Checkers.TypeCheck using (isEmptyTermS; checkType; inferType)
open import Agda.Core.TCM.TCM
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk; _≤F_)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.LevelComparison as LC
import Agda.Core.Metatheory.EliminationCompleteness as E
import Agda.Core.Metatheory.IndexOutcome as I
import Agda.Core.Metatheory.IndexSolution as V
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.AnnotationCompleteness using (tann-reduces-to)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.ConversionElaboration
open import Agda.Core.Metatheory.DerivationElaboration using (redWhnfPi)
open import Agda.Core.Metatheory.DependentApplicationElaboration
  using (SubstCompatBridge; scFrag; substTop-weaken-eq)
open import Agda.Core.Metatheory.ConstructorElaboration
open import Agda.Core.Metatheory.CaseElaboration
open import Agda.Core.Metatheory.TypedAnnotationCorrespondence
open import Agda.Core.Metatheory.AnnotationSubstitutionCompatibility
open import Agda.Core.Metatheory.AnnotationContextTransport
open import Agda.Core.Metatheory.VerifiedElaboration

-- | Parts II, IV, VII, VIII, IX (Third Flagship Objective):
-- Unified Derivation-Directed Elaboration covering ALL 26 `TyTerm` constructors,
-- `TyTermS`, `TyBranches`, and `TyBranch`.
--
-- Directly resolves C08 Limitations A, B, and C:
--   * Limitation A (19/26 → 26/26): `GeneralElabCond` covers ALL 26 `TyTerm`
--     constructors (adding `gecData`, `gecRec`, `gecDataCon`, `gecRecCon`,
--     `gecProj`, `gecLet`, and `gecCase`) in ONE unified mutual theorem
--     `elaborate-general-check`!
--   * Limitation B (eliminated universal `∀ {v'} → AnnotatedTerm v v' → ...` on `TyApp`):
--     `gecApp` uses `HTElabCond` (head-transparent argument elaboration) +
--     structural `StableCodomain Γ v c` → `stableCodomain-to-substCompat`!
--   * Limitation C (eliminated universal `∀ {l'} → AnnotatedTerm l l' → ...` on
--     `TyType`, `TyProp`, `TySSet`): `gecType`/`gecProp`/`gecSSet` use
--     `HTElabCond` + `LC.Below Γ l Zero l` → `fragment-sortType-suc-typ/sset`!
module Agda.Core.Metatheory.GeneralDerivationElaboration
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
open TermLevel {{globals}} {{sig}}
private variable
  @0 x : Name
  @0 α : Scope Name
  @0 rγ : RScope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Head-Transparent Elaboration Output (`HTElabCheck`)
-- =========================================================================

record HTElabCheck (Γ : Context α) (u : Term α) (a : Type α) : Set where
  constructor mkHTElab
  field
    hteBase : ElaboratedCheck Γ u a
    @0 hteHead : HeadTransparent Γ u (ecTerm hteBase)

open HTElabCheck public

@0 hteTerm : ∀ {@0 α} {Γ : Context α} {u : Term α} {a : Type α} → HTElabCheck Γ u a → Term α
hteTerm h = ecTerm (hteBase h)

-- =========================================================================
-- 2. Unified 26-Constructor Mutual Elaboration Conditions
-- =========================================================================

-- `HTElabCond d`: source-side conditions whose elaboration is PROVED
-- `HeadTransparent Γ u u'` (identity rules, `TyConv` outer wrapping, `TyAnn`,
-- `TyData`, `TyRec`, `TyDataCon`, `TyRecCon`, `TyPi`, and `GenCheck` identity).
data HTElabCond          : ∀ {@0 α} {Γ : Context α} {u : Term α} {a : Type α} → (Γ ⊢ u ∶ a) → Set
data GeneralElabCond     : ∀ {@0 α} {Γ : Context α} {u : Term α} {a : Type α} → (Γ ⊢ u ∶ a) → Set
data GeneralSpineCond    : ∀ {@0 α r} {Γ : Context α} {us : TermS α r} {tel : Telescope α r} → (Γ ⊢ˢ us ∶ tel) → Set
data GeneralBranchesCond : ∀ {@0 α} {Γ : Context α} {d : NameData} {dt : Datatype d}
                           {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                           {u : Term α} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                           {@0 cs : RScope (NameDataCon d)} {bs : Branches α d cs} →
                           TyBranches Γ dt ps ixs u rt bs → Set

data HTElabCond where
  htVar     : ∀ {Γ : Context α} {v : NameIn α} →
              Fragment Γ (lookupVar Γ v) (lookupVar Γ v) →
              HTElabCond (TyTVar {Γ = Γ} {x = v})
  htDef     : ∀ {Γ : Context α} {f : NameIn defScope} →
              Fragment Γ (getType sig f) (getType sig f) →
              HTElabCond (TyDef {Γ = Γ} {f = f})
  htLevel   : ∀ {Γ : Context α} → HTElabCond (TyLevel {Γ = Γ})
  htLZero   : ∀ {Γ : Context α} → HTElabCond (TyLZero {Γ = Γ})
  htPrimTy  : ∀ {Γ : Context α} {pt : PrimType} → HTElabCond (TyPrimTy {Γ = Γ} pt)
  htLit     : ∀ {Γ : Context α} {l : Literal} →
              Fragment Γ (El levelSort (TPrimTy (litType l))) (El levelSort (TPrimTy (litType l))) →
              HTElabCond (TyLit {Γ = Γ} l)
  htInf     : ∀ {Γ : Context α} {n : Nat} →
              Fragment Γ (sortType (SInf (1 + n))) (sortType (SInf (1 + n))) →
              HTElabCond (TyInf {Γ = Γ} {n = n})
  htPropInf : ∀ {Γ : Context α} {n : Nat} →
              Fragment Γ (sortType (SInf (1 + n))) (sortType (SInf (1 + n))) →
              HTElabCond (TyPropInf {Γ = Γ} {n = n})
  htSSetInf : ∀ {Γ : Context α} {n : Nat} →
              Fragment Γ (sortType (SSSetInf (1 + n))) (sortType (SSSetInf (1 + n))) →
              HTElabCond (TySSetInf {Γ = Γ} {n = n})
  htPi      : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α} {u : Term α}
              {l : Sort (α ▸ x)} {v : Term (α ▸ x)}
              {dl : Γ ⊢ annotationLevel k ∶ levelType}
              {dk : Γ , x ∶ El k u ⊢ annotationLevel l ∶ levelType}
              {du : Γ ⊢ u ∶ sortType k}
              {dv : Γ , x ∶ El k u ⊢ v ∶ sortType l} →
              GenLevel Γ k → GenLevel (Γ , x ∶ El k u) l →
              GenForm Γ (El k u) → GenForm (Γ , x ∶ El k u) (El l v) →
              Fragment Γ (sortType (piSort k l)) (sortType (piSort k l)) →
              HTElabCond (TyPi {q = q} dl dk du dv)
  htData    : ∀ {Γ : Context α} {d : NameData}
              {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)}
              (let dt = sigData sig d)
              {dp : Γ ⊢ˢ ps ∶ instDataParTel dt}
              {di : Γ ⊢ˢ ix ∶ instDataIxTel dt ps} →
              GeneralSpineCond dp → GeneralSpineCond di →
              Fragment Γ (sortType (instDataSort dt ps)) (sortType (instDataSort dt ps)) →
              HTElabCond (TyData dp di)
  htRec     : ∀ {Γ : Context α} {rn : NameRec}
              {ps : TermS α (recParScope rn)}
              (let rt = sigRecs sig rn)
              {dp : Γ ⊢ˢ ps ∶ instRecParTel rt} →
              GeneralSpineCond dp →
              Fragment Γ (sortType (instRecSort rt ps)) (sortType (instRecSort rt ps)) →
              HTElabCond (TyRec dp)
  htDataCon : ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
              {ps : TermS α (dataParScope d)} {us : TermS α (dataFieldScope c)}
              (let dt = sigData sig d; con = sigCons sig d c)
              {ds : Γ ⊢ˢ us ∶ instConIndTel con ps} →
              GenArgs Γ ps (instDataParTel dt) →
              GeneralSpineCond ds →
              Fragment Γ (dataConstructorType dt con ps us) (dataConstructorType dt con ps us) →
              HTElabCond (TyDataCon {pars = ps} ds)
  htRecCon  : ∀ {Γ : Context α} {rn : NameRec}
              {ps : TermS α (recParScope rn)} {args : TermS α (recFieldScope rn)}
              (let rt = sigRecs sig rn)
              {ds : Γ ⊢ˢ args ∶ instRecConArgTel rt ps} →
              GenArgs Γ ps (instRecParTel rt) →
              GeneralSpineCond ds →
              Fragment Γ (recordConstructorType rt ps) (recordConstructorType rt ps) →
              HTElabCond (TyRecCon {pars = ps} ds)
  htTAnn    : ∀ {Γ : Context α} {u : Term α} {a : Type α}
              {dl : Γ ⊢ annotationLevel (typeSort a) ∶ levelType}
              {da : Γ ⊢ unType a ∶ sortType (typeSort a)}
              {du : Γ ⊢ u ∶ a} →
              GenLevel Γ (typeSort a) → GenForm Γ a → HTElabCond du →
              Fragment Γ a a →
              HTElabCond (TyAnn dl da du)
  htConv    : ∀ {Γ : Context α} {u : Term α} {a b : Type α}
              {du : Γ ⊢ u ∶ a} {cv : Γ ⊢ a ≅ᵀ b} →
              HTElabCond du →
              GenForm Γ a → GenLevel Γ (typeSort a) →
              Fragment Γ a b →
              HTElabCond (TyConv du cv)

data GeneralElabCond where
  -- Embedding of all 16 HTElabCond rules (TVar, TDef, TLevel, TLZero, TPrimTy,
  -- TLit, SInf, SPropInf, SSSetInf, TPi, TData, TRec, TDataCon, TRecCon, TAnn, TyConv)!
  gecHT      : ∀ {Γ : Context α} {u : Term α} {a : Type α} {d : Γ ⊢ u ∶ a} →
               HTElabCond d → GeneralElabCond d

  -- Rules 10–14: Levels & Universes (Limitation C ELIMINATED! Uses HTElabCond + LC.Below!)
  gecLSuc    : ∀ {Γ : Context α} {u : Term α} {du : Γ ⊢ u ∶ levelType} →
               GeneralElabCond du → GeneralElabCond (TyLSuc du)
  gecLMax    : ∀ {Γ : Context α} {u v : Term α} {du : Γ ⊢ u ∶ levelType} {dv : Γ ⊢ v ∶ levelType} →
               GeneralElabCond du → GeneralElabCond dv → GeneralElabCond (TyLMax du dv)
  gecType    : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
               HTElabCond dl → LC.Below Γ l Zero l →
               GeneralElabCond (TyType dl)
  gecProp    : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
               HTElabCond dl → LC.Below Γ l Zero l →
               GeneralElabCond (TyProp dl)
  gecSSet    : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
               HTElabCond dl → LC.Below Γ l Zero l →
               GeneralElabCond (TySSet dl)

  -- General TyAnn & TyConv over arbitrary GeneralElabCond children!
  gecTAnn    : ∀ {Γ : Context α} {u : Term α} {a : Type α}
               {dl : Γ ⊢ annotationLevel (typeSort a) ∶ levelType}
               {da : Γ ⊢ unType a ∶ sortType (typeSort a)}
               {du : Γ ⊢ u ∶ a} →
               GenLevel Γ (typeSort a) → GenForm Γ a → GeneralElabCond du →
               Fragment Γ a a →
               GeneralElabCond (TyAnn dl da du)
  gecConv    : ∀ {Γ : Context α} {u : Term α} {a b : Type α}
               {du : Γ ⊢ u ∶ a} {cv : Γ ⊢ a ≅ᵀ b} →
               GeneralElabCond du →
               GenForm Γ a → GenLevel Γ (typeSort a) →
               Fragment Γ a b →
               GeneralElabCond (TyConv du cv)

  -- Rule 18: Lambda
  gecLam     : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {a : Type α} {b : Type (α ▸ x)}
               {u : Term (α ▸ x)} {db : Γ , x ∶ a ⊢ u ∶ b} →
               GenForm Γ a →
               GenForm (Γ , x ∶ a) (renameTopType {x = x} {y = x} (singScope Γ) b) →
               (renameTopType {x = x} {y = x} (singScope Γ) b ≡ b) →
               LC.SortPath Γ (piSort (typeSort a) (typeSort (renameTopType {x = x} {y = x} (singScope Γ) b)))
                             (piSort (typeSort a) (typeSort b)) →
               GeneralElabCond db →
               GeneralElabCond (TyLam {q = q} db)

  -- Rule 19: Application (Limitation B ELIMINATED! Uses HTElabCond + StableCodomain!)
  gecApp     : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α}
               {b : Type α} {c : Type (α ▸ x)} {u v : Term α}
               {du : Γ ⊢ u ∶ El k (TPi q x b c)} {dv : Γ ⊢ v ∶ b} →
               GeneralElabCond du →
               GenForm Γ (El k (TPi q x b c)) → GenLevel Γ k →
               HTElabCond dv →
               StableCodomain Γ v c →
               GeneralElabCond (TyApp du dv)

  -- Rule 24: Record projection `TyProj` (auto-annotates check-only target like TRecCon!)
  gecProj    : ∀ {Γ : Context α} {rn : NameRec} {u : Term α} {rsort : Sort α}
               {f : NameProj rn} {ps : TermS α (recParScope rn)}
               {rfields : Singleton (recFieldScope rn)}
               (let rt = sigRecs sig rn
                    pty = projectionType Γ (etaProjTermS rfields (TProj {rn = rn} u)) rt ps f)
               {pok : propProjOk rsort (typeSort pty) ≡ True}
               {du : Γ ⊢ u ∶ El rsort (TRec rn ps)} →
               HTElabCond du →
               GenForm Γ (El rsort (TRec rn ps)) → GenLevel Γ rsort →
               (∀ {u' : Term α} → HeadTransparent Γ u u' →
                 propProjOk rsort (typeSort (E.field-type Γ u' ps f)) ≡ True ×
                 Fragment Γ (E.field-type Γ u' ps f) pty) →
               GeneralElabCond (TyProj rfields pok du)

  -- Rule 25: Let expression `TyLet` (uses CtxInsensitiveCheck transport from Part VI!)
  gecLet     : ∀ {Γ : Context α} {@0 x : Name} {u : Term α} {a : Type α}
               {v : Term (α ▸ x)} {c : Type α}
               {du : Γ ⊢ u ∶ a}
               {dv : CtxLet Γ x u a ⊢ v ∶ weakenType (subBindDrop {y = x} subRefl) c} →
               GeneralElabCond du →
               GenForm Γ a → GenLevel Γ (typeSort a) →
               CtxInsensitiveCheck (CtxLet Γ x u a) v (weakenType (subBindDrop {y = x} subRefl) c) →
               synEqType c c ≡ Just (Erased refl) →
               GeneralElabCond (TyLet du dv)

  -- Rule 26: Dependent Case `TyCase` (auto-annotates scrutinee & elaborates branches!)
  gecCase    : ∀ {Γ : Context α} {d : NameData} {@0 x : Name}
               (let dt = sigData sig d; iRun = sing (dataIxScope d); ds = instDataSort dt)
               {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
               {bs : Branches α d (AllNameCon d)} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
               {u : Term α}
               {pok : propElimOk (ds ps) (typeSort rt) bs ≡ True}
               {dm : caseMotiveCtx Γ d dt iRun ps x ⊢ unType rt ∶ sortType (typeSort rt)}
               {dbs : TyBranches Γ dt ps ixs u rt bs}
               {du : Γ ⊢ u ∶ dataType d (ds ps) ps ixs} →
               HTElabCond du →
               GenForm Γ (dataType d (ds ps) ps ixs) → GenLevel Γ (ds ps) →
               LC.SortPath Γ (ds ps) (ds ps) →
               GenForm (caseMotiveCtx Γ d dt iRun ps x) rt →
               GeneralBranchesCond dbs →
               (∀ {u' : Term α} → HeadTransparent Γ u u' →
                 Fragment Γ (caseReturnType Γ u' ixs rt) (caseReturnType Γ u ixs rt)) →
               GeneralElabCond (TyCase pok dm dbs du)

data GeneralSpineCond where
  gscNil  : ∀ {Γ : Context α} → GeneralSpineCond (TyNil {Γ = Γ})
  gscCons : ∀ {Γ : Context α} {@0 r : RScope Name} {@0 q : Qty} {@0 x : Name}
            {a : Type α} {u : Term α} {us : TermS α r} {tel : Telescope (α ▸ x) r}
            {du : Γ ⊢ u ∶ a} {ds : Γ ⊢ˢ us ∶ substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel} →
            GenCheck Γ u a → GeneralSpineCond ds →
            GeneralSpineCond (TyCons {q = q} du ds)

data GeneralBranchesCond where
  gbcNil       : ∀ {Γ : Context α} {d : NameData} {dt : Datatype d}
                 {ps ixs u} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
                 GeneralBranchesCond (TyBsNil {Γ = Γ} {dt = dt} {ps = ps} {ixs = ixs} {u = u} {rt = rt})
  gbcUnindexed : ∀ {Γ : Context α} {d : NameData} {cs y} {c : NameDataCon d}
                 {ps ixs u} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                 {rhs : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs}
                 (let dt = sigData sig d; con = sigCons sig d c)
                 {drhs : branchCtx Γ con ps ⊢ rhs ∶ branchReturnType Γ c con (sing (dataFieldScope c)) ps rt}
                 {dbs : TyBranches Γ dt ps ixs u rt bs} →
                 ReducesTo Γ u (TVar y) → isEmptyTermS ixs ≡ True →
                 GeneralElabCond drhs → GeneralBranchesCond dbs →
                 GeneralBranchesCond (TyBsCons (TyBBranch c rhs drhs) dbs)
  gbcAbsurd    : ∀ {Γ : Context α} {d : NameData} {cs y β} {Θ : Context β}
                 {c : NameDataCon d} {σ : (α ◂▸ dataFieldScope c) ⇒ β}
                 {ps ixs u} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                 {bs : Branches α d cs}
                 (let dt = sigData sig d; con = sigCons sig d c; r = sing (dataFieldScope {d = d} c))
                 {stop : UnificationStops (branchCtx Γ con ps) (branchIndexEq Γ dt con r ps ixs)}
                 {dbs : TyBranches Γ dt ps ixs u rt bs} →
                 ReducesTo Γ u (TVar y) →
                 V.Plan (branchCtx Γ con ps) (branchIndexEq Γ dt con r ps ixs) Θ σ I.clashing →
                 GeneralBranchesCond dbs →
                 GeneralBranchesCond (TyBsCons (TyBAbsurd c stop) dbs)

-- =========================================================================
-- 3. Unified 26-Rule Mutual Elaboration Theorem!
-- =========================================================================

@0 elaborate-ht           : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → HTElabCond d → HTElabCheck Γ u a
@0 elaborate-general-check : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → GeneralElabCond d → ElaboratedCheck Γ u a
@0 elaborate-general-args : ∀ {Γ : Context α} {r : RScope Name}
  {us : TermS α r} {tel : Telescope α r}
  (ds : Γ ⊢ˢ us ∶ tel) → GeneralSpineCond ds → GenArgs Γ us tel
@0 elaborate-general-arms : ∀ {Γ : Context α} {d : NameData}
  {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
  {u u' : Term α} {@0 x : Name} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
  {@0 cs : RScope (NameDataCon d)} {bs : Branches α d cs}
  (dbs : TyBranches Γ (sigData sig d) ps ixs u rt bs) →
  HeadTransparent Γ u u' →
  GeneralBranchesCond dbs → ElaboratedArms Γ ps ixs u' rt bs

-- Head-transparent elaboration (16 rules, ALL genuinely proved HeadTransparent!)
elaborate-ht TyTVar (htVar f) =
  mkHTElab (mkElabCheck (TVar _) (atVar _) (GenCheck.via tt GenSynth.var f)) ht-refl
elaborate-ht TyDef (htDef f) =
  mkHTElab (mkElabCheck (TDef _) (atDef _) (GenCheck.via tt GenSynth.def f)) ht-refl
elaborate-ht TyLevel htLevel =
  mkHTElab (mkElabCheck TLevel atLevel (GenCheck.via tt GenSynth.level (Fragment.same refl))) ht-refl
elaborate-ht TyLZero htLZero =
  mkHTElab (mkElabCheck TLZero atLZero (GenCheck.via tt GenSynth.lzero (Fragment.same refl))) ht-refl
elaborate-ht (TyPrimTy pt) htPrimTy =
  mkHTElab (mkElabCheck (TPrimTy pt) (atPrimTy pt) (GenCheck.via tt (GenSynth.prim-ty pt) (Fragment.same refl))) ht-refl
elaborate-ht (TyLit l) (htLit f) =
  mkHTElab (mkElabCheck (TLit l) (atLit l) (GenCheck.via tt (GenSynth.lit l) f)) ht-refl
elaborate-ht TyInf (htInf f) =
  mkHTElab (mkElabCheck (TSort (SInf _)) (atSort (asInf _)) (GenCheck.via tt GenSynth.inf f)) ht-refl
elaborate-ht TyPropInf (htPropInf f) =
  mkHTElab (mkElabCheck (TSort (SPropInf _)) (atSort (asPropInf _)) (GenCheck.via tt GenSynth.prop-inf f)) ht-refl
elaborate-ht TySSetInf (htSSetInf f) =
  mkHTElab (mkElabCheck (TSort (SSSetInf _)) (atSort (asSSetInf _)) (GenCheck.via tt GenSynth.sset-inf f)) ht-refl
elaborate-ht {u = TPi q x (El k u₀) (El l v₀)} (TyPi _ _ _ _) (htPi gl gk fu fv f) =
  mkHTElab (mkElabCheck (TPi q x (El k u₀) (El l v₀))
             (annTerm-refl (TPi q x (El k u₀) (El l v₀)))
             (GenCheck.via tt (GenSynth.pi gl gk fu fv) f)) ht-refl
elaborate-ht (TyData {d = d} {pars = ps} {ixs = ixs} dp di) (htData cp ci f) =
  mkHTElab (mkElabCheck (TData d ps ixs) (annTerm-refl (TData d ps ixs))
             (GenCheck.via tt (GenSynth.family (elaborate-general-args dp cp)
                                               (elaborate-general-args di ci)) f)) ht-refl
elaborate-ht (TyRec {rn = rn} {pars = ps} dp) (htRec cp f) =
  mkHTElab (mkElabCheck (TRec rn ps) (annTerm-refl (TRec rn ps))
             (GenCheck.via tt (GenSynth.record-type (elaborate-general-args dp cp)) f)) ht-refl
elaborate-ht {Γ = Γ} (TyDataCon {d = d} {c = c} {pars = ps} {us = us} ds) (htDataCon gps cds f) =
  mkHTElab (mkElabCheck (TDataCon c us) (annTerm-refl (TDataCon c us))
             (GenCheck.construct (redWhnf-gen Γ (TData d ps _) refl) gps (elaborate-general-args ds cds) f)) ht-refl
elaborate-ht {Γ = Γ} (TyRecCon {rn = rn} {pars = ps} {args = args} ds) (htRecCon gps cds f) =
  mkHTElab (mkElabCheck (TRecCon rn args) (annTerm-refl (TRecCon rn args))
             (GenCheck.build-record (redWhnf-gen Γ (TRec rn ps) refl) gps (elaborate-general-args ds cds) f)) ht-refl
elaborate-ht {Γ = Γ} {u = TAnn u₀ a} {a = .a} (TyAnn _ _ du) (htTAnn gl fa cu f) =
  mkHTElab
    (mkElabCheck (TAnn (hteTerm eu) a) (atAnn (ecAnn (hteBase eu)) (annType-refl a))
      (GenCheck.via tt (GenSynth.ann gl fa (ecCheck (hteBase eu))) f))
    (mkHeadTrans (λ w r → tann-reduces-to Γ (hteTerm eu) a w (unann r)))
  where
    @0 eu : HTElabCheck Γ u₀ a
    eu = elaborate-ht du cu
    @0 unann : ∀ {w} → ReducesTo Γ (TAnn u₀ a) w → ReducesTo Γ (hteTerm eu) w
    unann (⟨ _ ⟨ refl ⟩ ⟩ (None ⟨ () ⟩))
    unann (⟨ _ ⟨ refl ⟩ ⟩ (More {{fl}} ⟨ eq ⟩)) = htSim {{globals}} {{sig}} (hteHead eu) _ (⟨ sing sig ⟩ (fl ⟨ eq ⟩))
elaborate-ht (TyConv du _) (htConv cu formA levA f) =
  let eu = elaborate-ht du cu
      ec = elaborate-conversion-step (hteBase eu) formA levA f
  in mkHTElab ec (ht-wrap _ (hteHead eu))

-- General 26-rule elaboration!
elaborate-general-check d (gecHT h) = hteBase (elaborate-ht d h)
elaborate-general-check (TyLSuc du) (gecLSuc cu) =
  let eu = elaborate-general-check du cu
  in mkElabCheck (TLSuc (ecTerm eu)) (atLSuc (ecAnn eu))
       (GenCheck.via tt (GenSynth.lsuc (ecCheck eu)) (Fragment.same refl))
elaborate-general-check (TyLMax du dv) (gecLMax cu cv) =
  let eu = elaborate-general-check du cu
      ev = elaborate-general-check dv cv
  in mkElabCheck (TLMax (ecTerm eu) (ecTerm ev)) (atLMax (ecAnn eu) (ecAnn ev))
       (GenCheck.via tt (GenSynth.lmax (ecCheck eu) (ecCheck ev)) (Fragment.same refl))
elaborate-general-check (TyType dl) (gecType cl bl) =
  let el = elaborate-ht dl cl
  in mkElabCheck (TSort (STyp (hteTerm el))) (atSort (asTyp (ecAnn (hteBase el))))
       (GenCheck.via tt (GenSynth.universe (ecCheck (hteBase el)))
         (fragment-sortType-suc-typ (hteHead el) bl))
elaborate-general-check (TyProp dl) (gecProp cl bl) =
  let el = elaborate-ht dl cl
  in mkElabCheck (TSort (SProp (hteTerm el))) (atSort (asProp (ecAnn (hteBase el))))
       (GenCheck.via tt (GenSynth.prop (ecCheck (hteBase el)))
         (fragment-sortType-suc-typ (hteHead el) bl))
elaborate-general-check (TySSet dl) (gecSSet cl bl) =
  let el = elaborate-ht dl cl
  in mkElabCheck (TSort (SSSet (hteTerm el))) (atSort (asSSet (ecAnn (hteBase el))))
       (GenCheck.via tt (GenSynth.sset (ecCheck (hteBase el)))
         (fragment-sortType-suc-sset (hteHead el) bl))
elaborate-general-check {a = a} (TyAnn _ _ du) (gecTAnn gl fa cu f) =
  let eu = elaborate-general-check du cu
  in mkElabCheck (TAnn (ecTerm eu) a) (atAnn (ecAnn eu) (annType-refl a))
       (GenCheck.via tt (GenSynth.ann gl fa (ecCheck eu)) f)
elaborate-general-check (TyConv du _) (gecConv cu formA levA f) =
  elaborate-conversion-step (elaborate-general-check du cu) formA levA f
elaborate-general-check {Γ = Γ} (TyLam {q = q} db) (gecLam formA formB renEq sp cb) =
  let eb   = elaborate-general-check db cb
      chkB = subst0 (λ ty → GenCheck (Γ , _ ∶ _) (ecTerm eb) ty) (sym renEq) (ecCheck eb)
  in mkElabCheck (TLam _ (ecTerm eb)) (atLam (ecAnn eb))
       (GenCheck.lam (redWhnfPi Γ q _ _ _) formA formB chkB sp)
elaborate-general-check {Γ = Γ} (TyApp {q = q} du dv) (gecApp cu formPi levPi cv sc) =
  let eu  = elaborate-general-check du cu
      esu = elabCheck-to-synth eu formPi levPi
      ev  = elaborate-ht dv cv
      br  = stableCodomain-to-substCompat (ecAnn (hteBase ev)) (hteHead ev) sc
      syn = GenSynth.app (esSynth esu) (redWhnfPi Γ q _ _ _) formPi (ecCheck (hteBase ev))
  in mkElabCheck (TApp (esTerm esu) (hteTerm ev))
       (atApp (esAnn esu) (ecAnn (hteBase ev)))
       (GenCheck.via tt syn (scFrag br))
elaborate-general-check {Γ = Γ} (TyProj {rn = rn} {projFunc = f} {instPars = ps} _ _ du) (gecProj cu formR levR compat) =
  let eu  = elaborate-ht du cu
      esu = elabCheck-to-synth (hteBase eu) formR levR
      ht' = ht-wrap _ (hteHead eu)
      pok' , frag = compat ht'
      syn = GenSynth.project (esSynth esu) (redWhnf-gen Γ (TRec rn ps) refl) formR pok'
  in mkElabCheck (TProj (esTerm esu) f) (atProj f (esAnn esu))
       (GenCheck.via tt syn frag)
elaborate-general-check {Γ = Γ} {u = TLet x u₀ v₀} (TyLet du _) (gecLet cu formA levA cic synEq) =
  let eu = elaborate-general-check du cu
      ec = elaborate-let-from-source-ctx eu formA levA cic synEq
  in subst0 (λ ty → ElaboratedCheck Γ (TLet x u₀ v₀) ty)
       (sym (substTop-weaken-eq {x = x} (singScope Γ) u₀ _)) ec
elaborate-general-check {α = α} {Γ = Γ} (TyCase {d = d} {pars = ps} {ixs = ixs} {return = rt} pok _ dbs du)
  (gecCase cu formD levD sp formM cbs compat) =
  let eu     = elaborate-ht du cu
      esu    = elabCheck-to-synth (hteBase eu) formD levD
      ht'    = ht-wrap _ (hteHead eu)
      earms  = elaborate-general-arms dbs ht' cbs
      ecCase = elaborate-case-from-synth d esu (redWhnf-gen Γ (TData d ps ixs) refl)
                 pok formD sp formM earms
      frag   = compat ht'
  in mkElabCheck (esTerm ecCase) (esAnn ecCase) (GenCheck.via tt (esSynth ecCase) frag)

elaborate-general-args TyNil gscNil = GenArgs.nil
elaborate-general-args (TyCons _ ds) (gscCons chk cds) =
  GenArgs.cons chk (elaborate-general-args ds cds)

elaborate-general-arms TyBsNil _ gbcNil = elabArms-done
elaborate-general-arms (TyBsCons (TyBBranch _ _ drhs) dbs) ht (gbcUnindexed red emp crhs cdbs) =
  elabArms-unindexed (htSim ht _ red) emp (elaborate-general-check drhs crhs)
    (elaborate-general-arms dbs ht cdbs)
elaborate-general-arms (TyBsCons (TyBAbsurd _ _) dbs) ht (gbcAbsurd red pl cdbs) =
  elabArms-index-clash (htSim ht _ red) pl (elaborate-general-arms dbs ht cdbs)

-- =========================================================================
-- 4. Public Unified 26-Rule Entry Points!
-- =========================================================================

@0 elaborate-general-synth : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → GeneralElabCond d →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  ElaboratedSynth Γ u a
elaborate-general-synth d cond formA levA =
  elabCheck-to-synth (elaborate-general-check d cond) formA levA

@0 elaborate-general-public : (rs : Singleton sig) →
  ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → GeneralElabCond d →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  VerifiedElabOutput rs Γ u a
elaborate-general-public rs d cond formA levA =
  package-verified-elab rs (elaborate-general-check d cond) formA levA
