{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Checkers.Converter using (synEqType)
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.LevelComparison as LC
import Agda.Core.Metatheory.EliminationCompleteness as E
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.ConversionElaboration
open import Agda.Core.Metatheory.DependentApplicationElaboration using (substTop-weaken-eq; scFrag)
open import Agda.Core.Metatheory.AnnotationDiscovery
open import Agda.Core.Metatheory.TypedAnnotationCorrespondence
open import Agda.Core.Metatheory.AnnotationSubstitutionCompatibility
open import Agda.Core.Metatheory.AnnotationContextTransport
open import Agda.Core.Metatheory.GeneralDerivationElaboration

-- | Part XII: Constructive AnnotationPlan Generation (Level P1).
--
-- Resolves C08 Limitation E (Level P1): instead of requiring the caller to
-- hand-write an `AnnotationPlan` and prove `ValidAnnotationPlan`, we
-- CONSTRUCTIVELY generate `p : AnnotationPlan {α = α}` directly from
-- declarative typing derivations (`Γ ⊢ u ∶ a`) and prove:
--   1. `ValidAnnotationPlan Γ p u a` (i.e., `GenCheck Γ (applyPlan p u) a`)
--   2. `AnnotatedTerm u (applyPlan p u)`
--   3. `stripTerm (applyPlan p u) ≡ stripTerm u`
--   4. `EventuallyOk rs (λ _ → checkType Γ (applyPlan p u) a)`
module Agda.Core.Metatheory.AnnotationPlanConstruction
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α : Scope Name

-- =========================================================================
-- 1. Plan-producing elaboration records
-- =========================================================================

record PlanElabCheck (Γ : Context α) (u : Term α) (a : Type α) : Set where
  constructor mkPlanElab
  field
    pecPlan     : AnnotationPlan {α = α}
    @0 pecValid : ValidAnnotationPlan Γ pecPlan u a

open PlanElabCheck public

record PlanHTElab (Γ : Context α) (u : Term α) (a : Type α) : Set where
  constructor mkPlanHT
  field
    phtBase    : PlanElabCheck Γ u a
    @0 phtHead : HeadTransparent Γ u (applyPlan (pecPlan phtBase) u)

open PlanHTElab public

@0 planElab-to-elabCheck : ∀ {Γ : Context α} {u : Term α} {a : Type α} →
  PlanElabCheck Γ u a → ElaboratedCheck Γ u a
planElab-to-elabCheck pe = validPlan-to-elaboratedCheck (pecPlan pe) (pecValid pe)

@0 planElab-public : (rs : Singleton sig) →
  ∀ {Γ : Context α} {u : Term α} {a : Type α} →
  (pe : PlanElabCheck Γ u a) →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  EventuallyOk rs (λ _ → checkType Γ (applyPlan (pecPlan pe) u) a)
planElab-public rs pe formA levA =
  elabCheck-public rs (planElab-to-elabCheck pe) formA levA

-- =========================================================================
-- 2. Inductive conditions for constructive AnnotationPlan generation
-- =========================================================================

data PlanHTCond : ∀ {Γ : Context α} {u : Term α} {a : Type α} → (Γ ⊢ u ∶ a) → Set
data PlanCond   : ∀ {Γ : Context α} {u : Term α} {a : Type α} → (Γ ⊢ u ∶ a) → Set

data PlanHTCond where
  phtVar     : ∀ {Γ : Context α} {v : NameIn α} →
               Fragment Γ (lookupVar Γ v) (lookupVar Γ v) →
               PlanHTCond (TyTVar {Γ = Γ} {x = v})
  phtDef     : ∀ {Γ : Context α} {f : NameIn defScope} →
               Fragment Γ (getType sig f) (getType sig f) →
               PlanHTCond (TyDef {Γ = Γ} {f = f})
  phtLevel   : ∀ {Γ : Context α} → PlanHTCond (TyLevel {Γ = Γ})
  phtLZero   : ∀ {Γ : Context α} → PlanHTCond (TyLZero {Γ = Γ})
  phtPrimTy  : ∀ {Γ : Context α} {pt : PrimType} → PlanHTCond (TyPrimTy {Γ = Γ} pt)
  phtLit     : ∀ {Γ : Context α} {l : Literal} →
               Fragment Γ (El levelSort (TPrimTy (litType l))) (El levelSort (TPrimTy (litType l))) →
               PlanHTCond (TyLit {Γ = Γ} l)
  phtInf     : ∀ {Γ : Context α} {n : Nat} →
               Fragment Γ (sortType (SInf (1 + n))) (sortType (SInf (1 + n))) →
               PlanHTCond (TyInf {Γ = Γ} {n = n})
  phtPropInf : ∀ {Γ : Context α} {n : Nat} →
               Fragment Γ (sortType (SInf (1 + n))) (sortType (SInf (1 + n))) →
               PlanHTCond (TyPropInf {Γ = Γ} {n = n})
  phtSSetInf : ∀ {Γ : Context α} {n : Nat} →
               Fragment Γ (sortType (SSSetInf (1 + n))) (sortType (SSSetInf (1 + n))) →
               PlanHTCond (TySSetInf {Γ = Γ} {n = n})
  phtPi      : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α} {u : Term α}
                 {l : Sort (α ▸ x)} {v : Term (α ▸ x)}
                 {dl : Γ ⊢ annotationLevel k ∶ levelType}
                 {dk : Γ , x ∶ El k u ⊢ annotationLevel l ∶ levelType}
                 {du : Γ ⊢ u ∶ sortType k}
                 {dv : Γ , x ∶ El k u ⊢ v ∶ sortType l} →
               GenLevel Γ k → GenLevel (Γ , x ∶ El k u) l →
               GenForm Γ (El k u) → GenForm (Γ , x ∶ El k u) (El l v) →
               Fragment Γ (sortType (piSort k l)) (sortType (piSort k l)) →
               PlanHTCond (TyPi {q = q} dl dk du dv)
  phtData    : ∀ {Γ : Context α} {d : NameData}
                 {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)}
                 (let dt = sigData sig d)
                 {dp : Γ ⊢ˢ ps ∶ instDataParTel dt}
                 {di : Γ ⊢ˢ ix ∶ instDataIxTel dt ps} →
               GeneralSpineCond dp → GeneralSpineCond di →
               Fragment Γ (sortType (instDataSort dt ps)) (sortType (instDataSort dt ps)) →
               PlanHTCond (TyData dp di)
  phtRec     : ∀ {Γ : Context α} {rn : NameRec} {ps : TermS α (recParScope rn)}
                 (let rt = sigRecs sig rn)
                 {dp : Γ ⊢ˢ ps ∶ instRecParTel rt} →
               GeneralSpineCond dp →
               Fragment Γ (sortType (instRecSort rt ps)) (sortType (instRecSort rt ps)) →
               PlanHTCond (TyRec dp)
  phtDataCon : ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
                 {ps : TermS α (dataParScope d)} {us : TermS α (dataFieldScope c)}
                 (let dt = sigData sig d; con = sigCons sig d c)
                 {ds : Γ ⊢ˢ us ∶ instConIndTel con ps} →
               GenArgs Γ ps (instDataParTel dt) →
               GeneralSpineCond ds →
               Fragment Γ (dataConstructorType dt con ps us) (dataConstructorType dt con ps us) →
               PlanHTCond (TyDataCon {pars = ps} ds)
  phtRecCon  : ∀ {Γ : Context α} {rn : NameRec}
                 {ps : TermS α (recParScope rn)} {args : TermS α (recFieldScope rn)}
                 (let rt = sigRecs sig rn)
                 {ds : Γ ⊢ˢ args ∶ instRecConArgTel rt ps} →
               GenArgs Γ ps (instRecParTel rt) →
               GeneralSpineCond ds →
               Fragment Γ (recordConstructorType rt ps) (recordConstructorType rt ps) →
               PlanHTCond (TyRecCon {pars = ps} ds)
  phtTAnn    : ∀ {Γ : Context α} {u : Term α} {a : Type α}
                 {dl : Γ ⊢ annotationLevel (typeSort a) ∶ levelType}
                 {da : Γ ⊢ unType a ∶ sortType (typeSort a)}
                 {du : Γ ⊢ u ∶ a} →
               GenLevel Γ (typeSort a) → GenForm Γ a → GenCheck Γ u a →
               Fragment Γ a a →
               PlanHTCond (TyAnn dl da du)
  phtConv    : ∀ {Γ : Context α} {u : Term α} {a b : Type α}
                 {du : Γ ⊢ u ∶ a} {cv : Γ ⊢ a ≅ᵀ b} →
               PlanHTCond du → GenForm Γ a → GenLevel Γ (typeSort a) →
               Fragment Γ a b →
               PlanHTCond (TyConv du cv)

data PlanCond where
  pcHT      : ∀ {Γ : Context α} {u : Term α} {a : Type α} {d : Γ ⊢ u ∶ a} →
              PlanHTCond d → PlanCond d
  pcLSuc    : ∀ {Γ : Context α} {u : Term α} {du : Γ ⊢ u ∶ levelType} →
              PlanCond du → PlanCond (TyLSuc du)
  pcLMax    : ∀ {Γ : Context α} {u v : Term α}
                {du : Γ ⊢ u ∶ levelType} {dv : Γ ⊢ v ∶ levelType} →
              PlanCond du → PlanCond dv → PlanCond (TyLMax du dv)
  pcType    : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
              GenCheck Γ l levelType → LC.Below Γ l Zero l → PlanCond (TyType dl)
  pcProp    : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
              GenCheck Γ l levelType → LC.Below Γ l Zero l → PlanCond (TyProp dl)
  pcSSet    : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
              GenCheck Γ l levelType → LC.Below Γ l Zero l → PlanCond (TySSet dl)
  pcLamKeep : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {a : Type α} {b : Type (α ▸ x)}
                {u : Term (α ▸ x)} {db : Γ , x ∶ a ⊢ u ∶ b} →
              GenForm Γ a →
              GenForm (Γ , x ∶ a) (renameTopType {x = x} {y = x} (singScope Γ) b) →
              (renameTopType {x = x} {y = x} (singScope Γ) b ≡ b) →
              LC.SortPath Γ (piSort (typeSort a) (typeSort (renameTopType {x = x} {y = x} (singScope Γ) b)))
                            (piSort (typeSort a) (typeSort b)) →
              GenCheck (Γ , x ∶ a) u b →
              PlanCond (TyLam {q = q} db)
  pcLamPlan : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {a : Type α} {b : Type (α ▸ x)}
                {u : Term (α ▸ x)} {db : Γ , x ∶ a ⊢ u ∶ b} →
              GenForm Γ a →
              GenForm (Γ , x ∶ a) (renameTopType {x = x} {y = x} (singScope Γ) b) →
              (renameTopType {x = x} {y = x} (singScope Γ) b ≡ b) →
              LC.SortPath Γ (piSort (typeSort a) (typeSort (renameTopType {x = x} {y = x} (singScope Γ) b)))
                            (piSort (typeSort a) (typeSort b)) →
              (pBody : ∀ {@0 y : Name} → AnnotationPlan {α = α ▸ y}) →
              ValidAnnotationPlan (Γ , x ∶ a) (pBody {y = x}) u b →
              PlanCond (TyLam {q = q} db)
  pcApp     : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α}
                {b : Type α} {c : Type (α ▸ x)} {u v : Term α}
                {du : Γ ⊢ u ∶ El k (TPi q x b c)} {dv : Γ ⊢ v ∶ b} →
              PlanCond du →
              GenForm Γ (El k (TPi q x b c)) → GenLevel Γ k →
              PlanHTCond dv →
              StableCodomain Γ v c →
              PlanCond (TyApp du dv)
  pcProj    : ∀ {Γ : Context α} {rn : NameRec} {u : Term α} {rsort : Sort α}
                {f : NameProj rn} {ps : TermS α (recParScope rn)}
                {rfields : Singleton (recFieldScope rn)}
                (let rt = sigRecs sig rn
                     pty = projectionType Γ (etaProjTermS rfields (TProj {rn = rn} u)) rt ps f)
                {pok : propProjOk rsort (typeSort pty) ≡ True}
                {du : Γ ⊢ u ∶ El rsort (TRec rn ps)} →
              PlanHTCond du →
              GenForm Γ (El rsort (TRec rn ps)) → GenLevel Γ rsort →
              (∀ {u' : Term α} → HeadTransparent Γ u u' →
                propProjOk rsort (typeSort (E.field-type Γ u' ps f)) ≡ True ×
                Fragment Γ (E.field-type Γ u' ps f) pty) →
              PlanCond (TyProj rfields pok du)
  pcLetKeep : ∀ {Γ : Context α} {@0 x : Name} {u : Term α} {a : Type α}
                {v : Term (α ▸ x)} {c : Type α}
                {du : Γ ⊢ u ∶ a}
                {dv : CtxLet Γ x u a ⊢ v ∶ weakenType (subBindDrop {y = x} subRefl) c} →
              PlanCond du →
              GenForm Γ a → GenLevel Γ (typeSort a) →
              CtxInsensitiveCheck (CtxLet Γ x u a) v (weakenType (subBindDrop {y = x} subRefl) c) →
              synEqType c c ≡ Just (Erased refl) →
              PlanCond (TyLet du dv)
  pcConv    : ∀ {Γ : Context α} {u : Term α} {a b : Type α}
                {du : Γ ⊢ u ∶ a} {cv : Γ ⊢ a ≅ᵀ b} →
              PlanCond du → GenForm Γ a → GenLevel Γ (typeSort a) →
              Fragment Γ a b →
              PlanCond (TyConv du cv)

-- =========================================================================
-- 3. Constructive AnnotationPlan Generator + Soundness Proof
-- =========================================================================

@0 construct-plan-ht : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → PlanHTCond d → PlanHTElab Γ u a
construct-plan-ht TyTVar (phtVar f) =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt GenSynth.var f)) ht-refl
construct-plan-ht TyDef (phtDef f) =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt GenSynth.def f)) ht-refl
construct-plan-ht TyLevel phtLevel =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt GenSynth.level (Fragment.same refl))) ht-refl
construct-plan-ht TyLZero phtLZero =
  mkPlanHT (mkPlanElab pKeep genCheck-lzero) ht-refl
construct-plan-ht (TyPrimTy pt) phtPrimTy =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt (GenSynth.prim-ty pt) (Fragment.same refl))) ht-refl
construct-plan-ht (TyLit l) (phtLit f) =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt (GenSynth.lit l) f)) ht-refl
construct-plan-ht TyInf (phtInf f) =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt GenSynth.inf f)) ht-refl
construct-plan-ht TyPropInf (phtPropInf f) =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt GenSynth.prop-inf f)) ht-refl
construct-plan-ht TySSetInf (phtSSetInf f) =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt GenSynth.sset-inf f)) ht-refl
construct-plan-ht (TyPi _ _ _ _) (phtPi la lb fa fb f) =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt (GenSynth.pi la lb fa fb) f)) ht-refl
construct-plan-ht (TyData dp di) (phtData gp gi f) =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt
    (GenSynth.family (elaborate-general-args dp gp) (elaborate-general-args di gi)) f)) ht-refl
construct-plan-ht (TyRec dp) (phtRec gp f) =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt
    (GenSynth.record-type (elaborate-general-args dp gp)) f)) ht-refl
construct-plan-ht {Γ = Γ} (TyDataCon {d = d} {c = c} {pars = ps} ds) (phtDataCon gp gs f) =
  mkPlanHT (mkPlanElab pKeep
    (GenCheck.construct (redWhnf-gen Γ (TData d ps _) refl) gp (elaborate-general-args ds gs) f)) ht-refl
construct-plan-ht {Γ = Γ} (TyRecCon {rn = rn} {pars = ps} ds) (phtRecCon gp gs f) =
  mkPlanHT (mkPlanElab pKeep
    (GenCheck.build-record (redWhnf-gen Γ (TRec rn ps) refl) gp (elaborate-general-args ds gs) f)) ht-refl
construct-plan-ht (TyAnn _ _ _) (phtTAnn la fa chk f) =
  mkPlanHT (mkPlanElab pKeep (GenCheck.via tt (GenSynth.ann la fa chk) f)) ht-refl
construct-plan-ht (TyConv {a = a} du _) (phtConv cu fa la frag) =
  let pu = construct-plan-ht du cu
  in mkPlanHT
       (mkPlanElab (pWrap a (pecPlan (phtBase pu)))
         (GenCheck.via tt (GenSynth.ann la fa (pecValid (phtBase pu))) frag))
       (ht-wrap a (phtHead pu))

@0 construct-plan-check : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → PlanCond d → PlanElabCheck Γ u a
construct-plan-check d (pcHT c) = phtBase (construct-plan-ht d c)
construct-plan-check (TyLSuc du) (pcLSuc cu) =
  let pu = construct-plan-check du cu
  in mkPlanElab (pLSuc (pecPlan pu))
       (GenCheck.via tt (GenSynth.lsuc (pecValid pu)) (Fragment.same refl))
construct-plan-check (TyLMax du dv) (pcLMax cu cv) =
  let pu = construct-plan-check du cu
      pv = construct-plan-check dv cv
  in mkPlanElab (pLMax (pecPlan pu) (pecPlan pv))
       (GenCheck.via tt (GenSynth.lmax (pecValid pu) (pecValid pv)) (Fragment.same refl))
construct-plan-check {Γ = Γ} (TyType _) (pcType cl bLL) =
  mkPlanElab pKeep
    (GenCheck.via tt (GenSynth.universe cl) (fragment-sortType-suc-typ ht-refl bLL))
construct-plan-check {Γ = Γ} (TyProp _) (pcProp cl bLL) =
  mkPlanElab pKeep
    (GenCheck.via tt (GenSynth.prop cl) (fragment-sortType-suc-typ ht-refl bLL))
construct-plan-check {Γ = Γ} (TySSet _) (pcSSet cl bLL) =
  mkPlanElab pKeep
    (GenCheck.via tt (GenSynth.sset cl) (fragment-sortType-suc-sset ht-refl bLL))
construct-plan-check {Γ = Γ} (TyLam _) (pcLamKeep {q = q} {x = x} {a = a} {b = b} fa fb eq sp chk) =
  let chk' = subst0 (λ ty → GenCheck (Γ , x ∶ a) _ ty) (sym eq) chk
  in mkPlanElab pKeep
       (GenCheck.lam (redWhnf-gen Γ (TPi q x a b) refl) fa fb chk' sp)
construct-plan-check {Γ = Γ} (TyLam _) (pcLamPlan {q = q} {x = x} {a = a} {b = b} fa fb eq sp pBody validBody) =
  let chk' = subst0 (λ ty → GenCheck (Γ , x ∶ a) _ ty) (sym eq) validBody
  in mkPlanElab (pLam pBody)
       (GenCheck.lam (redWhnf-gen Γ (TPi q x a b) refl) fa fb chk' sp)
construct-plan-check {Γ = Γ} (TyApp du dv)
  (pcApp {q = q} {x = x} {k = k} {b = b} {c = c} {u = u} {v = v} cu formPi levPi cv sc) =
  let pu  = construct-plan-check du cu
      pv  = construct-plan-ht dv cv
      ann = GenSynth.ann levPi formPi (pecValid pu)
      syn = GenSynth.app ann (redWhnf-gen Γ (TPi q x b c) refl) formPi (pecValid (phtBase pv))
      br  = stableCodomain-to-substCompat (applyPlan-annotated (pecPlan (phtBase pv)) v) (phtHead pv) sc
  in mkPlanElab (pApp (pWrap (El k (TPi q x b c)) (pecPlan pu)) (pecPlan (phtBase pv)))
       (GenCheck.via tt syn (scFrag br))
construct-plan-check {Γ = Γ} (TyProj _ _ du)
  (pcProj {rn = rn} {rsort = rsort} {f = f} {ps = ps} cu formR levR compat) =
  let pu         = construct-plan-ht du cu
      ht'        = ht-wrap (El rsort (TRec rn ps)) (phtHead pu)
      pok' , frg = compat ht'
      ann        = GenSynth.ann levR formR (pecValid (phtBase pu))
      syn        = GenSynth.project ann (redWhnf-gen Γ (TRec rn ps) refl) formR pok'
  in mkPlanElab (pProj (pWrap (El rsort (TRec rn ps)) (pecPlan (phtBase pu))))
       (GenCheck.via tt syn frg)
construct-plan-check {Γ = Γ} {u = TLet x u₀ v₀} (TyLet du _)
  (pcLetKeep {a = a} {c = c} cu formA levA cic synEq) =
  let pu  = construct-plan-check du cu
      eu  = planElab-to-elabCheck pu
      ec  = elaborate-let-from-source-ctx eu formA levA cic synEq
      chk = subst0 (λ ty → GenCheck Γ (TLet x (TAnn (applyPlan (pecPlan pu) u₀) a) v₀) ty)
              (sym (substTop-weaken-eq {x = x} (singScope Γ) u₀ c)) (ecCheck ec)
  in mkPlanElab (pLet (pWrap a (pecPlan pu)) (λ {_} → pKeep)) chk
construct-plan-check (TyConv du _) (pcConv {a = a} cu fa la frag) =
  let pu = construct-plan-check du cu
  in mkPlanElab (pWrap a (pecPlan pu))
       (GenCheck.via tt (GenSynth.ann la fa (pecValid pu)) frag)
