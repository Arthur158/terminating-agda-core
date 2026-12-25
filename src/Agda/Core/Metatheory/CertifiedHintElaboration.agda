{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.Converter using (synEqType)
open import Agda.Core.Checkers.TypeCheck using (checkType)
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
open import Agda.Core.Metatheory.DependentApplicationElaboration using (substTop-weaken-eq)
open import Agda.Core.Metatheory.AnnotationDiscovery using (requiresHeadAnnotation)
open import Agda.Core.Metatheory.TypedAnnotationCorrespondence
open import Agda.Core.Metatheory.AnnotationSubstitutionCompatibility
open import Agda.Core.Metatheory.AnnotationContextTransport
open import Agda.Core.Metatheory.GeneralDerivationElaboration
open import Agda.Core.Metatheory.HintDirectedElaboration
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan
open import Agda.Core.Metatheory.ExecutablePlanCoherence
open import Agda.Core.Metatheory.SourceHintAdmissibility

-- | Parts III (2/2) & IV: Certified Executable Plan Soundness and
-- Proof-Level Hint Construction from Declarative Typing Derivations.
--
-- Connects:
--   1. Part II (`discovery-coherence`) + Part III (`admissible-hints-sound`):
--      * `discovered-plan-sound  : AdmissibleHints Γ h u a → GenCheck Γ (applyDiscoveredPlan h u) a`
--      * `discovered-plan-public : AdmissibleHints Γ h u a → GenForm Γ a → GenLevel Γ (typeSort a) →
--                                  EventuallyOk rs (λ _ → checkType Γ (applyDiscoveredPlan h u) a)`
--   2. Part IV (Declarative derivation → Admissible hints → Executable discovery):
--      * `construct-ht-hints : (d : Γ ⊢ u ∶ a) → HTElabCond d →
--                               Σ[ h ∈ ElabHints ] AdmissibleHTHints Γ h u a`
--      * `construct-admissible-hints : (d : Γ ⊢ u ∶ a) → DiscoveryCond d →
--                                       Σ[ h ∈ ElabHints ] AdmissibleHints Γ h u a`
--      * `declarative-discovery-complete` & `declarative-discovery-public`
--
-- Explicitly distinguishes:
--   * Proof-level (`@0`): `construct-admissible-hints` inspects erased typing
--     derivations (`@0 Γ ⊢ u ∶ a`) to synthesize `ElabHints` + admissibility.
--   * Executable (non-`@0`): `discoverPlanComplete h u` and `applyDiscoveredPlan h u`
--     run at runtime on `ElabHints` and `Term α` with zero erased data.
module Agda.Core.Metatheory.CertifiedHintElaboration
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

-- =========================================================================
-- 1. Part III (2/2): Certified Soundness & Public `checkType` Completeness
-- =========================================================================

@0 discovered-plan-sound : ∀ {Γ : Context α} {h : ElabHints {α = α}} {u : Term α} {a : Type α} →
  AdmissibleHints Γ h u a →
  GenCheck Γ (applyDiscoveredPlan h u) a
discovered-plan-sound {Γ = Γ} {h = h} {u = u} {a = a} adm =
  subst0 (λ t → GenCheck Γ t a) (sym (discovery-coherence h u)) (admissible-hints-sound adm)

@0 discovered-plan-to-elabCheck : ∀ {Γ : Context α} {h : ElabHints {α = α}} {u : Term α} {a : Type α} →
  AdmissibleHints Γ h u a →
  ElaboratedCheck Γ u a
discovered-plan-to-elabCheck {h = h} {u = u} adm =
  mkElabCheck (applyDiscoveredPlan h u) (applyDiscoveredPlan-annotated h u) (discovered-plan-sound adm)

@0 discovered-plan-public : (rs : Singleton sig) →
  ∀ {Γ : Context α} {h : ElabHints {α = α}} {u : Term α} {a : Type α} →
  AdmissibleHints Γ h u a →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  EventuallyOk rs (λ _ → checkType Γ (applyDiscoveredPlan h u) a)
discovered-plan-public rs adm formA levA =
  elabCheck-public rs (discovered-plan-to-elabCheck adm) formA levA

-- =========================================================================
-- 2. Part IV: Proof-Level Construction of Admissible Hints from Typing
-- =========================================================================

-- Notice: `construct-ht-hints` works directly on C09's 16-rule `HTElabCond`
-- (except `htTAnn` whose inner term must be unannotated `hNone` — handled by
-- `dcHT` below!).
data DiscoveryHTCond : ∀ {Γ : Context α} {u : Term α} {a : Type α} → (Γ ⊢ u ∶ a) → Set
data DiscoveryCond   : ∀ {Γ : Context α} {u : Term α} {a : Type α} → (Γ ⊢ u ∶ a) → Set

data DiscoveryHTCond where
  dhtVar     : ∀ {Γ : Context α} {v : NameIn α} →
               Fragment Γ (lookupVar Γ v) (lookupVar Γ v) →
               DiscoveryHTCond (TyTVar {Γ = Γ} {x = v})
  dhtDef     : ∀ {Γ : Context α} {f : NameIn defScope} →
               Fragment Γ (getType sig f) (getType sig f) →
               DiscoveryHTCond (TyDef {Γ = Γ} {f = f})
  dhtLevel   : ∀ {Γ : Context α} → DiscoveryHTCond (TyLevel {Γ = Γ})
  dhtLZero   : ∀ {Γ : Context α} → DiscoveryHTCond (TyLZero {Γ = Γ})
  dhtPrimTy  : ∀ {Γ : Context α} {pt : PrimType} → DiscoveryHTCond (TyPrimTy {Γ = Γ} pt)
  dhtLit     : ∀ {Γ : Context α} {l : Literal} →
               Fragment Γ (El levelSort (TPrimTy (litType l))) (El levelSort (TPrimTy (litType l))) →
               DiscoveryHTCond (TyLit {Γ = Γ} l)
  dhtInf     : ∀ {Γ : Context α} {n : Nat} →
               Fragment Γ (sortType (SInf (1 + n))) (sortType (SInf (1 + n))) →
               DiscoveryHTCond (TyInf {Γ = Γ} {n = n})
  dhtPropInf : ∀ {Γ : Context α} {n : Nat} →
               Fragment Γ (sortType (SInf (1 + n))) (sortType (SInf (1 + n))) →
               DiscoveryHTCond (TyPropInf {Γ = Γ} {n = n})
  dhtSSetInf : ∀ {Γ : Context α} {n : Nat} →
               Fragment Γ (sortType (SSSetInf (1 + n))) (sortType (SSSetInf (1 + n))) →
               DiscoveryHTCond (TySSetInf {Γ = Γ} {n = n})
  dhtPi      : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α} {u : Term α}
                 {l : Sort (α ▸ x)} {v : Term (α ▸ x)}
                 {dl : Γ ⊢ annotationLevel k ∶ levelType}
                 {dk : Γ , x ∶ El k u ⊢ annotationLevel l ∶ levelType}
                 {du : Γ ⊢ u ∶ sortType k}
                 {dv : Γ , x ∶ El k u ⊢ v ∶ sortType l} →
               GenLevel Γ k → GenLevel (Γ , x ∶ El k u) l →
               GenForm Γ (El k u) → GenForm (Γ , x ∶ El k u) (El l v) →
               Fragment Γ (sortType (piSort k l)) (sortType (piSort k l)) →
               DiscoveryHTCond (TyPi {q = q} dl dk du dv)
  dhtData    : ∀ {Γ : Context α} {d : NameData}
                 {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)}
                 (let dt = sigData sig d)
                 {dp : Γ ⊢ˢ ps ∶ instDataParTel dt}
                 {di : Γ ⊢ˢ ix ∶ instDataIxTel dt ps} →
               GeneralSpineCond dp → GeneralSpineCond di →
               Fragment Γ (sortType (instDataSort dt ps)) (sortType (instDataSort dt ps)) →
               DiscoveryHTCond (TyData dp di)
  dhtRec     : ∀ {Γ : Context α} {rn : NameRec} {ps : TermS α (recParScope rn)}
                 (let rt = sigRecs sig rn)
                 {dp : Γ ⊢ˢ ps ∶ instRecParTel rt} →
               GeneralSpineCond dp →
               Fragment Γ (sortType (instRecSort rt ps)) (sortType (instRecSort rt ps)) →
               DiscoveryHTCond (TyRec dp)
  dhtDataCon : ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
                 {ps : TermS α (dataParScope d)} {us : TermS α (dataFieldScope c)}
                 (let dt = sigData sig d; con = sigCons sig d c)
                 {ds : Γ ⊢ˢ us ∶ instConIndTel con ps} →
               GenArgs Γ ps (instDataParTel dt) →
               GeneralSpineCond ds →
               Fragment Γ (dataConstructorType dt con ps us) (dataConstructorType dt con ps us) →
               DiscoveryHTCond (TyDataCon {pars = ps} ds)
  dhtRecCon  : ∀ {Γ : Context α} {rn : NameRec}
                 {ps : TermS α (recParScope rn)} {args : TermS α (recFieldScope rn)}
                 (let rt = sigRecs sig rn)
                 {ds : Γ ⊢ˢ args ∶ instRecConArgTel rt ps} →
               GenArgs Γ ps (instRecParTel rt) →
               GeneralSpineCond ds →
               Fragment Γ (recordConstructorType rt ps) (recordConstructorType rt ps) →
               DiscoveryHTCond (TyRecCon {pars = ps} ds)
  dhtTAnn    : ∀ {Γ : Context α} {u : Term α} {a : Type α}
                 {dl : Γ ⊢ annotationLevel (typeSort a) ∶ levelType}
                 {da : Γ ⊢ unType a ∶ sortType (typeSort a)}
                 {du : Γ ⊢ u ∶ a} →
               GenLevel Γ (typeSort a) → GenForm Γ a →
               AdmissibleHints Γ hNone u a →
               Fragment Γ a a →
               DiscoveryHTCond (TyAnn dl da du)
  dhtConv    : ∀ {Γ : Context α} {u : Term α} {a b : Type α}
                 {du : Γ ⊢ u ∶ a} {cv : Γ ⊢ a ≅ᵀ b} →
               DiscoveryHTCond du → GenForm Γ a → GenLevel Γ (typeSort a) →
               Fragment Γ a b →
               DiscoveryHTCond (TyConv du cv)

data DiscoveryCond where
  dcHT       : ∀ {Γ : Context α} {u : Term α} {a : Type α} {d : Γ ⊢ u ∶ a} →
               DiscoveryHTCond d → DiscoveryCond d
  dcLSuc     : ∀ {Γ : Context α} {u : Term α} {du : Γ ⊢ u ∶ levelType} →
               DiscoveryCond du → DiscoveryCond (TyLSuc du)
  dcLMax     : ∀ {Γ : Context α} {u v : Term α}
                 {du : Γ ⊢ u ∶ levelType} {dv : Γ ⊢ v ∶ levelType} →
               DiscoveryCond du → DiscoveryCond dv → DiscoveryCond (TyLMax du dv)
  dcType     : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
               AdmissibleHints Γ hNone l levelType → LC.Below Γ l Zero l →
               DiscoveryCond (TyType dl)
  dcProp     : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
               AdmissibleHints Γ hNone l levelType → LC.Below Γ l Zero l →
               DiscoveryCond (TyProp dl)
  dcSSet     : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
               AdmissibleHints Γ hNone l levelType → LC.Below Γ l Zero l →
               DiscoveryCond (TySSet dl)
  dcLamNone  : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {a : Type α} {b : Type (α ▸ x)}
                 {u : Term (α ▸ x)} {db : Γ , x ∶ a ⊢ u ∶ b} →
               GenForm Γ a →
               GenForm (Γ , x ∶ a) (renameTopType {x = x} {y = x} (singScope Γ) b) →
               (renameTopType {x = x} {y = x} (singScope Γ) b ≡ b) →
               LC.SortPath Γ (piSort (typeSort a) (typeSort (renameTopType {x = x} {y = x} (singScope Γ) b)))
                             (piSort (typeSort a) (typeSort b)) →
               AdmissibleHints (Γ , x ∶ a) hNone u b →
               DiscoveryCond (TyLam {q = q} db)
  dcLamHints : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {a : Type α} {b : Type (α ▸ x)}
                 {u : Term (α ▸ x)} {db : Γ , x ∶ a ⊢ u ∶ b} →
               GenForm Γ a →
               GenForm (Γ , x ∶ a) (renameTopType {x = x} {y = x} (singScope Γ) b) →
               (renameTopType {x = x} {y = x} (singScope Γ) b ≡ b) →
               LC.SortPath Γ (piSort (typeSort a) (typeSort (renameTopType {x = x} {y = x} (singScope Γ) b)))
                             (piSort (typeSort a) (typeSort b)) →
               (hb : ∀ {@0 y : Name} → ElabHints {α = α ▸ y}) →
               AdmissibleHints (Γ , x ∶ a) (hb {y = x}) u b →
               DiscoveryCond (TyLam {q = q} db)
  dcAppWrap  : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α}
                 {b : Type α} {c : Type (α ▸ x)} {u v : Term α}
                 {du : Γ ⊢ u ∶ El k (TPi q x b c)} {dv : Γ ⊢ v ∶ b} →
               requiresHeadAnnotation u ≡ True →
               DiscoveryCond du →
               GenForm Γ (El k (TPi q x b c)) → GenLevel Γ k →
               DiscoveryHTCond dv →
               StableCodomain Γ v c →
               DiscoveryCond (TyApp du dv)
  dcAppSynth : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α}
                 {b : Type α} {c : Type (α ▸ x)} {u v : Term α}
                 {du : Γ ⊢ u ∶ El k (TPi q x b c)} {dv : Γ ⊢ v ∶ b}
                 {hu : ElabHints {α = α}} →
               requiresHeadAnnotation u ≡ False →
               AdmissibleSynthHints Γ hu u (El k (TPi q x b c)) →
               GenForm Γ (El k (TPi q x b c)) →
               DiscoveryHTCond dv →
               StableCodomain Γ v c →
               DiscoveryCond (TyApp du dv)
  dcLetWrap  : ∀ {Γ : Context α} {@0 x : Name} {u : Term α} {a : Type α}
                 {v : Term (α ▸ x)} {c : Type α}
                 {du : Γ ⊢ u ∶ a}
                 {dv : CtxLet Γ x u a ⊢ v ∶ weakenType (subBindDrop {y = x} subRefl) c} →
               requiresHeadAnnotation u ≡ True →
               DiscoveryCond du →
               GenForm Γ a → GenLevel Γ (typeSort a) →
               CtxInsensitiveCheck (CtxLet Γ x u a) v (weakenType (subBindDrop {y = x} subRefl) c) →
               synEqType c c ≡ Just (Erased refl) →
               DiscoveryCond (TyLet du dv)
  dcProjWrap : ∀ {Γ : Context α} {rn : NameRec} {u : Term α} {rsort : Sort α}
                 {f : NameProj rn} {ps : TermS α (recParScope rn)}
                 {rfields : Singleton (recFieldScope rn)}
                 (let rt = sigRecs sig rn
                      pty = projectionType Γ (etaProjTermS rfields (TProj {rn = rn} u)) rt ps f)
                 {pok : propProjOk rsort (typeSort pty) ≡ True}
                 {du : Γ ⊢ u ∶ El rsort (TRec rn ps)} →
               requiresHeadAnnotation u ≡ True →
               DiscoveryHTCond du →
               GenForm Γ (El rsort (TRec rn ps)) → GenLevel Γ rsort →
               (∀ {u' : Term α} → HeadTransparent Γ u u' →
                 propProjOk rsort (typeSort (E.field-type Γ u' ps f)) ≡ True ×
                 Fragment Γ (E.field-type Γ u' ps f) pty) →
               DiscoveryCond (TyProj rfields pok du)
  dcConv     : ∀ {Γ : Context α} {u : Term α} {a b : Type α}
                 {du : Γ ⊢ u ∶ a} {cv : Γ ⊢ a ≅ᵀ b} →
               DiscoveryCond du → GenForm Γ a → GenLevel Γ (typeSort a) →
               Fragment Γ a b →
               DiscoveryCond (TyConv du cv)

-- Proof-level construction of `ElabHints` + `AdmissibleHTHints`!
@0 construct-ht-hints : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → DiscoveryHTCond d →
  Σ[ h ∈ ElabHints {α = α} ] AdmissibleHTHints Γ h u a
construct-ht-hints TyTVar (dhtVar f) = hNone , ahtVar f
construct-ht-hints TyDef (dhtDef f) = hNone , ahtDef f
construct-ht-hints TyLevel dhtLevel = hNone , ahtLevel
construct-ht-hints TyLZero dhtLZero = hNone , ahtLZero
construct-ht-hints (TyPrimTy pt) dhtPrimTy = hNone , ahtPrimTy pt
construct-ht-hints (TyLit l) (dhtLit f) = hNone , ahtLit l f
construct-ht-hints TyInf (dhtInf f) = hNone , ahtInf f
construct-ht-hints TyPropInf (dhtPropInf f) = hNone , ahtPropInf f
construct-ht-hints TySSetInf (dhtSSetInf f) = hNone , ahtSSetInf f
construct-ht-hints (TyPi _ _ _ _) (dhtPi la lb fa fb f) = hNone , ahtPi la lb fa fb f
construct-ht-hints (TyData dp di) (dhtData gp gi f) =
  hNone , ahtData (elaborate-general-args dp gp) (elaborate-general-args di gi) f
construct-ht-hints (TyRec dp) (dhtRec gp f) =
  hNone , ahtRec (elaborate-general-args dp gp) f
construct-ht-hints (TyDataCon ds) (dhtDataCon gp gs f) =
  hNone , ahtDataCon gp (elaborate-general-args ds gs) f
construct-ht-hints (TyRecCon ds) (dhtRecCon gp gs f) =
  hNone , ahtRecCon gp (elaborate-general-args ds gs) f
construct-ht-hints (TyAnn _ _ _) (dhtTAnn la fa au f) =
  hNone , ahtTAnn la fa au f
construct-ht-hints (TyConv du _) (dhtConv {a = a} cu fa la f) =
  let h , ah = construct-ht-hints du cu
  in hWrap a h , ahtWrap ah fa la f

-- MAIN PART IV THEOREM: Construct `ElabHints` + `AdmissibleHints` from declarative typing!
@0 construct-admissible-hints : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → DiscoveryCond d →
  Σ[ h ∈ ElabHints {α = α} ] AdmissibleHints Γ h u a
construct-admissible-hints d (dcHT c) =
  let h , ah = construct-ht-hints d c
  in h , ahHT ah
construct-admissible-hints (TyLSuc du) (dcLSuc cu) =
  let h , ah = construct-admissible-hints du cu
  in hLSuc h , ahSynth (ashLSuc ah) (Fragment.same refl)
construct-admissible-hints (TyLMax du dv) (dcLMax cu cv) =
  let hu , ahu = construct-admissible-hints du cu
      hv , ahv = construct-admissible-hints dv cv
  in hLMax hu hv , ahSynth (ashLMax ahu ahv) (Fragment.same refl)
construct-admissible-hints (TyType _) (dcType al bl) = hNone , ahType al bl
construct-admissible-hints (TyProp _) (dcProp al bl) = hNone , ahProp al bl
construct-admissible-hints (TySSet _) (dcSSet al bl) = hNone , ahSSet al bl
construct-admissible-hints (TyLam _) (dcLamNone fa fb eq sp ab) =
  hNone , ahLamNone fa fb eq sp ab
construct-admissible-hints (TyLam _) (dcLamHints fa fb eq sp hb ab) =
  hLam hb , ahLam fa fb eq sp ab
construct-admissible-hints (TyApp du dv) (dcAppWrap {q = q} {x = x} {k = k} {b = b} {c = c} req cu formPi levPi cv sc) =
  let hu , ahu = construct-admissible-hints du cu
      hv , ahv = construct-ht-hints dv cv
  in hApp (Just (El k (TPi q x b c))) hu hv , ahAppWrap req ahu formPi levPi ahv sc
construct-admissible-hints (TyApp _ dv) (dcAppSynth {hu = hu} req su formPi cv sc) =
  let hv , ahv = construct-ht-hints dv cv
  in hApp Nothing hu hv , ahAppSynth req su formPi ahv sc
construct-admissible-hints {Γ = Γ} {u = TLet x u₀ v₀} (TyLet du _) (dcLetWrap {a = a} {c = c} req cu formA levA cic synEq) =
  let hu , ahu = construct-admissible-hints du cu
      adm = ahLetWrap req ahu formA levA cic synEq
  in hLet (Just a) hu (λ {_} → hNone) ,
     subst0 (λ ty → AdmissibleHints Γ (hLet (Just a) hu (λ {_} → hNone)) (TLet x u₀ v₀) ty)
       (sym (substTop-weaken-eq {x = x} (singScope Γ) u₀ c)) adm
construct-admissible-hints (TyProj _ _ du) (dcProjWrap {rn = rn} {rsort = rsort} {ps = ps} req cu formR levR compat) =
  let hu , ahu = construct-ht-hints du cu
  in hProj (Just (El rsort (TRec rn ps))) hu , ahProjWrap req ahu formR levR compat
construct-admissible-hints (TyConv du _) (dcConv {a = a} cu fa la f) =
  let hu , ahu = construct-admissible-hints du cu
  in hWrap a hu , ahWrap ahu fa la f

-- COMPOSED PART IV THEOREM: Declarative typing → Executable Plan Discovery → GenCheck & checkType!
@0 declarative-discovery-complete : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → DiscoveryCond d →
  Σ[ h ∈ ElabHints {α = α} ]
    (AnnotatedTerm u (applyDiscoveredPlan h u) × GenCheck Γ (applyDiscoveredPlan h u) a)
declarative-discovery-complete {u = u} d cond =
  let h , adm = construct-admissible-hints d cond
  in h , (applyDiscoveredPlan-annotated h u , discovered-plan-sound adm)

@0 declarative-discovery-public : (rs : Singleton sig) →
  ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → DiscoveryCond d →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  Σ[ h ∈ ElabHints {α = α} ]
    (AnnotatedTerm u (applyDiscoveredPlan h u) ×
     EventuallyOk rs (λ _ → checkType Γ (applyDiscoveredPlan h u) a))
declarative-discovery-public rs {u = u} d cond formA levA =
  let h , adm = construct-admissible-hints d cond
  in h , (applyDiscoveredPlan-annotated h u , discovered-plan-public rs adm formA levA)
