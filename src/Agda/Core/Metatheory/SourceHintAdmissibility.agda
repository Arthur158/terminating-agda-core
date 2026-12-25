{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.Converter using (synEqType)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary)
import Agda.Core.Metatheory.LevelComparison as LC
import Agda.Core.Metatheory.EliminationCompleteness as E
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.AnnotationCompleteness using (tann-reduces-to)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.ConversionElaboration using (mkElabCheck; ecCheck)
open import Agda.Core.Metatheory.DependentApplicationElaboration using (substTop-weaken-eq; scFrag)
open import Agda.Core.Metatheory.AnnotationDiscovery using (requiresHeadAnnotation)
open import Agda.Core.Metatheory.TypedAnnotationCorrespondence
open import Agda.Core.Metatheory.AnnotationSubstitutionCompatibility
open import Agda.Core.Metatheory.AnnotationContextTransport
open import Agda.Core.Metatheory.HintDirectedElaboration

-- | Part III (1/2): Independent Source-Directed Hint Admissibility.
--
-- Replaces C09's circular `ValidHints Γ h u a = GenCheck Γ (elaborateWithHints h u) a`
-- with three mutual inductive source-directed judgments:
--   * `AdmissibleHTHints Γ h u a`    — head-transparent admissible hints
--   * `AdmissibleSynthHints Γ h u a` — directly synthesizable admissible hints
--   * `AdmissibleHints Γ h u a`      — general checking-mode admissible hints
--
-- NO constructor demands `GenCheck Γ (elaborateWithHints h u) a`. Every
-- constructor is justified purely from source syntax, local type hints,
-- formation/level/comparison premises, `StableCodomain`, and `CtxInsensitiveCheck`.
--
-- Proves:
--   `admissible-hints-sound : AdmissibleHints Γ h u a → GenCheck Γ (elaborateWithHints h u) a`
module Agda.Core.Metatheory.SourceHintAdmissibility
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

-- =========================================================================
-- 1. Mutual Source-Directed Hint Admissibility Judgments
-- =========================================================================

data AdmissibleHTHints    (Γ : Context α) : ElabHints {α = α} → Term α → Type α → Set
data AdmissibleSynthHints (Γ : Context α) : ElabHints {α = α} → Term α → Type α → Set
data AdmissibleHints      (Γ : Context α) : ElabHints {α = α} → Term α → Type α → Set

data AdmissibleHTHints {α = α} Γ where
  ahtVar     : ∀ {v : NameIn α} {a : Type α} →
               Fragment Γ (lookupVar Γ v) a →
               AdmissibleHTHints Γ hNone (TVar v) a
  ahtDef     : ∀ {f : NameIn defScope} {a : Type α} →
               Fragment Γ (getType sig f) a →
               AdmissibleHTHints Γ hNone (TDef f) a
  ahtLevel   : AdmissibleHTHints Γ hNone TLevel (sortType levelSort)
  ahtLZero   : AdmissibleHTHints Γ hNone TLZero levelType
  ahtPrimTy  : ∀ (pt : PrimType) → AdmissibleHTHints Γ hNone (TPrimTy pt) (sortType levelSort)
  ahtLit     : ∀ (l : Literal) {a : Type α} →
               Fragment Γ (El levelSort (TPrimTy (litType l))) a →
               AdmissibleHTHints Γ hNone (TLit l) a
  ahtInf     : ∀ {n : Nat} {a : Type α} →
               Fragment Γ (sortType (SInf (1 + n))) a →
               AdmissibleHTHints Γ hNone (TSort (SInf n)) a
  ahtPropInf : ∀ {n : Nat} {a : Type α} →
               Fragment Γ (sortType (SInf (1 + n))) a →
               AdmissibleHTHints Γ hNone (TSort (SPropInf n)) a
  ahtSSetInf : ∀ {n : Nat} {a : Type α} →
               Fragment Γ (sortType (SSSetInf (1 + n))) a →
               AdmissibleHTHints Γ hNone (TSort (SSSetInf n)) a
  ahtPi      : ∀ {@0 q : Qty} {@0 x : Name} {k : Sort α} {u : Term α}
                 {l : Sort (α ▸ x)} {v : Term (α ▸ x)} {a : Type α} →
               GenLevel Γ k → GenLevel (Γ , x ∶ El k u) l →
               GenForm Γ (El k u) → GenForm (Γ , x ∶ El k u) (El l v) →
               Fragment Γ (sortType (piSort k l)) a →
               AdmissibleHTHints Γ hNone (TPi q x (El k u) (El l v)) a
  ahtData    : ∀ {d : NameData} {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)}
                 {a : Type α} (let dt = sigData sig d) →
               GenArgs Γ ps (instDataParTel dt) →
               GenArgs Γ ix (instDataIxTel dt ps) →
               Fragment Γ (sortType (instDataSort dt ps)) a →
               AdmissibleHTHints Γ hNone (TData d ps ix) a
  ahtRec     : ∀ {rn : NameRec} {ps : TermS α (recParScope rn)} {a : Type α}
                 (let rt = sigRecs sig rn) →
               GenArgs Γ ps (instRecParTel rt) →
               Fragment Γ (sortType (instRecSort rt ps)) a →
               AdmissibleHTHints Γ hNone (TRec rn ps) a
  ahtDataCon : ∀ {d : NameData} {c : NameDataCon d}
                 {ps : TermS α (dataParScope d)} {us : TermS α (dataFieldScope c)}
                 (let dt = sigData sig d; con = sigCons sig d c) →
               GenArgs Γ ps (instDataParTel dt) →
               GenArgs Γ us (instConIndTel con ps) →
               Fragment Γ (dataConstructorType dt con ps us) (dataConstructorType dt con ps us) →
               AdmissibleHTHints Γ hNone (TDataCon {d = d} c us) (dataConstructorType dt con ps us)
  ahtRecCon  : ∀ {rn : NameRec} {ps : TermS α (recParScope rn)}
                 {args : TermS α (recFieldScope rn)}
                 (let rt = sigRecs sig rn) →
               GenArgs Γ ps (instRecParTel rt) →
               GenArgs Γ args (instRecConArgTel rt ps) →
               Fragment Γ (recordConstructorType rt ps) (recordConstructorType rt ps) →
               AdmissibleHTHints Γ hNone (TRecCon rn args) (recordConstructorType rt ps)
  ahtTAnn    : ∀ {u : Term α} {a b : Type α} →
               GenLevel Γ (typeSort a) → GenForm Γ a →
               AdmissibleHints Γ hNone u a →
               Fragment Γ a b →
               AdmissibleHTHints Γ hNone (TAnn u a) b
  ahtWrap    : ∀ {h : ElabHints {α = α}} {u : Term α} {a b : Type α} →
               AdmissibleHTHints Γ h u a →
               GenForm Γ a → GenLevel Γ (typeSort a) →
               Fragment Γ a b →
               AdmissibleHTHints Γ (hWrap a h) u b

data AdmissibleSynthHints {α = α} Γ where
  ashVar     : ∀ {v : NameIn α} →
               AdmissibleSynthHints Γ hNone (TVar v) (lookupVar Γ v)
  ashDef     : ∀ {f : NameIn defScope} →
               AdmissibleSynthHints Γ hNone (TDef f) (getType sig f)
  ashLevel   : AdmissibleSynthHints Γ hNone TLevel (sortType levelSort)
  ashLZero   : AdmissibleSynthHints Γ hNone TLZero levelType
  ashPrimTy  : ∀ (pt : PrimType) → AdmissibleSynthHints Γ hNone (TPrimTy pt) (sortType levelSort)
  ashLit     : ∀ (l : Literal) →
               AdmissibleSynthHints Γ hNone (TLit l) (El levelSort (TPrimTy (litType l)))
  ashInf     : ∀ {n : Nat} →
               AdmissibleSynthHints Γ hNone (TSort (SInf n)) (sortType (SInf (1 + n)))
  ashPropInf : ∀ {n : Nat} →
               AdmissibleSynthHints Γ hNone (TSort (SPropInf n)) (sortType (SInf (1 + n)))
  ashSSetInf : ∀ {n : Nat} →
               AdmissibleSynthHints Γ hNone (TSort (SSSetInf n)) (sortType (SSSetInf (1 + n)))
  ashPi      : ∀ {@0 q : Qty} {@0 x : Name} {k : Sort α} {u : Term α}
                 {l : Sort (α ▸ x)} {v : Term (α ▸ x)} →
               GenLevel Γ k → GenLevel (Γ , x ∶ El k u) l →
               GenForm Γ (El k u) → GenForm (Γ , x ∶ El k u) (El l v) →
               AdmissibleSynthHints Γ hNone (TPi q x (El k u) (El l v)) (sortType (piSort k l))
  ashData    : ∀ {d : NameData} {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)}
                 (let dt = sigData sig d) →
               GenArgs Γ ps (instDataParTel dt) →
               GenArgs Γ ix (instDataIxTel dt ps) →
               AdmissibleSynthHints Γ hNone (TData d ps ix) (sortType (instDataSort dt ps))
  ashRec     : ∀ {rn : NameRec} {ps : TermS α (recParScope rn)}
                 (let rt = sigRecs sig rn) →
               GenArgs Γ ps (instRecParTel rt) →
               AdmissibleSynthHints Γ hNone (TRec rn ps) (sortType (instRecSort rt ps))
  ashTAnn    : ∀ {u : Term α} {a : Type α} →
               GenLevel Γ (typeSort a) → GenForm Γ a →
               AdmissibleHints Γ hNone u a →
               AdmissibleSynthHints Γ hNone (TAnn u a) a
  ashLSuc    : ∀ {h : ElabHints {α = α}} {u : Term α} →
               AdmissibleHints Γ h u levelType →
               AdmissibleSynthHints Γ (hLSuc h) (TLSuc u) levelType
  ashLMax    : ∀ {hu hv : ElabHints {α = α}} {u v : Term α} →
               AdmissibleHints Γ hu u levelType →
               AdmissibleHints Γ hv v levelType →
               AdmissibleSynthHints Γ (hLMax hu hv) (TLMax u v) levelType
  ashWrap    : ∀ {h : ElabHints {α = α}} {u : Term α} {a : Type α} →
               GenLevel Γ (typeSort a) → GenForm Γ a →
               AdmissibleHints Γ h u a →
               AdmissibleSynthHints Γ (hWrap a h) u a
  ashAppWrap : ∀ {@0 q : Qty} {@0 x : Name} {k : Sort α} {b : Type α} {c : Type (α ▸ x)}
                 {hu hv : ElabHints {α = α}} {u v : Term α} →
               requiresHeadAnnotation u ≡ True →
               AdmissibleHints Γ hu u (El k (TPi q x b c)) →
               GenForm Γ (El k (TPi q x b c)) → GenLevel Γ k →
               AdmissibleHints Γ hv v b →
               AdmissibleSynthHints Γ (hApp (Just (El k (TPi q x b c))) hu hv) (TApp u v)
                 (substTop {t = Type} (singScope Γ) (elaborateWithHints hv v) c)
  ashAppSynth : ∀ {@0 q : Qty} {@0 x : Name} {k : Sort α} {b : Type α} {c : Type (α ▸ x)}
                  {mty : Maybe (Type α)} {hu hv : ElabHints {α = α}} {u v : Term α} →
                requiresHeadAnnotation u ≡ False →
                AdmissibleSynthHints Γ hu u (El k (TPi q x b c)) →
                GenForm Γ (El k (TPi q x b c)) →
                AdmissibleHints Γ hv v b →
                AdmissibleSynthHints Γ (hApp mty hu hv) (TApp u v)
                  (substTop {t = Type} (singScope Γ) (elaborateWithHints hv v) c)

data AdmissibleHints {α = α} Γ where
  ahHT       : ∀ {h : ElabHints {α = α}} {u : Term α} {a : Type α} →
               AdmissibleHTHints Γ h u a →
               AdmissibleHints Γ h u a
  ahSynth    : ∀ {h : ElabHints {α = α}} {u : Term α} {a b : Type α} →
               AdmissibleSynthHints Γ h u a →
               Fragment Γ a b →
               AdmissibleHints Γ h u b
  ahLamNone  : ∀ {@0 q : Qty} {@0 x : Name} {k : Sort α} {a : Type α} {b : Type (α ▸ x)}
                 {u : Term (α ▸ x)} →
               GenForm Γ a →
               GenForm (Γ , x ∶ a) (renameTopType {x = x} {y = x} (singScope Γ) b) →
               (renameTopType {x = x} {y = x} (singScope Γ) b ≡ b) →
               LC.SortPath Γ (piSort (typeSort a) (typeSort (renameTopType {x = x} {y = x} (singScope Γ) b))) k →
               AdmissibleHints (Γ , x ∶ a) hNone u b →
               AdmissibleHints Γ hNone (TLam x u) (El k (TPi q x a b))
  ahLam      : ∀ {@0 q : Qty} {@0 x : Name} {k : Sort α} {a : Type α} {b : Type (α ▸ x)}
                 {hb : ∀ {@0 y : Name} → ElabHints {α = α ▸ y}} {u : Term (α ▸ x)} →
               GenForm Γ a →
               GenForm (Γ , x ∶ a) (renameTopType {x = x} {y = x} (singScope Γ) b) →
               (renameTopType {x = x} {y = x} (singScope Γ) b ≡ b) →
               LC.SortPath Γ (piSort (typeSort a) (typeSort (renameTopType {x = x} {y = x} (singScope Γ) b))) k →
               AdmissibleHints (Γ , x ∶ a) (hb {y = x}) u b →
               AdmissibleHints Γ (hLam hb) (TLam x u) (El k (TPi q x a b))
  -- Dependent application with check-only head (inserts `TAnn` using the `Just` hint!)
  ahAppWrap  : ∀ {@0 q : Qty} {@0 x : Name} {k : Sort α} {b : Type α} {c : Type (α ▸ x)}
                 {hu hv : ElabHints {α = α}} {u v : Term α} →
               requiresHeadAnnotation u ≡ True →
               AdmissibleHints Γ hu u (El k (TPi q x b c)) →
               GenForm Γ (El k (TPi q x b c)) → GenLevel Γ k →
               AdmissibleHTHints Γ hv v b →
               StableCodomain Γ v c →
               AdmissibleHints Γ (hApp (Just (El k (TPi q x b c))) hu hv) (TApp u v)
                 (substTop {t = Type} (singScope Γ) v c)
  -- Dependent application with already-synthesizable head (inserts ZERO extra head `TAnn`!)
  ahAppSynth : ∀ {@0 q : Qty} {@0 x : Name} {k : Sort α} {b : Type α} {c : Type (α ▸ x)}
                 {mty : Maybe (Type α)} {hu hv : ElabHints {α = α}} {u v : Term α} →
               requiresHeadAnnotation u ≡ False →
               AdmissibleSynthHints Γ hu u (El k (TPi q x b c)) →
               GenForm Γ (El k (TPi q x b c)) →
               AdmissibleHTHints Γ hv v b →
               StableCodomain Γ v c →
               AdmissibleHints Γ (hApp mty hu hv) (TApp u v)
                 (substTop {t = Type} (singScope Γ) v c)
  -- Let expression with check-only bound term (wraps bound term & transports body from source context!)
  ahLetWrap  : ∀ {@0 x : Name} {a c : Type α}
                 {hu : ElabHints {α = α}} {u : Term α} {v : Term (α ▸ x)} →
               requiresHeadAnnotation u ≡ True →
               AdmissibleHints Γ hu u a →
               GenForm Γ a → GenLevel Γ (typeSort a) →
               CtxInsensitiveCheck (CtxLet Γ x u a) v (weakenType (subBindDrop {y = x} subRefl) c) →
               synEqType c c ≡ Just (Erased refl) →
               AdmissibleHints Γ (hLet (Just a) hu (λ {_} → hNone)) (TLet x u v) c
  -- Let expression with general body hints (works for ANY body hint `hv`!)
  ahLetBody  : ∀ {@0 x : Name} {a c : Type α}
                 {hu : ElabHints {α = α}} {hv : ∀ {@0 y : Name} → ElabHints {α = α ▸ y}}
                 {u : Term α} {v : Term (α ▸ x)} →
               requiresHeadAnnotation u ≡ True →
               AdmissibleHints Γ hu u a →
               GenForm Γ a → GenLevel Γ (typeSort a) →
               AdmissibleHints (CtxLet Γ x (TAnn (elaborateWithHints hu u) a) a) (hv {y = x}) v
                 (weakenType (subBindDrop {y = x} subRefl) c) →
               Fragment Γ (substTop {t = Type} (singScope Γ) (TAnn (elaborateWithHints hu u) a)
                                    (weakenType (subBindDrop {y = x} subRefl) c)) c →
               AdmissibleHints Γ (hLet (Just a) hu hv) (TLet x u v) c
  -- Let expression with already-synthesizable bound term (inserts ZERO extra `TAnn`!)
  ahLetSynth : ∀ {@0 x : Name} {a c : Type α} {mty : Maybe (Type α)}
                 {hu : ElabHints {α = α}} {hv : ∀ {@0 y : Name} → ElabHints {α = α ▸ y}}
                 {u : Term α} {v : Term (α ▸ x)} →
               requiresHeadAnnotation u ≡ False →
               AdmissibleSynthHints Γ hu u a →
               GenForm Γ a →
               AdmissibleHints (CtxLet Γ x (elaborateWithHints hu u) a) (hv {y = x}) v
                 (weakenType (subBindDrop {y = x} subRefl) c) →
               Fragment Γ (substTop {t = Type} (singScope Γ) (elaborateWithHints hu u)
                                    (weakenType (subBindDrop {y = x} subRefl) c)) c →
               AdmissibleHints Γ (hLet mty hu hv) (TLet x u v) c
  -- Record projection with check-only target (e.g., TRecCon)
  ahProjWrap : ∀ {rn : NameRec} {rsort : Sort α} {ps : TermS α (recParScope rn)}
                 {f : NameProj rn} {hu : ElabHints {α = α}} {u : Term α} {res : Type α} →
               requiresHeadAnnotation u ≡ True →
               AdmissibleHTHints Γ hu u (El rsort (TRec rn ps)) →
               GenForm Γ (El rsort (TRec rn ps)) → GenLevel Γ rsort →
               (∀ {u' : Term α} → HeadTransparent Γ u u' →
                 propProjOk rsort (typeSort (E.field-type Γ u' ps f)) ≡ True ×
                 Fragment Γ (E.field-type Γ u' ps f) res) →
               AdmissibleHints Γ (hProj (Just (El rsort (TRec rn ps))) hu) (TProj {rn = rn} u f) res
  -- Record projection with already-synthesizable target
  ahProjSynth : ∀ {rn : NameRec} {rsort : Sort α} {ps : TermS α (recParScope rn)}
                  {f : NameProj rn} {mty : Maybe (Type α)} {hu : ElabHints {α = α}}
                  {u : Term α} {res : Type α} →
                requiresHeadAnnotation u ≡ False →
                AdmissibleSynthHints Γ hu u (El rsort (TRec rn ps)) →
                GenForm Γ (El rsort (TRec rn ps)) →
                propProjOk rsort (typeSort (E.field-type Γ (elaborateWithHints hu u) ps f)) ≡ True →
                Fragment Γ (E.field-type Γ (elaborateWithHints hu u) ps f) res →
                AdmissibleHints Γ (hProj mty hu) (TProj {rn = rn} u f) res
  -- Universe formation (no universal level-annotation premise!)
  ahType     : ∀ {l : Term α} →
               AdmissibleHints Γ hNone l levelType → LC.Below Γ l Zero l →
               AdmissibleHints Γ hNone (TSort (STyp l)) (sortType (STyp (TLSuc l)))
  ahProp     : ∀ {l : Term α} →
               AdmissibleHints Γ hNone l levelType → LC.Below Γ l Zero l →
               AdmissibleHints Γ hNone (TSort (SProp l)) (sortType (STyp (TLSuc l)))
  ahSSet     : ∀ {l : Term α} →
               AdmissibleHints Γ hNone l levelType → LC.Below Γ l Zero l →
               AdmissibleHints Γ hNone (TSort (SSSet l)) (sortType (SSSet (TLSuc l)))
  -- Explicit conversion wrapper hint
  ahWrap     : ∀ {h : ElabHints {α = α}} {u : Term α} {a b : Type α} →
               AdmissibleHints Γ h u a →
               GenForm Γ a → GenLevel Γ (typeSort a) →
               Fragment Γ a b →
               AdmissibleHints Γ (hWrap a h) u b

-- =========================================================================
-- 2. Mutual Soundness Proofs (`admissible-hints-sound`)
-- =========================================================================

@0 admissible-ht-sound : ∀ {Γ : Context α} {h : ElabHints {α = α}} {u : Term α} {a : Type α} →
  AdmissibleHTHints Γ h u a →
  GenCheck Γ (elaborateWithHints h u) a × HeadTransparent Γ u (elaborateWithHints h u)
@0 admissible-synth-sound : ∀ {Γ : Context α} {h : ElabHints {α = α}} {u : Term α} {a : Type α} →
  AdmissibleSynthHints Γ h u a →
  GenSynth Γ (elaborateWithHints h u) a
@0 admissible-hints-sound : ∀ {Γ : Context α} {h : ElabHints {α = α}} {u : Term α} {a : Type α} →
  AdmissibleHints Γ h u a →
  GenCheck Γ (elaborateWithHints h u) a

admissible-ht-sound (ahtVar f) = GenCheck.via tt GenSynth.var f , ht-refl
admissible-ht-sound (ahtDef f) = GenCheck.via tt GenSynth.def f , ht-refl
admissible-ht-sound ahtLevel = GenCheck.via tt GenSynth.level (Fragment.same refl) , ht-refl
admissible-ht-sound ahtLZero = genCheck-lzero , ht-refl
admissible-ht-sound (ahtPrimTy pt) = GenCheck.via tt (GenSynth.prim-ty pt) (Fragment.same refl) , ht-refl
admissible-ht-sound (ahtLit l f) = GenCheck.via tt (GenSynth.lit l) f , ht-refl
admissible-ht-sound (ahtInf f) = GenCheck.via tt GenSynth.inf f , ht-refl
admissible-ht-sound (ahtPropInf f) = GenCheck.via tt GenSynth.prop-inf f , ht-refl
admissible-ht-sound (ahtSSetInf f) = GenCheck.via tt GenSynth.sset-inf f , ht-refl
admissible-ht-sound (ahtPi gl gk fu fv f) = GenCheck.via tt (GenSynth.pi gl gk fu fv) f , ht-refl
admissible-ht-sound (ahtData gp gi f) = GenCheck.via tt (GenSynth.family gp gi) f , ht-refl
admissible-ht-sound (ahtRec gp f) = GenCheck.via tt (GenSynth.record-type gp) f , ht-refl
admissible-ht-sound {Γ = Γ} (ahtDataCon {d = d} {ps = ps} gp gu f) =
  GenCheck.construct (redWhnf-gen Γ (TData d ps _) refl) gp gu f , ht-refl
admissible-ht-sound {Γ = Γ} (ahtRecCon {rn = rn} {ps = ps} gp ga f) =
  GenCheck.build-record (redWhnf-gen Γ (TRec rn ps) refl) gp ga f , ht-refl
admissible-ht-sound (ahtTAnn gl fa au f) =
  GenCheck.via tt (GenSynth.ann gl fa (admissible-hints-sound au)) f , ht-refl
admissible-ht-sound (ahtWrap {a = a} ah fa la f) =
  let chk , ht = admissible-ht-sound ah
  in GenCheck.via tt (GenSynth.ann la fa chk) f , ht-wrap a ht

admissible-synth-sound ashVar = GenSynth.var
admissible-synth-sound ashDef = GenSynth.def
admissible-synth-sound ashLevel = GenSynth.level
admissible-synth-sound ashLZero = GenSynth.lzero
admissible-synth-sound (ashPrimTy pt) = GenSynth.prim-ty pt
admissible-synth-sound (ashLit l) = GenSynth.lit l
admissible-synth-sound ashInf = GenSynth.inf
admissible-synth-sound ashPropInf = GenSynth.prop-inf
admissible-synth-sound ashSSetInf = GenSynth.sset-inf
admissible-synth-sound (ashPi gl gk fu fv) = GenSynth.pi gl gk fu fv
admissible-synth-sound (ashData gp gi) = GenSynth.family gp gi
admissible-synth-sound (ashRec gp) = GenSynth.record-type gp
admissible-synth-sound (ashTAnn gl fa au) = GenSynth.ann gl fa (admissible-hints-sound au)
admissible-synth-sound (ashLSuc au) = GenSynth.lsuc (admissible-hints-sound au)
admissible-synth-sound (ashLMax au av) = GenSynth.lmax (admissible-hints-sound au) (admissible-hints-sound av)
admissible-synth-sound (ashWrap gl fa au) = GenSynth.ann gl fa (admissible-hints-sound au)
admissible-synth-sound {Γ = Γ} (ashAppWrap {q = q} {x = x} {b = b} {c = c} {u = u} req au formPi levPi av)
  with requiresHeadAnnotation u | req
... | True | refl =
  let ann = GenSynth.ann levPi formPi (admissible-hints-sound au)
  in GenSynth.app ann (redWhnf-gen Γ (TPi q x b c) refl) formPi (admissible-hints-sound av)
admissible-synth-sound {Γ = Γ} (ashAppSynth {q = q} {x = x} {b = b} {c = c} {mty = Nothing} {u = u} _ su formPi av) =
  GenSynth.app (admissible-synth-sound su) (redWhnf-gen Γ (TPi q x b c) refl) formPi (admissible-hints-sound av)
admissible-synth-sound {Γ = Γ} (ashAppSynth {q = q} {x = x} {b = b} {c = c} {mty = Just _} {u = u} req su formPi av)
  with requiresHeadAnnotation u | req
... | False | refl =
  GenSynth.app (admissible-synth-sound su) (redWhnf-gen Γ (TPi q x b c) refl) formPi (admissible-hints-sound av)

@0 admissible-synth-ordinary : ∀ {Γ : Context α} {h : ElabHints {α = α}} {u : Term α} {a : Type α} →
  AdmissibleSynthHints Γ h u a → Ordinary (elaborateWithHints h u)
admissible-synth-ordinary ashVar = tt
admissible-synth-ordinary ashDef = tt
admissible-synth-ordinary ashLevel = tt
admissible-synth-ordinary ashLZero = tt
admissible-synth-ordinary (ashPrimTy _) = tt
admissible-synth-ordinary (ashLit _) = tt
admissible-synth-ordinary ashInf = tt
admissible-synth-ordinary ashPropInf = tt
admissible-synth-ordinary ashSSetInf = tt
admissible-synth-ordinary (ashPi _ _ _ _) = tt
admissible-synth-ordinary (ashData _ _) = tt
admissible-synth-ordinary (ashRec _) = tt
admissible-synth-ordinary (ashTAnn _ _ _) = tt
admissible-synth-ordinary (ashLSuc _) = tt
admissible-synth-ordinary (ashLMax _ _) = tt
admissible-synth-ordinary (ashWrap _ _ _) = tt
admissible-synth-ordinary (ashAppWrap _ _ _ _ _) = tt
admissible-synth-ordinary (ashAppSynth _ _ _ _) = tt

admissible-hints-sound (ahHT ah) = fst (admissible-ht-sound ah)
admissible-hints-sound (ahSynth as f) =
  GenCheck.via (admissible-synth-ordinary as) (admissible-synth-sound as) f
admissible-hints-sound {Γ = Γ} (ahLamNone {q = q} {x = x} {a = a} {b = b} fa fb eq sp ab) =
  let chk = subst0 (λ ty → GenCheck (Γ , x ∶ a) _ ty) (sym eq) (admissible-hints-sound ab)
  in GenCheck.lam (redWhnf-gen Γ (TPi q x a b) refl) fa fb chk sp
admissible-hints-sound {Γ = Γ} (ahLam {q = q} {x = x} {a = a} {b = b} fa fb eq sp ab) =
  let chk = subst0 (λ ty → GenCheck (Γ , x ∶ a) _ ty) (sym eq) (admissible-hints-sound ab)
  in GenCheck.lam (redWhnf-gen Γ (TPi q x a b) refl) fa fb chk sp
admissible-hints-sound {Γ = Γ} (ahAppWrap {q = q} {x = x} {b = b} {c = c} {hv = hv} {u = u} {v = v} req au formPi levPi av sc)
  with requiresHeadAnnotation u | req
... | True | refl =
  let ann = GenSynth.ann levPi formPi (admissible-hints-sound au)
      cv , htv = admissible-ht-sound av
      syn = GenSynth.app ann (redWhnf-gen Γ (TPi q x b c) refl) formPi cv
      br  = stableCodomain-to-substCompat (elaborateWithHints-annotated hv v) htv sc
  in GenCheck.via tt syn (scFrag br)
admissible-hints-sound {Γ = Γ} (ahAppSynth {q = q} {x = x} {b = b} {c = c} {mty = Nothing} {hv = hv} {u = u} {v = v} _ su formPi av sc) =
  let cv , htv = admissible-ht-sound av
      syn = GenSynth.app (admissible-synth-sound su) (redWhnf-gen Γ (TPi q x b c) refl) formPi cv
      br  = stableCodomain-to-substCompat (elaborateWithHints-annotated hv v) htv sc
  in GenCheck.via tt syn (scFrag br)
admissible-hints-sound {Γ = Γ} (ahAppSynth {q = q} {x = x} {b = b} {c = c} {mty = Just _} {hv = hv} {u = u} {v = v} req su formPi av sc)
  with requiresHeadAnnotation u | req
... | False | refl =
  let cv , htv = admissible-ht-sound av
      syn = GenSynth.app (admissible-synth-sound su) (redWhnf-gen Γ (TPi q x b c) refl) formPi cv
      br  = stableCodomain-to-substCompat (elaborateWithHints-annotated hv v) htv sc
  in GenCheck.via tt syn (scFrag br)
admissible-hints-sound {Γ = Γ} (ahLetWrap {x = x} {a = a} {c = c} {hu = hu} {u = u} {v = v} req au formA levA cic synEq)
  with requiresHeadAnnotation u | req
... | True | refl =
  let eu = mkElabCheck (elaborateWithHints hu u) (elaborateWithHints-annotated hu u) (admissible-hints-sound au)
      ec = elaborate-let-from-source-ctx eu formA levA cic synEq
  in ecCheck ec
admissible-hints-sound {Γ = Γ} (ahLetBody {x = x} {a = a} {u = u} req au formA levA av frag)
  with requiresHeadAnnotation u | req
... | True | refl =
  let ann = GenSynth.ann levA formA (admissible-hints-sound au)
  in GenCheck.let-at ann formA (admissible-hints-sound av) frag
admissible-hints-sound {Γ = Γ} (ahLetSynth {mty = Nothing} _ su formA av frag) =
  GenCheck.let-at (admissible-synth-sound su) formA (admissible-hints-sound av) frag
admissible-hints-sound {Γ = Γ} (ahLetSynth {mty = Just _} {u = u} req su formA av frag)
  with requiresHeadAnnotation u | req
... | False | refl =
  GenCheck.let-at (admissible-synth-sound su) formA (admissible-hints-sound av) frag
admissible-hints-sound {Γ = Γ} (ahProjWrap {rn = rn} {rsort = rsort} {ps = ps} {f = f} {u = u} req au formR levR compat)
  with requiresHeadAnnotation u | req
... | True | refl =
  let cu , htu = admissible-ht-sound au
      ht' = ht-wrap (El rsort (TRec rn ps)) htu
      pok' , frg = compat ht'
      ann = GenSynth.ann levR formR cu
      syn = GenSynth.project ann (redWhnf-gen Γ (TRec rn ps) refl) formR pok'
  in GenCheck.via tt syn frg
admissible-hints-sound {Γ = Γ} (ahProjSynth {rn = rn} {rsort = rsort} {ps = ps} {f = f} {mty = Nothing} _ su formR pok frg) =
  let syn = GenSynth.project (admissible-synth-sound su) (redWhnf-gen Γ (TRec rn ps) refl) formR pok
  in GenCheck.via tt syn frg
admissible-hints-sound {Γ = Γ} (ahProjSynth {rn = rn} {rsort = rsort} {ps = ps} {f = f} {mty = Just _} {u = u} req su formR pok frg)
  with requiresHeadAnnotation u | req
... | False | refl =
  let syn = GenSynth.project (admissible-synth-sound su) (redWhnf-gen Γ (TRec rn ps) refl) formR pok
  in GenCheck.via tt syn frg
admissible-hints-sound (ahType al bl) =
  GenCheck.via tt (GenSynth.universe (admissible-hints-sound al)) (fragment-sortType-suc-typ ht-refl bl)
admissible-hints-sound (ahProp al bl) =
  GenCheck.via tt (GenSynth.prop (admissible-hints-sound al)) (fragment-sortType-suc-typ ht-refl bl)
admissible-hints-sound (ahSSet al bl) =
  GenCheck.via tt (GenSynth.sset (admissible-hints-sound al)) (fragment-sortType-suc-sset ht-refl bl)
admissible-hints-sound (ahWrap au fa la f) =
  GenCheck.via tt (GenSynth.ann la fa (admissible-hints-sound au)) f
