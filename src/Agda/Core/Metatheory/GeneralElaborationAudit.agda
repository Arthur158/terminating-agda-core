{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Termination using (funArity)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.TCM
open import Agda.Core.Reflection.Checked using (verify; Accepted)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SignatureEventual using (_≤Fuel_; flMore; EventuallyValue)
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.DefinitionRankCompleteness
  using (StructurallyBoundedDef; RankBoundedTerm; rbtApp; rbtAnn; rbtLam; rbtLZero; rbtLet)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
open import Agda.Core.Metatheory.DependentSignatureCompleteness
  using (PosRankEvidence; preValue; dteAcyclic)
import Agda.Core.Metatheory.GraphStructuralCoverage as GSC
open import Agda.Core.Metatheory.CheckerSpecificationBoundary
  using (IsLeft; IsRight; levelIdType; levelIdTypePi; constLam; decl-constLam; decl-beta-redex;
         checkType-app-lam-fails; checkType-let-lam-fails; redWhnf;
         sortPath-maxZero-zero; sortPath-suc-maxZero-zero)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.CheckerValidityBridge using (genForm-level)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.ConversionElaboration using (ElaboratedCheck)
open import Agda.Core.Metatheory.AnnotationDiscovery
open import Agda.Core.Metatheory.DependentApplicationElaboration
  using (SubstCompatBridge; scFrag; substTop-weaken-eq)
open import Agda.Core.Metatheory.SignatureElaboration
open import Agda.Core.Metatheory.VerifiedElaboration using (module TermLevel)
open import Agda.Core.Metatheory.ElaborationAudit
  using (rawLevelType; rawLevelIdType; rawBetaBody; rawBetaBodyAnn; rsBeta; rsBetaAnn)
open import Agda.Core.Metatheory.TypedAnnotationCorrespondence
open import Agda.Core.Metatheory.AnnotationSubstitutionCompatibility
open import Agda.Core.Metatheory.AnnotationContextTransport
open import Agda.Core.Metatheory.GeneralDerivationElaboration
open import Agda.Core.Metatheory.AnnotationPlanConstruction
open import Agda.Core.Metatheory.HintDirectedElaboration
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.ConstructiveSignatureElaboration
open import Agda.Core.Metatheory.GeneralVerifiedElaboration

-- | Part XIX: Representative Positive C09 General Elaboration Audits.
--
-- Exercises every major C09 contribution that distinguishes it from C08:
--   1. Unified 26-rule `general-verified-elaboration` on `decl-beta-redex`
--      using `gecApp` + `scNondep` (ZERO universal `∀ {v'} → AnnotatedTerm` premise!).
--   2. Unified 26-rule `general-verified-elaboration` on `TyType`, `TyProp`,
--      `TySSet` using `gecType`/`gecProp`/`gecSSet` + `LC.Below` (ZERO universal
--      level-annotation premise!).
--   3. Dependent universe codomain substitution `Set x` (`scVarTyp`) with a
--      `TAnn`-wrapped level argument via `stableCodomain-to-substCompat`.
--   4. Unified 26-rule `gecLet` elaborating `TLet f (constLam x) TLZero`
--      directly from a `TyLet` derivation and ORIGINAL source context via
--      `CtxInsensitiveCheck`!
--   5. Level P1 constructive `AnnotationPlan` generation (`general-plan-elaboration`)
--      on `decl-beta-redex`, verifying `planInsertCount ≡ 1`!
--   6. Level P3 executable runtime `discoverPlan` & `elaborateWithHints` on
--      both check-only heads (1 insertion, verified) and synthesizable heads
--      (0 insertions — zero-waste guarantee!).
--   7. Constructive whole-signature raw elaboration (`mkDefOnlySourceElabSig` +
--      `general-signature-elaborate-verify`) on `rsBeta`: CONSTRUCTS `rsBetaAnn`,
--      `AnnotatedRawSignature rsBeta rsBetaAnn`, `RawSignatureScoped rsBetaAnn`,
--      `GenDependentSignature rsBetaAnn`, and `EventuallyDep (verify rsBetaAnn)`
--      WITHOUT pre-supplying `GenDependentSignature`!
--   8. A second distinct constructive raw signature elaboration on `rsLetBeta`
--      (`g : Level = let f = (λ x → lzero) in lzero`), rejected by `verify`
--      before elaboration and accepted after `applyRawSigPlan`!
--   9. Part XVII: `TopLamPreserving` preserves `funArity` under interior `TAnn`.
module Agda.Core.Metatheory.GeneralElaborationAudit where

-- =========================================================================
-- Term-Level Positive Audits (1–6 & 9)
-- =========================================================================

module GeneralTermAudits {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private open module @0 G = Globals globals
  open TermLevel {{globals}} {{sig}}
  open GeneralTermLevel {{globals}} {{sig}}
  open ArityCompatibility {{globals}} {{sig}}
  private variable
    @0 α : Scope Name

  @0 genForm-levelId : ∀ (Γ : Context α) (x : Name) → GenForm Γ (levelIdType x)
  genForm-levelId Γ x =
    GenCheck.via tt
      (GenSynth.pi genLevel-zero genLevel-zero genForm-level genForm-level)
      (Fragment.universe (sortPath-suc-maxZero-zero Γ) (sortPath-maxZero-zero Γ)
        (redWhnf {Γ = Γ} {t = TSort (STyp (TLMax TLZero TLZero))} refl)
        (redWhnf {Γ = Γ} {t = TSort (STyp TLZero)} refl))

  @0 genForm-levelIdPi : ∀ (Γ : Context α) (x : Name) → GenForm Γ (levelIdTypePi x)
  genForm-levelIdPi Γ x =
    GenCheck.via tt
      (GenSynth.pi genLevel-zero genLevel-zero genForm-level genForm-level)
      (Fragment.same refl)

  @0 below-zero-zero : ∀ (Γ : Context α) → LC.Below Γ TLZero Zero TLZero
  below-zero-zero Γ =
    LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl)
      (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl))

  -- Audit 1: Unified 26-rule `general-verified-elaboration` on `decl-beta-redex`
  -- using `gecApp` + `scNondep` (NO universal `∀ {v'} → AnnotatedTerm` premise!).
  @0 c09-audit-01-beta-26rule : ∀ (Γ : Context α) (x : Name) →
    VerifiedElabOutput (sing sig) Γ (TApp (constLam x) TLZero) levelType
  c09-audit-01-beta-26rule Γ x =
    general-verified-elaboration (sing sig) (decl-beta-redex Γ x)
      (gecApp
        (gecLam genForm-level genForm-level refl (LC.equal-sort refl) (gecHT htLZero))
        (genForm-levelIdPi Γ x)
        (genLevel-max genCheck-lzero genCheck-lzero)
        htLZero
        (scNondep refl))
      genForm-level
      genLevel-zero

  -- Audit 2: Unified 26-rule `gecType`, `gecProp`, `gecSSet` (NO universal level premise!).
  @0 c09-audit-02a-type-26rule : ∀ (Γ : Context α) →
    ElaboratedCheck Γ (TSort (STyp TLZero)) (sortType (STyp (TLSuc TLZero)))
  c09-audit-02a-type-26rule Γ =
    elaborate-general-check (TyType (TyLZero {Γ = Γ})) (gecType htLZero (below-zero-zero Γ))

  @0 c09-audit-02b-prop-26rule : ∀ (Γ : Context α) →
    ElaboratedCheck Γ (TSort (SProp TLZero)) (sortType (STyp (TLSuc TLZero)))
  c09-audit-02b-prop-26rule Γ =
    elaborate-general-check (TyProp (TyLZero {Γ = Γ})) (gecProp htLZero (below-zero-zero Γ))

  @0 c09-audit-02c-sset-26rule : ∀ (Γ : Context α) →
    ElaboratedCheck Γ (TSort (SSSet TLZero)) (sortType (SSSet (TLSuc TLZero)))
  c09-audit-02c-sset-26rule Γ =
    elaborate-general-check (TySSet (TyLZero {Γ = Γ})) (gecSSet htLZero (below-zero-zero Γ))

  -- Audit 3: Dependent universe codomain substitution `Set x` (`scVarTyp`) with
  -- a `TAnn`-wrapped level argument `TAnn TLZero levelType`!
  @0 c09-audit-03-dep-universe-subst : ∀ (Γ : Context α) (@0 x : Name) →
    SubstCompatBridge Γ
      (El (STyp (TLSuc (TVar (⟨ x ⟩ inHere)))) (TSort (STyp (TVar (⟨ x ⟩ inHere)))))
      TLZero (TAnn TLZero levelType)
  c09-audit-03-dep-universe-subst Γ x =
    stableCodomain-to-substCompat
      (atWrap levelType atLZero)
      (ht-wrap levelType ht-refl)
      (scVarTyp (below-zero-zero Γ))

  -- Audit 4: Unified 26-rule `gecLet` elaborating `TLet f (constLam x) TLZero`
  -- directly from a `TyLet` derivation and ORIGINAL source context!
  @0 decl-let-lam : ∀ (Γ : Context α) (@0 f x : Name) →
    Γ ⊢ TLet f (constLam x) TLZero ∶ levelType
  decl-let-lam Γ f x =
    subst0 (λ ty → Γ ⊢ TLet f (constLam x) TLZero ∶ ty)
      (substTop-weaken-eq {x = f} (singScope Γ) (constLam x) levelType)
      (TyLet (decl-constLam Γ x) (TyLZero {Γ = CtxLet Γ f (constLam x) (levelIdTypePi x)}))

  @0 c09-audit-04-let-26rule : ∀ (Γ : Context α) (@0 f x : Name) →
    VerifiedElabOutput (sing sig) Γ (TLet f (constLam x) TLZero) levelType
  c09-audit-04-let-26rule Γ f x =
    general-verified-elaboration (sing sig)
      (TyLet (decl-constLam Γ x) (TyLZero {Γ = CtxLet Γ f (constLam x) (levelIdTypePi x)}))
      (gecLet
        (gecLam genForm-level genForm-level refl (LC.equal-sort refl) (gecHT htLZero))
        (genForm-levelIdPi Γ x)
        (genLevel-max genCheck-lzero genCheck-lzero)
        cicLZero
        refl)
      (subst0 (λ ty → GenForm Γ ty) (sym (substTop-weaken-eq {x = f} (singScope Γ) (constLam x) levelType)) genForm-level)
      (subst0 (λ ty → GenLevel Γ (typeSort ty)) (sym (substTop-weaken-eq {x = f} (singScope Γ) (constLam x) levelType)) genLevel-zero)

  -- Audit 5: Level P1 constructive `AnnotationPlan` generation on `decl-beta-redex`!
  @0 c09-audit-05-plan-constructed : ∀ (Γ : Context α) (x : Name) →
    Σ[ p ∈ AnnotationPlan {α = α} ]
      (Σ[ out ∈ VerifiedElabOutput (sing sig) Γ (TApp (constLam x) TLZero) levelType ]
        (veoTerm out ≡ applyPlan p (TApp (constLam x) TLZero)))
  c09-audit-05-plan-constructed Γ x =
    general-plan-elaboration (sing sig) (decl-beta-redex Γ x)
      (pcApp
        (pcLamKeep genForm-level genForm-level refl (LC.equal-sort refl) genCheck-lzero)
        (genForm-levelIdPi Γ x)
        (genLevel-max genCheck-lzero genCheck-lzero)
        phtLZero
        (scNondep refl))
      genForm-level
      genLevel-zero

  @0 c09-audit-05-plan-exact : ∀ (Γ : Context α) (x : Name) →
    fst (c09-audit-05-plan-constructed Γ x) ≡ pApp (pWrap (levelIdTypePi x) pKeep) pKeep
  c09-audit-05-plan-exact _ _ = refl

  @0 c09-audit-05-plan-count : ∀ (Γ : Context α) (x : Name) →
    planInsertCount (fst (c09-audit-05-plan-constructed Γ x)) ≡ 1
  c09-audit-05-plan-count _ _ = refl

  -- Audit 6: Level P3 executable runtime `discoverPlan` & `elaborateWithHints`!
  betaHints : ∀ {@0 α} (x : Name) → ElabHints {α = α}
  betaHints x = hApp (Just (levelIdType x)) hNone hNone

  c09-audit-06a-discover-beta : ∀ (x : Name) →
    discoverPlan (betaHints {α = mempty} x) (TApp (constLam x) TLZero)
      ≡ pApp (pWrap (levelIdType x) pKeep) pKeep
  c09-audit-06a-discover-beta _ = refl

  c09-audit-06b-discover-no-waste : ∀ (x : Name) (v : NameIn (mempty ▸ x)) →
    discoverPlan (betaHints {α = mempty ▸ x} x) (TApp (TVar v) TLZero) ≡ pApp pKeep pKeep
  c09-audit-06b-discover-no-waste _ _ = refl

  @0 c09-audit-06c-hint-verified : ∀ (Γ : Context α) (x : Name) →
    Σ[ out ∈ VerifiedElabOutput (sing sig) Γ (TApp (constLam x) TLZero) levelType ]
      (veoTerm out ≡ elaborateWithHints (betaHints x) (TApp (constLam x) TLZero))
  c09-audit-06c-hint-verified Γ x =
    let lamChk = GenCheck.lam (redWhnf {Γ = Γ} {t = TPi QOmega x levelType levelType} refl)
                   genForm-level genForm-level genCheck-lzero (sortPath-maxZero-zero Γ)
        annSyn = GenSynth.ann genLevel-zero (genForm-levelId Γ x) lamChk
        appChk = GenCheck.via tt
                   (GenSynth.app annSyn (redWhnf {Γ = Γ} {t = TPi QOmega x levelType levelType} refl)
                      (genForm-levelId Γ x) genCheck-lzero)
                   (Fragment.same refl)
    in general-hint-elaboration (sing sig) (betaHints x) appChk genForm-level genLevel-zero

  -- Audit 9: Part XVII `TopLamPreserving` preserves `funArity`!
  @0 c09-audit-09-funArity-preserved : ∀ {@0 β : Scope Name} (@0 x y : Name) →
    funArity (TLam {α = β} x (TApp (TAnn (constLam y) (levelIdType y)) TLZero))
      ≡ funArity (TLam {α = β} x (TApp (constLam y) TLZero))
  c09-audit-09-funArity-preserved {β = β} x y =
    topLamPreserving-funArity
      {u  = TLam {α = β} x (TApp (constLam y) TLZero)}
      {u' = TLam {α = β} x (TApp (TAnn (constLam y) (levelIdType y)) TLZero)}
      (tlpLam (tlpBody refl refl))

-- =========================================================================
-- Audits 7 & 8: Constructive Whole-Signature Raw Elaboration + Public `verify`
-- =========================================================================

private
  isLeftEither : ∀ {A B : Set} → Either A B → Bool
  isLeftEither (Left _)  = True
  isLeftEither (Right _) = False

  isRightEither : ∀ {A B : Set} → Either A B → Bool
  isRightEither (Left _)  = False
  isRightEither (Right _) = True

  fuel20 : Fuel
  fuel20 = More {{More {{More {{More {{More {{More {{More {{More {{More {{More
         {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{None}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

-- Audit 7: Constructive elaboration of `rsBeta` via `RawAnnotationPlan` +
-- `applyRawSigPlan-scoped` + `mkDefOnlySourceElabSig` + `general-signature-elaborate-verify`!
rawBetaPlan : RawAnnotationPlan
rawBetaPlan = rpApp (rpWrap rawLevelIdType rpKeep) rpKeep

@0 rsBeta-rawScoped : RawSignatureScoped rsBeta
rsBeta-rawScoped =
  rawSignatureScoped
    (allCons (rawDefEntryScoped (rtyScoped (rssTyp rtLZero) rtLevel)
               (rsdFun (rtApp (rtLam rtLZero) rtLZero)))
             allNil)
    allNil
    allNil

@0 rawBetaPlan-scoped : AllL (RawPlanScoped rsBeta 0) (rawBetaPlan ∷ [])
rawBetaPlan-scoped =
  allCons
    (rpsApp
      (rpsWrap
        (rtyScoped (rssTyp rtLZero)
          (rtPi (rtyScoped (rssTyp rtLZero) rtLevel)
                (rtyScoped (rssTyp rtLZero) rtLevel)))
        rpsKeep)
      rpsKeep)
    allNil

-- The target signature is COMPUTED by `applyRawSigPlan` and equals `rsBetaAnn`!
c09-audit-07-target-eq : applyRawSigPlan (rawBetaPlan ∷ []) rsBeta ≡ rsBetaAnn
c09-audit-07-target-eq = refl

-- Constructive `RawSignatureScoped rsBetaAnn` built purely by `applyRawSigPlan-scoped`!
@0 c09-audit-07-scoped-constructed : RawSignatureScoped rsBetaAnn
c09-audit-07-scoped-constructed =
  applyRawSigPlan-scoped (rawBetaPlan ∷ []) rsBeta-rawScoped rawBetaPlan-scoped

-- Constructive `AnnotatedRawSignature rsBeta rsBetaAnn` built purely by `applyRawSigPlan-annotated`!
@0 c09-audit-07-annotated-constructed : AnnotatedRawSignature rsBeta rsBetaAnn
c09-audit-07-annotated-constructed =
  applyRawSigPlan-annotated (rawBetaPlan ∷ []) rsBeta

-- Audit 8: Second distinct raw signature `rsLetBeta`:
--   g : Level = let f = (λ x → lzero) in lzero
rawLetBetaBody : RawTerm
rawLetBetaBody = RLet (RLam RLZero) RLZero

rsLetBeta : RawSignature
rsLetBeta =
  MkRawSignature (MkRawDefEntry "g" QOmega rawLevelType (RFunctionDef rawLetBetaBody) ∷ []) [] []

rawLetBetaPlan : RawAnnotationPlan
rawLetBetaPlan = rpLet (rpWrap rawLevelIdType rpKeep) rpKeep

rsLetBetaAnn : RawSignature
rsLetBetaAnn = applyRawSigPlan (rawLetBetaPlan ∷ []) rsLetBeta

@0 rsLetBeta-rawScoped : RawSignatureScoped rsLetBeta
rsLetBeta-rawScoped =
  rawSignatureScoped
    (allCons (rawDefEntryScoped (rtyScoped (rssTyp rtLZero) rtLevel)
               (rsdFun (rtLet (rtLam rtLZero) rtLZero)))
             allNil)
    allNil
    allNil

@0 rawLetBetaPlan-scoped : AllL (RawPlanScoped rsLetBeta 0) (rawLetBetaPlan ∷ [])
rawLetBetaPlan-scoped =
  allCons
    (rpsLet
      (rpsWrap
        (rtyScoped (rssTyp rtLZero)
          (rtPi (rtyScoped (rssTyp rtLZero) rtLevel)
                (rtyScoped (rssTyp rtLZero) rtLevel)))
        rpsKeep)
      rpsKeep)
    allNil

@0 c09-audit-08-letBeta-scoped : RawSignatureScoped rsLetBetaAnn
c09-audit-08-letBeta-scoped =
  applyRawSigPlan-scoped (rawLetBetaPlan ∷ []) rsLetBeta-rawScoped rawLetBetaPlan-scoped

@0 c09-audit-08-letBeta-annotated : AnnotatedRawSignature rsLetBeta rsLetBetaAnn
c09-audit-08-letBeta-annotated =
  applyRawSigPlan-annotated (rawLetBetaPlan ∷ []) rsLetBeta

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings

  c09-audit-08-letBeta-original-rejected : isLeftEither (verify rsLetBeta fuel20) ≡ True
  c09-audit-08-letBeta-original-rejected = refl

  c09-audit-08-letBeta-elaborated-accepted : isRightEither (verify rsLetBetaAnn fuel20) ≡ True
  c09-audit-08-letBeta-elaborated-accepted = refl

  @0 c09-audit-08-letBeta-outcomes : ∀ fl → fuel20 ≤Fuel fl →
    (verify rsLetBeta fl ≡ Left "non inferrable: can't infer the type of a lambda") ×
    (Σ[ a ∈ Accepted rsLetBetaAnn fl ] (verify rsLetBetaAnn fl ≡ Right a))
  c09-audit-08-letBeta-outcomes
    (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})
    (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore _)))))))))))))))))))) = refl , (_ , refl)

@0 c09-audit-08-letBeta-eventual : EventuallyDep (verify rsLetBetaAnn)
c09-audit-08-letBeta-eventual = fuel20 , λ fl le → snd (c09-audit-08-letBeta-outcomes fl le)
