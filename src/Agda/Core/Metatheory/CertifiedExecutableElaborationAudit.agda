{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Reflection.Checked using (verify; Accepted)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk)
open import Agda.Core.Metatheory.SignatureEventual using (_≤Fuel_; flMore)
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf; scopedEqOf)
import Agda.Core.Metatheory.DefinitionDependencies as DD
open import Agda.Core.Metatheory.CheckerSpecificationBoundary
  using (levelIdType; levelIdTypePi; constLam; decl-constLam; decl-beta-redex;
         redWhnf; sortPath-maxZero-zero; sortPath-suc-maxZero-zero)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.CheckerValidityBridge using (genForm-level; genForm-sort-zero)
open import Agda.Core.Metatheory.DeclarativeSignatureBridge using (GenDependentSignature)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.SignatureElaboration using (AnnotatedRawSignature)
open import Agda.Core.Metatheory.ElaborationAudit using (rawLevelType; rawLevelIdType; rsBeta; rsBetaAnn)
open import Agda.Core.Metatheory.GeneralElaborationAudit using (rsLetBeta; rsLetBetaAnn)
open import Agda.Core.Metatheory.AnnotationSubstitutionCompatibility using (scNondep; scVarTyp)
open import Agda.Core.Metatheory.HintDirectedElaboration
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan
open import Agda.Core.Metatheory.ExecutablePlanCoherence
open import Agda.Core.Metatheory.SourceHintAdmissibility
open import Agda.Core.Metatheory.CertifiedHintElaboration
open import Agda.Core.Metatheory.ConstructiveSignatureWitnesses
open import Agda.Core.Metatheory.SourceDirectedSignatureCompleteness
open import Agda.Core.Metatheory.CertifiedExecutableElaboration

-- | Part VIII (1/2): Positive Certified Executable Elaboration Audits (C10).
--
-- Covers every positive requirement in Task C10:
--   1. C09 `rsBeta` (`rsBetaAnn` & `rsBetaPiAnn`) through actual constructive certificate theorems.
--   2. C09 `rsLetBeta` (`rsLetBetaAnn`) through the same constructive certificate theorem.
--   3. Annotation insertion INSIDE a lambda body (`ahLam` + `ahAppWrap` + `certified-public-checkType`).
--   4. Annotation insertion INSIDE a let body referencing the bound variable (`ahLetSynth` + `ahAppWrap`).
--   5. Nested binders referencing bound variables (`TLam x (TLam y (TApp (constLam z) (TVar v)))`).
--   6. Multiple annotations in one expression (`TLMax` of two beta-redexes, `termPlanInsertCount ≡ 2`).
--   7. Already-synthesizable application head (`TApp (TVar v) TLZero`, `termPlanInsertCount ≡ 0`).
--   8. Dependent application (`Set x` via `scVarTyp`) through `ahAppWrap` + `certified-check`.
--   9. Declarative-to-executable-discovery bridge (`certified-declarative-public`) on `decl-beta-redex`.
--  10. Multi-definition signature `rsMulti` (`d0 : Level = lzero`, `d1 : Level = (λ x → lzero) d0`):
--      rejected by `verify` before elaboration at ALL fuel ≥ 20, and certified through
--      `certified-source-definitions-verify` (with ZERO positivity/rank/data/rec/target-certificate
--      assumptions!) into `GenDependentSignature rsMultiAnn` and `EventuallyDep (verify rsMultiAnn)`.
module Agda.Core.Metatheory.CertifiedExecutableElaborationAudit where

-- =========================================================================
-- Audits 1 & 2: C09 Beta & Let-Beta through actual Constructive Certificates
-- =========================================================================

@0 c10-audit-01a-beta-genDep : GenDependentSignature rsBetaAnn
c10-audit-01a-beta-genDep = rsBetaAnn-genDependent

@0 c10-audit-01b-beta-verify : AnnotatedRawSignature rsBeta rsBetaAnn × EventuallyDep (verify rsBetaAnn)
c10-audit-01b-beta-verify = rsBetaAnn-verify-certified

@0 c10-audit-01c-betaPi-verify : AnnotatedRawSignature rsBeta rsBetaPiAnn × EventuallyDep (verify rsBetaPiAnn)
c10-audit-01c-betaPi-verify = rsBetaPiAnn-verify-certified

@0 c10-audit-02a-letBeta-genDep : GenDependentSignature rsLetBetaAnn
c10-audit-02a-letBeta-genDep = rsLetBetaAnn-genDependent

@0 c10-audit-02b-letBeta-verify : AnnotatedRawSignature rsLetBeta rsLetBetaAnn × EventuallyDep (verify rsLetBetaAnn)
c10-audit-02b-letBeta-verify = rsLetBetaAnn-verify-certified

-- =========================================================================
-- Audits 3–9: Term-Level Certified Executable Discovery & Admissibility
-- =========================================================================

module CertifiedTermAudits {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private open module @0 G = Globals globals
  open CertifiedTermLevel {{globals}} {{sig}}
  private variable
    @0 α : Scope Name

  opaque
    unfolding ScopeThings

    @0 lookupVar-let-here : ∀ (Γ : Context α) (@0 f : Name) (u : Term α) →
      lookupVar (CtxLet Γ f u levelType) (⟨ f ⟩ inHere) ≡ levelType
    lookupVar-let-here _ _ _ = refl

    @0 lookupVar-ext-there-here : ∀ (Γ : Context α) (@0 x y : Name) →
      lookupVar ((Γ , x ∶ levelType) , y ∶ levelType) (⟨ x ⟩ inThere inHere) ≡ levelType
    lookupVar-ext-there-here _ _ _ = refl

    @0 lookupVar-ext-here-id : ∀ (Γ : Context α) (@0 f : Name) (x : Name) →
      lookupVar (Γ , f ∶ levelIdType x) (⟨ f ⟩ inHere) ≡ levelIdType x
    lookupVar-ext-here-id _ _ _ = refl

    @0 lookupVar-ext-here-level : ∀ (Γ : Context α) (@0 x : Name) →
      lookupVar (Γ , x ∶ levelType) (⟨ x ⟩ inHere) ≡ levelType
    lookupVar-ext-here-level _ _ = refl

    @0 renameTop-setVar : ∀ (Γ : Context α) (@0 x : Name) →
      renameTopType {x = x} {y = x} (singScope Γ)
        (El (STyp (TLSuc (TVar (⟨ x ⟩ inHere)))) (TSort (STyp (TVar (⟨ x ⟩ inHere)))))
      ≡ El (STyp (TLSuc (TVar (⟨ x ⟩ inHere)))) (TSort (STyp (TVar (⟨ x ⟩ inHere))))
    renameTop-setVar _ _ = refl

    @0 piSort-setVar : ∀ (@0 x : Name) →
      piSort {α = α} {x = x} (typeSort levelType) (STyp (TLSuc (TVar (⟨ x ⟩ inHere)))) ≡ SInf 0
    piSort-setVar _ = refl

  @0 frag-eq : ∀ {Γ : Context α} {a : Type α} → a ≡ levelType → Fragment Γ a levelType
  frag-eq refl = Fragment.same refl

  @0 genForm-levelId : ∀ (Γ : Context α) (@0 x : Name) → GenForm Γ (levelIdType x)
  genForm-levelId Γ x =
    GenCheck.via tt
      (GenSynth.pi genLevel-zero genLevel-zero genForm-level genForm-level)
      (Fragment.universe (sortPath-suc-maxZero-zero Γ) (sortPath-maxZero-zero Γ)
        (redWhnf {Γ = Γ} {t = TSort (STyp (TLMax TLZero TLZero))} refl)
        (redWhnf {Γ = Γ} {t = TSort (STyp TLZero)} refl))

  @0 genForm-levelIdPi : ∀ (Γ : Context α) (@0 x : Name) → GenForm Γ (levelIdTypePi x)
  genForm-levelIdPi Γ x =
    GenCheck.via tt
      (GenSynth.pi genLevel-zero genLevel-zero genForm-level genForm-level)
      (Fragment.same refl)

  @0 below-zero-zero : ∀ (Γ : Context α) → LC.Below Γ TLZero Zero TLZero
  below-zero-zero Γ =
    LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl)
      (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl))

  @0 adm-beta-redex : ∀ (Γ : Context α) (@0 y : Name) →
    AdmissibleHints Γ (hApp (Just (levelIdType y)) hNone hNone) (TApp (constLam y) TLZero) levelType
  adm-beta-redex Γ y =
    ahAppWrap refl
      (ahLamNone genForm-level genForm-level refl (sortPath-maxZero-zero Γ) (ahHT ahtLZero))
      (genForm-levelId Γ y)
      genLevel-zero
      ahtLZero
      (scNondep refl)

  -- Audit 3: Annotation insertion INSIDE a lambda body!
  lamBetaHints : ∀ {@0 α} (y : Name) → ElabHints {α = α}
  lamBetaHints y = hLam (λ {_} → hApp (Just (levelIdType y)) hNone hNone)

  c10-audit-03a-lam-body-count : ∀ (@0 x : Name) (y : Name) →
    termPlanInsertCount (discoverBinderPlan (lamBetaHints {α = mempty} y) (TLam x (TApp (constLam y) TLZero))) ≡ 1
  c10-audit-03a-lam-body-count _ _ = refl

  @0 c10-audit-03b-lam-body-coherence : ∀ (@0 x : Name) (y : Name) →
    elaborateByPlan (lamBetaHints {α = α} y) (TLam x (TApp (constLam y) TLZero))
      ≡ TLam x (TApp (TAnn (constLam y) (levelIdType y)) TLZero)
  c10-audit-03b-lam-body-coherence x y =
    plan-coherence (lamBetaHints y) (TLam x (TApp (constLam y) TLZero))

  @0 c10-audit-03c-lam-body-public : ∀ (Γ : Context α) (@0 x : Name) (y : Name) →
    EventuallyOk (sing sig)
      (λ _ → checkType Γ (elaborateByPlan (lamBetaHints y) (TLam x (TApp (constLam y) TLZero))) (levelIdType x))
  c10-audit-03c-lam-body-public Γ x y =
    certified-public-checkType (sing sig) {h = lamBetaHints y}
      (ahLam genForm-level genForm-level refl (sortPath-maxZero-zero Γ) (adm-beta-redex (Γ , x ∶ levelType) y))
      (genForm-levelId Γ x)
      genLevel-zero

  -- Audit 4: Annotation insertion INSIDE a let body referencing the bound variable!
  letBodyHints : ∀ {@0 α} (y : Name) → ElabHints {α = α}
  letBodyHints y = hLet Nothing hNone (λ {_} → hApp (Just (levelIdType y)) hNone hNone)

  c10-audit-04a-let-body-count : ∀ (@0 f : Name) (y : Name) →
    termPlanInsertCount (discoverBinderPlan (letBodyHints {α = mempty} y)
      (TLet f TLZero (TApp (constLam y) (TVar (⟨ f ⟩ inHere))))) ≡ 1
  c10-audit-04a-let-body-count _ _ = refl

  @0 c10-audit-04b-let-body-public : ∀ (Γ : Context α) (@0 f : Name) (y : Name) →
    EventuallyOk (sing sig)
      (λ _ → checkType Γ
        (elaborateByPlan (letBodyHints y) (TLet f TLZero (TApp (constLam y) (TVar (⟨ f ⟩ inHere)))))
        levelType)
  c10-audit-04b-let-body-public Γ f y =
    let Γ₁ = CtxLet Γ f TLZero levelType
        admBody : AdmissibleHints Γ₁ (hApp (Just (levelIdType y)) hNone hNone)
                    (TApp (constLam y) (TVar (⟨ f ⟩ inHere))) levelType
        admBody =
          ahAppWrap refl
            (ahLamNone genForm-level genForm-level refl (sortPath-maxZero-zero Γ₁) (ahHT ahtLZero))
            (genForm-levelId Γ₁ y)
            genLevel-zero
            (ahtVar (frag-eq (lookupVar-let-here Γ f TLZero)))
            (scNondep refl)
    in certified-public-checkType (sing sig) {h = letBodyHints y}
         (ahLetSynth refl ashLZero genForm-level admBody (Fragment.same refl))
         genForm-level
         genLevel-zero

  -- Audit 5: Nested binders referencing bound variables!
  nestedLamHints : ∀ {@0 α} (z : Name) → ElabHints {α = α}
  nestedLamHints z = hLam (λ {_} → hLam (λ {_} → hApp (Just (levelIdType z)) hNone hNone))

  c10-audit-05a-nested-count : ∀ (@0 x y : Name) (z : Name) →
    termPlanInsertCount (discoverBinderPlan (nestedLamHints {α = mempty} z)
      (TLam x (TLam y (TApp (constLam z) (TVar (⟨ x ⟩ inThere inHere)))))) ≡ 1
  c10-audit-05a-nested-count _ _ _ = refl

  @0 c10-audit-05b-nested-check : ∀ (Γ : Context α) (@0 x y : Name) (z : Name) →
    let t = TLam x (TLam y (TApp (constLam z) (TVar (⟨ x ⟩ inThere inHere))))
        Γ₁ = Γ , x ∶ levelType
        Γ₂ = Γ₁ , y ∶ levelType
        ty = El (STyp TLZero) (TPi QOmega x levelType (levelIdType y))
    in GenCheck Γ (elaborateByPlan (nestedLamHints z) t) ty
  c10-audit-05b-nested-check Γ x y z =
    let Γ₁ = Γ , x ∶ levelType
        Γ₂ = Γ₁ , y ∶ levelType
        admInner =
          ahAppWrap refl
            (ahLamNone genForm-level genForm-level refl (sortPath-maxZero-zero Γ₂) (ahHT ahtLZero))
            (genForm-levelId Γ₂ z)
            genLevel-zero
            (ahtVar (frag-eq (lookupVar-ext-there-here Γ x y)))
            (scNondep refl)
        admMid = ahLam genForm-level genForm-level refl (sortPath-maxZero-zero Γ₁) admInner
    in certified-check {h = nestedLamHints z} (ahLam genForm-level (genForm-levelId Γ₁ y) refl (sortPath-maxZero-zero Γ) admMid)

  -- Audit 6: Multiple annotations in one expression (`termPlanInsertCount ≡ 2`)!
  doubleBetaHints : ∀ {@0 α} (x y : Name) → ElabHints {α = α}
  doubleBetaHints x y =
    hLMax (hApp (Just (levelIdType x)) hNone hNone) (hApp (Just (levelIdType y)) hNone hNone)

  c10-audit-06a-multi-count : ∀ (x y : Name) →
    termPlanInsertCount (discoverBinderPlan (doubleBetaHints {α = mempty} x y)
      (TLMax (TApp (constLam x) TLZero) (TApp (constLam y) TLZero))) ≡ 2
  c10-audit-06a-multi-count _ _ = refl

  @0 c10-audit-06b-multi-public : ∀ (Γ : Context α) (x y : Name) →
    EventuallyOk (sing sig)
      (λ _ → checkType Γ
        (elaborateByPlan (doubleBetaHints x y) (TLMax (TApp (constLam x) TLZero) (TApp (constLam y) TLZero)))
        levelType)
  c10-audit-06b-multi-public Γ x y =
    certified-public-checkType (sing sig)
      (ahSynth (ashLMax (adm-beta-redex Γ x) (adm-beta-redex Γ y)) (Fragment.same refl))
      genForm-level
      genLevel-zero

  -- Audit 7: Already-synthesizable application head (`termPlanInsertCount ≡ 0` even with `Just` hint)!
  c10-audit-07a-synth-head-count : ∀ (@0 f : Name) (x : Name) →
    termPlanInsertCount (discoverBinderPlan (hApp (Just (levelIdType x)) hNone hNone)
      (TApp (TVar {α = mempty ▸ f} (⟨ f ⟩ inHere)) TLZero)) ≡ 0
  c10-audit-07a-synth-head-count _ _ = refl

  @0 c10-audit-07b-synth-head-check : ∀ (Γ : Context α) (@0 f : Name) (x : Name) →
    let Γ₁ = Γ , f ∶ levelIdType x
    in GenCheck Γ₁
         (elaborateByPlan (hApp (Just (levelIdType x)) hNone hNone) (TApp (TVar (⟨ f ⟩ inHere)) TLZero))
         levelType
  c10-audit-07b-synth-head-check Γ f x =
    let Γ₁ = Γ , f ∶ levelIdType x
    in certified-check {h = hApp (Just (levelIdType x)) hNone hNone}
         (ahAppSynth refl
           (subst0 (λ ty → AdmissibleSynthHints Γ₁ hNone (TVar (⟨ f ⟩ inHere)) ty)
             (lookupVar-ext-here-id Γ f x) ashVar)
           (genForm-levelId Γ₁ x) ahtLZero (scNondep refl))

  -- Audit 8: Dependent application with dependent universe codomain `Set x`
  -- (`scVarTyp` + `ahAppSynth` + `ahtWrap` on a `TAnn`-wrapped argument)!
  @0 c10-audit-08-dep-app-check : ∀ (Γ : Context α) (@0 x : Name) (f : NameIn α) →
    let cod : Type (α ▸ x)
        cod = El (STyp (TLSuc (TVar (⟨ x ⟩ inHere)))) (TSort (STyp (TVar (⟨ x ⟩ inHere))))
        piTy : Type α
        piTy = El (SInf 0) (TPi QOmega x levelType cod)
        u = TApp (TVar f) TLZero
        h = hApp Nothing hNone (hWrap levelType hNone)
    in lookupVar Γ f ≡ piTy →
       GenForm Γ piTy →
       GenCheck Γ (elaborateByPlan h u) (substTop {t = Type} (singScope Γ) TLZero cod)
  c10-audit-08-dep-app-check Γ x f eqF formPi =
    let cod : Type (α ▸ x)
        cod = El (STyp (TLSuc (TVar (⟨ x ⟩ inHere)))) (TSort (STyp (TVar (⟨ x ⟩ inHere))))
        piTy : Type α
        piTy = El (SInf 0) (TPi QOmega x levelType cod)
        synF : AdmissibleSynthHints Γ hNone (TVar f) piTy
        synF = subst0 (λ ty → AdmissibleSynthHints Γ hNone (TVar f) ty) eqF ashVar
    in certified-check {h = hApp Nothing hNone (hWrap levelType hNone)}
         (ahAppSynth refl synF formPi
           (ahtWrap ahtLZero genForm-level genLevel-zero (Fragment.same refl))
           (scVarTyp (below-zero-zero Γ)))

  -- Audit 9: Full Part IV declarative-to-executable-discovery bridge on `decl-beta-redex`!
  @0 c10-audit-09-decl-discovery-public : ∀ (Γ : Context α) (@0 x : Name) →
    Σ[ h ∈ ElabHints {α = α} ]
      (AnnotatedTerm (TApp (constLam x) TLZero) (elaborateByPlan h (TApp (constLam x) TLZero)) ×
       EventuallyOk (sing sig) (λ _ → checkType Γ (elaborateByPlan h (TApp (constLam x) TLZero)) levelType))
  c10-audit-09-decl-discovery-public Γ x =
    certified-declarative-public (sing sig) (decl-beta-redex Γ x)
      (dcAppWrap refl
        (dcLamNone genForm-level genForm-level refl (LC.equal-sort refl) (ahHT ahtLZero))
        (genForm-levelIdPi Γ x)
        (genLevel-max genCheck-lzero genCheck-lzero)
        dhtLZero
        (scNondep refl))
      genForm-level
      genLevel-zero

-- =========================================================================
-- Audit 10: Multi-Definition Signature (`d0 : Level = lzero`,
--           `d1 : Level = (λ x → lzero) d0`) through `certified-source-definitions-verify`!
-- =========================================================================

-- Note: in `MkRawSignature (d1 ∷ d0 ∷ []) [] []`, index 0 = d1, index 1 = d0!
-- `d1` calls `d0` (index 1) and applies `(λ x → lzero)` to `d0` — requiring
-- genuine annotation insertion on `(λ x → lzero)`!
rawMultiDefs : List RawDefEntry
rawMultiDefs =
  MkRawDefEntry "d1" QOmega rawLevelType (RFunctionDef (RApp (RLam RLZero) (RDef 1))) ∷
  MkRawDefEntry "d0" QOmega rawLevelType (RFunctionDef RLZero) ∷
  []

rsMulti : RawSignature
rsMulti = MkRawSignature rawMultiDefs [] []

rawMultiPlans : List RawAnnotationPlan
rawMultiPlans = rpApp (rpWrap rawLevelIdType rpKeep) rpKeep ∷ rpKeep ∷ []

rsMultiAnn : RawSignature
rsMultiAnn = applyRawSigPlan rawMultiPlans rsMulti

@0 rsMulti-rawScoped : RawSignatureScoped rsMulti
rsMulti-rawScoped =
  rawSignatureScoped
    (allCons (rawDefEntryScoped (rtyScoped (rssTyp rtLZero) rtLevel)
               (rsdFun (rtApp (rtLam rtLZero) (rtDef (s<s z<s)))))
      (allCons (rawDefEntryScoped (rtyScoped (rssTyp rtLZero) rtLevel)
                 (rsdFun rtLZero))
               allNil))
    allNil
    allNil

@0 rawMultiPlans-scoped : AllL (RawPlanScoped rsMulti 0) rawMultiPlans
rawMultiPlans-scoped =
  allCons
    (rpsApp
      (rpsWrap
        (rtyScoped (rssTyp rtLZero)
          (rtPi (rtyScoped (rssTyp rtLZero) rtLevel)
                (rtyScoped (rssTyp rtLZero) rtLevel)))
        rpsKeep)
      rpsKeep)
    (allCons rpsKeep allNil)

private
  isRightEither : ∀ {A B : Set} → Either A B → Bool
  isRightEither (Left _)  = False
  isRightEither (Right _) = True

  fromRight : ∀ {A B : Set} (e : Either A B) → isRightEither e ≡ True → B
  fromRight (Right b) refl = b

  @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
  right-inj refl = refl

  @0 withConcreteSig : ∀ {rs : RawSignature} {sc : RawSignatureScoped rs}
    {P : @0 Signature {{SC.buildGlobals rs}} → Set}
    (sigC : Signature {{SC.buildGlobals rs}}) →
    SC.Scoped.scopeCheckSignature rs ≡ Right sigC →
    P sigC → P (scopedSigOf sc)
  withConcreteSig {sc = sc} {P = P} _ eqC p =
    subst0 P (right-inj (trans (sym eqC) (scopedEqOf sc))) p

  -- Reverse order for acyclic call check: d1 (index 0) → 1, d0 (index 1) → 0,
  -- so `ord 1 < ord 0` (`0 < 1 ≡ True`)!
  revOrder : Nat → Nat
  revOrder zero    = 1
  revOrder (suc _) = 0

@0 rsMulti-sourceConds : SourceDefinitionConditions rawMultiDefs
rsMulti-sourceConds =
  mkSourceDefConditions
    rawMultiPlans
    rsMulti-rawScoped
    rawMultiPlans-scoped
    revOrder
    acycMulti
    defsMulti
  where
    @0 sc' : RawSignatureScoped rsMultiAnn
    sc' = applyRawSigPlan-scoped rawMultiPlans rsMulti-rawScoped rawMultiPlans-scoped

    @0 sig' : Signature {{SC.buildGlobals rsMultiAnn}}
    sig' = scopedSigOf sc'

    opaque
      unfolding ScopeThings RScope
                SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
                SC.lookupList SC.lookupListR
                SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
                SC.Scoped.ScopeCheckThings

      sigC : Signature {{SC.buildGlobals rsMultiAnn}}
      sigC = fromRight (SC.Scoped.scopeCheckSignature rsMultiAnn) refl

      @0 defsMulti : ∀ (f : NameIn (Globals.defScope (SC.buildGlobals rsMultiAnn))) →
        SourceDefCert.SourceDefEntryCert {{SC.buildGlobals rsMultiAnn}} {{sig'}} f
      defsMulti f =
        withConcreteSig {rs = rsMultiAnn} {sc = sc'}
          {P = λ s → SourceDefCert.SourceDefEntryCert {{SC.buildGlobals rsMultiAnn}} {{s}} f}
          sigC refl (go f)
        where
          instance
            @0 iG : Globals
            iG = SC.buildGlobals rsMultiAnn
            iS : Signature {{iG}}
            iS = sigC
          @0 go : ∀ (g : NameIn (Globals.defScope iG)) →
            SourceDefCert.SourceDefEntryCert {{iG}} {{iS}} g
          go (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
            SourceDefCert.mkSourceDefEntryCert
              genForm-level
              genForm-sort-zero
              genLevel-zero
              (genLevel-suc genCheck-lzero)
              (SourceDefCert.sbcAdmissible
                {u = TApp (constLam "x") (TDef (⟨ "d0" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)))}
                (hApp (Just (levelIdType "x")) hNone hNone)
                (ahAppWrap refl
                  (ahLamNone genForm-level genForm-level refl (sortPath-maxZero-zero CtxEmpty) (ahHT ahtLZero))
                  (CertifiedTermAudits.genForm-levelId CtxEmpty "x")
                  genLevel-zero
                  (ahtDef (Fragment.same refl))
                  (scNondep refl))
                refl)
          go (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
            SourceDefCert.mkSourceDefEntryCert
              genForm-level
              genForm-sort-zero
              genLevel-zero
              (genLevel-suc genCheck-lzero)
              (SourceDefCert.sbcAdmissible {u = TLZero} hNone (ahHT ahtLZero) refl)
          go (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))

      @0 acycMulti : DD.AcyclicDefinitions rsMultiAnn sig' revOrder
      acycMulti =
        withConcreteSig {rs = rsMultiAnn} {sc = sc'}
          {P = λ s → DD.AcyclicDefinitions rsMultiAnn s revOrder}
          sigC refl go
        where
          @0 go : DD.AcyclicDefinitions rsMultiAnn sigC revOrder
          go (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ refl =
            DD.croApp (DD.croAnn (DD.croLam DD.croLZero)
                        (DD.tcroEl (DD.scroTyp DD.croLZero)
                          (DD.croPi (DD.tcroEl (DD.scroTyp DD.croLZero) DD.croLevel)
                                    (DD.tcroEl (DD.scroTyp DD.croLZero) DD.croLevel))))
                      (DD.croDef (λ _ _ → refl))
          go (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) _ refl = DD.croLZero
          go (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ _

-- Complete multi-definition certification via `certified-source-definitions-verify`!
-- ZERO positivity, rank-bound, data/rec, or target-certificate assumptions!
@0 c10-audit-10-multi-certified :
  Σ[ rs' ∈ RawSignature ]
    (AnnotatedRawSignature rsMulti rs' ×
     (GenDependentSignature rs' ×
      EventuallyDep (verify rs')))
c10-audit-10-multi-certified = certified-source-definitions-verify rsMulti-sourceConds
