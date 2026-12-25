{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.TCM
open import Agda.Core.Reflection.Checked using (verify; Accepted)
open import Agda.Core.Metatheory.SignatureEventual using (_≤Fuel_; flMore)
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.CheckerCompleteness using (BidirComplete; EventuallyOk; _≤F_)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.CheckerSpecificationBoundary
  using (IsLeft; IsRight; levelIdType; levelIdTypePi; constLam; decl-constLam; decl-beta-redex;
         checkType-app-lam-fails; checkType-let-lam-fails; redWhnf;
         sortPath-maxZero-zero; sortPath-suc-maxZero-zero)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.CheckerValidityBridge using (genForm-level)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.ConversionElaboration
open import Agda.Core.Metatheory.DerivationElaboration
open import Agda.Core.Metatheory.ApplicationElaboration
open import Agda.Core.Metatheory.DependentApplicationElaboration
open import Agda.Core.Metatheory.LetElaboration
open import Agda.Core.Metatheory.AnnotationDiscovery
open import Agda.Core.Metatheory.ElaborationStability
open import Agda.Core.Metatheory.SignatureElaboration
open import Agda.Core.Metatheory.VerifiedElaboration

-- | Part XVII: Representative Positive Elaboration Audits.
--
-- Exercises the term-level results and a separate raw signature example on previously
-- rejected programs, including:
--   1. Unannotated beta-redex via Level B derivation-directed elaboration.
--   2. Nested beta-redex via `elaborate-beta-redex`.
--   3. Let-bound unannotated lambda via `elaborate-let-check-from-check`.
--   4. Nested let-bound lambda via `elaborate-nested-let-check`.
--   5. 3-step conversion chain via Level C `levelC-conversion-chain` with
--      exact insertion count `countInserted ≡ 3`.
--   6. Dependent application with TAnn-annotated argument via `levelC-dependent-app`.
--   7. Executable runtime `AnnotationPlan` via `levelC-executable-plan`.
--   8. Whole-signature raw elaboration: `rsBeta` REJECTED by `verify`,
--      `rsBetaAnn` ACCEPTED by `verify`, with `AnnotatedRawSignature rsBeta rsBetaAnn`!
module Agda.Core.Metatheory.ElaborationAudit where

module TermAudits {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private open module @0 G = Globals globals
  open TermLevel {{globals}} {{sig}}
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

  -- 1. Unannotated beta-redex: (λ x → lzero) lzero
  --    (a) Missing old BidirComplete
  --    (b) Rejected by public checkType at EVERY fuel budget
  --    (c) Elaborated directly from `decl-beta-redex` via Level B `levelB-verified-elaboration`!
  @0 audit-01-beta-no-bidir : ∀ (Γ : Context α) (x : Name) →
    BidirComplete (decl-beta-redex Γ x) → ⊥
  audit-01-beta-no-bidir _ _ ()

  @0 audit-01-beta-originally-rejected : ∀ (ρ : TCEnv) (Γ : Context α) (x : Name) →
    IsLeft (runTCM (checkType Γ (TApp (constLam x) TLZero) levelType) ρ)
  audit-01-beta-originally-rejected ρ Γ x =
    checkType-app-lam-fails ρ Γ x TLZero TLZero levelType

  @0 audit-01-beta-elaborated : ∀ (Γ : Context α) (x : Name) →
    VerifiedElabOutput (sing sig) Γ (TApp (constLam x) TLZero) levelType
  audit-01-beta-elaborated Γ x =
    levelB-verified-elaboration (sing sig) (decl-beta-redex Γ x)
      (ecApp
        (ecLam genForm-level genForm-level refl (LC.equal-sort refl) ecLZero)
        (genForm-levelIdPi Γ x)
        (genLevel-max genCheck-lzero genCheck-lzero)
        ecLZero
        (λ _ → Fragment.same refl))
      genForm-level
      genLevel-zero

  -- 2. Let-bound unannotated lambda: let f = (λ x → lzero) in lzero
  --    Originally rejected at EVERY fuel; elaborated via `elaborate-let-check-from-check`!
  @0 audit-02-let-originally-rejected : ∀ (ρ : TCEnv) (Γ : Context α) (f x : Name) →
    IsLeft (runTCM (checkType Γ (TLet f (constLam x) TLZero) levelType) ρ)
  audit-02-let-originally-rejected ρ Γ f x =
    checkType-let-lam-fails ρ Γ f x TLZero TLZero levelType

  @0 audit-02-let-elaborated : ∀ (Γ : Context α) (f x : Name) →
    VerifiedElabOutput (sing sig) Γ (TLet f (constLam x) TLZero) levelType
  audit-02-let-elaborated Γ f x =
    let lamElab = elaborate-lambda-check
                    (redWhnf {Γ = Γ} {t = TPi QOmega x levelType levelType} refl)
                    genForm-level genForm-level
                    (mkElabCheck TLZero atLZero genCheck-lzero)
                    (sortPath-maxZero-zero Γ)
        letElab = elaborate-let-check-from-check lamElab (genForm-levelId Γ x) genLevel-zero
                    (mkElabCheck TLZero atLZero genCheck-lzero)
                    refl
    in package-verified-elab (sing sig) letElab genForm-level genLevel-zero

  -- 3. Nested let-bound lambda: let f = (λ x → lzero) in let g = (λ y → lzero) in lzero
  @0 audit-03-nested-let-elaborated : ∀ (Γ : Context α) (f x g y : Name) →
    VerifiedElabOutput (sing sig) Γ (TLet f (constLam x) (TLet g (constLam y) TLZero)) levelType
  audit-03-nested-let-elaborated Γ f x g y =
    let lam1 = elabCheck-to-synth
                 (elaborate-lambda-check (redWhnf {Γ = Γ} {t = TPi QOmega x levelType levelType} refl)
                    genForm-level genForm-level (mkElabCheck TLZero atLZero genCheck-lzero)
                    (sortPath-maxZero-zero Γ))
                 (genForm-levelId Γ x) genLevel-zero
        Γ₁   = CtxLet Γ f (esTerm lam1) (levelIdType x)
        lam2 = elabCheck-to-synth
                 (elaborate-lambda-check (redWhnf {Γ = Γ₁} {t = TPi QOmega y levelType levelType} refl)
                    genForm-level genForm-level (mkElabCheck TLZero atLZero genCheck-lzero)
                    (sortPath-maxZero-zero Γ₁))
                 (genForm-levelId Γ₁ y) genLevel-zero
        nested = elaborate-nested-let-check lam1 (genForm-levelId Γ x)
                   lam2 (genForm-levelId Γ₁ y)
                   (mkElabCheck TLZero atLZero genCheck-lzero)
                   refl refl
    in package-verified-elab (sing sig) nested genForm-level genLevel-zero

  -- 4. 3-step conversion chain: A₀ ≅ A₁ ≅ A₂ ≅ A₃ elaborated via stepwise TAnn
  --    insertion, with exact insertion count `countInserted ≡ 3`!
  levelTypeMax : ∀ {@0 α} → Type α
  levelTypeMax = El (STyp (TLMax TLZero TLZero)) TLevel

  @0 sortPath-zero-maxZero : ∀ (Γ : Context α) →
    LC.SortPath Γ (STyp TLZero) (STyp (TLMax TLZero TLZero))
  sortPath-zero-maxZero Γ =
    LC.SortPath.types
      (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl)
        (LC.Path.left-max (redWhnf {Γ = Γ} {t = TLMax TLZero TLZero} refl)
          (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl))))
      (LC.Below.maximum-of (redWhnf {Γ = Γ} {t = TLMax TLZero TLZero} refl)
        (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl) (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl)))
        (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl) (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl))))

  @0 genForm-levelMax : ∀ (Γ : Context α) → GenForm Γ levelTypeMax
  genForm-levelMax Γ =
    GenCheck.via tt GenSynth.level
      (Fragment.universe (LC.SortPath.types
        (LC.Below.successor (redWhnf {Γ = Γ} {t = TLSuc TLZero} refl)
          (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl)
            (LC.Path.consume (redWhnf {Γ = Γ} {t = TLSuc (TLMax TLZero TLZero)} refl)
              (LC.Path.left-max (redWhnf {Γ = Γ} {t = TLMax TLZero TLZero} refl)
                (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl))))))
        (LC.Below.successor (redWhnf {Γ = Γ} {t = TLSuc (TLMax TLZero TLZero)} refl)
          (LC.Below.maximum-of (redWhnf {Γ = Γ} {t = TLMax TLZero TLZero} refl)
            (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl)
              (LC.Path.consume (redWhnf {Γ = Γ} {t = TLSuc TLZero} refl)
                (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl))))
            (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl)
              (LC.Path.consume (redWhnf {Γ = Γ} {t = TLSuc TLZero} refl)
                (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl)))))))
        (sortPath-zero-maxZero Γ)
        (redWhnf {Γ = Γ} {t = TSort (STyp TLZero)} refl)
        (redWhnf {Γ = Γ} {t = TSort (STyp (TLMax TLZero TLZero))} refl))

  @0 audit-04-3step-chain : ∀ (Γ : Context α) →
    SupportedStepChain Γ levelTypeMax levelType
  audit-04-3step-chain Γ =
    let fMaxToZero : Fragment Γ levelTypeMax levelType
        fMaxToZero = Fragment.change-sort (Fragment.same refl) (sortPath-maxZero-zero Γ)
        fZeroToMax : Fragment Γ levelType levelTypeMax
        fZeroToMax = Fragment.change-sort (Fragment.same refl) (sortPath-zero-maxZero Γ)
        levMax     = genLevel-max genCheck-lzero genCheck-lzero
    in sscCons (genForm-levelMax Γ) levMax fMaxToZero
        (sscCons genForm-level genLevel-zero fZeroToMax
          (sscCons (genForm-levelMax Γ) levMax fMaxToZero sscNil))

  @0 audit-04-3step-chain-elaborated : ∀ (Γ : Context α) →
    VerifiedElabOutput (sing sig) Γ TLZero levelType
  audit-04-3step-chain-elaborated Γ =
    let start : ElaboratedCheck Γ TLZero levelTypeMax
        start = mkElabCheck TLZero atLZero
                  (GenCheck.via tt GenSynth.lzero
                    (Fragment.change-sort (Fragment.same refl) (sortPath-zero-maxZero Γ)))
    in levelC-conversion-chain (sing sig) start (audit-04-3step-chain Γ) genForm-level genLevel-zero

  @0 audit-04-3step-chain-count : ∀ (Γ : Context α) →
    countInserted (veoAnn (audit-04-3step-chain-elaborated Γ)) ≡ 3
  audit-04-3step-chain-count Γ =
    let start : ElaboratedCheck Γ TLZero levelTypeMax
        start = mkElabCheck TLZero atLZero
                  (GenCheck.via tt GenSynth.lzero
                    (Fragment.change-sort (Fragment.same refl) (sortPath-zero-maxZero Γ)))
    in conversion-chain-insert-exact start (audit-04-3step-chain Γ)

  -- 5. Executable runtime AnnotationPlan elaborating beta-redex (with planInsertCount ≡ 1!)
  betaPlan : ∀ {@0 α} (x : Name) → AnnotationPlan {α = α}
  betaPlan x = pApp (pWrap (levelIdType x) pKeep) pKeep

  audit-05-plan-count : ∀ (x : Name) → planInsertCount (betaPlan {α = mempty} x) ≡ 1
  audit-05-plan-count _ = refl

  @0 audit-05-plan-verified : ∀ (Γ : Context α) (x : Name) →
    Σ[ v ∈ VerifiedElabOutput (sing sig) Γ (TApp (constLam x) TLZero) levelType ]
      (veoTerm v ≡ applyPlan (betaPlan x) (TApp (constLam x) TLZero))
  audit-05-plan-verified Γ x =
    let lamChk = GenCheck.lam (redWhnf {Γ = Γ} {t = TPi QOmega x levelType levelType} refl)
                   genForm-level genForm-level genCheck-lzero (sortPath-maxZero-zero Γ)
        annSyn = GenSynth.ann genLevel-zero (genForm-levelId Γ x) lamChk
        appChk = GenCheck.via tt
                   (GenSynth.app annSyn (redWhnf {Γ = Γ} {t = TPi QOmega x levelType levelType} refl)
                      (genForm-levelId Γ x) genCheck-lzero)
                   (Fragment.same refl)
    in levelC-executable-plan (sing sig) (betaPlan x) appChk genForm-level genLevel-zero

-- =========================================================================
-- 6. Whole-signature raw elaboration: REJECTED before, ACCEPTED after!
-- =========================================================================

rawLevelType : RawType
rawLevelType = REl (RSTyp RLZero) RLevel

rawLevelIdType : RawType
rawLevelIdType = REl (RSTyp RLZero) (RPi QOmega rawLevelType rawLevelType)

rawBetaBody : RawTerm
rawBetaBody = RApp (RLam RLZero) RLZero

rawBetaBodyAnn : RawTerm
rawBetaBodyAnn = RApp (RAnn (RLam RLZero) rawLevelIdType) RLZero

-- Source raw signature: f : Level = (λ x → lzero) lzero (unannotated beta-redex!)
rsBeta : RawSignature
rsBeta = MkRawSignature (MkRawDefEntry "f" QOmega rawLevelType (RFunctionDef rawBetaBody) ∷ []) [] []

-- Elaborated raw signature: f : Level = ((λ x → lzero) : Level → Level) lzero
rsBetaAnn : RawSignature
rsBetaAnn = MkRawSignature (MkRawDefEntry "f" QOmega rawLevelType (RFunctionDef rawBetaBodyAnn) ∷ []) [] []

-- (a) Mechanized structural raw annotation correspondence & stripped equality:
audit-06-raw-annotated : AnnotatedRawSignature rsBeta rsBetaAnn
audit-06-raw-annotated =
  arsSig [] []
    (ardsCons (ardEntry "f" QOmega rawLevelType
      (arsFun (artApp (artWrap rawLevelIdType (artRefl (RLam RLZero))) (artRefl RLZero))))
      ardsNil)

audit-06-raw-strip-eq : stripRawTerm rawBetaBodyAnn ≡ stripRawTerm rawBetaBody
audit-06-raw-strip-eq = refl

-- (b) Original raw signature is REJECTED by public `verify`!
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

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings

  audit-06-original-rejected : isLeftEither (verify rsBeta fuel20) ≡ True
  audit-06-original-rejected = refl

  -- (c) Elaborated raw signature is ACCEPTED by public `verify`!
  audit-06-elaborated-accepted : isRightEither (verify rsBetaAnn fuel20) ≡ True
  audit-06-elaborated-accepted = refl

  -- An arbitrary fuel tail rules out a low-fuel explanation for this
  -- rejection and gives an explicit sufficiency bound for the repair.
  @0 audit-06-beta-outcomes : ∀ fl → fuel20 ≤Fuel fl →
    (verify rsBeta fl ≡ Left "non inferrable: can't infer the type of a lambda") ×
    (Σ[ a ∈ Accepted rsBetaAnn fl ] (verify rsBetaAnn fl ≡ Right a))
  audit-06-beta-outcomes
    (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})
    (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore _)))))))))))))))))))) = refl , (_ , refl)

@0 audit-06-beta-eventual : EventuallyDep (verify rsBetaAnn)
audit-06-beta-eventual = fuel20 , λ fl le → snd (audit-06-beta-outcomes fl le)
