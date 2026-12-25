{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Termination using (funArity)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.TCM
open import Agda.Core.Reflection.Checked using (verify)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.CheckerSpecificationBoundary
  using (IsLeft; levelIdType; constLam; checkType-app-lam-fails; redWhnf)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationDiscovery
open import Agda.Core.Metatheory.ElaborationAudit using (rawLevelType; rawLevelIdType; rsBeta)
open import Agda.Core.Metatheory.GeneralElaborationAudit using (rsLetBeta)
open import Agda.Core.Metatheory.TypedAnnotationCorrespondence
open import Agda.Core.Metatheory.HintDirectedElaboration
open import Agda.Core.Metatheory.RawElaborationCorrespondence

-- | Part XX: Adversarial & Boundary Audits for C09 (including binder regressions).
--
-- Documents exact mathematical boundaries of C09's elaboration layer:
--   1. Outer `TAnn` on a top-level `TLam` strictly breaks `funArity`.
--   2. `TLSuc` with an interior `TAnn` is NOT `HeadTransparent` (justifying
--      the two-tier `HTElabCond` / `GeneralElabCond` split!).
--   3. `AnnotatedTerm` is NOT symmetric (`TAnn` cannot be stripped to match).
--   4. `AnnotatedTerm` structurally permits ill-typed annotations (explaining
--      why C08 Limitation B's universal quantification was overly strong!).
--   5. `requiresHeadAnnotation` boundary across check-only vs synthesizable
--      term constructors (8 concrete checks).
--   6. `discoverPlan` with `Nothing` hint inserts 0 wrappers, leaving
--      unannotated beta-redex rejected by `checkType` at every fuel.
--   7. `applyRawPlan` constructor mismatch safety (3 checks).
--   8. Mismatched `rpKeep` plan on `rsBeta` and `rsLetBeta` leaves both
--      rejected by public `verify`!
module Agda.Core.Metatheory.GeneralElaborationBoundaryAudit where

module TermBoundaryAudits {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private open module @0 G = Globals globals
  open ArityCompatibility {{globals}} {{sig}}
  private variable
    @0 α : Scope Name

  -- Boundary 1: Outer `TAnn` on a top-level `TLam` breaks `funArity` (`Zero ≠ Suc Zero`).
  @0 boundary-01-outer-tann-breaks-arity : ∀ {@0 β : Scope Name} (@0 x : Name) →
    funArity (TAnn (constLam {α = β} x) (levelIdType x)) ≡ funArity (constLam {α = β} x) → ⊥
  boundary-01-outer-tann-breaks-arity {β = β} x =
    outer-tann-changes-funArity {x = x} (TLZero {α = β ▸ x}) (levelIdType x)

  -- Boundary 2: `TLSuc (TAnn TLZero levelType)` does NOT reduce to `TLSuc TLZero`!
  -- Proves mathematically why `TLSuc` cannot be in `HTElabCond`!
  @0 boundary-02-lsuc-not-headTransparent : ∀ (Γ : Context α) →
    HeadTransparent Γ (TLSuc TLZero) (TLSuc (TAnn TLZero levelType)) → ⊥
  boundary-02-lsuc-not-headTransparent Γ ht with htSim ht (TLSuc TLZero) (redWhnf {Γ = Γ} {t = TLSuc TLZero} refl)
  ... | ⟨ _ ⟨ refl ⟩ ⟩ (None ⟨ () ⟩)
  ... | ⟨ _ ⟨ refl ⟩ ⟩ (More {{_}} ⟨ () ⟩)

  -- Boundary 3: `AnnotatedTerm` is NOT symmetric.
  @0 boundary-03-annotated-not-symmetric : ∀ {@0 α} →
    AnnotatedTerm (TAnn (TLZero {α = α}) levelType) TLZero → ⊥
  boundary-03-annotated-not-symmetric ()

  -- Boundary 4: `AnnotatedTerm` structurally permits ill-typed annotations!
  -- (Illustrates why C08 Limitation B's `∀ {v'} → AnnotatedTerm v v' → ...`
  -- quantified over ill-typed terms that elaboration never produces!)
  @0 boundary-04-illtyped-structural-annotation : ∀ {@0 α} →
    AnnotatedTerm (TLZero {α = α}) (TAnn TLZero (sortType levelSort))
  boundary-04-illtyped-structural-annotation = atWrap (sortType levelSort) atLZero

  -- Boundary 5–12: Exact `requiresHeadAnnotation` classification (8 checks).
  boundary-05-req-lam : ∀ (@0 x : Name) → requiresHeadAnnotation (constLam {α = α} x) ≡ True
  boundary-05-req-lam _ = refl

  boundary-06-req-var : ∀ (v : NameIn α) → requiresHeadAnnotation (TVar v) ≡ False
  boundary-06-req-var _ = refl

  boundary-07-req-def : ∀ (f : NameIn defScope) → requiresHeadAnnotation (TDef {α = α} f) ≡ False
  boundary-07-req-def _ = refl

  boundary-08-req-lzero : requiresHeadAnnotation (TLZero {α = α}) ≡ False
  boundary-08-req-lzero = refl

  boundary-09-req-level : requiresHeadAnnotation (TLevel {α = α}) ≡ False
  boundary-09-req-level = refl

  boundary-10-req-tann : ∀ (@0 x : Name) →
    requiresHeadAnnotation (TAnn (constLam {α = α} x) (levelIdType x)) ≡ False
  boundary-10-req-tann _ = refl

  boundary-11-req-app : ∀ (@0 x : Name) →
    requiresHeadAnnotation (TApp (constLam {α = α} x) TLZero) ≡ False
  boundary-11-req-app _ = refl

  boundary-12-req-pi : ∀ (@0 x : Name) →
    requiresHeadAnnotation (TPi QOmega x (levelType {α = α}) levelType) ≡ False
  boundary-12-req-pi _ = refl

  -- Boundary 13: `discoverPlan` with `Nothing` hint inserts 0 wrappers,
  -- leaving unannotated beta-redex rejected by `checkType` at every fuel!
  boundary-13a-nothing-hint-count : ∀ (@0 x : Name) →
    planInsertCount (discoverPlan (hApp Nothing hNone hNone) (TApp (constLam {α = mempty} x) TLZero)) ≡ 0
  boundary-13a-nothing-hint-count _ = refl

  @0 boundary-13b-nothing-hint-still-rejected : ∀ (ρ : TCEnv) (Γ : Context α) (x : Name) →
    IsLeft (runTCM (checkType Γ (elaborateWithHints (hApp Nothing hNone hNone) (TApp (constLam x) TLZero)) levelType) ρ)
  boundary-13b-nothing-hint-still-rejected ρ Γ x =
    checkType-app-lam-fails ρ Γ x TLZero TLZero levelType

-- Boundary 14–16: Raw-level mismatch safety & unannotated plan rejection!
boundary-14a-rawPlan-mismatch-app :
  applyRawPlan (rpApp rpKeep rpKeep) RLZero ≡ RLZero
boundary-14a-rawPlan-mismatch-app = refl

boundary-14b-rawPlan-mismatch-lam :
  applyRawPlan (rpLam rpKeep) RLZero ≡ RLZero
boundary-14b-rawPlan-mismatch-lam = refl

boundary-14c-rawPlan-mismatch-let :
  applyRawPlan (rpLet rpKeep rpKeep) RLZero ≡ RLZero
boundary-14c-rawPlan-mismatch-let = refl

private
  isLeftEither : ∀ {A B : Set} → Either A B → Bool
  isLeftEither (Left _)  = True
  isLeftEither (Right _) = False

  fuel20 : Fuel
  fuel20 = More {{More {{More {{More {{More {{More {{More {{More {{More {{More
         {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{None}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings

  -- Boundary 15: Applying `rpKeep` to `rsBeta` leaves it rejected by `verify`.
  boundary-15-keep-beta-rejected :
    isLeftEither (verify (applyRawSigPlan (rpKeep ∷ []) rsBeta) fuel20) ≡ True
  boundary-15-keep-beta-rejected = refl

  -- Boundary 16: Applying `rpKeep` to `rsLetBeta` leaves it rejected by `verify`.
  boundary-16-keep-letBeta-rejected :
    isLeftEither (verify (applyRawSigPlan (rpKeep ∷ []) rsLetBeta) fuel20) ≡ True
  boundary-16-keep-letBeta-rejected = refl

-- Both paths preserve stripped syntax. They can still produce different terms.
module BinderHintBoundary {{@0 globals : Globals}} {{@0 sig : Signature}} where
  @0 lambda-plan-skips-body : ∀ (@0 x : Name) →
    let h = hLam {α = mempty} (λ {_} → hWrap levelType hNone)
        t = constLam {α = mempty} x
    in applyPlan (discoverPlan h t) t ≡ elaborateWithHints h t → ⊥
  lambda-plan-skips-body x ()

  @0 let-plan-skips-body : ∀ (@0 x : Name) →
    let h = hLet {α = mempty} Nothing hNone (λ {_} → hWrap levelType hNone)
        t = TLet {α = mempty} x TLZero TLZero
    in applyPlan (discoverPlan h t) t ≡ elaborateWithHints h t → ⊥
  let-plan-skips-body x ()
