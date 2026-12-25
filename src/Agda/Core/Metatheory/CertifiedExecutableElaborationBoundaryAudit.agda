{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
import Agda.Core.Checkers.Termination as TC
open import Agda.Core.Rules.Termination using (funArity; unAppsAcc)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.TCM
open import Agda.Core.Reflection.Checked using (verify)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SignatureEventual using (_≤Fuel_; flMore)
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawTermScoped; rtVar; _<ℕ_)
open import Agda.Core.Metatheory.CheckerSpecificationBoundary
  using (IsLeft; levelIdType; constLam; checkType-app-lam-fails; redWhnf)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationDiscovery using (applyPlan)
open import Agda.Core.Metatheory.HintDirectedElaboration as HDE
open import Agda.Core.Metatheory.TypedAnnotationCorrespondence using (HeadTransparent)
open import Agda.Core.Metatheory.GeneralElaborationBoundaryAudit
  using (module BinderHintBoundary; module TermBoundaryAudits)
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan
open import Agda.Core.Metatheory.ExecutablePlanCoherence
open import Agda.Core.Metatheory.TerminationPreservationUnderAnnotations
open import Agda.Core.Metatheory.CertifiedExecutableElaboration
open import Agda.Core.Metatheory.CertifiedExecutableElaborationAudit using (rsMulti)

-- | Part VIII (2/2): Adversarial & Boundary Audits for C10.
--
-- Mechanizes all required negative & boundary properties:
--   1–2. Old C09 binder counterexamples preserved (`lambda-plan-skips-body`,
--        `let-plan-skips-body`), contrasted with C10's `plan-coherence`.
--   3. Missing hint (`hApp Nothing hNone hNone`) leaves unannotated beta-redex
--      rejected by `checkType` at EVERY fuel (`IsLeft`).
--   4. Incorrect annotation type (`Just levelType` on a lambda) produces a
--      structurally valid `AnnotatedTerm` that fails typing (`checkType` rejects).
--   5. Mismatched structural hints safely leave the term unchanged (`termPlanInsertCount ≡ 0`).
--   6. Outer `TAnn` on top-level `TLam` breaks `funArity`.
--   7. Call-head `TAnn` on `TDef g` preserves `funArity` yet breaks `unAppsAcc`.
--   8. Ill-scoped raw term (`RVar 5` at depth 0) cannot inhabit `RawTermScoped`.
--   9. Unannotated multi-definition signature `rsMulti` is rejected by `verify`
--      at ALL fuel ≥ 20 with `"non inferrable: can't infer the type of a lambda"`.
--  10. `TLSuc` with interior `TAnn` fails `HeadTransparent` (outside `HTElabCond`).
module Agda.Core.Metatheory.CertifiedExecutableElaborationBoundaryAudit where

module TermBoundaries {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private open module @0 G = Globals globals
  open CertifiedTermLevel {{globals}} {{sig}}
  private variable
    @0 α : Scope Name

  -- Boundary 1 & 2: Old C09 binder counterexamples preserved as regressions,
  -- contrasted directly with C10's corrected `elaborateByPlan`!
  @0 c10-boundary-01a-old-lam-bug : ∀ (@0 x : Name) →
    let h = hLam {α = mempty} (λ {_} → hWrap levelType hNone)
        t = constLam {α = mempty} x
    in applyPlan (HDE.discoverPlan h t) t ≡ elaborateWithHints h t → ⊥
  c10-boundary-01a-old-lam-bug = BinderHintBoundary.lambda-plan-skips-body

  @0 c10-boundary-01b-new-lam-fixed : ∀ (@0 x : Name) →
    let h = hLam {α = mempty} (λ {_} → hWrap levelType hNone)
        t = constLam {α = mempty} x
    in elaborateByPlan h t ≡ elaborateWithHints h t
  c10-boundary-01b-new-lam-fixed x =
    plan-coherence (hLam (λ {_} → hWrap levelType hNone)) (constLam x)

  @0 c10-boundary-02a-old-let-bug : ∀ (@0 x : Name) →
    let h = hLet {α = mempty} Nothing hNone (λ {_} → hWrap levelType hNone)
        t = TLet {α = mempty} x TLZero TLZero
    in applyPlan (HDE.discoverPlan h t) t ≡ elaborateWithHints h t → ⊥
  c10-boundary-02a-old-let-bug = BinderHintBoundary.let-plan-skips-body

  @0 c10-boundary-02b-new-let-fixed : ∀ (@0 x : Name) →
    let h = hLet {α = mempty} Nothing hNone (λ {_} → hWrap levelType hNone)
        t = TLet {α = mempty} x TLZero TLZero
    in elaborateByPlan h t ≡ elaborateWithHints h t
  c10-boundary-02b-new-let-fixed x =
    plan-coherence (hLet Nothing hNone (λ {_} → hWrap levelType hNone)) (TLet x TLZero TLZero)

  -- Boundary 3: Missing hint leaves beta-redex rejected by `checkType` at EVERY fuel!
  @0 c10-boundary-03-missing-hint-rejected : ∀ (ρ : TCEnv) (Γ : Context α) (@0 x : Name) →
    IsLeft (runTCM (checkType Γ (elaborateByPlan (hApp Nothing hNone hNone) (TApp (constLam x) TLZero)) levelType) ρ)
  c10-boundary-03-missing-hint-rejected ρ Γ x =
    checkType-app-lam-fails ρ Γ x TLZero TLZero levelType

  -- Boundary 4: Incorrect annotation type (`Just levelType` on `TLam`) is
  -- structurally `AnnotatedTerm`, yet fails `checkType` at every fuel with `More`!
  @0 c10-boundary-04a-wrong-hint-still-annotated : ∀ (@0 x : Name) →
    AnnotatedTerm (TApp (constLam {α = α} x) TLZero)
      (elaborateByPlan (hApp (Just levelType) hNone hNone) (TApp (constLam x) TLZero))
  c10-boundary-04a-wrong-hint-still-annotated x =
    plan-annotated (hApp (Just levelType) hNone hNone) (TApp (constLam x) TLZero)

  @0 c10-boundary-04b-wrong-hint-rejected : ∀ (fl : Fuel) (Γ : Context α) (@0 x : Name) →
    IsLeft (runTCM
      (checkType Γ
        (elaborateByPlan (hApp (Just levelType) hNone hNone) (TApp (constLam x) TLZero))
        levelType)
      (MkTCEnv (sing sig) (More {{More {{More {{fl}}}}}})))
  c10-boundary-04b-wrong-hint-rejected _ _ _ = tt

  -- Boundary 5: Mismatched structural hints safely keep term unchanged (`count ≡ 0`).
  c10-boundary-05a-mismatch-app :
    termPlanInsertCount (discoverBinderPlan (hApp (Just (levelType {α = mempty})) hNone hNone) TLZero) ≡ 0
  c10-boundary-05a-mismatch-app = refl

  c10-boundary-05b-mismatch-lam :
    termPlanInsertCount (discoverBinderPlan (hLam (λ {_} → hWrap levelType hNone)) (TLZero {α = mempty})) ≡ 0
  c10-boundary-05b-mismatch-lam = refl

  c10-boundary-05c-mismatch-let :
    termPlanInsertCount (discoverBinderPlan (hLet (Just (levelType {α = mempty})) hNone (λ {_} → hNone)) TLZero) ≡ 0
  c10-boundary-05c-mismatch-let = refl

  -- Boundary 6: Outer `TAnn` on `TLam` breaks `funArity`.
  @0 c10-boundary-06-outer-tann-breaks-arity : ∀ {@0 β : Scope Name} (@0 x : Name) →
    funArity (TAnn (constLam {α = β} x) (levelIdType x)) ≡ funArity (constLam {α = β} x) → ⊥
  c10-boundary-06-outer-tann-breaks-arity {β = β} x =
    TermBoundaryAudits.boundary-01-outer-tann-breaks-arity {β = β} x

  -- Boundary 7: Call-head `TAnn` on `TDef g` preserves `funArity` yet breaks `unAppsAcc`!
  @0 c10-boundary-07a-call-head-preserves-arity :
    ∀ (g : NameIn defScope) (a : Type α) (v : Term α) →
    funArity (TApp (TAnn (TDef g) a) v) ≡ funArity (TApp (TDef g) v)
  c10-boundary-07a-call-head-preserves-arity _ _ _ = refl

  @0 c10-boundary-07b-call-head-breaks-unApps :
    ∀ (g : NameIn defScope) (a : Type α) (v : Term α) →
    fst (unAppsAcc (TApp (TAnn (TDef g) a) v) []) ≡ fst (unAppsAcc (TApp (TDef g) v) []) → ⊥
  c10-boundary-07b-call-head-breaks-unApps _ _ _ ()

  -- Check the actual branch predicates used by collectAppCallsF.
  -- These decisions alone do not determine the final graph.
  @0 direct-head-dispatch : ∀ (g : NameIn defScope) (v : Term α) →
    TC.definitionHead (fst (unAppsAcc (TApp (TDef g) v) [])) ≡ Just g
  direct-head-dispatch _ _ = refl

  @0 annotated-head-dispatch : ∀ (g : NameIn defScope) (a : Type α) (v : Term α) →
    let hd = fst (unAppsAcc (TApp (TAnn (TDef g) a) v) [])
    in (TC.definitionHead hd ≡ Nothing) × (TC.isSpineHead hd ≡ True)
  annotated-head-dispatch _ _ _ = refl , refl

  -- Boundary 10: `TLSuc` with interior `TAnn` is NOT `HeadTransparent` (outside `HTElabCond`).
  @0 c10-boundary-10-lsuc-not-ht : ∀ (Γ : Context α) →
    HeadTransparent Γ (TLSuc TLZero) (TLSuc (TAnn TLZero levelType)) → ⊥
  c10-boundary-10-lsuc-not-ht = TermBoundaryAudits.boundary-02-lsuc-not-headTransparent

-- Boundary 8: Ill-scoped raw term (`RVar 5` at depth 0) cannot inhabit `RawTermScoped`!
@0 c10-boundary-08-ill-scoped-raw : ∀ (rs : RawSignature) →
  RawTermScoped rs 0 (RVar 5) → ⊥
c10-boundary-08-ill-scoped-raw _ (rtVar ())

-- Boundary 9: Unannotated multi-definition signature `rsMulti` is REJECTED by
-- public `verify` at ALL fuel ≥ 20!
private
  fuel20 : Fuel
  fuel20 = More {{More {{More {{More {{More {{More {{More {{More {{More {{More
         {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{None}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings

  @0 c10-boundary-09-multi-unannotated-rejected : ∀ fl → fuel20 ≤Fuel fl →
    verify rsMulti fl ≡ Left "non inferrable: can't infer the type of a lambda"
  c10-boundary-09-multi-unannotated-rejected
    (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})
    (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore (flMore _)))))))))))))))))))) = refl
