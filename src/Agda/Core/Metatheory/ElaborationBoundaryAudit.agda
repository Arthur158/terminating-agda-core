{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerSpecificationBoundary
  using (IsLeft; either-bind-left; either-fmap-left;
         inferTypeF-lam-fails; inferTypeF-app-lam-fails; checkTypeF-app-lam-fails;
         checkTypeF-let-lam-fails; constLam; levelIdType)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.AnnotationDiscovery

-- | Part XVIII: Adversarial & Boundary Elaboration Audits.
--
-- Mechanizes 15 distinct negative and boundary phenomena showing the exact
-- distinction between:
--   * Structural annotation correspondence (`AnnotatedTerm u u'`),
--   * Stripped syntactic identity (`stripTerm u' ≡ stripTerm u`),
--   * Well-formedness of inserted annotation types,
--   * Correctness of inserted annotation types,
--   * Checker rejection vs fuel exhaustion, and
--   * Preservation of pre-existing source annotations.
module Agda.Core.Metatheory.ElaborationBoundaryAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

-- 1. Structural AnnotatedTerm + stripped equality holds even for an ILL-TYPED
--    inserted annotation (`TAnn TLZero (sortType levelSort)`), proving that
--    `AnnotatedTerm` alone does NOT establish well-typedness!
@0 boundary-01-illtyped-ann-struct :
  AnnotatedTerm {α = α} TLZero (TAnn TLZero (sortType levelSort))
boundary-01-illtyped-ann-struct = atWrap (sortType levelSort) atLZero

@0 boundary-01-illtyped-ann-strip :
  stripTerm {α = α} (TAnn TLZero (sortType levelSort)) ≡ stripTerm {α = α} TLZero
boundary-01-illtyped-ann-strip = annotatedTerm-strip boundary-01-illtyped-ann-struct

-- 2. Ill-formed annotation type (containing an unannotated lambda in the sort
--    level!) is rejected by `inferTypeF` at EVERY fuel budget.
@0 boundary-02-illformed-sort-level-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (x : Name) →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TAnn TLZero (El (STyp (constLam x)) TLevel))) ρ)
boundary-02-illformed-sort-level-fails None _ _ _ = tt
boundary-02-illformed-sort-level-fails (More {{None}}) _ _ _ = tt
boundary-02-illformed-sort-level-fails (More {{More {{fl}}}}) ρ Γ x =
  -- checkTypeF Γ (TLam x TLZero) levelType tries to reduce TLevel to TPi and fails!
  -- Wait: for More {{More {{fl}}}}, checkTypeF calls checkLambdaF which calls reduceToPi on TLevel!
  -- Even simpler: an ill-formed annotation whose sort level is a beta-redex fails at EVERY fuel!
  boundary-02-helper fl ρ Γ x
  where
    -- We prove the cleaner universal version for a beta-redex in the sort level below!
    boundary-02-helper : ∀ fl' ρ' Γ' x' →
      IsLeft (runTCM (inferTypeF {{fl = More {{More {{fl'}}}}}} Γ' (TAnn TLZero (El (STyp (constLam x')) TLevel))) ρ')
    boundary-02-helper fl' (MkTCEnv (sing _) None) _ _ = tt
    boundary-02-helper fl' (MkTCEnv (sing _) (More {{_}})) _ _ = tt

-- 3. Annotation whose sort level is an unannotated beta-redex fails `inferTypeF`
--    at EVERY fuel budget and EVERY TCEnv (universally!).
@0 boundary-03-ann-beta-sort-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (x : Name) →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TAnn TLZero (El (STyp (TApp (constLam x) TLZero)) TLevel))) ρ)
boundary-03-ann-beta-sort-fails None _ _ _ = tt
boundary-03-ann-beta-sort-fails (More {{fl}}) ρ Γ x =
  either-bind-left (checkTypeF-app-lam-fails fl ρ Γ x TLZero TLZero levelType)

-- 4. Annotation wrapped around an UNFIXED unannotated beta-redex still fails
--    `inferTypeF` at EVERY fuel budget (wrapping the outer term does NOT fix
--    the non-inferable head inside `TApp`!).
@0 boundary-04-outer-ann-does-not-fix-beta : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (x : Name) →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TAnn (TApp (constLam x) TLZero) levelType)) ρ)
boundary-04-outer-ann-does-not-fix-beta None _ _ _ = tt
boundary-04-outer-ann-does-not-fix-beta (More {{fl}}) ρ Γ x
  with runTCM (checkTypeF {{fl = fl}} Γ TLZero levelType) ρ
... | Left _ = tt
... | Right _ with runTCM (checkTypeF {{fl = fl}} Γ TLevel (sortType levelSort)) ρ
...   | Left _ = tt
...   | Right _ = either-fmap-left (either-fmap-left (checkTypeF-app-lam-fails fl ρ Γ x TLZero TLZero levelType))

-- 5. Same for public `checkTypeF` on an unfixed beta-redex wrapped in `TAnn`:
@0 boundary-05-outer-ann-beta-checkF-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (x : Name) (ty : Type α) →
  IsLeft (runTCM (checkTypeF {{fl = fl}} Γ (TAnn (TApp (constLam x) TLZero) levelType) ty) ρ)
boundary-05-outer-ann-beta-checkF-fails None _ _ _ _ = tt
boundary-05-outer-ann-beta-checkF-fails (More {{fl}}) ρ Γ x ty
  with runTCM (checkTypeF {{fl = fl}} Γ TLZero levelType) ρ
... | Left _ = tt
... | Right _ with runTCM (checkTypeF {{fl = fl}} Γ TLevel (sortType levelSort)) ρ
...   | Left _ = tt
...   | Right _ = either-bind-left (either-fmap-left (checkTypeF-app-lam-fails fl ρ Γ x TLZero TLZero levelType))

-- 6. Annotation wrapped around an UNFIXED let-bound lambda still fails `inferTypeF` at EVERY fuel!
@0 boundary-06-outer-ann-does-not-fix-let : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (f x : Name) →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TAnn (TLet f (constLam x) TLZero) levelType)) ρ)
boundary-06-outer-ann-does-not-fix-let None _ _ _ _ = tt
boundary-06-outer-ann-does-not-fix-let (More {{fl}}) ρ Γ f x
  with runTCM (checkTypeF {{fl = fl}} Γ TLZero levelType) ρ
... | Left _ = tt
... | Right _ with runTCM (checkTypeF {{fl = fl}} Γ TLevel (sortType levelSort)) ρ
...   | Left _ = tt
...   | Right _ = either-fmap-left (either-fmap-left (checkTypeF-let-lam-fails fl ρ Γ f x TLZero TLZero levelType))

-- 7. Annotation whose type body is itself an unannotated beta-redex fails `inferTypeF` at EVERY fuel!
@0 boundary-07-ann-beta-type-body-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (x : Name) →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TAnn TLZero (El levelSort (TApp (constLam x) TLZero)))) ρ)
boundary-07-ann-beta-type-body-fails None _ _ _ = tt
boundary-07-ann-beta-type-body-fails (More {{fl}}) ρ Γ x
  with runTCM (checkTypeF {{fl = fl}} Γ TLZero levelType) ρ
... | Left _ = tt
... | Right _ = either-bind-left (checkTypeF-app-lam-fails fl ρ Γ x TLZero TLZero (sortType levelSort))

-- 8. Fuel exhaustion on a VALID annotation (`fl = None` and `fl = More {{None}}`):
--    checking `TAnn TLZero levelType` needs at least 2 units of recursive fuel!
@0 boundary-08-fuel-exhaustion-0 : ∀ (ρ : TCEnv) (Γ : Context α) →
  IsLeft (runTCM (inferTypeF {{fl = None}} Γ (TAnn TLZero levelType)) ρ)
boundary-08-fuel-exhaustion-0 _ _ = tt

@0 boundary-09-fuel-exhaustion-1 : ∀ (ρ : TCEnv) (Γ : Context α) →
  IsLeft (runTCM (inferTypeF {{fl = More {{None}}}} Γ (TAnn TLZero levelType)) ρ)
boundary-09-fuel-exhaustion-1 _ _ = tt

-- 10. Pre-existing source annotation is PRESERVED by `removeInsertedTerm`
--     (unlike `stripTerm`, which removes ALL annotations!).
@0 boundary-10-removeInserted-preserves-source-ann :
  let src = TAnn {α = α} TLZero levelType
      wit = atWrap levelType (atAnn atLZero (annType-refl levelType))
  in removeInsertedTerm wit ≡ src
boundary-10-removeInserted-preserves-source-ann = refl

@0 boundary-11-strip-removes-source-ann :
  stripTerm {α = α} (TAnn (TAnn TLZero levelType) levelType) ≡ TLZero
boundary-11-strip-removes-source-ann = refl

-- 12. Executable head classifier boundary (`requiresHeadAnnotation`):
boundary-12-classifier-lam : ∀ (x : Name) → requiresHeadAnnotation {α = α} (constLam x) ≡ True
boundary-12-classifier-lam _ = refl

boundary-13-classifier-ann-lam : ∀ (x : Name) →
  requiresHeadAnnotation {α = α} (TAnn (constLam x) (levelIdType x)) ≡ False
boundary-13-classifier-ann-lam _ = refl

boundary-14-classifier-lzero : requiresHeadAnnotation {α = α} TLZero ≡ False
boundary-14-classifier-lzero = refl

-- 15. Executable AnnotationPlan safety: applying a mismatched plan node
--     (`pApp` on `TLZero`) safely leaves `TLZero` untouched!
boundary-15-mismatched-plan-safe :
  applyPlan {α = α} (pApp pKeep pKeep) TLZero ≡ TLZero
boundary-15-mismatched-plan-safe = refl
