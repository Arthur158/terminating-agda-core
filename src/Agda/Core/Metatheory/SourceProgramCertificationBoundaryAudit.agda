{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.TCM
open import Agda.Core.Metatheory.CheckerSpecificationBoundary using (IsLeft)
open import Agda.Core.Rules.Termination using (funArity)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
open import Agda.Core.Metatheory.ElaborationAudit using (rawLevelType; rsBeta)
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan
open import Agda.Core.Metatheory.VerifiedSourceProgram

-- | Part XI (2/3): Negative & Boundary Audits for C11 Source-Program Certification.
--
-- Mechanizes 8 explicit negative/boundary results:
--   1. Self-referencing definition (`d0 = d0`): rejected by `rawCheckAcyclic` AND
--      uninhabited `RawAcyclicDefinitions` for EVERY `ord : Nat → Nat`!
--   2. Mutually cyclic definitions (`d0 = d1`, `d1 = d0`): uninhabited
--      `RawAcyclicDefinitions` for EVERY `ord : Nat → Nat`!
--   3. Forward reference (`d0 = d1`, `d1 = lzero`): `rawCheckAcyclic id` returns `False`.
--   4. Annotation introducing forbidden dependency (`RDef 0` in `d0`'s annotation):
--      `rawCheckPlansOrder` returns `False` AND `unsafe-annotation-breaks-raw-order`!
--   5. Ill-scoped raw annotation plan (`RVar 5` at depth 0): `¬ RawPlanScoped`.
--   6. Incompatible raw plan vs scoped term (`scopeCheckPlan` returns `Left`).
--   7. Unannotated let-bound lambda (`let f = (λ x → lzero) in lzero`):
--      executable `inferTermPlan` cleanly returns `Nothing`.
--   8. Outer `TAnn` on top-level `TLam` changes `funArity` from `Suc Zero` to `Zero`.
module Agda.Core.Metatheory.SourceProgramCertificationBoundaryAudit where

private
  @0 lt-irrefl : ∀ (n : Nat) → (n < n) ≡ True → ⊥
  lt-irrefl zero    ()
  lt-irrefl (suc n) h = lt-irrefl n h

  @0 lt-asym : ∀ (a b : Nat) → (a < b) ≡ True → (b < a) ≡ True → ⊥
  lt-asym zero    zero    () _
  lt-asym zero    (suc _) _  ()
  lt-asym (suc _) zero    () _
  lt-asym (suc a) (suc b) h1 h2 = lt-asym a b h1 h2

-- =========================================================================
-- Boundary 1: Self-Referencing Raw Definition (`d0 = d0`)
-- =========================================================================

rsSelfLoop : RawSignature
rsSelfLoop = MkRawSignature
  (MkRawDefEntry "d0" QOmega rawLevelType (RFunctionDef (RDef 0)) ∷ []) [] []

@0 boundary-01a-selfLoop-exec-false : rawCheckAcyclic rsSelfLoop (λ n → n) ≡ False
boundary-01a-selfLoop-exec-false = refl

@0 boundary-01b-selfLoop-no-order : ∀ (ord : RawDefOrder) → RawAcyclicDefinitions rsSelfLoop ord → ⊥
boundary-01b-selfLoop-no-order ord (rdoCons (rsdoFun (rcroDef h)) _) = lt-irrefl (ord 0) h

-- =========================================================================
-- Boundary 2: Mutually Cyclic Raw Definitions (`d0 = d1`, `d1 = d0`)
-- =========================================================================

rsMutualCycle : RawSignature
rsMutualCycle = MkRawSignature
  (MkRawDefEntry "d0" QOmega rawLevelType (RFunctionDef (RDef 1))
 ∷ MkRawDefEntry "d1" QOmega rawLevelType (RFunctionDef (RDef 0))
 ∷ []) [] []

@0 boundary-02-mutualCycle-no-order : ∀ (ord : RawDefOrder) → RawAcyclicDefinitions rsMutualCycle ord → ⊥
boundary-02-mutualCycle-no-order ord (rdoCons (rsdoFun (rcroDef h10)) (rdoCons (rsdoFun (rcroDef h01)) _)) =
  lt-asym (ord 1) (ord 0) h10 h01

-- =========================================================================
-- Boundary 3: Forward Reference Rejected Under Identity Ordering
-- =========================================================================

rsForwardRef : RawSignature
rsForwardRef = MkRawSignature
  (MkRawDefEntry "d0" QOmega rawLevelType (RFunctionDef (RDef 1))
 ∷ MkRawDefEntry "d1" QOmega rawLevelType (RFunctionDef RLZero)
 ∷ []) [] []

@0 boundary-03-forwardRef-id-false : rawCheckAcyclic rsForwardRef (λ n → n) ≡ False
boundary-03-forwardRef-id-false = refl

-- =========================================================================
-- Boundary 4: Annotation Introducing Forbidden Dependency Breaks Acyclicity
-- =========================================================================

@0 boundary-04a-unsafe-plan-exec-false :
  rawCheckPlansOrder (λ n → n) 0 (rpWrap (REl (RSTyp (RDef 0)) RLevel) rpKeep ∷ []) ≡ False
boundary-04a-unsafe-plan-exec-false = refl

@0 boundary-04b-unsafe-annotation-breaks-order :
  ∀ (ord : RawDefOrder) →
  RawAcyclicDefinitions
    (applyRawSigPlan (rpWrap (REl (RSTyp (RDef 0)) RLevel) rpKeep ∷ [])
      (MkRawSignature (MkRawDefEntry "d0" QOmega rawLevelType (RFunctionDef RLZero) ∷ []) [] []))
    ord → ⊥
boundary-04b-unsafe-annotation-breaks-order ord (rdoCons (rsdoFun h) _) =
  snd (unsafe-annotation-breaks-raw-order ord) h

-- =========================================================================
-- Boundary 5: Ill-Scoped Raw Annotation Plan Rejected
-- =========================================================================

@0 boundary-05-illScoped-plan-rejected :
  RawPlanScoped rsBeta 0 (rpWrap (REl (RSTyp (RVar 5)) RLevel) rpKeep) → ⊥
boundary-05-illScoped-plan-rejected (rpsWrap (rtyScoped (rssTyp (rtVar ())) _) _)

-- =========================================================================
-- Boundary 6: Incompatible Raw Plan vs Scoped Term (`scopeCheckPlan` → `Left`)
-- =========================================================================

@0 boundary-06-incompatible-plan-left :
  ∀ (sig : Signature {{SC.buildGlobals rsBeta}}) →
  RawPlanCommute.scopeCheckPlan rsBeta sig (sing (Monoid.mempty iMonoidScope))
    (rpApp rpKeep rpKeep) RLZero TLZero
    ≡ Left "plan/term mismatch on app"
boundary-06-incompatible-plan-left _ = refl

-- =========================================================================
-- Boundary 7: Let-Bound Lambda Outside Executable `inferTermPlan` Fragment
-- =========================================================================

@0 boundary-07-let-lam-nothing :
  ∀ {{@0 g : Globals}} {{sig : Signature}} (fl : Fuel) {@0 α : Scope Name}
    (Γ : Context α) (@0 f x : Name) →
  inferTermPlan (More {{More {{fl}}}}) Γ (TLet f (TLam x TLZero) TLZero) levelType ≡ Nothing
boundary-07-let-lam-nothing fl Γ f x = infer-let-lam-returns-nothing fl Γ f x

-- =========================================================================
-- Boundary 8: Outer `TAnn` on Top-Level `TLam` Changes `funArity`
-- =========================================================================

@0 boundary-08-outer-ann-changes-arity :
  ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {@0 α : Scope Name} (@0 x : Name) →
  funArity {α = α} (TLam x TLZero) ≡ Suc Zero ×
  funArity {α = α} (TAnn (TLam x TLZero) (El levelSort (TPi QOmega x levelType levelType))) ≡ Zero
boundary-08-outer-ann-changes-arity _ = refl , refl

-- A plan can be inferred even when the expected type is wrong.
module CandidateBoundary {{@0 globals : Globals}} {{@0 sig : Signature}} where
  @0 candidate-kept : ∀ (fl : Fuel) →
    inferTermPlan (More {{fl}}) CtxEmpty TLevel levelType ≡ Just tpKeep
  candidate-kept _ = refl

  @0 candidate-rejected : ∀ (fl : Fuel) →
    IsLeft (runTCM (checkType CtxEmpty (applyTermPlan TLevel tpKeep) levelType)
      (MkTCEnv (sing sig) (More {{More {{More {{More {{More {{fl}}}}}}}}}})))
  candidate-rejected _ = tt
