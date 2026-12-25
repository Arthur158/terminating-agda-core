{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Metatheory.RawScopeCompleteness using (lenL)
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.RawDefinitionDependencies

-- | Part III (P1): Raw Dependency Preservation Under Raw Annotation Plans.
--
-- Proves that applying a `RawAnnotationPlan` whose inserted `rpWrap` types
-- satisfy `RawTypeCallsRespectOrder ord caller` UNCONDITIONALLY preserves
-- `RawCallsRespectOrder` and `RawAcyclicDefinitions` across whole signatures:
--   * `raw-calls-preserved`
--   * `raw-acyclicity-preserved`
--   * Structural preservation of def names, declaration types, and table length
--   * Mechanized counterexample `unsafe-annotation-breaks-raw-order` showing
--     that inserting a self-referencing annotation type destroys acyclicity
--     under EVERY `RawDefOrder`.
module Agda.Core.Metatheory.RawAnnotationDependencyPreservation where

-- =========================================================================
-- 1. Order-Respecting Raw Annotation Plans
-- =========================================================================

data RawPlanRespectsOrder (ord : RawDefOrder) (caller : Nat) : RawAnnotationPlan → Set where
  rproKeep : RawPlanRespectsOrder ord caller rpKeep
  rproWrap : ∀ {ty p} → RawTypeCallsRespectOrder ord caller ty →
             RawPlanRespectsOrder ord caller p →
             RawPlanRespectsOrder ord caller (rpWrap ty p)
  rproApp  : ∀ {p q} → RawPlanRespectsOrder ord caller p → RawPlanRespectsOrder ord caller q →
             RawPlanRespectsOrder ord caller (rpApp p q)
  rproLam  : ∀ {p} → RawPlanRespectsOrder ord caller p →
             RawPlanRespectsOrder ord caller (rpLam p)
  rproLet  : ∀ {p q} → RawPlanRespectsOrder ord caller p → RawPlanRespectsOrder ord caller q →
             RawPlanRespectsOrder ord caller (rpLet p q)
  rproProj : ∀ {p} → RawPlanRespectsOrder ord caller p →
             RawPlanRespectsOrder ord caller (rpProj p)
  rproLSuc : ∀ {p} → RawPlanRespectsOrder ord caller p →
             RawPlanRespectsOrder ord caller (rpLSuc p)
  rproLMax : ∀ {p q} → RawPlanRespectsOrder ord caller p → RawPlanRespectsOrder ord caller q →
             RawPlanRespectsOrder ord caller (rpLMax p q)

data RawPlansRespectOrder (ord : RawDefOrder) : Nat → List RawAnnotationPlan → Set where
  rprosNil  : ∀ {idx} → RawPlansRespectOrder ord idx []
  rprosCons : ∀ {idx p ps} → RawPlanRespectsOrder ord idx p →
              RawPlansRespectOrder ord (suc idx) ps →
              RawPlansRespectOrder ord idx (p ∷ ps)

-- Executable checker for `RawPlanRespectsOrder` + soundness!
rawCheckPlanOrder : RawDefOrder → Nat → RawAnnotationPlan → Bool
rawCheckPlanOrder _   _      rpKeep       = True
rawCheckPlanOrder ord caller (rpWrap ty p) =
  allDepsRespect ord caller (rawTypeDependencies ty) && rawCheckPlanOrder ord caller p
rawCheckPlanOrder ord caller (rpApp p q)  = rawCheckPlanOrder ord caller p && rawCheckPlanOrder ord caller q
rawCheckPlanOrder ord caller (rpLam p)    = rawCheckPlanOrder ord caller p
rawCheckPlanOrder ord caller (rpLet p q)  = rawCheckPlanOrder ord caller p && rawCheckPlanOrder ord caller q
rawCheckPlanOrder ord caller (rpProj p)   = rawCheckPlanOrder ord caller p
rawCheckPlanOrder ord caller (rpLSuc p)   = rawCheckPlanOrder ord caller p
rawCheckPlanOrder ord caller (rpLMax p q) = rawCheckPlanOrder ord caller p && rawCheckPlanOrder ord caller q

rawCheckPlansOrder : RawDefOrder → Nat → List RawAnnotationPlan → Bool
rawCheckPlansOrder _   _   []       = True
rawCheckPlansOrder ord idx (p ∷ ps) = rawCheckPlanOrder ord idx p && rawCheckPlansOrder ord (suc idx) ps

private
  @0 and-split : ∀ {a b : Bool} → (a && b) ≡ True → a ≡ True × b ≡ True
  and-split {True}  refl = refl , refl
  and-split {False} ()

@0 raw-plan-check-sound : ∀ {ord caller} (p : RawAnnotationPlan) →
  rawCheckPlanOrder ord caller p ≡ True → RawPlanRespectsOrder ord caller p
raw-plan-check-sound rpKeep _ = rproKeep
raw-plan-check-sound (rpWrap ty p) eq =
  let h1 , h2 = and-split eq
  in rproWrap (raw-type-deps-sound ty h1) (raw-plan-check-sound p h2)
raw-plan-check-sound (rpApp p q) eq =
  let h1 , h2 = and-split eq in rproApp (raw-plan-check-sound p h1) (raw-plan-check-sound q h2)
raw-plan-check-sound (rpLam p) eq = rproLam (raw-plan-check-sound p eq)
raw-plan-check-sound (rpLet p q) eq =
  let h1 , h2 = and-split eq in rproLet (raw-plan-check-sound p h1) (raw-plan-check-sound q h2)
raw-plan-check-sound (rpProj p) eq = rproProj (raw-plan-check-sound p eq)
raw-plan-check-sound (rpLSuc p) eq = rproLSuc (raw-plan-check-sound p eq)
raw-plan-check-sound (rpLMax p q) eq =
  let h1 , h2 = and-split eq in rproLMax (raw-plan-check-sound p h1) (raw-plan-check-sound q h2)

@0 raw-plans-check-sound : ∀ {ord idx} (ps : List RawAnnotationPlan) →
  rawCheckPlansOrder ord idx ps ≡ True → RawPlansRespectOrder ord idx ps
raw-plans-check-sound [] _ = rprosNil
raw-plans-check-sound (p ∷ ps) eq =
  let h1 , h2 = and-split eq
  in rprosCons (raw-plan-check-sound p h1) (raw-plans-check-sound ps h2)

-- =========================================================================
-- 2. Main Preservation Theorems (`raw-calls-preserved`, `raw-acyclicity-preserved`)
-- =========================================================================

@0 raw-calls-preserved : ∀ {ord caller u p} →
  RawCallsRespectOrder ord caller u →
  RawPlanRespectsOrder ord caller p →
  RawCallsRespectOrder ord caller (applyRawPlan p u)
raw-calls-preserved h rproKeep          = h
raw-calls-preserved h (rproWrap hty hp) = rcroAnn (raw-calls-preserved h hp) hty
raw-calls-preserved (rcroApp hu hv) (rproApp hp hq) =
  rcroApp (raw-calls-preserved hu hp) (raw-calls-preserved hv hq)
raw-calls-preserved h@rcroVar          (rproApp _ _) = h
raw-calls-preserved h@(rcroDef _)      (rproApp _ _) = h
raw-calls-preserved h@(rcroData _ _)   (rproApp _ _) = h
raw-calls-preserved h@(rcroRec _)      (rproApp _ _) = h
raw-calls-preserved h@(rcroDataCon _)  (rproApp _ _) = h
raw-calls-preserved h@(rcroRecCon _)   (rproApp _ _) = h
raw-calls-preserved h@(rcroLam _)      (rproApp _ _) = h
raw-calls-preserved h@(rcroProj _)     (rproApp _ _) = h
raw-calls-preserved h@(rcroCase _ _ _) (rproApp _ _) = h
raw-calls-preserved h@(rcroPi _ _)     (rproApp _ _) = h
raw-calls-preserved h@(rcroSort _)     (rproApp _ _) = h
raw-calls-preserved rcroLevel          (rproApp _ _) = rcroLevel
raw-calls-preserved rcroLZero          (rproApp _ _) = rcroLZero
raw-calls-preserved h@(rcroLSuc _)     (rproApp _ _) = h
raw-calls-preserved h@(rcroLMax _ _)   (rproApp _ _) = h
raw-calls-preserved h@rcroPrimTy       (rproApp _ _) = h
raw-calls-preserved h@rcroLit          (rproApp _ _) = h
raw-calls-preserved h@(rcroLet _ _)    (rproApp _ _) = h
raw-calls-preserved h@(rcroAnn _ _)    (rproApp _ _) = h
raw-calls-preserved (rcroLam hb)       (rproLam hp)  = rcroLam (raw-calls-preserved hb hp)
raw-calls-preserved h@rcroVar          (rproLam _)   = h
raw-calls-preserved h@(rcroDef _)      (rproLam _)   = h
raw-calls-preserved h@(rcroData _ _)   (rproLam _)   = h
raw-calls-preserved h@(rcroRec _)      (rproLam _)   = h
raw-calls-preserved h@(rcroDataCon _)  (rproLam _)   = h
raw-calls-preserved h@(rcroRecCon _)   (rproLam _)   = h
raw-calls-preserved h@(rcroApp _ _)    (rproLam _)   = h
raw-calls-preserved h@(rcroProj _)     (rproLam _)   = h
raw-calls-preserved h@(rcroCase _ _ _) (rproLam _)   = h
raw-calls-preserved h@(rcroPi _ _)     (rproLam _)   = h
raw-calls-preserved h@(rcroSort _)     (rproLam _)   = h
raw-calls-preserved rcroLevel          (rproLam _)   = rcroLevel
raw-calls-preserved rcroLZero          (rproLam _)   = rcroLZero
raw-calls-preserved h@(rcroLSuc _)     (rproLam _)   = h
raw-calls-preserved h@(rcroLMax _ _)   (rproLam _)   = h
raw-calls-preserved h@rcroPrimTy       (rproLam _)   = h
raw-calls-preserved h@rcroLit          (rproLam _)   = h
raw-calls-preserved h@(rcroLet _ _)    (rproLam _)   = h
raw-calls-preserved h@(rcroAnn _ _)    (rproLam _)   = h
raw-calls-preserved (rcroLet hu hv)    (rproLet hp hq) =
  rcroLet (raw-calls-preserved hu hp) (raw-calls-preserved hv hq)
raw-calls-preserved h@rcroVar          (rproLet _ _) = h
raw-calls-preserved h@(rcroDef _)      (rproLet _ _) = h
raw-calls-preserved h@(rcroData _ _)   (rproLet _ _) = h
raw-calls-preserved h@(rcroRec _)      (rproLet _ _) = h
raw-calls-preserved h@(rcroDataCon _)  (rproLet _ _) = h
raw-calls-preserved h@(rcroRecCon _)   (rproLet _ _) = h
raw-calls-preserved h@(rcroLam _)      (rproLet _ _) = h
raw-calls-preserved h@(rcroApp _ _)    (rproLet _ _) = h
raw-calls-preserved h@(rcroProj _)     (rproLet _ _) = h
raw-calls-preserved h@(rcroCase _ _ _) (rproLet _ _) = h
raw-calls-preserved h@(rcroPi _ _)     (rproLet _ _) = h
raw-calls-preserved h@(rcroSort _)     (rproLet _ _) = h
raw-calls-preserved rcroLevel          (rproLet _ _) = rcroLevel
raw-calls-preserved rcroLZero          (rproLet _ _) = rcroLZero
raw-calls-preserved h@(rcroLSuc _)     (rproLet _ _) = h
raw-calls-preserved h@(rcroLMax _ _)   (rproLet _ _) = h
raw-calls-preserved h@rcroPrimTy       (rproLet _ _) = h
raw-calls-preserved h@rcroLit          (rproLet _ _) = h
raw-calls-preserved h@(rcroAnn _ _)    (rproLet _ _) = h
raw-calls-preserved (rcroProj hu)      (rproProj hp) = rcroProj (raw-calls-preserved hu hp)
raw-calls-preserved h@rcroVar          (rproProj _)  = h
raw-calls-preserved h@(rcroDef _)      (rproProj _)  = h
raw-calls-preserved h@(rcroData _ _)   (rproProj _)  = h
raw-calls-preserved h@(rcroRec _)      (rproProj _)  = h
raw-calls-preserved h@(rcroDataCon _)  (rproProj _)  = h
raw-calls-preserved h@(rcroRecCon _)   (rproProj _)  = h
raw-calls-preserved h@(rcroLam _)      (rproProj _)  = h
raw-calls-preserved h@(rcroApp _ _)    (rproProj _)  = h
raw-calls-preserved h@(rcroCase _ _ _) (rproProj _)  = h
raw-calls-preserved h@(rcroPi _ _)     (rproProj _)  = h
raw-calls-preserved h@(rcroSort _)     (rproProj _)  = h
raw-calls-preserved rcroLevel          (rproProj _)  = rcroLevel
raw-calls-preserved rcroLZero          (rproProj _)  = rcroLZero
raw-calls-preserved h@(rcroLSuc _)     (rproProj _)  = h
raw-calls-preserved h@(rcroLMax _ _)   (rproProj _)  = h
raw-calls-preserved h@rcroPrimTy       (rproProj _)  = h
raw-calls-preserved h@rcroLit          (rproProj _)  = h
raw-calls-preserved h@(rcroLet _ _)    (rproProj _)  = h
raw-calls-preserved h@(rcroAnn _ _)    (rproProj _)  = h
raw-calls-preserved (rcroLSuc hu)      (rproLSuc hp) = rcroLSuc (raw-calls-preserved hu hp)
raw-calls-preserved h@rcroVar          (rproLSuc _)  = h
raw-calls-preserved h@(rcroDef _)      (rproLSuc _)  = h
raw-calls-preserved h@(rcroData _ _)   (rproLSuc _)  = h
raw-calls-preserved h@(rcroRec _)      (rproLSuc _)  = h
raw-calls-preserved h@(rcroDataCon _)  (rproLSuc _)  = h
raw-calls-preserved h@(rcroRecCon _)   (rproLSuc _)  = h
raw-calls-preserved h@(rcroLam _)      (rproLSuc _)  = h
raw-calls-preserved h@(rcroApp _ _)    (rproLSuc _)  = h
raw-calls-preserved h@(rcroProj _)     (rproLSuc _)  = h
raw-calls-preserved h@(rcroCase _ _ _) (rproLSuc _)  = h
raw-calls-preserved h@(rcroPi _ _)     (rproLSuc _)  = h
raw-calls-preserved h@(rcroSort _)     (rproLSuc _)  = h
raw-calls-preserved rcroLevel          (rproLSuc _)  = rcroLevel
raw-calls-preserved rcroLZero          (rproLSuc _)  = rcroLZero
raw-calls-preserved h@(rcroLMax _ _)   (rproLSuc _)  = h
raw-calls-preserved h@rcroPrimTy       (rproLSuc _)  = h
raw-calls-preserved h@rcroLit          (rproLSuc _)  = h
raw-calls-preserved h@(rcroLet _ _)    (rproLSuc _)  = h
raw-calls-preserved h@(rcroAnn _ _)    (rproLSuc _)  = h
raw-calls-preserved (rcroLMax hu hv)   (rproLMax hp hq) =
  rcroLMax (raw-calls-preserved hu hp) (raw-calls-preserved hv hq)
raw-calls-preserved h@rcroVar          (rproLMax _ _) = h
raw-calls-preserved h@(rcroDef _)      (rproLMax _ _) = h
raw-calls-preserved h@(rcroData _ _)   (rproLMax _ _) = h
raw-calls-preserved h@(rcroRec _)      (rproLMax _ _) = h
raw-calls-preserved h@(rcroDataCon _)  (rproLMax _ _) = h
raw-calls-preserved h@(rcroRecCon _)   (rproLMax _ _) = h
raw-calls-preserved h@(rcroLam _)      (rproLMax _ _) = h
raw-calls-preserved h@(rcroApp _ _)    (rproLMax _ _) = h
raw-calls-preserved h@(rcroProj _)     (rproLMax _ _) = h
raw-calls-preserved h@(rcroCase _ _ _) (rproLMax _ _) = h
raw-calls-preserved h@(rcroPi _ _)     (rproLMax _ _) = h
raw-calls-preserved h@(rcroSort _)     (rproLMax _ _) = h
raw-calls-preserved rcroLevel          (rproLMax _ _) = rcroLevel
raw-calls-preserved rcroLZero          (rproLMax _ _) = rcroLZero
raw-calls-preserved h@(rcroLSuc _)     (rproLMax _ _) = h
raw-calls-preserved h@rcroPrimTy       (rproLMax _ _) = h
raw-calls-preserved h@rcroLit          (rproLMax _ _) = h
raw-calls-preserved h@(rcroLet _ _)    (rproLMax _ _) = h
raw-calls-preserved h@(rcroAnn _ _)    (rproLMax _ _) = h

@0 raw-defs-ordered-preserved : ∀ {ord idx ds ps} →
  RawDefsOrdered ord idx ds →
  RawPlansRespectOrder ord idx ps →
  RawDefsOrdered ord idx (applyRawDefsPlan ps ds)
raw-defs-ordered-preserved hds rprosNil = hds
raw-defs-ordered-preserved rdoNil (rprosCons _ _) = rdoNil
raw-defs-ordered-preserved (rdoCons rsdoAxiom hds) (rprosCons _ hps) =
  rdoCons rsdoAxiom (raw-defs-ordered-preserved hds hps)
raw-defs-ordered-preserved (rdoCons (rsdoFun hb) hds) (rprosCons hp hps) =
  rdoCons (rsdoFun (raw-calls-preserved hb hp)) (raw-defs-ordered-preserved hds hps)

@0 raw-acyclicity-preserved : ∀ {rs ord ps} →
  RawAcyclicDefinitions rs ord →
  RawPlansRespectOrder ord 0 ps →
  RawAcyclicDefinitions (applyRawSigPlan ps rs) ord
raw-acyclicity-preserved {MkRawSignature _ _ _} = raw-defs-ordered-preserved

-- =========================================================================
-- 3. Structural Preservation of Names & Declaration Types
-- =========================================================================

@0 applyRawDefsPlan-names : ∀ (ps : List RawAnnotationPlan) (ds : List RawDefEntry) →
  map rawDefName (applyRawDefsPlan ps ds) ≡ map rawDefName ds
applyRawDefsPlan-names []       _                               = refl
applyRawDefsPlan-names (_ ∷ _)  []                              = refl
applyRawDefsPlan-names (p ∷ ps) (MkRawDefEntry _ _ _ _ ∷ ds)    =
  cong (_ ∷_) (applyRawDefsPlan-names ps ds)

@0 applyRawDefsPlan-types : ∀ (ps : List RawAnnotationPlan) (ds : List RawDefEntry) →
  map rawDefType (applyRawDefsPlan ps ds) ≡ map rawDefType ds
applyRawDefsPlan-types []       _                               = refl
applyRawDefsPlan-types (_ ∷ _)  []                              = refl
applyRawDefsPlan-types (p ∷ ps) (MkRawDefEntry _ _ _ _ ∷ ds)    =
  cong (_ ∷_) (applyRawDefsPlan-types ps ds)

-- =========================================================================
-- 4. Mechanized Counterexample: Unrestricted Annotation Breaks Acyclicity!
-- =========================================================================

private
  @0 nat-lt-irrefl : ∀ (n : Nat) → (n < n) ≡ True → ⊥
  nat-lt-irrefl zero    ()
  nat-lt-irrefl (suc n) eq = nat-lt-irrefl n eq

-- Source term `RLZero` is acyclic under EVERY `ord`, yet wrapping it with an
-- annotation type referencing definition 0 (`REl (RSTyp (RDef 0)) RLevel`)
-- breaks `RawCallsRespectOrder ord 0` under EVERY `ord : RawDefOrder`!
@0 unsafe-annotation-breaks-raw-order : ∀ (ord : RawDefOrder) →
  RawCallsRespectOrder ord 0 RLZero ×
  (RawCallsRespectOrder ord 0 (applyRawPlan (rpWrap (REl (RSTyp (RDef 0)) RLevel) rpKeep) RLZero) → ⊥)
unsafe-annotation-breaks-raw-order ord =
  rcroLZero , λ { (rcroAnn _ (rtcroEl (rscroTyp (rcroDef eq)) _)) → nat-lt-irrefl (ord 0) eq }
