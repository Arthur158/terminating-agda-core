{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing using (annotationLevel)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked using (verify)
open import Agda.Core.Metatheory.SignatureEventual using (EventuallyEither)
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped; AllL)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
open import Agda.Core.Metatheory.DependentSignatureCompleteness using (dteAcyclic)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.DeclarativeSignatureBridge
open import Agda.Core.Metatheory.SignatureElaboration using (AnnotatedRawSignature)
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.DefinitionOnlyCertification
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan
open import Agda.Core.Metatheory.RawDefinitionDependencies
open import Agda.Core.Metatheory.RawAnnotationDependencyPreservation
open import Agda.Core.Metatheory.RawScopedDependencyBridge
open import Agda.Core.Metatheory.ScopedRawPlanCorrespondence
open import Agda.Core.Metatheory.SourceBodyCertification
open import Agda.Core.Metatheory.SourceDefinitionTypingTransport

-- | Part VII (P2): General Source-Program Certification Theorem.
--
-- Eliminates ALL target-side assumptions that C10's `SourceDefinitionConditions`
-- still required (`sdcOrd`, `sdcAcyc`, `sdcDefs` over the elaborated target
-- signature `sig₁`):
--
--   * `spcOrd` / `spcAcyclic` / `spcPlanOrd` live PURELY on the original raw
--     source signature `rs` and raw plans `ps` (NO target `DD.AcyclicDefinitions`!).
--   * `spcDefs` lives PURELY in the original scoped source signature `sig₀`
--     (NO target `GenCheck {{sig₁}}`, NO target `SourceDefEntryCert {{sig₁}}`!).
--   * Every function body is tied to the ACTUAL scope-checked original raw body
--     via `rawDefBody` + `scopeCheckTerm` + `CompatiblePlan` (NO unverified
--     disconnected target body!).
--
-- From `SourceProgramConditions defs`, constructively derives:
--   1. `elaborateSourceProgram defs c : RawSignature`
--   2. `source-program-certified` : `GenDependentSignature (elaborateSourceProgram defs c)`
--   3. `source-program-verify`    : `EventuallyDep (verify (elaborateSourceProgram defs c))`
--   4. `source-program-checkRaw`  : `EventuallyEither (SC.Scoped.checkRawSignature (elaborateSourceProgram defs c))`
--   5. `source-program-complete`  : `AnnotatedRawSignature rs rs' × GenDependentSignature rs' × EventuallyDep (verify rs')`
module Agda.Core.Metatheory.SourceProgramCertification where

private
  @0 rew : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  rew _ refl p = p

  nameInIdxNat : ∀ {@0 α : Scope Name} → NameIn α → Nat
  nameInIdxNat (⟨ _ ⟩ (i ⟨ _ ⟩)) = indexToNat i

  @0 trNameIn-inv : ∀ {@0 α₁ α₂ : Scope Name} (e : α₁ ≡ α₂) (x : NameIn α₂) →
    trNameIn e (trNameIn (sym e) x) ≡ x
  trNameIn-inv refl _ = refl

  -- Transport `UFCheck` across `Globals` equality (trivial by `refl` on `gEq`!)
  @0 trUFCheck : ∀ {g₁ g₂ : Globals} (gEq : g₁ ≡ g₂)
    {sig₀ : Signature {{g₁}}} {u : Term {{g₁}} (Monoid.mempty iMonoidScope)}
    {a : Type {{g₁}} (Monoid.mempty iMonoidScope)} →
    UFCheck {{g₁}} sig₀ CtxEmpty u a →
    UFCheck {{g₂}} (trSig gEq sig₀) CtxEmpty (trTerm gEq u) (trType gEq a)
  trUFCheck refl h = h

  @0 trUFForm : ∀ {g₁ g₂ : Globals} (gEq : g₁ ≡ g₂)
    {sig₀ : Signature {{g₁}}} {a : Type {{g₁}} (Monoid.mempty iMonoidScope)} →
    UFForm {{g₁}} sig₀ CtxEmpty a →
    UFForm {{g₂}} (trSig gEq sig₀) CtxEmpty (trType gEq a)
  trUFForm refl h = h

  @0 trUFLevel : ∀ {g₁ g₂ : Globals} (gEq : g₁ ≡ g₂)
    {sig₀ : Signature {{g₁}}} {a : Type {{g₁}} (Monoid.mempty iMonoidScope)} →
    UFLevel {{g₁}} sig₀ CtxEmpty (typeSort {{g₁}} a) →
    UFLevel {{g₂}} (trSig gEq sig₀) CtxEmpty (typeSort {{g₂}} (trType gEq a))
  trUFLevel refl h = h

  @0 trUFSucLevel : ∀ {g₁ g₂ : Globals} (gEq : g₁ ≡ g₂)
    {sig₀ : Signature {{g₁}}} {a : Type {{g₁}} (Monoid.mempty iMonoidScope)} →
    UFLevel {{g₁}} sig₀ CtxEmpty (sucSort {{g₁}} (typeSort {{g₁}} a)) →
    UFLevel {{g₂}} (trSig gEq sig₀) CtxEmpty (sucSort {{g₂}} (typeSort {{g₂}} (trType gEq a)))
  trUFSucLevel refl h = h

  @0 trUFSortForm : ∀ {g₁ g₂ : Globals} (gEq : g₁ ≡ g₂)
    {sig₀ : Signature {{g₁}}} {a : Type {{g₁}} (Monoid.mempty iMonoidScope)} →
    UFForm {{g₁}} sig₀ CtxEmpty (sortType {{g₁}} (typeSort {{g₁}} a)) →
    UFForm {{g₂}} (trSig gEq sig₀) CtxEmpty (sortType {{g₂}} (typeSort {{g₂}} (trType gEq a)))
  trUFSortForm refl h = h

  @0 trGetType-direct : ∀ {defs₁ defs₂ : List RawDefEntry}
    (eqNames : map rawDefName defs₁ ≡ map rawDefName defs₂)
    (sig₀ : Signature {{SC.buildGlobals (MkRawSignature defs₁ [] [])}})
    (f' : NameIn (Globals.defScope (SC.buildGlobals (MkRawSignature defs₂ [] [])))) →
    let eqDS = listToScope-map rawDefName defs₁ defs₂ eqNames
        gEq  = ScopeCheckCong.gEq defs₁ defs₂ [] [] eqNames
    in trType gEq (getType {{SC.buildGlobals (MkRawSignature defs₁ [] [])}} sig₀ (trNameIn (sym eqDS) f'))
         ≡ getType {{SC.buildGlobals (MkRawSignature defs₂ [] [])}} (trSig gEq sig₀) f'
  trGetType-direct {defs₁ = defs₁} {defs₂ = defs₂} eqNames sig₀ f' =
    go (listToScope-map rawDefName defs₁ defs₂ eqNames) sig₀ f'
    where
      mkG : Scope Name → Globals
      mkG ds = record
        { defScope         = ds
        ; dataScope        = Globals.dataScope        (SC.buildGlobals (MkRawSignature defs₁ [] []))
        ; dataParScope     = Globals.dataParScope     (SC.buildGlobals (MkRawSignature defs₁ [] []))
        ; dataIxScope      = Globals.dataIxScope      (SC.buildGlobals (MkRawSignature defs₁ [] []))
        ; dataConstructors = Globals.dataConstructors (SC.buildGlobals (MkRawSignature defs₁ [] []))
        ; dataFieldScope   = Globals.dataFieldScope   (SC.buildGlobals (MkRawSignature defs₁ [] []))
        ; recScope         = Globals.recScope         (SC.buildGlobals (MkRawSignature defs₁ [] []))
        ; recParScope      = Globals.recParScope      (SC.buildGlobals (MkRawSignature defs₁ [] []))
        ; recFieldScope    = Globals.recFieldScope    (SC.buildGlobals (MkRawSignature defs₁ [] []))
        ; recCon           = Globals.recCon           (SC.buildGlobals (MkRawSignature defs₁ [] []))
        }

      @0 go : ∀ {@0 ds₁ ds₂ : Scope Name} (e : ds₁ ≡ ds₂) (s : Signature {{mkG ds₁}}) (x : NameIn ds₂) →
        trType (cong mkG e) (getType {{mkG ds₁}} {α = Monoid.mempty iMonoidScope} s (trNameIn (sym e) x))
          ≡ getType {{mkG ds₂}} {α = Monoid.mempty iMonoidScope} (trSig (cong mkG e) s) x
      go refl _ _ = refl

-- =========================================================================
-- 1. Purely Source-Side Definition Specification (in source `sig₀` ONLY!)
-- =========================================================================

-- A definition body in the original raw signature `rs = MkRawSignature defs [] []`
-- is either an axiom, or a raw function body `u` that scope-checks to `t` in `rs`,
-- paired with a compatible scoped plan `q : TermPlan t` whose elaborated term
-- `applyTermPlan t q` checks in the SOURCE signature `sig₀` via `UFCheck sig₀`!
data SourceBodySpec (defs : List RawDefEntry) (ps : List RawAnnotationPlan)
                    (sc : RawSignatureScoped (MkRawSignature defs [] []))
                    (f : NameIn (Globals.defScope (SC.buildGlobals (MkRawSignature defs [] []))))
                    : Set where
  sbsAxiom :
    rawDefBody (SC.lookupList defs f) ≡ RAxiomDef →
    SourceBodySpec defs ps sc f
  sbsFun   :
    let rs   = MkRawSignature defs [] []
        g₀   = SC.buildGlobals rs
        sig₀ = scopedSigOf sc
        r0   = sing (Monoid.mempty iMonoidScope)
        p    = nthRawPlan ps (nameInIdxNat f)
    in ∀ {u : RawTerm}
         {t : Term {{g₀}} (Monoid.mempty iMonoidScope)}
         {q : TermPlan {{g₀}} {{sig₀}} t} →
       rawDefBody (SC.lookupList defs f) ≡ RFunctionDef u →
       SC.Scoped.scopeCheckTerm rs r0 u ≡ Right t →
       RawPlanCommute.CompatiblePlan rs sig₀ r0 p u t q →
       UFCheck {{g₀}} sig₀ CtxEmpty (applyTermPlan {{g₀}} {{sig₀}} t q) (getType {{g₀}} sig₀ f) →
       SourceBodySpec defs ps sc f

-- Complete source-side specification for a single definition `f` in `sig₀`!
record SourceDefSpec (defs : List RawDefEntry) (ps : List RawAnnotationPlan)
                     (sc : RawSignatureScoped (MkRawSignature defs [] []))
                     (f : NameIn (Globals.defScope (SC.buildGlobals (MkRawSignature defs [] []))))
                     : Set where
  constructor mkSourceDefSpec
  field
    @0 sdsTypeForm     : let g₀ = SC.buildGlobals (MkRawSignature defs [] []); sig₀ = scopedSigOf sc
                         in UFForm {{g₀}} sig₀ CtxEmpty (getType {{g₀}} sig₀ f)
    @0 sdsTypeSortForm : let g₀ = SC.buildGlobals (MkRawSignature defs [] []); sig₀ = scopedSigOf sc
                         in UFForm {{g₀}} sig₀ CtxEmpty (sortType {{g₀}} (typeSort {{g₀}} (getType {{g₀}} sig₀ f)))
    @0 sdsTypeLevel    : let g₀ = SC.buildGlobals (MkRawSignature defs [] []); sig₀ = scopedSigOf sc
                         in UFLevel {{g₀}} sig₀ CtxEmpty (typeSort {{g₀}} (getType {{g₀}} sig₀ f))
    @0 sdsTypeSucLevel : let g₀ = SC.buildGlobals (MkRawSignature defs [] []); sig₀ = scopedSigOf sc
                         in UFLevel {{g₀}} sig₀ CtxEmpty (sucSort {{g₀}} (typeSort {{g₀}} (getType {{g₀}} sig₀ f)))
    @0 sdsBody         : SourceBodySpec defs ps sc f

open SourceDefSpec public

-- =========================================================================
-- 2. Purely Source-Directed Program Conditions (ZERO target-side fields!)
-- =========================================================================

record SourceProgramConditions (defs : List RawDefEntry) : Set where
  constructor mkSourceProgramConditions
  field
    spcPlans      : List RawAnnotationPlan
    @0 spcScoped  : RawSignatureScoped (MkRawSignature defs [] [])
    @0 spcPlanOk  : AllL (RawPlanScoped (MkRawSignature defs [] []) 0) spcPlans
    spcOrd        : RawDefOrder
    @0 spcAcyclic : RawAcyclicDefinitions (MkRawSignature defs [] []) spcOrd
    @0 spcPlanOrd : RawPlansRespectOrder spcOrd 0 spcPlans
    @0 spcDefs    : ∀ (f : NameIn (Globals.defScope (SC.buildGlobals (MkRawSignature defs [] [])))) →
                    SourceDefSpec defs spcPlans spcScoped f

open SourceProgramConditions public

-- =========================================================================
-- 3. MAIN PART VII THEOREMS: Constructive Certification & Public `verify`
-- =========================================================================

elaborateSourceProgram : ∀ (defs : List RawDefEntry) → SourceProgramConditions defs → RawSignature
elaborateSourceProgram defs c = applyRawSigPlan (spcPlans c) (MkRawSignature defs [] [])

private
  @0 transport-sourceDefSpec :
    ∀ (defs : List RawDefEntry) (c : SourceProgramConditions defs) →
    let rs   = MkRawSignature defs [] []
        ps   = spcPlans c
        rs'  = elaborateSourceProgram defs c
        sc'  = applyRawSigPlan-scoped ps (spcScoped c) (spcPlanOk c)
        g₁   = SC.buildGlobals rs'
        sig₁ = scopedSigOf sc'
    in ∀ (f' : NameIn (Globals.defScope g₁)) →
       GenInSig.GenDef {{g₁}} {{sig₁}} f'
  transport-sourceDefSpec defs c f' =
    let rs      = MkRawSignature defs [] []
        ps      = spcPlans c
        sc      = spcScoped c
        pok     = spcPlanOk c
        rs'     = applyRawSigPlan ps rs
        sc'     = applyRawSigPlan-scoped ps sc pok
        g₀      = SC.buildGlobals rs
        g₁      = SC.buildGlobals rs'
        sig₀    = scopedSigOf sc
        sig₁    = scopedSigOf sc'
        eqNames = sym (applyRawDefsPlan-names ps defs)
        eqDS    = listToScope-map rawDefName defs (applyRawDefsPlan ps defs) eqNames
        gEq     = ScopeCheckCong.gEq defs (applyRawDefsPlan ps defs) [] [] eqNames
        sig₀'   = trSig gEq sig₀
        same    = applyRawSigPlan-same-defTypes ps defs [] [] sc pok
        f       = trNameIn (sym eqDS) f'
        spec    = spcDefs c f
        -- Type equality: trType gEq (getType sig₀ f) ≡ getType sig₁ f'
        eqTy₀   : trType gEq (getType {{g₀}} sig₀ f) ≡ getType {{g₁}} sig₀' f'
        eqTy₀   = trGetType-direct eqNames sig₀ f'
        eqTy    : trType gEq (getType {{g₀}} sig₀ f) ≡ getType {{g₁}} sig₁ f'
        eqTy    = trans eqTy₀ (sameDefTypes-getType {{g₁}} {sig₀ = sig₀'} {sig₁ = sig₁} same f')
        -- Transport type formation & levels from `sig₀` to `sig₁`!
        gForm   : GenForm {{g₁}} {{sig₁}} CtxEmpty (getType {{g₁}} sig₁ f')
        gForm   = rew (λ a → GenForm {{g₁}} {{sig₁}} CtxEmpty a) eqTy
                    (transport-uf-check {{g₁}} same (trUFForm gEq (sdsTypeForm spec)))
        gSForm  : GenForm {{g₁}} {{sig₁}} CtxEmpty (sortType {{g₁}} (typeSort {{g₁}} (getType {{g₁}} sig₁ f')))
        gSForm  = rew (λ a → GenForm {{g₁}} {{sig₁}} CtxEmpty (sortType {{g₁}} (typeSort {{g₁}} a))) eqTy
                    (transport-uf-check {{g₁}} same (trUFSortForm gEq (sdsTypeSortForm spec)))
        gLev    : GenLevel {{g₁}} {{sig₁}} CtxEmpty (typeSort {{g₁}} (getType {{g₁}} sig₁ f'))
        gLev    = rew (λ tm → GenCheck {{g₁}} {{sig₁}} CtxEmpty tm (levelType {{g₁}}))
                    (ufAnnotationLevel-eq {{g₁}} sig₁ (typeSort {{g₁}} (getType {{g₁}} sig₁ f')))
                    (rew (λ a → GenCheck {{g₁}} {{sig₁}} CtxEmpty (ufAnnotationLevel {{g₁}} (typeSort {{g₁}} a)) (levelType {{g₁}})) eqTy
                      (transport-uf-check {{g₁}} same (trUFLevel gEq (sdsTypeLevel spec))))
        gSLev   : GenLevel {{g₁}} {{sig₁}} CtxEmpty (sucSort {{g₁}} (typeSort {{g₁}} (getType {{g₁}} sig₁ f')))
        gSLev   = rew (λ tm → GenCheck {{g₁}} {{sig₁}} CtxEmpty tm (levelType {{g₁}}))
                    (ufAnnotationLevel-eq {{g₁}} sig₁ (sucSort {{g₁}} (typeSort {{g₁}} (getType {{g₁}} sig₁ f'))))
                    (rew (λ a → GenCheck {{g₁}} {{sig₁}} CtxEmpty (ufAnnotationLevel {{g₁}} (sucSort {{g₁}} (typeSort {{g₁}} a))) (levelType {{g₁}})) eqTy
                      (transport-uf-check {{g₁}} same (trUFSucLevel gEq (sdsTypeSucLevel spec))))
        -- Transport body check from `sig₀` to `sig₁` & connect to actual `getDefinition sig₁ f'`!
        gBody   : GenInSig.GenDefBody {{g₁}} {{sig₁}} (getType {{g₁}} sig₁ f') (getDefinition {{g₁}} sig₁ f')
        gBody   = case (sdsBody spec) of λ where
          (sbsAxiom eqAx) →
            let eqDef = trans (cong (getDefinition {{g₁}} sig₁) (sym (trNameIn-inv eqDS f')))
                              (applyRawSigPlan-defAxiom-eq ps defs [] [] sc pok f eqAx)
            in rew (GenInSig.GenDefBody {{g₁}} {{sig₁}} (getType {{g₁}} sig₁ f')) (sym eqDef) tt
          (sbsFun {t = t} {q = q} eqRaw eqSc compat hChk) →
            let eqDef = trans (cong (getDefinition {{g₁}} sig₁) (sym (trNameIn-inv eqDS f')))
                              (applyRawSigPlan-defBody-eq ps defs [] [] sc pok f eqRaw eqSc compat)
                chk₁ : GenCheck {{g₁}} {{sig₁}} CtxEmpty (trTerm gEq (applyTermPlan {{g₀}} {{sig₀}} t q)) (getType {{g₁}} sig₁ f')
                chk₁ = rew (λ a → GenCheck {{g₁}} {{sig₁}} CtxEmpty (trTerm gEq (applyTermPlan {{g₀}} {{sig₀}} t q)) a) eqTy
                         (transport-uf-check {{g₁}} same (trUFCheck gEq hChk))
            in rew (GenInSig.GenDefBody {{g₁}} {{sig₁}} (getType {{g₁}} sig₁ f')) (sym eqDef) chk₁
    in GenInSig.mkGenDef gForm gSForm gLev gSLev gBody

-- 1. Constructive `GenDependentSignature` directly from `SourceProgramConditions`!
@0 source-program-certified :
  ∀ (defs : List RawDefEntry) (c : SourceProgramConditions defs) →
  GenDependentSignature (elaborateSourceProgram defs c)
source-program-certified defs c =
  let rs0  = MkRawSignature defs [] []
      ps   = spcPlans c
      sc'  = applyRawSigPlan-scoped ps (spcScoped c) (spcPlanOk c)
      sig' = scopedSigOf sc'
      open DefOnlyCert (applyRawDefsPlan ps defs) sig'
  in mkGenDependentSignature
       sc'
       defOnly-posRankEvidence
       defOnly-datas
       defOnly-defRanks
       defOnly-cons
       defOnly-recs
       (transport-sourceDefSpec defs c)
       (dteAcyclic (spcOrd c)
         (elaborated-signature-acyclic rs0 ps (spcOrd c) (spcScoped c) (spcPlanOk c)
           (spcAcyclic c) (spcPlanOrd c)))

-- 2. Public `verify` completeness directly from `SourceProgramConditions`!
@0 source-program-verify :
  ∀ (defs : List RawDefEntry) (c : SourceProgramConditions defs) →
  EventuallyDep (verify (elaborateSourceProgram defs c))
source-program-verify defs c =
  genDependent-verify-complete (source-program-certified defs c)

-- 3. `checkRawSignature` completeness directly from `SourceProgramConditions`!
@0 source-program-checkRaw :
  ∀ (defs : List RawDefEntry) (c : SourceProgramConditions defs) →
  EventuallyEither (SC.Scoped.checkRawSignature (elaborateSourceProgram defs c))
source-program-checkRaw defs c =
  genDependent-signature-complete (source-program-certified defs c)

-- 4. MAIN UNIFIED C11 END-TO-END THEOREM:
--    From purely source-side `SourceProgramConditions defs`, constructively
--    produces the elaborated raw signature `rs'`, its `AnnotatedRawSignature`
--    correspondence, its `GenDependentSignature` certificate, and
--    `EventuallyDep (verify rs')`!
@0 source-program-complete :
  ∀ (defs : List RawDefEntry) (c : SourceProgramConditions defs) →
  let rs  = MkRawSignature defs [] []
      rs' = elaborateSourceProgram defs c
  in AnnotatedRawSignature rs rs' ×
     (GenDependentSignature rs' ×
      EventuallyDep (verify rs'))
source-program-complete defs c =
  applyRawSigPlan-annotated (spcPlans c) (MkRawSignature defs [] []) ,
  (source-program-certified defs c , source-program-verify defs c)
