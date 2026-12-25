{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Reflection.Checked using (verify)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf; scopedEqOf)
open import Agda.Core.Metatheory.DeclarativeSignatureBridge using (GenDependentSignature)
open import Agda.Core.Metatheory.SignatureElaboration using (AnnotatedRawSignature)
open import Agda.Core.Metatheory.ElaborationAudit using (rawLevelType; rawLevelIdType; rsBeta)
open import Agda.Core.Metatheory.GeneralElaborationAudit using (rsLetBeta)
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan
open import Agda.Core.Metatheory.VerifiedSourceProgram
import Agda.Core.Metatheory.RawScopedDependencyBridge as RSDB

-- | Part XI (1/3): Positive End-to-End Audits for C11 Source-Program Certification.
--
-- Instantiates `source-program-complete` (ZERO target-side assumptions!) on:
--   1. `rsBeta` (C09 beta-redex signature)
--   2. `rsLetBeta` (C09 let-beta signature)
--   3. `rsThree` — a 3-definition interacting signature (`d0`, `d1` calling `d0`,
--      `d2` calling both `d0` and `d1` with TWO annotations in `RLMax` and
--      nested binders), verified via executable `rawCheckAcyclic` + `rawCheckPlansOrder`
--      + `source-program-complete`!
--   4. Executable runtime hint inference `inferTermPlan` / `elaborateByInference`
--      on `(λ x → lzero) lzero` (ZERO user hints!).
--   5. Executable `scopeCheckPlan` + `scopeCheckPlan-sound` on `rsBeta`.
module Agda.Core.Metatheory.SourceProgramCertificationAudit where

private
  @0 rew : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  rew _ refl p = p

  @0 bind-right-inv : ∀ {A B C : Set} (m : Either A B) {f : B → Either A C} {c : C} →
    (m >>= f) ≡ Right c → Σ[ b ∈ B ] ((m ≡ Right b) × (f b ≡ Right c))
  bind-right-inv (Left _)  ()
  bind-right-inv (Right b) eq = b , (refl , eq)

  @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
  right-inj refl = refl

  opaque
    unfolding SC.Scoped.ScopeCheckThings

    @0 getType-level-from-raw :
      ∀ (rs : RawSignature) (sc : RawSignatureScoped rs) {@0 α : Scope Name}
        (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
      rawDefType (SC.lookupList (rawDefs rs) f) ≡ rawLevelType →
      getType {{SC.buildGlobals rs}} {α = α} (scopedSigOf sc) f ≡ levelType {{SC.buildGlobals rs}}
    getType-level-from-raw rs sc f eqRaw =
      let eqE = RSDB.ScopedBridge.scopeCheckSignature-defEntry rs (scopedSigOf sc) (scopedEqOf sc) f
          r0  = sing (Monoid.mempty iMonoidScope)
          ty , eqTy , eqR = bind-right-inv (SC.Scoped.scopeCheckType rs r0 (rawDefType (SC.lookupList (rawDefs rs) f))) eqE
          _  , _    , eqR' = bind-right-inv (SC.Scoped.scopeCheckDefBody rs (rawDefBody (SC.lookupList (rawDefs rs) f))) eqR
          eqFst : ty ≡ fst (sigDefs {{SC.buildGlobals rs}} (scopedSigOf sc) f)
          eqFst = cong fst (right-inj eqR')
          eqTyL : ty ≡ levelType {{SC.buildGlobals rs}}
          eqTyL = right-inj (trans (sym eqTy) (cong (SC.Scoped.scopeCheckType rs r0) eqRaw))
      in cong (substType {{SC.buildGlobals rs}} ⌈⌉) (trans (sym eqFst) eqTyL)

  @0 mkLevelSourceDefSpec :
    ∀ {defs : List RawDefEntry} {ps : List RawAnnotationPlan}
      {sc : RawSignatureScoped (MkRawSignature defs [] [])}
      {f : NameIn (Globals.defScope (SC.buildGlobals (MkRawSignature defs [] [])))} →
    getType {{SC.buildGlobals (MkRawSignature defs [] [])}} (scopedSigOf sc) f
      ≡ levelType {{SC.buildGlobals (MkRawSignature defs [] [])}} →
    SourceBodySpec defs ps sc f →
    SourceDefSpec defs ps sc f
  mkLevelSourceDefSpec {defs = defs} {sc = sc} {f = f} eqTy bd =
    let g₀   = SC.buildGlobals (MkRawSignature defs [] [])
        sig₀ = scopedSigOf sc
    in mkSourceDefSpec
         (rew (λ a → UFForm {{g₀}} sig₀ CtxEmpty a) (sym eqTy) (uf-form-level {{g₀}}))
         (rew (λ a → UFForm {{g₀}} sig₀ CtxEmpty (sortType {{g₀}} (typeSort {{g₀}} a))) (sym eqTy) (uf-form-sort-zero {{g₀}}))
         (rew (λ a → UFLevel {{g₀}} sig₀ CtxEmpty (typeSort {{g₀}} a)) (sym eqTy) (uf-lzero {{g₀}}))
         (rew (λ a → UFLevel {{g₀}} sig₀ CtxEmpty (sucSort {{g₀}} (typeSort {{g₀}} a))) (sym eqTy)
              (ufcVia {{g₀}} (λ _ → tt) (ufsLSuc {{g₀}} (uf-lzero {{g₀}})) (uffSame {{g₀}} (λ _ → refl))))
         bd

  -- Helper: sort path `STyp (TLMax TLZero TLZero) ↔ STyp TLZero` in `UF`
  @0 uf-sortPath-maxZero-zero : ∀ {{@0 g : Globals}} {@0 α : Scope Name} {Γ : Context α} →
    UFSortPath Γ (STyp (TLMax TLZero TLZero)) (STyp TLZero)
  uf-sortPath-maxZero-zero =
    ufspTypes
      (ufbMax (ufrWhnf swhLMax)
        (ufbBottom (ufrWhnf swhLZero) (ufpAtZero (ufrWhnf swhLZero)))
        (ufbBottom (ufrWhnf swhLZero) (ufpAtZero (ufrWhnf swhLZero))))
      (ufbBottom (ufrWhnf swhLZero)
        (ufpLeftMax (ufrWhnf swhLMax) (ufpAtZero (ufrWhnf swhLZero))))

  @0 uf-sortPath-suc-maxZero-zero : ∀ {{@0 g : Globals}} {@0 α : Scope Name} {Γ : Context α} →
    UFSortPath Γ (STyp (TLSuc (TLMax TLZero TLZero))) (STyp (TLSuc TLZero))
  uf-sortPath-suc-maxZero-zero =
    ufspTypes
      (ufbSuc (ufrWhnf swhLSuc)
        (ufbMax (ufrWhnf swhLMax)
          (ufbBottom (ufrWhnf swhLZero) (ufpStep (ufrWhnf swhLSuc) (ufpAtZero (ufrWhnf swhLZero))))
          (ufbBottom (ufrWhnf swhLZero) (ufpStep (ufrWhnf swhLSuc) (ufpAtZero (ufrWhnf swhLZero))))))
      (ufbSuc (ufrWhnf swhLSuc)
        (ufbBottom (ufrWhnf swhLZero)
          (ufpStep (ufrWhnf swhLSuc) (ufpLeftMax (ufrWhnf swhLMax) (ufpAtZero (ufrWhnf swhLZero))))))

  @0 uf-form-levelId : ∀ {{@0 g : Globals}} {sig₀ : Signature} {@0 α : Scope Name}
    {Γ : Context α} {@0 x : Name} →
    UFForm sig₀ Γ (El levelSort (TPi QOmega x levelType levelType))
  uf-form-levelId =
    ufcVia (λ _ → tt)
      (ufsPi uf-lzero uf-lzero uf-form-level uf-form-level)
      (uffUniverse uf-sortPath-suc-maxZero-zero uf-sortPath-maxZero-zero
        (ufrWhnf swhSort) (ufrWhnf swhSort))

  @0 uf-check-constLam : ∀ {{@0 g : Globals}} {sig₀ : Signature} {@0 α : Scope Name}
    {Γ : Context α} {@0 x : Name} →
    UFCheck sig₀ Γ (TLam x TLZero) (El levelSort (TPi QOmega x levelType levelType))
  uf-check-constLam =
    ufcLam (ufrWhnf swhPi) uf-form-level uf-form-level uf-lzero uf-sortPath-maxZero-zero

  @0 uf-check-beta-ann : ∀ {{@0 g : Globals}} {sig₀ : Signature} {@0 α : Scope Name}
    {Γ : Context α} {@0 x : Name} {v : Term α} →
    UFCheck sig₀ Γ v levelType →
    UFCheck sig₀ Γ (TApp (TAnn (TLam x TLZero) (El levelSort (TPi QOmega x levelType levelType))) v) levelType
  uf-check-beta-ann hv =
    ufcVia (λ _ → tt)
      (ufsApp
        (ufsAnn uf-lzero uf-form-levelId uf-check-constLam)
        (ufrWhnf swhPi)
        uf-form-levelId
        hv)
      (uffSame (λ _ → refl))

-- =========================================================================
-- Audit 1: `rsBeta` via C11 `source-program-complete` (ZERO target assumptions!)
-- =========================================================================

defsBeta : List RawDefEntry
defsBeta = rawDefs rsBeta

plansBeta : List RawAnnotationPlan
plansBeta = rpApp (rpWrap rawLevelIdType rpKeep) rpKeep ∷ []

@0 beta-raw-acyclic-exec : rawCheckAcyclic rsBeta (λ n → n) ≡ True
beta-raw-acyclic-exec = refl

@0 beta-plan-order-exec : rawCheckPlansOrder (λ n → n) 0 plansBeta ≡ True
beta-plan-order-exec = refl

private
  @0 scBeta : RawSignatureScoped (MkRawSignature defsBeta [] [])
  scBeta = rawSignatureScoped
    (AllL.allCons (rawDefEntryScoped (rtyScoped (rssTyp rtLZero) rtLevel) (rsdFun (rtApp (rtLam rtLZero) rtLZero))) AllL.allNil)
    AllL.allNil AllL.allNil

  @0 pokBeta : AllL (RawPlanScoped (MkRawSignature defsBeta [] []) 0) plansBeta
  pokBeta = AllL.allCons
    (rpsApp (rpsWrap (rtyScoped (rssTyp rtLZero) (rtPi (rtyScoped (rssTyp rtLZero) rtLevel) (rtyScoped (rssTyp rtLZero) rtLevel))) rpsKeep) rpsKeep)
    AllL.allNil

  module BetaSpec where
    private
      instance
        @0 ig : Globals
        ig = SC.buildGlobals (MkRawSignature defsBeta [] [])
        @0 isig : Signature
        isig = scopedSigOf scBeta

    opaque
      unfolding ScopeThings SC.listToScope SC.singListScope SC.Scoped.ScopeCheckThings

      @0 defsBetaSpec : ∀ (f : NameIn (Globals.defScope ig)) →
        SourceDefSpec defsBeta plansBeta scBeta f
      defsBetaSpec f@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
        let r0 = sing (Monoid.mempty iMonoidScope)
            eqTy : getType isig f ≡ levelType
            eqTy = getType-level-from-raw (MkRawSignature defsBeta [] []) scBeta f refl
            t₀ : Term (Monoid.mempty iMonoidScope)
            t₀ = TApp (TLam "x" TLZero) TLZero
            q₀ : TermPlan t₀
            q₀ = tpApp (tpWrap (El levelSort (TPi QOmega "x" levelType levelType)) tpKeep) tpKeep
        in mkLevelSourceDefSpec eqTy
             (sbsFun {u = RApp (RLam RLZero) RLZero} {t = t₀} {q = q₀}
               refl refl
               (RawPlanCommute.cpApp r0
                 (RawPlanCommute.cpWrap r0 refl (RawPlanCommute.cpKeep r0 _ _))
                 (RawPlanCommute.cpKeep r0 _ _))
               (rew (UFCheck isig CtxEmpty _) (sym eqTy) (uf-check-beta-ann uf-lzero)))
      defsBetaSpec (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

@0 spcBeta : SourceProgramConditions defsBeta
spcBeta = mkSourceProgramConditions
  plansBeta scBeta pokBeta (λ n → n)
  (raw-acyclic-check-sound rsBeta (λ n → n) beta-raw-acyclic-exec)
  (raw-plans-check-sound plansBeta beta-plan-order-exec)
  BetaSpec.defsBetaSpec

@0 c11-audit-01-beta-complete :
  let rs' = elaborateSourceProgram defsBeta spcBeta
  in AnnotatedRawSignature rsBeta rs' ×
     (GenDependentSignature rs' ×
      EventuallyDep (verify rs'))
c11-audit-01-beta-complete = source-program-complete defsBeta spcBeta

-- =========================================================================
-- Audit 2: `rsLetBeta` via C11 `source-program-complete`
-- =========================================================================

defsLetBeta : List RawDefEntry
defsLetBeta = rawDefs rsLetBeta

plansLetBeta : List RawAnnotationPlan
plansLetBeta = rpLet (rpWrap rawLevelIdType rpKeep) rpKeep ∷ []

@0 letBeta-raw-acyclic-exec : rawCheckAcyclic rsLetBeta (λ n → n) ≡ True
letBeta-raw-acyclic-exec = refl

@0 letBeta-plan-order-exec : rawCheckPlansOrder (λ n → n) 0 plansLetBeta ≡ True
letBeta-plan-order-exec = refl

private
  @0 scLetBeta : RawSignatureScoped (MkRawSignature defsLetBeta [] [])
  scLetBeta = rawSignatureScoped
    (AllL.allCons (rawDefEntryScoped (rtyScoped (rssTyp rtLZero) rtLevel) (rsdFun (rtLet (rtLam rtLZero) rtLZero))) AllL.allNil)
    AllL.allNil AllL.allNil

  @0 pokLetBeta : AllL (RawPlanScoped (MkRawSignature defsLetBeta [] []) 0) plansLetBeta
  pokLetBeta = AllL.allCons
    (rpsLet (rpsWrap (rtyScoped (rssTyp rtLZero) (rtPi (rtyScoped (rssTyp rtLZero) rtLevel) (rtyScoped (rssTyp rtLZero) rtLevel))) rpsKeep) rpsKeep)
    AllL.allNil

  module LetBetaSpec where
    private
      instance
        @0 ig : Globals
        ig = SC.buildGlobals (MkRawSignature defsLetBeta [] [])
        @0 isig : Signature
        isig = scopedSigOf scLetBeta

    opaque
      unfolding ScopeThings SC.listToScope SC.singListScope SC.Scoped.ScopeCheckThings

      @0 defsLetBetaSpec : ∀ (f : NameIn (Globals.defScope ig)) →
        SourceDefSpec defsLetBeta plansLetBeta scLetBeta f
      defsLetBetaSpec f@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
        let r0 = sing (Monoid.mempty iMonoidScope)
            eqTy : getType isig f ≡ levelType
            eqTy = getType-level-from-raw (MkRawSignature defsLetBeta [] []) scLetBeta f refl
            t₀ : Term (Monoid.mempty iMonoidScope)
            t₀ = TLet "x" (TLam "x" TLZero) TLZero
            q₀ : TermPlan t₀
            q₀ = tpLet (tpWrap (El levelSort (TPi QOmega "x" levelType levelType)) tpKeep) tpKeep
            bodyChk : UFCheck isig CtxEmpty (applyTermPlan t₀ q₀) levelType
            bodyChk = ufcLetAt
              (ufsAnn uf-lzero uf-form-levelId uf-check-constLam)
              uf-form-levelId
              uf-lzero
              (uffSame (λ _ → refl))
        in mkLevelSourceDefSpec eqTy
             (sbsFun {u = RLet (RLam RLZero) RLZero} {t = t₀} {q = q₀}
               refl refl
               (RawPlanCommute.cpLet r0
                 (RawPlanCommute.cpWrap r0 refl (RawPlanCommute.cpKeep r0 _ _))
                 (RawPlanCommute.cpKeep (singBind r0) _ _))
               (rew (UFCheck isig CtxEmpty _) (sym eqTy) bodyChk))
      defsLetBetaSpec (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

@0 spcLetBeta : SourceProgramConditions defsLetBeta
spcLetBeta = mkSourceProgramConditions
  plansLetBeta scLetBeta pokLetBeta (λ n → n)
  (raw-acyclic-check-sound rsLetBeta (λ n → n) letBeta-raw-acyclic-exec)
  (raw-plans-check-sound plansLetBeta letBeta-plan-order-exec)
  LetBetaSpec.defsLetBetaSpec

@0 c11-audit-02-letBeta-complete :
  let rs' = elaborateSourceProgram defsLetBeta spcLetBeta
  in AnnotatedRawSignature rsLetBeta rs' ×
     (GenDependentSignature rs' ×
      EventuallyDep (verify rs'))
c11-audit-02-letBeta-complete = source-program-complete defsLetBeta spcLetBeta

-- =========================================================================
-- Audit 3: 3-Definition Interacting Signature (`d0`, `d1` calling `d0`,
--          `d2` calling `d0` and `d1` with TWO annotations inside `RLMax`!)
-- =========================================================================

defsThree : List RawDefEntry
defsThree =
    MkRawDefEntry "d0" QOmega rawLevelType (RFunctionDef RLZero)
  ∷ MkRawDefEntry "d1" QOmega rawLevelType (RFunctionDef (RApp (RLam RLZero) (RDef 0)))
  ∷ MkRawDefEntry "d2" QOmega rawLevelType
      (RFunctionDef (RLMax (RApp (RLam RLZero) (RDef 0)) (RApp (RLam (RDef 0)) (RDef 1))))
  ∷ []

rsThree : RawSignature
rsThree = MkRawSignature defsThree [] []

plansThree : List RawAnnotationPlan
plansThree =
    rpKeep
  ∷ rpApp (rpWrap rawLevelIdType rpKeep) rpKeep
  ∷ rpLMax (rpApp (rpWrap rawLevelIdType rpKeep) rpKeep)
           (rpApp (rpWrap rawLevelIdType rpKeep) rpKeep)
  ∷ []

-- Executable raw acyclicity & plan-order checks pass by `refl`!
@0 three-raw-acyclic-exec : rawCheckAcyclic rsThree (λ n → n) ≡ True
three-raw-acyclic-exec = refl

@0 three-plan-order-exec : rawCheckPlansOrder (λ n → n) 0 plansThree ≡ True
three-plan-order-exec = refl

private
  @0 scThree : RawSignatureScoped rsThree
  scThree = rawSignatureScoped
    (AllL.allCons (rawDefEntryScoped (rtyScoped (rssTyp rtLZero) rtLevel) (rsdFun rtLZero))
      (AllL.allCons (rawDefEntryScoped (rtyScoped (rssTyp rtLZero) rtLevel)
                  (rsdFun (rtApp (rtLam rtLZero) (rtDef z<s))))
        (AllL.allCons (rawDefEntryScoped (rtyScoped (rssTyp rtLZero) rtLevel)
                    (rsdFun (rtLMax (rtApp (rtLam rtLZero) (rtDef z<s))
                                    (rtApp (rtLam (rtDef z<s)) (rtDef (s<s z<s))))))
          AllL.allNil)))
    AllL.allNil AllL.allNil

  @0 planIdOkThree : RawPlanScoped rsThree 0 (rpApp (rpWrap rawLevelIdType rpKeep) rpKeep)
  planIdOkThree = rpsApp (rpsWrap (rtyScoped (rssTyp rtLZero) (rtPi (rtyScoped (rssTyp rtLZero) rtLevel) (rtyScoped (rssTyp rtLZero) rtLevel))) rpsKeep) rpsKeep

  @0 pokThree : AllL (RawPlanScoped rsThree 0) plansThree
  pokThree = AllL.allCons rpsKeep (AllL.allCons planIdOkThree (AllL.allCons (rpsLMax planIdOkThree planIdOkThree) AllL.allNil))

  module ThreeSpec where
    private
      instance
        @0 ig : Globals
        ig = SC.buildGlobals rsThree
        @0 isig : Signature
        isig = scopedSigOf scThree

    opaque
      unfolding ScopeThings SC.listToScope SC.singListScope SC.Scoped.ScopeCheckThings

      @0 defsThreeSpec : ∀ (f : NameIn (Globals.defScope ig)) →
        SourceDefSpec defsThree plansThree scThree f
      defsThreeSpec f@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
        let r0 = sing (Monoid.mempty iMonoidScope)
            eqTy = getType-level-from-raw rsThree scThree f refl
        in mkLevelSourceDefSpec eqTy
             (sbsFun {u = RLZero} {t = TLZero} {q = tpKeep}
               refl refl (RawPlanCommute.cpKeep r0 _ _)
               (rew (UFCheck isig CtxEmpty _) (sym eqTy) uf-lzero))
      defsThreeSpec f@(⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
        let r0 = sing (Monoid.mempty iMonoidScope)
            eqTy = getType-level-from-raw rsThree scThree f refl
            d0 : NameIn (Globals.defScope ig)
            d0 = ⟨ "d0" ⟩ (Zero ⟨ IsZero refl ⟩)
            eqD0 : getType isig d0 ≡ levelType
            eqD0 = getType-level-from-raw rsThree scThree d0 refl
            t₁ : Term (Monoid.mempty iMonoidScope)
            t₁ = TApp (TLam "x" TLZero) (TDef d0)
            q₁ : TermPlan t₁
            q₁ = tpApp (tpWrap (El levelSort (TPi QOmega "x" levelType levelType)) tpKeep) tpKeep
            d0Chk : UFCheck isig CtxEmpty (TDef d0) levelType
            d0Chk = ufcVia (λ _ → tt) (rew (UFSynth isig CtxEmpty (TDef d0)) eqD0 (ufsDef {f = d0})) (uffSame (λ _ → refl))
        in mkLevelSourceDefSpec eqTy
             (sbsFun {u = RApp (RLam RLZero) (RDef 0)} {t = t₁} {q = q₁}
               refl refl
               (RawPlanCommute.cpApp r0
                 (RawPlanCommute.cpWrap r0 refl (RawPlanCommute.cpKeep r0 _ _))
                 (RawPlanCommute.cpKeep r0 _ _))
               (rew (UFCheck isig CtxEmpty _) (sym eqTy) (uf-check-beta-ann d0Chk)))
      defsThreeSpec f@(⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) =
        let r0 = sing (Monoid.mempty iMonoidScope)
            eqTy = getType-level-from-raw rsThree scThree f refl
            d0 : NameIn (Globals.defScope ig)
            d0 = ⟨ "d0" ⟩ (Zero ⟨ IsZero refl ⟩)
            d1 : NameIn (Globals.defScope ig)
            d1 = ⟨ "d1" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
            eqD0 : ∀ {@0 α} → getType {α = α} isig d0 ≡ levelType
            eqD0 = getType-level-from-raw rsThree scThree d0 refl
            eqD1 : getType isig d1 ≡ levelType
            eqD1 = getType-level-from-raw rsThree scThree d1 refl
            t₂ : Term (Monoid.mempty iMonoidScope)
            t₂ = TLMax (TApp (TLam "x" TLZero) (TDef d0)) (TApp (TLam "x" (TDef d0)) (TDef d1))
            q₂ : TermPlan t₂
            q₂ = tpLMax (tpApp (tpWrap (El levelSort (TPi QOmega "x" levelType levelType)) tpKeep) tpKeep)
                        (tpApp (tpWrap (El levelSort (TPi QOmega "x" levelType levelType)) tpKeep) tpKeep)
            d0Chk : ∀ {@0 α} {Γ : Context α} → UFCheck isig Γ (TDef d0) levelType
            d0Chk {Γ = Γ} = ufcVia (λ _ → tt) (rew (UFSynth isig Γ (TDef d0)) eqD0 (ufsDef {f = d0})) (uffSame (λ _ → refl))
            d1Chk : UFCheck isig CtxEmpty (TDef d1) levelType
            d1Chk = ufcVia (λ _ → tt) (rew (UFSynth isig CtxEmpty (TDef d1)) eqD1 (ufsDef {f = d1})) (uffSame (λ _ → refl))
            lamD0 : UFCheck isig CtxEmpty (TLam "x" (TDef d0)) (El levelSort (TPi QOmega "x" levelType levelType))
            lamD0 = ufcLam (ufrWhnf swhPi) uf-form-level uf-form-level d0Chk uf-sortPath-maxZero-zero
            rhsChk = ufcVia (λ _ → tt)
                       (ufsApp (ufsAnn uf-lzero uf-form-levelId lamD0) (ufrWhnf swhPi) uf-form-levelId d1Chk)
                       (uffSame (λ _ → refl))
            bodyChk = ufcVia (λ _ → tt) (ufsLMax (uf-check-beta-ann d0Chk) rhsChk) (uffSame (λ _ → refl))
        in mkLevelSourceDefSpec eqTy
             (sbsFun {u = RLMax (RApp (RLam RLZero) (RDef 0)) (RApp (RLam (RDef 0)) (RDef 1))}
               {t = t₂} {q = q₂}
               refl refl
               (RawPlanCommute.cpLMax r0
                 (RawPlanCommute.cpApp r0 (RawPlanCommute.cpWrap r0 refl (RawPlanCommute.cpKeep r0 _ _)) (RawPlanCommute.cpKeep r0 _ _))
                 (RawPlanCommute.cpApp r0 (RawPlanCommute.cpWrap r0 refl (RawPlanCommute.cpKeep r0 _ _)) (RawPlanCommute.cpKeep r0 _ _)))
               (rew (UFCheck isig CtxEmpty _) (sym eqTy) bodyChk))
      defsThreeSpec (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩))

@0 spcThree : SourceProgramConditions defsThree
spcThree = mkSourceProgramConditions
  plansThree scThree pokThree (λ n → n)
  (raw-acyclic-check-sound rsThree (λ n → n) three-raw-acyclic-exec)
  (raw-plans-check-sound plansThree three-plan-order-exec)
  ThreeSpec.defsThreeSpec

-- MAIN 3-DEFINITION INTERACTING AUDIT (ZERO target-side assumptions!):
@0 c11-audit-03-three-complete :
  let rs' = elaborateSourceProgram defsThree spcThree
  in AnnotatedRawSignature rsThree rs' ×
     (GenDependentSignature rs' ×
      EventuallyDep (verify rs'))
c11-audit-03-three-complete = source-program-complete defsThree spcThree

-- =========================================================================
-- Audit 4: Executable Runtime Hint Inference (`inferTermPlan`, ZERO hints!)
-- =========================================================================

@0 c11-audit-04-runtime-hint-inference :
  ∀ {{@0 g : Globals}} {{sig : Signature}} (fl : Fuel) {@0 α : Scope Name}
    (Γ : Context α) (@0 x : Name) →
  let u = TApp (TLam x TLZero) TLZero
      expectedPi = El (STyp (TLMax TLZero TLZero)) (TPi QOmega x levelType levelType)
  in elaborateByInference (More {{More {{fl}}}}) Γ u levelType
       ≡ Just (TApp (TAnn (TLam x TLZero) expectedPi) TLZero)
c11-audit-04-runtime-hint-inference fl Γ x = infer-beta-redex-automatic fl Γ x

-- =========================================================================
-- Audit 5: Executable `scopeCheckPlan` + `scopeCheckPlan-sound` on `rsBeta`
-- =========================================================================

module ScopeCheckPlanAudit where
  private
    instance
      @0 ig : Globals
      ig = SC.buildGlobals rsBeta
      @0 isig : Signature
      isig = scopedSigOf scBeta

  opaque
    unfolding ScopeThings SC.listToScope SC.singListScope SC.Scoped.ScopeCheckThings

    @0 c11-audit-05-scopeCheckPlan-beta :
      let r0 = sing (Monoid.mempty iMonoidScope)
          u  = RApp (RLam RLZero) RLZero
          p  = rpApp (rpWrap rawLevelIdType rpKeep) rpKeep
          t  : Term (Monoid.mempty iMonoidScope)
          t  = TApp (TLam "x" TLZero) TLZero
          q  : TermPlan t
          q  = tpApp (tpWrap (El levelSort (TPi QOmega "x" levelType levelType)) tpKeep) tpKeep
      in RawPlanCommute.scopeCheckPlan rsBeta isig r0 p u t ≡ Right q
    c11-audit-05-scopeCheckPlan-beta = refl
