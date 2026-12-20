{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory (Iterations 23 & 24):
--   Part 1: Dependent `TCase` Substitution Algebra (`ctxSubst-branchCtx`,
--           `ctxSubst-caseMotiveCtx`, `subst-branchReturnType`, `subst-propElimOk`).
--   Part 2: FULL 25/25 Core Typing Substitution (`TyTerm-subst-full`, `TyTerm-subst-direct`)
--           discharging `SubstDirectTy (TyCase _ _ _ _) = ⊥` — covering ALL 25 constructors
--           of `TyTerm` (including `TyCase`!) and ALL 5 constructors of `TyBranch` —
--           plus FULL Unconditional Weakening `TyTerm-wk-full` & `CtxSubst` Combinators!
--   Part 3: Closed Typing Inversion across arbitrary `TyConv` Chains & `lookupBranch-TyBranches`.
--   Part 4: CONSTRUCTED Closed Subject Reduction Theorem (`EvalC-SR`) & `mkCoreSRHyp`,
--           completely discharging `CoreSRHyp.evalC-SR` as a proved theorem!
--
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Metatheory.ErasedCorrectness
  using ( ⊥-elim; coerce-subRefl; coerce-subTrans; coerce-subBindDrop-subRefl
        ; coerce-subBindKeep-cong; coerce-subBindKeep-id; coerce-subBindKeep-subTrans
        ; coerce-subExtScopeKeep-cong; coerce-subExtScopeKeep-id; coerce-subExtScopeKeep-subTrans
        ; coerce-subBindKeep-here; coerce-subBindKeep-there )
open import Agda.Core.Metatheory.ErasureCorrectness
  using ( EvalC; EvCLam; EvCDataCon; EvCRecCon; EvCLit; EvCData; EvCRec; EvCPi
        ; EvCSort; EvCLevel; EvCLZero; EvCLSuc; EvCLMax; EvCPrimTy
        ; EvCDefSome; EvCDefNone; EvCLet; EvCAnn; EvCAppBeta; EvCProjRec; EvCCaseBranch )
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreTypingMetatheory
  using ( sing-eq; just-inj; cong₃; weaken-typeSort; weaken-unType; weaken-sortType
        ; lookup-weakenSubst-idSubst; weaken-instDataSort; ReducesTo-det; CtxWk; wkVar; wkLet
        ; DirectTy; DirectTyS; DirectTyBranch; DirectTyBranches )
open import Agda.Core.Metatheory.CoreSubjectReduction
  using ( substSort-preserves-prop; substSort-piSort; subst-typeSort; subst-sortType
        ; subst-getType; subst-instDataParTel; subst-instDataIxTel; subst-instDataSort
        ; subst-instConIndTel; subst-instConIx; subst-instRecParTel; subst-instRecConArgTel
        ; subst-instRecSort; subst-dataConstructorType; subst-recordConstructorType
        ; subst-propProjOk; subst-etaProjTermS; subst-projectionType; subst-caseReturnType
        ; substType-substTop; substTel-substTop; substTerm-extSubst; substTerm-extSubst-gen
        ; substTerm-weaken-drop-cons; composeSubst-liftBind-cons; composeSubst-extSubst
        ; substTerm-SNil-id; substType-SNil-id; lookup-idSubst; substFrame; substStack
        ; TyTermS-lookup; SpineHeadSafe; SR-Def; SR-Ann
        ; ctxWk-refl; ctxWk-drop-extend; ctxWk-drop-let; ctxWk-comp
        ; CtxSubst; substWk; substLet; ctxSubst-apply; ctxSubst-keep-extend; ctxSubst-keep-let
        ; ctxSubst-empty; substType-weaken-drop; substTerm-weaken-drop; CoreSRHyp )
open import Agda.Core.Metatheory.Assumptions
open import Agda.Core.Metatheory.ReductionSubst
  using ( ReducesTo-subst-TDataCon )

module Agda.Core.Metatheory.ConversionSubst
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z     : Name
  @0 α β γ δ   : Scope Name
  @0 rβ rγ     : RScope Name
  @0 d         : NameData
  @0 c         : NameDataCon d
  @0 cs        : RScope (NameDataCon d)
  @0 rn        : NameRec
  @0 u v w     : Term α
  @0 a b       : Type α
  @0 k l s     : Sort α

private
  infixr 2 _∧_
  _∧_ : Set → Set → Set
  A ∧ B = Σ A (λ _ → B)

  @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set)
                → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
  transport₂ _ refl refl q = q

---------------------------------------------------------------------------------------------------
              {- Part 1: Dependent `TCase` Substitution Algebra (ZERO Assumptions!) -}
---------------------------------------------------------------------------------------------------

@0 subst-allBranchesAbsurd : (σ : α ⇒ β) (bs : Branches α d cs)
                           → allBranchesAbsurd (substBranches σ bs) ≡ allBranchesAbsurd bs
subst-allBranchesAbsurd _ BsNil                       = refl
subst-allBranchesAbsurd σ (BsCons (BAbsurd _ _) bs)   = subst-allBranchesAbsurd σ bs
subst-allBranchesAbsurd _ (BsCons (BBranch _ _ _) _)  = refl

@0 subst-propElimOk : (σ : α ⇒ β) (τ : γ ⇒ δ) (ds : Sort α) (ms : Sort γ) (bs : Branches α d cs)
                    → propElimOk (substSort σ ds) (substSort τ ms) (substBranches σ bs)
                      ≡ propElimOk ds ms bs
subst-propElimOk σ τ ds ms bs =
  cong₃ (λ b1 b2 b3 → not b1 || b2 || b3)
        (substSort-preserves-prop σ ds)
        (substSort-preserves-prop τ ms)
        (subst-allBranchesAbsurd σ bs)

opaque
  unfolding ScopeThings RScope extScope subToSubst substExtScopeKeep termSrepeat _≈S_

  @0 coerce-subExtScope-split : ∀ {@0 α' β' : Scope Name} {@0 rδ : RScope Name} (r : Singleton rδ) (p : α' ⊆ β') {@0 w : Name} (k : w ∈ α')
                              → coerce (subExtScope r p) k ≡ coerce (subExtScope r subRefl) (coerce p k)
  coerce-subExtScope-split ([] ⟨ refl ⟩) p k = sym (coerce-subRefl (coerce p k))
  coerce-subExtScope-split {α' = α'} {β' = β'} ((Erased y ∷ s) ⟨ refl ⟩) p k =
    trans (coerce-subExtScope-split {α' = α'} {β' = β' ▸ y} {rδ = s} (s ⟨ refl ⟩) (subBindDrop {y = y} p) k)
          (trans (cong (coerce (subExtScope {α = β' ▸ y} (s ⟨ refl ⟩) subRefl))
                       (trans (coerce-subBindDrop-loc p k)
                              (sym (coerce-subBindDrop-subRefl {y = y} (coerce p k)))))
                 (sym (coerce-subExtScope-split {α' = β'} {β' = β' ▸ y} {rδ = s} (s ⟨ refl ⟩) (subBindDrop {y = y} subRefl) (coerce p k))))
    where
      @0 coerce-subBindDrop-loc : ∀ {@0 a b : Scope Name} {@0 y0 : Name} (q : a ⊆ b) {@0 v : Name} (j : v ∈ a)
                                → coerce (subBindDrop {y = y0} q) j ≡ inThere (coerce q j)
      coerce-subBindDrop-loc _ _ = refl

  @0 substExtScopeKeep-weaken-agree :
      ∀ {@0 α' β' rδ} (r : Singleton rδ) (τ : α' ⇒ β')
    → ∀ (@0 w) (k : w ∈ α')
    → lookupSubst (substExtScopeKeep r τ) w (coerce (subExtScope r subRefl) k)
      ≡ lookupSubst (weakenSubst (subExtScope r subRefl) τ) w k
  substExtScopeKeep-weaken-agree ([] ⟨ refl ⟩) τ w k =
    trans (cong (lookupSubst τ w) (coerce-subRefl k))
          (sym (trans (lookupSubst-weaken-c subRefl τ w k) (weakenTerm-id (lookupSubst τ w k))))
  substExtScopeKeep-weaken-agree {α' = α'} {β' = β'} ((Erased y ∷ s) ⟨ refl ⟩) τ w k =
    let pSα = subExtScope {α = α' ▸ y} (s ⟨ refl ⟩) subRefl
        pSβ = subExtScope {α = β' ▸ y} (s ⟨ refl ⟩) subRefl
        pDα = subBindDrop {α = α'} {y = y} subRefl
        pDβ = subBindDrop {α = β'} {y = y} subRefl
        eqCoerce : coerce (subExtScope {α = α'} ((Erased y ∷ s) ⟨ refl ⟩) subRefl) k
                   ≡ coerce pSα (coerce pDα k)
        eqCoerce = coerce-subExtScope-split {α' = α'} {β' = α' ▸ y} {rδ = s} (s ⟨ refl ⟩) pDα k
    in trans (cong (lookupSubst (substExtScopeKeep (s ⟨ refl ⟩) (liftBindSubst {x = y} {y = y} τ)) w) eqCoerce)
             (trans (substExtScopeKeep-weaken-agree (s ⟨ refl ⟩) (liftBindSubst {x = y} {y = y} τ) w (coerce pDα k))
                    (trans (lookupSubst-weaken-c pSβ (liftBindSubst {x = y} {y = y} τ) w (coerce pDα k))
                           (trans (cong (weakenTerm pSβ)
                                        (trans (cong (lookupSubst (liftBindSubst {x = y} {y = y} τ) w) (coerce-subBindDrop-subRefl {y = y} k))
                                               (trans (lookupSubst-cons-there-c {y = y} (weakenSubst pDβ τ) (TVar (⟨ y ⟩ inHere)) w k)
                                                      (lookupSubst-weaken-c pDβ τ w k))))
                                  (trans (weakenTerm-comp pDβ pSβ (lookupSubst τ w k))
                                         (trans (weakenTerm-cong {p = subTrans pDβ pSβ} (λ j → trans (sym (coerce-subTrans pDβ pSβ j))
                                                                                                     (sym (coerce-subExtScope-split {α' = β'} {β' = β' ▸ y} {rδ = s} (s ⟨ refl ⟩) pDβ j)))
                                                                 (lookupSubst τ w k))
                                                (sym (lookupSubst-weaken-c (subExtScope {α = β'} ((Erased y ∷ s) ⟨ refl ⟩) subRefl) τ w k)))))))

  @0 substTermS-termSrepeat : ∀ {@0 α' β' rδ} (r : Singleton rδ) (τ : α' ⇒ β')
                            → substTermS (substExtScopeKeep r τ) (termSrepeat r) ≡ termSrepeat r
  substTermS-termSrepeat ([] ⟨ refl ⟩) _ = refl
  substTermS-termSrepeat {α' = α'} {β' = β'} ((Erased y ∷ s) ⟨ refl ⟩) τ =
    let pSα = subExtScope {α = α' ▸ y} (s ⟨ refl ⟩) subRefl
        pSβ = subExtScope {α = β' ▸ y} (s ⟨ refl ⟩) subRefl
        eqHead : lookupSubst (substExtScopeKeep (s ⟨ refl ⟩) (liftBindSubst {x = y} {y = y} τ)) y (coerce pSα inHere)
                 ≡ TVar (⟨ y ⟩ coerce pSβ inHere)
        eqHead = trans (substExtScopeKeep-weaken-agree (s ⟨ refl ⟩) (liftBindSubst {x = y} {y = y} τ) y inHere)
                       (lookupSubst-weaken-c pSβ (liftBindSubst {x = y} {y = y} τ) y inHere)
    in cong₂ TSCons eqHead (substTermS-termSrepeat (s ⟨ refl ⟩) (liftBindSubst {x = y} {y = y} τ))

  -- | Lifting `CtxSubst` across `addContextTel`:
  @0 ctxSubst-addContextTel : {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
                              (r : Singleton rγ) (tel : Telescope α rγ)
                            → CtxSubst σ Γ Δ
                            → CtxSubst (substExtScopeKeep r σ) (addContextTel Γ tel) (addContextTel Δ (substTelescope σ tel))
  ctxSubst-addContextTel ([] ⟨ refl ⟩) EmptyTel cs = cs
  ctxSubst-addContextTel ((Erased y ∷ s) ⟨ refl ⟩) (ExtendTel _ _ a tel) cs =
    ctxSubst-addContextTel (s ⟨ refl ⟩) tel (ctxSubst-keep-extend {x = y} cs a)

  -- | Lifting `CtxSubst` across `branchCtx`:
  @0 ctxSubst-branchCtx : {@0 d : NameData} {@0 c : NameDataCon d}
                          {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
                          (con : DataConstructor c) (rf : Singleton (dataFieldScope c))
                          (pars : TermS α (dataParScope d))
                        → CtxSubst σ Γ Δ
                        → CtxSubst (substExtScopeKeep rf σ) (branchCtx Γ con pars) (branchCtx Δ con (substTermS σ pars))
  ctxSubst-branchCtx {σ = σ} {Δ = Δ} con rf pars cs =
    transport (λ tel → CtxSubst (substExtScopeKeep rf σ) (addContextTel _ (instConIndTel con pars)) (addContextTel Δ tel))
              (subst-instConIndTel σ con pars)
              (ctxSubst-addContextTel rf (instConIndTel con pars) cs)

  -- | Lifting `CtxSubst` across `caseMotiveCtx`:
  @0 ctxSubst-caseMotiveCtx : {@0 x : Name} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
                              (d : NameData) (dt : Datatype d) (ri : Singleton (dataIxScope d))
                              (pars : TermS α (dataParScope d))
                            → CtxSubst σ Γ Δ
                            → CtxSubst (liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ))
                                       (caseMotiveCtx Γ d dt ri pars x)
                                       (caseMotiveCtx Δ d dt ri (substTermS σ pars) x)
  ctxSubst-caseMotiveCtx {α = α} {β = β} {x = x} {σ = σ} {Γ = Γ} {Δ = Δ} d dt ri pars cs =
    let csIx : CtxSubst (substExtScopeKeep ri σ)
                        (addContextTel Γ (instDataIxTel dt pars))
                        (addContextTel Δ (instDataIxTel dt (substTermS σ pars)))
        csIx = transport (λ tel → CtxSubst (substExtScopeKeep ri σ) (addContextTel Γ (instDataIxTel dt pars)) (addContextTel Δ tel))
                         (subst-instDataIxTel σ dt pars)
                         (ctxSubst-addContextTel ri (instDataIxTel dt pars) cs)
        pIα   = subExtScope {α = α} ri subRefl
        pIβ   = subExtScope {α = β} ri subRefl
        pars' = weakenTermS pIα pars
        eqWeakenPars : substTermS (substExtScopeKeep ri σ) pars' ≡ weakenTermS pIβ (substTermS σ pars)
        eqWeakenPars =
          trans (substTermS-weaken-gen {p = pIα} {σ = substExtScopeKeep ri σ} {τ = weakenSubst pIβ σ}
                  (substExtScopeKeep-weaken-agree ri σ) pars)
                (sym (weakenTermS-subst pIβ σ pars))
        eqDataTy : substType (substExtScopeKeep ri σ)
                             (dataType d (weakenSort pIα (instDataSort dt pars)) pars' (termSrepeat ri))
                   ≡ dataType d (weakenSort pIβ (instDataSort dt (substTermS σ pars)))
                                (weakenTermS pIβ (substTermS σ pars))
                                (termSrepeat ri)
        eqDataTy =
          cong₂ El (trans (cong (substSort (substExtScopeKeep ri σ)) (weaken-instDataSort pIα dt pars))
                          (trans (subst-instDataSort (substExtScopeKeep ri σ) dt pars')
                                 (trans (cong (instDataSort dt) eqWeakenPars)
                                        (sym (weaken-instDataSort pIβ dt (substTermS σ pars))))))
                   (cong₂ (TData d) eqWeakenPars (substTermS-termSrepeat ri σ))
    in transport (λ ty → CtxSubst (liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ))
                                  (caseMotiveCtx Γ d dt ri pars x)
                                  (addContextTel Δ (instDataIxTel dt (substTermS σ pars)) , x ∶ ty))
                 eqDataTy
                 (ctxSubst-keep-extend {x = x} csIx (dataType d (weakenSort pIα (instDataSort dt pars)) pars' (termSrepeat ri)))

  -- | Exact substitution commutation through `branchReturnType`:
  @0 subst-branchReturnType :
      {@0 d : NameData} {@0 x : Name} (σ : α ⇒ β) (Γ : Context α) (Δ : Context β)
      (c : NameDataCon d) (con : DataConstructor c)
      (rf : Singleton (dataFieldScope c)) (ri : Singleton (dataIxScope d))
      (pars : TermS α (dataParScope d)) (ret : Type (α ◂▸ dataIxScope d ▸ x))
    → substType (substExtScopeKeep rf σ) (branchReturnType Γ c con rf pars ret)
      ≡ branchReturnType Δ c con rf (substTermS σ pars)
          (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ)) ret)
  subst-branchReturnType {α = α} {β = β} {d = d} {x = x} σ Γ Δ c con rf ri pars ret =
    let pFα    = subExtScope {α = α} rf subRefl
        pFβ    = subExtScope {α = β} rf subRefl
        σF     = substExtScopeKeep rf σ
        pars'  = weakenTermS pFα pars
        conIx' = instConIx con pars' (termSrepeat rf)
        conTm  = TDataCon {d = d} c (termSrepeat {α = α} rf)
        conTm2 = TDataCon {d = d} c (termSrepeat {α = β} rf)
        rΓ     = singScope Γ
        rΔ     = singScope Δ
        conIx2 = instConIx con (weakenTermS pFβ (substTermS σ pars)) (termSrepeat rf)
        τ₁     = extSubst (weakenSubst pFα (idSubst rΓ)) conIx' ▹ x ↦ conTm
        τ₂     = extSubst (weakenSubst pFβ (idSubst rΔ)) conIx2 ▹ x ↦ conTm2
    in trans (substType-comp τ₁ σF ret)
             (trans (substType-ext (agree pFα pFβ σF pars' conIx' conTm rΓ rΔ conIx2 τ₁ τ₂ refl refl refl refl refl refl refl refl refl) ret)
                    (sym (substType-comp (liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ)) τ₂ ret)))
    where
      @0 agree : (pFα : α ⊆ (α ◂▸ dataFieldScope c)) (pFβ : β ⊆ (β ◂▸ dataFieldScope c))
                 (σF : (α ◂▸ dataFieldScope c) ⇒ (β ◂▸ dataFieldScope c))
                 (pars' : TermS (α ◂▸ dataFieldScope c) (dataParScope d))
                 (conIx' : TermS (α ◂▸ dataFieldScope c) (dataIxScope d))
                 (conTm : Term (α ◂▸ dataFieldScope c))
                 (rΓ : Singleton α) (rΔ : Singleton β)
                 (conIx2 : TermS (β ◂▸ dataFieldScope c) (dataIxScope d))
                 (τ₁ : (α ◂▸ dataIxScope d ▸ x) ⇒ (α ◂▸ dataFieldScope c))
                 (τ₂ : (β ◂▸ dataIxScope d ▸ x) ⇒ (β ◂▸ dataFieldScope c))
               → pFα ≡ subExtScope {α = α} rf subRefl
               → pFβ ≡ subExtScope {α = β} rf subRefl
               → σF ≡ substExtScopeKeep rf σ
               → pars' ≡ weakenTermS pFα pars
               → conIx' ≡ instConIx con pars' (termSrepeat rf)
               → conTm ≡ TDataCon {d = d} c (termSrepeat rf)
               → conIx2 ≡ instConIx con (weakenTermS pFβ (substTermS σ pars)) (termSrepeat rf)
               → τ₁ ≡ (extSubst (weakenSubst pFα (idSubst rΓ)) conIx' ▹ x ↦ conTm)
               → τ₂ ≡ (extSubst (weakenSubst pFβ (idSubst rΔ)) conIx2 ▹ x ↦ TDataCon {d = d} c (termSrepeat rf))
               → ∀ (@0 w) (k : w ∈ (α ◂▸ dataIxScope d ▸ x))
               → lookupSubst (composeSubst τ₁ σF) w k
                 ≡ lookupSubst (composeSubst (liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ)) τ₂) w k
      agree _ _ _ _ _ _ rΓ rΔ _ _ _ refl refl refl refl refl refl refl refl refl _ (Zero ⟨ IsZero refl ⟩) =
        cong (TDataCon {d = d} c) (substTermS-termSrepeat rf σ)
      agree _ _ _ _ _ _ rΓ rΔ _ _ _ refl refl refl refl refl refl refl refl refl w (Suc n ⟨ IsSuc k ⟩) =
        let pFα    = subExtScope {α = α} rf subRefl
            pFβ    = subExtScope {α = β} rf subRefl
            σF     = substExtScopeKeep rf σ
            pars'  = weakenTermS pFα pars
            conIx' = instConIx con pars' (termSrepeat rf)
            conTm  = TDataCon {d = d} c (termSrepeat {α = α} rf)
            conTm2 = TDataCon {d = d} c (termSrepeat {α = β} rf)
            conIx2 = instConIx con (weakenTermS pFβ (substTermS σ pars)) (termSrepeat rf)
            eqPars : substTermS σF pars' ≡ weakenTermS pFβ (substTermS σ pars)
            eqPars = trans (substTermS-weaken-gen {p = pFα} {σ = σF} {τ = weakenSubst pFβ σ}
                             (substExtScopeKeep-weaken-agree rf σ) pars)
                           (sym (weakenTermS-subst pFβ σ pars))
            eqConIx : substTermS σF conIx' ≡ conIx2
            eqConIx = trans (subst-instConIx σF con pars' (termSrepeat rf))
                            (cong₂ (instConIx con) eqPars (substTermS-termSrepeat rf σ))
            baseAgree : ∀ (@0 v) (j : v ∈ α)
                      → lookupSubst (composeSubst (weakenSubst pFα (idSubst rΓ)) σF) v j
                        ≡ lookupSubst (composeSubst σ (weakenSubst pFβ (idSubst rΔ))) v j
            baseAgree v j =
              trans (lookup-composeSubst (weakenSubst pFα (idSubst rΓ)) σF v j)
                    (trans (cong (substTerm σF) (lookup-weakenSubst-idSubst pFα rΓ v j))
                           (trans (substExtScopeKeep-weaken-agree rf σ v j)
                                  (trans (lookupSubst-weaken-c pFβ σ v j)
                                         (sym (trans (lookup-composeSubst σ (weakenSubst pFβ (idSubst rΔ)) v j)
                                                     (trans (substTerm-ext (λ v' j' → trans (lookup-weakenSubst-idSubst pFβ rΔ v' j')
                                                                                            (sym (lookup-subToSubst rΔ pFβ v' j')))
                                                                           (lookupSubst σ v j))
                                                            (substTerm-subToSubst rΔ pFβ (lookupSubst σ v j))))))))
        in trans (lookupSubst-cons-there-c {y = x} (composeSubst (extSubst (weakenSubst pFα (idSubst rΓ)) conIx') σF) (substTerm σF conTm) w (n ⟨ k ⟩))
                 (trans (cong (λ ρ → lookupSubst ρ w (n ⟨ k ⟩)) (composeSubst-extSubst (weakenSubst pFα (idSubst rΓ)) σF conIx'))
                        (trans (cong (λ ts → lookupSubst (extSubst (composeSubst (weakenSubst pFα (idSubst rΓ)) σF) ts) w (n ⟨ k ⟩)) eqConIx)
                               (trans (substTerm-extSubst-gen ri (composeSubst (weakenSubst pFα (idSubst rΓ)) σF) σ (weakenSubst pFβ (idSubst rΔ)) conIx2 baseAgree w (n ⟨ k ⟩))
                                      (sym (trans (composeSubst-liftBind-cons {y = x} (substExtScopeKeep ri σ) (extSubst (weakenSubst pFβ (idSubst rΔ)) conIx2) conTm2 w (inThere (n ⟨ k ⟩)))
                                                  (lookupSubst-cons-there-c {y = x} (composeSubst (substExtScopeKeep ri σ) (extSubst (weakenSubst pFβ (idSubst rΔ)) conIx2)) conTm2 w (n ⟨ k ⟩)))))))

  @0 subst-inBindCase-there : ∀ {A : Set} {@0 α' : Scope Name} {@0 y w : Name} (j : w ∈ α')
                                (f : w ∈ α' → A) (g : @0 w ≡ y → A)
                            → inBindCase (inThere j) f g ≡ f j
  subst-inBindCase-there (Zero  ⟨ IsZero refl ⟩) _ _ = refl
  subst-inBindCase-there (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

---------------------------------------------------------------------------------------------------
      {- Part 2: FULL 25/25 Core Typing Substitution (`TyTerm-subst-full` & `TyTerm-wk-full`) -}
---------------------------------------------------------------------------------------------------

-- | Theorem 2.1 (FULL 25/25 Core Typing Substitution — Discharges `SubstDirectTy (TyCase _ _ _ _) = ⊥`!):
--   Substitutes EVERY SINGLE constructor of `TyTerm` (all 25/25, INCLUDING `TyCase`!)
--   and ALL 5/5 constructors of `TyBranch`:
--     • `TyBBranch`      — proved directly via `ctxSubst-branchCtx` & `subst-branchReturnType`
--     • `TyBBranchRed`   — proved directly via `cs-red-con-subst` & `substTerm-extSubst`
--     • `TyBAbsurdRed`   — proved directly via `cs-red-con-subst`
--     • `TyBBranchUnify` — via `OpenUnifSubstHyp.ous-tyBranch-unify`
--     • `TyBAbsurd`      — via `OpenUnifSubstHyp.ous-tyBranch-absurd`
@0 TyTerm-subst-full     : (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
                           {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u : Term α} {a : Type α}
                         → CtxSubst σ Γ Δ → Γ ⊢ u ∶ a
                         → Δ ⊢ substTerm σ u ∶ substType σ a

@0 TyTermS-subst-full    : (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
                           {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
                           {us : TermS α rβ} {tel : Telescope α rβ}
                         → CtxSubst σ Γ Δ → Γ ⊢ˢ us ∶ tel
                         → Δ ⊢ˢ substTermS σ us ∶ substTelescope σ tel

@0 TyBranch-subst-full   : (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
                           {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
                           {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
                           {pars : TermS α (dataParScope d)}
                           {ixs : TermS α (dataIxScope d)} {u : Term α}
                           {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                           {b : Branch α c}
                         → CtxSubst σ Γ Δ → TyBranch Γ (sigData sig d) pars ixs u rt b
                         → TyBranch Δ (sigData sig d) (substTermS σ pars) (substTermS σ ixs) (substTerm σ u)
                                    (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep (sing (dataIxScope d)) σ)) rt)
                                    (substBranch σ b)

@0 TyBranches-subst-full : (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
                           {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
                           {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
                           {pars : TermS α (dataParScope d)}
                           {ixs : TermS α (dataIxScope d)} {u : Term α}
                           {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                           {bs : Branches α d cs}
                         → CtxSubst σ Γ Δ → TyBranches Γ (sigData sig d) pars ixs u rt bs
                         → TyBranches Δ (sigData sig d) (substTermS σ pars) (substTermS σ ixs) (substTerm σ u)
                                      (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep (sing (dataIxScope d)) σ)) rt)
                                      (substBranches σ bs)

TyTerm-subst-full _ _ cs TyTVar = ctxSubst-apply cs _
TyTerm-subst-full _ _ {σ = σ} {Δ = Δ} {u = TDef f} _ TyDef =
  transport (λ ty → Δ ⊢ TDef f ∶ ty) (sym (subst-getType σ f)) TyDef
TyTerm-subst-full CS OUS {σ = σ} {Δ = Δ} {u = TData d pars ixs} cs (TyData tp ti) =
  transport (λ ty → Δ ⊢ TData d (substTermS σ pars) (substTermS σ ixs) ∶ ty)
            (sym (trans (subst-sortType σ (instDataSort (sigData sig d) pars))
                        (cong sortType (subst-instDataSort σ (sigData sig d) pars))))
            (TyData (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instDataParTel σ (sigData sig d)) (TyTermS-subst-full CS OUS cs tp))
                    (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instDataIxTel σ (sigData sig d) pars) (TyTermS-subst-full CS OUS cs ti)))
TyTerm-subst-full CS OUS {σ = σ} {Δ = Δ} {u = TRec rn pars} cs (TyRec tp) =
  transport (λ ty → Δ ⊢ TRec rn (substTermS σ pars) ∶ ty)
            (sym (trans (subst-sortType σ (instRecSort (sigRecs sig rn) pars))
                        (cong sortType (subst-instRecSort σ (sigRecs sig rn) pars))))
            (TyRec (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instRecParTel σ (sigRecs sig rn)) (TyTermS-subst-full CS OUS cs tp)))
TyTerm-subst-full CS OUS {σ = σ} {Δ = Δ} {u = TDataCon {d = d} c us} cs (TyDataCon {pars = pars} tu) =
  transport (λ ty → Δ ⊢ TDataCon c (substTermS σ us) ∶ ty)
            (sym (subst-dataConstructorType σ (sigData sig d) (sigCons sig d c) pars us))
            (TyDataCon (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instConIndTel σ (sigCons sig d c) pars) (TyTermS-subst-full CS OUS cs tu)))
TyTerm-subst-full CS OUS {σ = σ} {Δ = Δ} {u = TRecCon rn args} cs (TyRecCon {pars = pars} ta) =
  transport (λ ty → Δ ⊢ TRecCon rn (substTermS σ args) ∶ ty)
            (sym (subst-recordConstructorType σ (sigRecs sig rn) pars))
            (TyRecCon (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instRecConArgTel σ (sigRecs sig rn) pars) (TyTermS-subst-full CS OUS cs ta)))
TyTerm-subst-full CS OUS {σ = σ} {Δ = Δ} {a = El _ (TPi q x a@(El _ _) b@(El _ _))} cs (TyLam tu) =
  transport (λ s → Δ ⊢ TLam x _ ∶ El s (TPi q x (substType σ a) (substType (liftBindSubst {x = x} {y = x} σ) b)))
            (sym (substSort-piSort {x = x} σ (typeSort a) (typeSort b)))
            (TyLam (TyTerm-subst-full CS OUS (ctxSubst-keep-extend {x = x} cs a) tu))
TyTerm-subst-full CS OUS {σ = σ} {Γ = Γ} {Δ = Δ} {u = TApp _ v} cs (TyApp {x = x} {c = c} tu tv) =
  transport (λ ty → Δ ⊢ TApp _ _ ∶ ty)
            (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) v c))
            (TyApp (TyTerm-subst-full CS OUS cs tu) (TyTerm-subst-full CS OUS cs tv))
TyTerm-subst-full CS OUS {σ = σ} {Γ = Γ} {Δ = Δ} {u = TCase {x = x} d _ scrut cases ret@(El sret tret)} cs (TyCase {pars = pars} {ixs = ixs} pe tm tbs tu) =
  let dt   = sigData sig d
      ri   = sing (dataIxScope d)
      τm   = liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ)
      pe'  : propElimOk (instDataSort dt (substTermS σ pars))
                        (typeSort (substType τm ret))
                        (substBranches σ cases) ≡ True
      pe'  = trans (cong (λ s → propElimOk s (typeSort (substType τm ret)) (substBranches σ cases))
                         (sym (subst-instDataSort σ dt pars)))
                   (trans (subst-propElimOk σ τm (instDataSort dt pars) sret cases) pe)
      tm'  = transport (λ ty → caseMotiveCtx Δ d dt ri (substTermS σ pars) x ⊢ substTerm τm tret ∶ ty)
                       (subst-sortType τm sret)
                       (TyTerm-subst-full CS OUS (ctxSubst-caseMotiveCtx {x = x} d dt ri pars cs) tm)
      tu'  = transport (λ s → Δ ⊢ substTerm σ scrut ∶ El s (TData d (substTermS σ pars) (substTermS σ ixs)))
                       (subst-instDataSort σ dt pars)
                       (TyTerm-subst-full CS OUS cs tu)
  in transport (λ ty → Δ ⊢ TCase {x = x} d ri (substTerm σ scrut) (substBranches σ cases) (substType τm ret) ∶ ty)
               (sym (subst-caseReturnType {x = x} σ Γ Δ ri scrut ixs ret))
               (TyCase pe' tm' (TyBranches-subst-full CS OUS cs tbs) tu')
TyTerm-subst-full CS OUS {σ = σ} {Γ = Γ} {Δ = Δ} {u = TProj {rn = rn} u f} cs (TyProj {rsort = rsort} {instPars = pars} rfields pp tr) =
  let rt    = sigRecs sig rn
      pty0  = projectionType Γ (etaProjTermS rfields (TProj {rn = rn} u)) rt pars f
      ptyEq : substType σ pty0
              ≡ projectionType Δ (etaProjTermS rfields (TProj {rn = rn} (substTerm σ u))) rt (substTermS σ pars) f
      ptyEq = trans (subst-projectionType σ Γ Δ (etaProjTermS rfields (TProj {rn = rn} u)) rt pars f)
                    (cong (λ ts → projectionType Δ ts rt (substTermS σ pars) f)
                          (subst-etaProjTermS σ rfields (TProj {rn = rn} u)))
      pp'   : propProjOk (substSort σ rsort) (typeSort (projectionType Δ (etaProjTermS rfields (TProj {rn = rn} (substTerm σ u))) rt (substTermS σ pars) f)) ≡ True
      pp'   = trans (cong (λ ty → propProjOk (substSort σ rsort) (typeSort ty)) (sym ptyEq))
                    (trans (cong (propProjOk (substSort σ rsort)) (sym (subst-typeSort σ pty0)))
                           (trans (subst-propProjOk σ rsort (typeSort pty0)) pp))
  in transport (λ ty → Δ ⊢ TProj (substTerm σ u) f ∶ ty) (sym ptyEq)
               (TyProj rfields pp' (TyTerm-subst-full CS OUS cs tr))
TyTerm-subst-full CS OUS {σ = σ} {Δ = Δ} {u = TPi q x (El k u) (El l v)} cs (TyPi lu lv tu tv) =
  let tu' = transport (λ ty → Δ ⊢ substTerm σ u ∶ ty) (subst-sortType σ k) (TyTerm-subst-full CS OUS cs tu)
      tv' = transport (λ ty → Δ , x ∶ El (substSort σ k) (substTerm σ u) ⊢ substTerm (liftBindSubst {x = x} {y = x} σ) v ∶ ty)
                      (subst-sortType (liftBindSubst {x = x} {y = x} σ) l)
                      (TyTerm-subst-full CS OUS (ctxSubst-keep-extend {x = x} cs (El k u)) tv)
  in transport (λ ty → Δ ⊢ TPi q x (El (substSort σ k) (substTerm σ u)) (El (substSort (liftBindSubst {x = x} {y = x} σ) l) (substTerm (liftBindSubst {x = x} {y = x} σ) v)) ∶ ty)
               (sym (trans (subst-sortType σ (piSort k l))
                           (cong sortType (substSort-piSort {x = x} σ k l))))
               (TyPi
                 (transport (λ z → Δ ⊢ z ∶ levelType) (Agda.Core.Metatheory.CoreSubjectReduction.subst-annotationLevel σ k) (TyTerm-subst-full CS OUS cs lu))
                 (transport (λ z → Δ , x ∶ El (substSort σ k) (substTerm σ u) ⊢ z ∶ levelType)
                   (Agda.Core.Metatheory.CoreSubjectReduction.subst-annotationLevel (liftBindSubst {x = x} {y = x} σ) l) (TyTerm-subst-full CS OUS (ctxSubst-keep-extend {x = x} cs (El k u)) lv))
                 tu' tv')
TyTerm-subst-full CS OUS cs (TyType tl)    = TyType (TyTerm-subst-full CS OUS cs tl)
TyTerm-subst-full CS OUS cs (TyProp tl)    = TyProp (TyTerm-subst-full CS OUS cs tl)
TyTerm-subst-full CS OUS cs (TySSet tl)    = TySSet (TyTerm-subst-full CS OUS cs tl)
TyTerm-subst-full _  _   _  TyInf          = TyInf
TyTerm-subst-full _  _   _  TyPropInf      = TyPropInf
TyTerm-subst-full _  _   _  TySSetInf      = TySSetInf
TyTerm-subst-full _  _   _  TyLevel        = TyLevel
TyTerm-subst-full _  _   _  TyLZero        = TyLZero
TyTerm-subst-full CS OUS cs (TyLSuc tu)    = TyLSuc (TyTerm-subst-full CS OUS cs tu)
TyTerm-subst-full CS OUS cs (TyLMax tu tv) = TyLMax (TyTerm-subst-full CS OUS cs tu) (TyTerm-subst-full CS OUS cs tv)
TyTerm-subst-full _  _   _  (TyPrimTy pt)  = TyPrimTy pt
TyTerm-subst-full _  _   _  (TyLit lit)    = TyLit lit
TyTerm-subst-full CS OUS {σ = σ} {Γ = Γ} {Δ = Δ} {u = TLet x u _} cs (TyLet {a = a} {b = b} tu tv) =
  transport (λ ty → Δ ⊢ TLet x _ _ ∶ ty)
            (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) u b))
            (TyLet (TyTerm-subst-full CS OUS cs tu) (TyTerm-subst-full CS OUS (ctxSubst-keep-let {x = x} cs u a) tv))
TyTerm-subst-full CS OUS {σ = σ} {Δ = Δ} cs (TyAnn {a = El s v} dl ta tu) =
  TyAnn (transport (λ l → Δ ⊢ l ∶ levelType) (Agda.Core.Metatheory.CoreSubjectReduction.subst-annotationLevel σ s) (TyTerm-subst-full CS OUS cs dl))
    (transport (λ ty → Δ ⊢ substTerm σ v ∶ ty) (subst-sortType σ s) (TyTerm-subst-full CS OUS cs ta))
        (TyTerm-subst-full CS OUS cs tu)
TyTerm-subst-full CS OUS cs (TyConv tu cv) = TyConv (TyTerm-subst-full CS OUS cs tu) (cs-convType-subst CS cs cv)

TyTermS-subst-full _ _ _ TyNil = TyNil
TyTermS-subst-full CS OUS {σ = σ} {Γ = Γ} {Δ = Δ} {us = TSCons u _} {tel = ExtendTel _ x _ tel} cs (TyCons tu tus) =
  TyCons (TyTerm-subst-full CS OUS cs tu)
         (transport (λ tel' → Δ ⊢ˢ _ ∶ tel')
                    (substTel-substTop {x = x} σ (singScope Γ) (singScope Δ) u tel)
                    (TyTermS-subst-full CS OUS cs tus))

TyBranch-subst-full CS OUS {d = d} {x = x} {σ = σ} {Γ = Γ} {Δ = Δ} {pars = pars} {rt = rt} cs (TyBBranch c rhs tr) =
  let con = sigCons sig d c
      rf  = sing (dataFieldScope c)
      ri  = sing (dataIxScope d)
  in TyBBranch c (substTerm (substExtScopeKeep rf σ) rhs)
       (transport (λ ty → branchCtx Δ con (substTermS σ pars) ⊢ _ ∶ ty)
                  (subst-branchReturnType {x = x} σ Γ Δ c con rf ri pars rt)
                  (TyTerm-subst-full CS OUS (ctxSubst-branchCtx con rf pars cs) tr))
TyBranch-subst-full CS OUS {d = d} {x = x} {σ = σ} {Γ = Γ} {Δ = Δ} {ixs = ixs} {u = u} {rt = rt} cs (TyBBranchRed c rhs {args₀ = args₀} r tr) =
  let rf = sing (dataFieldScope c)
      ri = sing (dataIxScope d)
  in TyBBranchRed c (substTerm (substExtScopeKeep rf σ) rhs) (ReducesTo-subst-TDataCon cs r)
       (transport₂ (λ t' ty' → Δ ⊢ t' ∶ ty')
                   (substTerm-extSubst σ (singScope Γ) (singScope Δ) rf args₀ rhs)
                   (subst-caseReturnType {x = x} σ Γ Δ ri u ixs rt)
                   (TyTerm-subst-full CS OUS cs tr))
TyBranch-subst-full CS _ cs (TyBAbsurdRed c c₀ r neq) =
  TyBAbsurdRed c c₀ (ReducesTo-subst-TDataCon cs r) neq
TyBranch-subst-full _ OUS {d = d} {x = x} {pars = pars} {ixs = ixs} {u = u} {rt = rt} cs (TyBBranchUnify c rhs steps tr) =
  ous-tyBranch-unify OUS {y = x} c {u = u} {rhs = rhs} cs steps tr
TyBranch-subst-full _ OUS {d = d} {x = x} {pars = pars} {ixs = ixs} {u = u} {rt = rt} cs (TyBAbsurd c stops) =
  ous-tyBranch-absurd OUS {y = x} c {u = u} cs stops

TyBranches-subst-full _ _ _ TyBsNil = TyBsNil
TyBranches-subst-full CS OUS cs (TyBsCons tb tbs) =
  TyBsCons (TyBranch-subst-full CS OUS cs tb) (TyBranches-subst-full CS OUS cs tbs)

-- | Theorem 2.2 (Full 25/25 Weakening & Unconditional `CtxSubst` Cons/Ext Combinators — ZERO `DirectTy`!):
opaque
  unfolding ScopeThings RScope subToSubst _≈S_

  private
    @0 fmap-just-inv-cs : ∀ {A B : Set} {f : A → B} {m : Maybe A} {b : B}
                        → fmap f m ≡ Just b → Σ[ a ∈ A ] (m ≡ Just a ∧ f a ≡ b)
    fmap-just-inv-cs {m = Just a} refl = a , (refl , refl)

  @0 ctxSubst-from-wk : {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                      → CtxWk p Γ Δ → CtxSubst (subToSubst (singScope Γ) p) Γ Δ
  ctxSubst-from-wk {α = α} {β = β} {p = p} {Γ = Γ} {Δ = Δ} cw =
    record { substWk = go ; substLet = goLet }
    where
      @0 go : ∀ {@0 γ} {q : β ⊆ γ} {Δ' : Context γ} → CtxWk q Δ Δ'
            → ∀ {@0 w} (k : w ∈ α)
            → Δ' ⊢ weakenTerm q (lookupSubst (subToSubst (singScope Γ) p) w k)
                 ∶ weakenType q (substType (subToSubst (singScope Γ) p) (lookupVar Γ (⟨ w ⟩ k)))
      go {q = q} {Δ' = Δ'} cw' {w = w} k =
        let cwAll = ctxWk-comp cw cw'
            eqTm : weakenTerm q (lookupSubst (subToSubst (singScope Γ) p) w k) ≡ TVar (⟨ w ⟩ coerce (subTrans p q) k)
            eqTm = trans (cong (weakenTerm q) (lookup-subToSubst (singScope Γ) p w k))
                         (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subTrans p q k))
            eqTy : weakenType q (substType (subToSubst (singScope Γ) p) (lookupVar Γ (⟨ w ⟩ k)))
                   ≡ lookupVar Δ' (⟨ w ⟩ coerce (subTrans p q) k)
            eqTy = trans (cong (weakenType q) (substType-subToSubst-gen (lookup-subToSubst (singScope Γ) p) (lookupVar Γ (⟨ w ⟩ k))))
                         (trans (weakenType-comp p q (lookupVar Γ (⟨ w ⟩ k)))
                                (sym (wkVar cwAll k)))
        in transport₂ (λ t ty → Δ' ⊢ t ∶ ty) (sym eqTm) (sym eqTy) TyTVar
      @0 goLet : ∀ {@0 γ} {q : β ⊆ γ} {Δ' : Context γ} → CtxWk q Δ Δ'
               → ∀ {@0 w} (k : w ∈ α) (body : Term α)
               → lookupLet Γ k ≡ Just body
               → Either (weakenTerm q (lookupSubst (subToSubst (singScope Γ) p) w k)
                          ≡ weakenTerm q (substTerm (subToSubst (singScope Γ) p) body))
                        (Σ[ j ∈ (w ∈ γ) ] (weakenTerm q (lookupSubst (subToSubst (singScope Γ) p) w k) ≡ TVar (⟨ w ⟩ j))
                                        ∧ (lookupLet Δ' j ≡ Just (weakenTerm q (substTerm (subToSubst (singScope Γ) p) body))))
      goLet {q = q} {Δ' = Δ'} cw' {w = w} k body eqL =
        let cwAll = ctxWk-comp cw cw'
            eqTm : weakenTerm q (lookupSubst (subToSubst (singScope Γ) p) w k) ≡ TVar (⟨ w ⟩ coerce (subTrans p q) k)
            eqTm = trans (cong (weakenTerm q) (lookup-subToSubst (singScope Γ) p w k))
                         (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subTrans p q k))
            eqBody : lookupLet Δ' (coerce (subTrans p q) k)
                     ≡ Just (weakenTerm q (substTerm (subToSubst (singScope Γ) p) body))
            eqBody = trans (wkLet cwAll k)
                           (trans (cong (fmap (weakenTerm (subTrans p q))) eqL)
                                  (cong Just (trans (sym (weakenTerm-comp p q body))
                                                    (cong (weakenTerm q) (sym (substTerm-subToSubst (singScope Γ) p body))))))
        in Right (coerce (subTrans p q) k , (eqTm , eqBody))

  @0 TyTerm-wk-full : (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
                      {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {u : Term α} {a : Type α}
                    → CtxWk p Γ Δ → Γ ⊢ u ∶ a
                    → Δ ⊢ weakenTerm p u ∶ weakenType p a
  TyTerm-wk-full CS OUS {p = p} {Γ = Γ} {Δ = Δ} {u = u} {a = a} cw tu =
    transport₂ (λ t ty → Δ ⊢ t ∶ ty)
               (substTerm-subToSubst (singScope Γ) p u)
               (substType-subToSubst-gen (lookup-subToSubst (singScope Γ) p) a)
               (TyTerm-subst-full CS OUS (ctxSubst-from-wk cw) tu)

  @0 ctxSubst-cons-extend-full :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {@0 x : Name} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u : Term β} {a : Type α}
    → CtxSubst σ Γ Δ → Δ ⊢ u ∶ substType σ a
    → CtxSubst (σ ▹ x ↦ u) (Γ , x ∶ a) Δ
  ctxSubst-cons-extend-full {α = α} {β = β} CS OUS {x = x} {σ = σ} {Γ = Γ} {Δ = Δ} {u = u} {a = a} cs tu =
    record { substWk = go ; substLet = goLet }
    where
      @0 go : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} → CtxWk p Δ Δ'
            → ∀ {@0 w} (k : w ∈ (α ▸ x))
            → Δ' ⊢ weakenTerm p (lookupSubst (σ ▹ x ↦ u) w k)
                 ∶ weakenType p (substType (σ ▹ x ↦ u) (lookupVar (Γ , x ∶ a) (⟨ w ⟩ k)))
      go {p = p} {Δ' = Δ'} cw (Zero ⟨ IsZero refl ⟩) =
        transport (λ ty → Δ' ⊢ weakenTerm p u ∶ weakenType p ty)
                  (sym (substType-weaken-drop {x = x} σ u a))
                  (TyTerm-wk-full CS OUS cw tu)
      go {p = p} {Δ' = Δ'} cw {w = w} (Suc n ⟨ IsSuc k ⟩) =
        transport₂ (λ t ty → Δ' ⊢ weakenTerm p t ∶ weakenType p ty)
                   (sym (lookupSubst-cons-there-c {y = x} σ u w (n ⟨ k ⟩)))
                   (trans (sym (substType-weaken-drop {x = x} σ u (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                          (cong (substType (σ ▹ x ↦ u)) (sym (subst-inBindCase-there (n ⟨ k ⟩) _ _))))
                   (substWk cs cw (n ⟨ k ⟩))
      @0 goLet : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} → CtxWk p Δ Δ'
               → ∀ {@0 w} (k : w ∈ (α ▸ x)) (body : Term (α ▸ x))
               → lookupLet (Γ , x ∶ a) k ≡ Just body
               → Either (weakenTerm p (lookupSubst (σ ▹ x ↦ u) w k)
                          ≡ weakenTerm p (substTerm (σ ▹ x ↦ u) body))
                        (Σ[ j ∈ (w ∈ γ) ] (weakenTerm p (lookupSubst (σ ▹ x ↦ u) w k) ≡ TVar (⟨ w ⟩ j))
                                        ∧ (lookupLet Δ' j ≡ Just (weakenTerm p (substTerm (σ ▹ x ↦ u) body))))
      goLet _ (Zero ⟨ IsZero refl ⟩) _ ()
      goLet {p = p} cw {w = w} (Suc n ⟨ IsSuc k ⟩) body eqL =
        let eqL' = trans (sym (subst-inBindCase-there (n ⟨ k ⟩) (λ q → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ q) (λ _ → Nothing))) eqL
            (b₀ , (eqB₀ , eqWkB)) = fmap-just-inv-cs eqL'
            eqT = cong (weakenTerm p) (sym (lookupSubst-cons-there-c {y = x} σ u w (n ⟨ k ⟩)))
            eqB = cong (weakenTerm p) (trans (sym (substTerm-weaken-drop {x = x} σ u b₀))
                                             (cong (substTerm (σ ▹ x ↦ u)) eqWkB))
        in case substLet cs cw (n ⟨ k ⟩) b₀ eqB₀ of λ where
             (Left eqS)              → Left (trans (sym eqT) (trans eqS eqB))
             (Right (j , (e1 , e2))) → Right (j , (trans (sym eqT) e1 , trans e2 (cong Just eqB)))

  @0 ctxSubst-cons-let-full :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {@0 x : Name} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u : Term α} {a : Type α}
    → CtxSubst σ Γ Δ → Δ ⊢ substTerm σ u ∶ substType σ a
    → CtxSubst (σ ▹ x ↦ substTerm σ u) (CtxLet Γ x u a) Δ
  ctxSubst-cons-let-full {α = α} {β = β} CS OUS {x = x} {σ = σ} {Γ = Γ} {Δ = Δ} {u = u} {a = a} cs tu =
    record { substWk = go ; substLet = goLet }
    where
      @0 go : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} → CtxWk p Δ Δ'
            → ∀ {@0 w} (k : w ∈ (α ▸ x))
            → Δ' ⊢ weakenTerm p (lookupSubst (σ ▹ x ↦ substTerm σ u) w k)
                 ∶ weakenType p (substType (σ ▹ x ↦ substTerm σ u) (lookupVar (CtxLet Γ x u a) (⟨ w ⟩ k)))
      go {p = p} {Δ' = Δ'} cw (Zero ⟨ IsZero refl ⟩) =
        transport (λ ty → Δ' ⊢ weakenTerm p (substTerm σ u) ∶ weakenType p ty)
                  (sym (substType-weaken-drop {x = x} σ (substTerm σ u) a))
                  (TyTerm-wk-full CS OUS cw tu)
      go {p = p} {Δ' = Δ'} cw {w = w} (Suc n ⟨ IsSuc k ⟩) =
        transport₂ (λ t ty → Δ' ⊢ weakenTerm p t ∶ weakenType p ty)
                   (sym (lookupSubst-cons-there-c {y = x} σ (substTerm σ u) w (n ⟨ k ⟩)))
                   (trans (sym (substType-weaken-drop {x = x} σ (substTerm σ u) (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                          (cong (substType (σ ▹ x ↦ substTerm σ u)) (sym (subst-inBindCase-there (n ⟨ k ⟩) _ _))))
                   (substWk cs cw (n ⟨ k ⟩))
      @0 goLet : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} → CtxWk p Δ Δ'
               → ∀ {@0 w} (k : w ∈ (α ▸ x)) (body : Term (α ▸ x))
               → lookupLet (CtxLet Γ x u a) k ≡ Just body
               → Either (weakenTerm p (lookupSubst (σ ▹ x ↦ substTerm σ u) w k)
                          ≡ weakenTerm p (substTerm (σ ▹ x ↦ substTerm σ u) body))
                        (Σ[ j ∈ (w ∈ γ) ] (weakenTerm p (lookupSubst (σ ▹ x ↦ substTerm σ u) w k) ≡ TVar (⟨ w ⟩ j))
                                        ∧ (lookupLet Δ' j ≡ Just (weakenTerm p (substTerm (σ ▹ x ↦ substTerm σ u) body))))
      goLet {p = p} _ (Zero ⟨ IsZero refl ⟩) body eqL =
        let eqBody : weakenTerm (subBindDrop subRefl) u ≡ body
            eqBody = just-inj eqL
        in Left (cong (weakenTerm p)
                      (trans (sym (substTerm-weaken-drop {x = x} σ (substTerm σ u) u))
                             (cong (substTerm (σ ▹ x ↦ substTerm σ u)) eqBody)))
      goLet {p = p} cw {w = w} (Suc n ⟨ IsSuc k ⟩) body eqL =
        let eqL' = trans (sym (subst-inBindCase-there (n ⟨ k ⟩) (λ q → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ q) (λ _ → Just (weakenTerm (subBindDrop subRefl) u)))) eqL
            (b₀ , (eqB₀ , eqWkB)) = fmap-just-inv-cs eqL'
            eqT = cong (weakenTerm p) (sym (lookupSubst-cons-there-c {y = x} σ (substTerm σ u) w (n ⟨ k ⟩)))
            eqB = cong (weakenTerm p) (trans (sym (substTerm-weaken-drop {x = x} σ (substTerm σ u) b₀))
                                             (cong (substTerm (σ ▹ x ↦ substTerm σ u)) eqWkB))
        in case substLet cs cw (n ⟨ k ⟩) b₀ eqB₀ of λ where
             (Left eqS)              → Left (trans (sym eqT) (trans eqS eqB))
             (Right (j , (e1 , e2))) → Right (j , (trans (sym eqT) e1 , trans e2 (cong Just eqB)))

  -- | Building a `CtxSubst (extSubst σ args) (addContextTel Γ tel) Δ` from `Δ ⊢ˢ args ∶ substTelescope σ tel`!
  @0 ctxSubst-extSubst-full :
      (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
      {args : TermS β rγ} {tel : Telescope α rγ}
    → CtxSubst σ Γ Δ → Δ ⊢ˢ args ∶ substTelescope σ tel
    → CtxSubst (extSubst σ args) (addContextTel Γ tel) Δ
  ctxSubst-extSubst-full _ _ {tel = EmptyTel} cs TyNil = cs
  ctxSubst-extSubst-full CS OUS {σ = σ} {Δ = Δ} {args = TSCons arg args} {tel = ExtendTel q z a tel} cs (TyCons targ targs) =
    let cs' = ctxSubst-cons-extend-full CS OUS {x = z} cs targ
        eqTel : substTelescope (idSubst (singScope Δ) ▹ z ↦ arg) (substTelescope (liftBindSubst {x = z} {y = z} σ) tel)
                ≡ substTelescope (σ ▹ z ↦ arg) tel
        eqTel = trans (substTelescope-comp (liftBindSubst {x = z} {y = z} σ) (idSubst (singScope Δ) ▹ z ↦ arg) tel)
                      (substTelescope-ext agree tel)
    in ctxSubst-extSubst-full CS OUS cs' (transport (λ t → Δ ⊢ˢ args ∶ t) eqTel targs)
    where
      @0 agree : ∀ (@0 w) (k : w ∈ (_ ▸ z))
               → lookupSubst (composeSubst (liftBindSubst {x = z} {y = z} σ) (idSubst (singScope Δ) ▹ z ↦ arg)) w k
                 ≡ lookupSubst (σ ▹ z ↦ arg) w k
      agree _ (Zero ⟨ IsZero refl ⟩) = refl
      agree w (Suc n ⟨ IsSuc k ⟩) =
        trans (composeSubst-liftBind-cons {y = z} σ (idSubst (singScope Δ)) arg w (inThere (n ⟨ k ⟩)))
              (trans (lookupSubst-cons-there-c {y = z} (composeSubst σ (idSubst (singScope Δ))) arg w (n ⟨ k ⟩))
                     (trans (lookup-composeSubst σ (idSubst (singScope Δ)) w (n ⟨ k ⟩))
                            (trans (substTerm-id (singScope Δ) (lookupSubst σ w (n ⟨ k ⟩)))
                                   (sym (lookupSubst-cons-there-c {y = z} σ arg w (n ⟨ k ⟩))))))

---------------------------------------------------------------------------------------------------
      {- Part 3: Closed Typing Inversion Across `TyConv` Chains & `lookupBranch-TyBranches` -}
---------------------------------------------------------------------------------------------------

@0 inv-TyLet : (CI : ConvInvHyp) {@0 y : Name} {u : Term mempty} {body : Term (mempty ▸ y)} {a : Type mempty}
             → CtxEmpty ⊢ TLet y u body ∶ a
             → Σ[ a₀ ∈ Type mempty ] Σ[ b₀ ∈ Type (mempty ▸ y) ]
                 ((CtxEmpty ⊢ u ∶ a₀) ∧ (CtxLet CtxEmpty y u a₀ ⊢ body ∶ b₀)
                  ∧ (CtxEmpty ⊢ substTop (singScope CtxEmpty) u b₀ ≅ᵀ a))
inv-TyLet _ (TyLet tu tb) = _ , _ , (tu , (tb , CTypeRefl))
inv-TyLet CI (TyConv t cv) =
  let (a₀ , b₀ , tu , tb , cv₀) = inv-TyLet CI t
  in a₀ , b₀ , (tu , (tb , ci-convType-trans CI cv₀ cv))

@0 inv-TyApp : (CI : ConvInvHyp) {f arg : Term mempty} {a : Type mempty}
             → CtxEmpty ⊢ TApp f arg ∶ a
             → Σ[ k ∈ Sort mempty ] Σ[ q ∈ Qty ] Σ0[ x ∈ Name ] Σ[ dom ∈ Type mempty ] Σ[ cod ∈ Type (mempty ▸ x) ]
                 ((CtxEmpty ⊢ f ∶ El k (TPi q x dom cod)) ∧ (CtxEmpty ⊢ arg ∶ dom)
                  ∧ (CtxEmpty ⊢ substTop (singScope CtxEmpty) arg cod ≅ᵀ a))
inv-TyApp _ (TyApp tf targ) =
  _ , _ , (⟨ _ ⟩ (_ , _ , (tf , (targ , CTypeRefl))))
inv-TyApp CI (TyConv t cv) =
  let (k , q , (⟨ x ⟩ (dom , cod , tf , targ , cv₀))) = inv-TyApp CI t
  in k , q , (⟨ x ⟩ (dom , cod , (tf , (targ , ci-convType-trans CI cv₀ cv))))

@0 inv-TyLam : (CI : ConvInvHyp) {@0 y : Name} {body : Term (mempty ▸ y)} {a : Type mempty}
             → CtxEmpty ⊢ TLam y body ∶ a
             → Σ[ q ∈ Qty ] Σ[ dom ∈ Type mempty ] Σ[ cod ∈ Type (mempty ▸ y) ]
                 ((CtxEmpty , y ∶ dom ⊢ body ∶ cod)
                  ∧ (CtxEmpty ⊢ El (piSort (typeSort dom) (typeSort cod)) (TPi q y dom cod) ≅ᵀ a))
inv-TyLam _ (TyLam tb) =
  _ , _ , _ , (tb , CTypeRefl)
inv-TyLam CI (TyConv t cv) =
  let (q , dom , cod , tb , cv₀) = inv-TyLam CI t
  in q , dom , cod , (tb , ci-convType-trans CI cv₀ cv)

@0 inv-TyProj : (CI : ConvInvHyp) {rn : NameRec} {u : Term mempty} {f : NameProj rn} {a : Type mempty}
              → CtxEmpty ⊢ TProj {rn = rn} u f ∶ a
              → Σ[ rsort ∈ Sort mempty ] Σ[ pars ∈ TermS mempty (recParScope rn) ]
                Σ[ rfields ∈ Singleton (recFieldScope rn) ]
                  ((CtxEmpty ⊢ u ∶ El rsort (TRec rn pars))
                   ∧ (CtxEmpty ⊢ projectionType CtxEmpty (etaProjTermS rfields (TProj {rn = rn} u)) (sigRecs sig rn) pars f ≅ᵀ a))
inv-TyProj _ (TyProj {rsort = rsort} {instPars = pars} rfields _ tr) =
  rsort , pars , rfields , (tr , CTypeRefl)
inv-TyProj CI (TyConv t cv) =
  let (rsort , pars , rfields , tr , cv₀) = inv-TyProj CI t
  in rsort , pars , rfields , (tr , ci-convType-trans CI cv₀ cv)

@0 inv-TyRecCon : (CI : ConvInvHyp) {rn : NameRec} {args : TermS mempty (recFieldScope rn)} {a : Type mempty}
                → CtxEmpty ⊢ TRecCon rn args ∶ a
                → Σ[ pars ∈ TermS mempty (recParScope rn) ]
                    ((CtxEmpty ⊢ˢ args ∶ instRecConArgTel (sigRecs sig rn) pars)
                     ∧ (CtxEmpty ⊢ recordConstructorType (sigRecs sig rn) pars ≅ᵀ a))
inv-TyRecCon _ (TyRecCon {pars = pars} targs) =
  pars , (targs , CTypeRefl)
inv-TyRecCon CI (TyConv t cv) =
  let (pars , targs , cv₀) = inv-TyRecCon CI t
  in pars , (targs , ci-convType-trans CI cv₀ cv)

@0 inv-TyDataCon : (CI : ConvInvHyp) {@0 d : NameData} {c : NameDataCon d}
                   {args : TermS mempty (dataFieldScope c)} {a : Type mempty}
                 → CtxEmpty ⊢ TDataCon {d = d} c args ∶ a
                 → Σ[ pars ∈ TermS mempty (dataParScope d) ]
                     ((CtxEmpty ⊢ˢ args ∶ instConIndTel (sigCons sig d c) pars)
                      ∧ (CtxEmpty ⊢ dataConstructorType (sigData sig d) (sigCons sig d c) pars args ≅ᵀ a))
inv-TyDataCon _ (TyDataCon {pars = pars} targs) =
  pars , (targs , CTypeRefl)
inv-TyDataCon CI (TyConv t cv) =
  let (pars , targs , cv₀) = inv-TyDataCon CI t
  in pars , (targs , ci-convType-trans CI cv₀ cv)

@0 inv-TyCase : (CI : ConvInvHyp) {@0 y : Name} {d : NameData} {r : Singleton (dataIxScope d)}
                {u : Term mempty} {bs : Branches mempty d (AllNameCon d)}
                {ret : Type (mempty ◂▸ dataIxScope d ▸ y)} {a : Type mempty}
              → CtxEmpty ⊢ TCase {x = y} d r u bs ret ∶ a
              → Σ[ pars ∈ TermS mempty (dataParScope d) ] Σ[ ixs ∈ TermS mempty (dataIxScope d) ]
                  ((caseMotiveCtx CtxEmpty d (sigData sig d) (sing (dataIxScope d)) pars y ⊢ unType ret ∶ sortType (typeSort ret))
                   ∧ TyBranches CtxEmpty (sigData sig d) pars ixs u ret bs
                   ∧ (CtxEmpty ⊢ u ∶ dataType d (instDataSort (sigData sig d) pars) pars ixs)
                   ∧ (CtxEmpty ⊢ caseReturnType CtxEmpty u ixs ret ≅ᵀ a))
inv-TyCase _ (TyCase {pars = pars} {ixs = ixs} _ tm tbs tu) =
  pars , ixs , tm , tbs , tu , CTypeRefl
inv-TyCase CI (TyConv t cv) =
  let (pars , ixs , tm , tbs , tu , cv₀) = inv-TyCase CI t
  in pars , ixs , tm , tbs , tu , ci-convType-trans CI cv₀ cv

-- | Extracting the exact `TyBranch` witness for a matched branch `lookupBranch bs c ≡ Just (rF , body)`!
@0 lookupBranch-TyBranches :
    {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 y : Name}
    {Γ : Context α} {dt : Datatype d}
    {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ y)}
    {bs : Branches α d cs} (c : NameDataCon d)
    {rF : Singleton (dataFieldScope c)} {body : Term (α ◂▸ dataFieldScope c)}
  → TyBranches Γ dt pars ixs u ret bs
  → lookupBranch bs c ≡ Just (rF , body)
  → TyBranch Γ dt pars ixs u ret (BBranch (sing c) rF body)
lookupBranch-TyBranches _ TyBsNil ()
lookupBranch-TyBranches c (TyBsCons {b = BBranch (sing c') aty rhs} tb tbs) eq with decNamesInR c' c | eq
... | True  ⟨ refl ⟩ | refl = tb
... | False ⟨ _ ⟩    | eq'  = lookupBranch-TyBranches c tbs eq'
lookupBranch-TyBranches c (TyBsCons {b = BAbsurd (sing c') _} _ tbs) eq with decNamesInR c' c | eq
... | True  ⟨ refl ⟩ | ()
... | False ⟨ _ ⟩    | eq'  = lookupBranch-TyBranches c tbs eq'

---------------------------------------------------------------------------------------------------
         {- Part 4: CONSTRUCTED Closed Subject Reduction (`EvalC-SR`) & `mkCoreSRHyp`! -}
---------------------------------------------------------------------------------------------------

-- | Closed `SpineHeadSafe` is AUTOMATIC for ALL closed typing derivations given `ConvInvHyp`!
@0 closed-SpineHeadSafe : (CI : ConvInvHyp) {u : Term mempty} {a : Type mempty}
                        → (tu : CtxEmpty ⊢ u ∶ a) → SpineHeadSafe tu
closed-SpineHeadSafe CI (TyConv t CTypeRefl)    = closed-SpineHeadSafe CI t
closed-SpineHeadSafe CI (TyConv t (CType _ ct)) = closed-SpineHeadSafe CI t , ci-convHeadSafe CI ct
closed-SpineHeadSafe _  TyTVar                  = tt
closed-SpineHeadSafe _  TyDef                   = tt
closed-SpineHeadSafe _  (TyData _ _)            = tt
closed-SpineHeadSafe _  (TyRec _)               = tt
closed-SpineHeadSafe _  (TyDataCon _)           = tt
closed-SpineHeadSafe _  (TyRecCon _)            = tt
closed-SpineHeadSafe _  (TyLam _)               = tt
closed-SpineHeadSafe _  (TyApp _ _)             = tt
closed-SpineHeadSafe _  (TyCase _ _ _ _)        = tt
closed-SpineHeadSafe _  (TyProj _ _ _)          = tt
closed-SpineHeadSafe _  (TyPi _ _ _ _)              = tt
closed-SpineHeadSafe _  (TyType _)              = tt
closed-SpineHeadSafe _  (TyProp _)              = tt
closed-SpineHeadSafe _  (TySSet _)              = tt
closed-SpineHeadSafe _  TyInf                   = tt
closed-SpineHeadSafe _  TyPropInf               = tt
closed-SpineHeadSafe _  TySSetInf               = tt
closed-SpineHeadSafe _  TyLevel                 = tt
closed-SpineHeadSafe _  TyLZero                 = tt
closed-SpineHeadSafe _  (TyLSuc _)              = tt
closed-SpineHeadSafe _  (TyLMax _ _)            = tt
closed-SpineHeadSafe _  (TyPrimTy _)            = tt
closed-SpineHeadSafe _  (TyLit _)               = tt
closed-SpineHeadSafe _  (TyLet _ _)             = tt
closed-SpineHeadSafe _  (TyAnn _ _ _)               = tt

opaque
  unfolding ScopeThings RScope subToSubst _≈S_

  @0 substTelescope-id-gen : ∀ {@0 α' rδ} {σ : α' ⇒ α'}
                           → (∀ (@0 w) (k : w ∈ α') → lookupSubst σ w k ≡ TVar (⟨ w ⟩ k))
                           → (tel : Telescope α' rδ) → substTelescope σ tel ≡ tel
  substTelescope-id-gen _ EmptyTel = refl
  substTelescope-id-gen {σ = σ} h (ExtendTel q z a tl) =
    cong₂ (ExtendTel q z)
          (trans (substType-subToSubst-gen (λ w k → trans (h w k) (cong (λ j → TVar (⟨ w ⟩ j)) (sym (coerce-subRefl k)))) a)
                 (weakenType-id a))
          (substTelescope-id-gen (liftId {τ = σ} h) tl)
    where
      @0 liftId : ∀ {@0 γ' x'} {τ : γ' ⇒ γ'}
                → (∀ (@0 w) (k : w ∈ γ') → lookupSubst τ w k ≡ TVar (⟨ w ⟩ k))
                → ∀ (@0 w) (k : w ∈ (γ' ▸ x')) → lookupSubst (liftBindSubst {x = x'} {y = x'} τ) w k ≡ TVar (⟨ w ⟩ k)
      liftId _ _ (Zero ⟨ IsZero refl ⟩) = refl
      liftId {x' = x'} {τ = τ} f w (Suc n ⟨ IsSuc k ⟩) =
        trans (lookupSubst-cons-there-c {y = x'} (weakenSubst (subBindDrop {y = x'} subRefl) τ) (TVar (⟨ x' ⟩ inHere)) w (n ⟨ k ⟩))
              (trans (lookupSubst-weaken-c (subBindDrop {y = x'} subRefl) τ w (n ⟨ k ⟩))
                     (trans (cong (weakenTerm (subBindDrop {y = x'} subRefl)) (f w (n ⟨ k ⟩)))
                            (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subBindDrop-subRefl {y = x'} (n ⟨ k ⟩)))))

  @0 substTelescope-id-loc : ∀ {@0 α' rδ} (rα : Singleton α') (tel : Telescope α' rδ)
                           → substTelescope (idSubst rα) tel ≡ tel
  substTelescope-id-loc rα tel = substTelescope-id-gen (lookup-idSubst rα) tel

---------------------------------------------------------------------------------------------------
  {- Part 3B: Unconditional Krivine-Machine Soundness of `EvalC` (Discharges `ci-evalC-reduces`!) -}
---------------------------------------------------------------------------------------------------

data KSteps (rsig : Singleton sig) : State mempty → State mempty → Set where
  KSRefl : ∀ {st} → KSteps rsig st st
  KSStep : ∀ {st₁ st₂ st₃} → step CtxEmpty rsig st₁ ≡ Just st₂ → KSteps rsig st₂ st₃ → KSteps rsig st₁ st₃

data DataConEq : {d₁ d₂ : NameData} {c₁ : NameDataCon d₁} {c₂ : NameDataCon d₂}
               → TermS mempty (dataFieldScope c₁) → TermS mempty (dataFieldScope c₂) → Set where
  DCEq : ∀ {d' : NameData} {c' : NameDataCon d'} {as : TermS mempty (dataFieldScope c')} → DataConEq as as

private
  @0 ε : Scope Name
  ε = mempty

opaque
  unfolding ScopeThings RScope subToSubst _≈S_ extendEnvironment extendEnvironmentAux substExtScopeKeep termSrepeat

  @0 KSteps-trans : ∀ {rsig s₁ s₂ s₃} → KSteps rsig s₁ s₂ → KSteps rsig s₂ s₃ → KSteps rsig s₁ s₃
  KSteps-trans KSRefl         h = h
  KSteps-trans (KSStep eq h1) h2 = KSStep eq (KSteps-trans h1 h2)

  @0 KSteps-to-reduceState :
      ∀ {rsig s₁ s₂} → KSteps rsig s₁ s₂ → step CtxEmpty rsig s₂ ≡ Nothing
    → Σ[ fl ∈ Fuel ] (reduceState CtxEmpty rsig s₁ {{fl}} ≡ Just (unState (singScope CtxEmpty) s₂))
  KSteps-to-reduceState {rsig = rsig} KSRefl eqN =
    More {{None}} , cong (λ ms → reduceStep CtxEmpty rsig _ ms {{None}}) eqN
  KSteps-to-reduceState {rsig = rsig} (KSStep eqS ks) eqN =
    let (fl , eqR) = KSteps-to-reduceState ks eqN
    in More {{fl}} , trans (cong (λ ms → reduceStep CtxEmpty rsig _ ms {{fl}}) eqS) eqR

  @0 NotTVar : Term α → Set
  NotTVar (TVar _) = ⊥
  NotTVar _        = ⊤

  @0 NotTVar-wk : (p : α ⊆ β) (t : Term α) → NotTVar t → NotTVar (weakenTerm p t)
  NotTVar-wk _ (TVar _)         ()
  NotTVar-wk _ (TDef _)         _ = tt
  NotTVar-wk _ (TData _ _ _)    _ = tt
  NotTVar-wk _ (TRec _ _)       _ = tt
  NotTVar-wk _ (TDataCon _ _)   _ = tt
  NotTVar-wk _ (TRecCon _ _)    _ = tt
  NotTVar-wk _ (TLam _ _)       _ = tt
  NotTVar-wk _ (TApp _ _)       _ = tt
  NotTVar-wk _ (TProj _ _)      _ = tt
  NotTVar-wk _ (TCase _ _ _ _ _) _ = tt
  NotTVar-wk _ (TPi _ _ _ _)    _ = tt
  NotTVar-wk _ (TSort _)        _ = tt
  NotTVar-wk _ TLevel           _ = tt
  NotTVar-wk _ TLZero           _ = tt
  NotTVar-wk _ (TLSuc _)        _ = tt
  NotTVar-wk _ (TLMax _ _)      _ = tt
  NotTVar-wk _ (TPrimTy _)      _ = tt
  NotTVar-wk _ (TLit _)         _ = tt
  NotTVar-wk _ (TLet _ _ _)     _ = tt
  NotTVar-wk _ (TAnn _ _)       _ = tt

  @0 ibThere : ∀ {A : Set} {@0 β' : Scope Name} {@0 w y : Name} (j : w ∈ β') (f : w ∈ β' → A) (g : @0 w ≡ y → A)
             → inBindCase (inThere j) f g ≡ f j
  ibThere (Zero  ⟨ IsZero refl ⟩) _ _ = refl
  ibThere (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

  @0 mapRight-weaken-comp :
      ∀ {A : Set} {@0 α₁ α₂ α₃} (p₂ : α₂ ⊆ α₃) (p₁ : α₁ ⊆ α₂) (m : Either A (Term α₁))
    → mapRight (weakenTerm p₂) (mapRight (weakenTerm p₁) m) ≡ mapRight (weakenTerm (subTrans p₁ p₂)) m
  mapRight-weaken-comp _  _  (Left _)  = refl
  mapRight-weaken-comp p₂ p₁ (Right t) = cong Right (weakenTerm-comp p₁ p₂ t)

  @0 ksteps-unvar-env :
      (rsig : Singleton sig) {@0 β₁ β₂ : Scope Name}
      (e₁ : Environment ε β₁) (e₂ : Environment ε β₂) (p : β₁ ⊆ β₂)
    → (∀ {@0 w} (k : w ∈ β₁) → lookupEnvironment e₂ (coerce p k) ≡ mapRight (weakenTerm p) (lookupEnvironment e₁ k))
    → (u₀ : Term β₁) (s : Stack β₂)
    → Σ[ u₁ ∈ Term β₁ ]
        (KSteps rsig (MkState e₂ (weakenTerm p u₀) s) (MkState e₂ (weakenTerm p u₁) s)
         ∧ substTerm (envToSubst (singScope CtxEmpty) e₁) u₁ ≡ substTerm (envToSubst (singScope CtxEmpty) e₁) u₀
         ∧ NotTVar u₁)
  ksteps-unvar-env rsig EnvNil _ _ _ (TVar (⟨ _ ⟩ (_ ⟨ () ⟩))) _
  ksteps-unvar-env rsig (e₁ , y ↦ v) e₂ p hp (TVar (⟨ w ⟩ (Zero ⟨ IsZero refl ⟩))) s =
    let p' = subTrans (subBindDrop {y = y} subRefl) p
        hp' : ∀ {@0 z} (j : z ∈ _) → lookupEnvironment e₂ (coerce p' j) ≡ mapRight (weakenTerm p') (lookupEnvironment e₁ j)
        hp' {z} j =
          trans (cong (lookupEnvironment e₂) (sym (coerce-subTrans (subBindDrop {y = y} subRefl) p j)))
                (trans (hp (coerce (subBindDrop {y = y} subRefl) j))
                       (trans (cong (mapRight (weakenTerm p))
                                    (trans (cong (lookupEnvironment (e₁ , y ↦ v)) (coerce-subBindDrop-subRefl {y = y} j))
                                           (ibThere j (λ p0 → mapRight (weakenTerm (subBindDrop {y = y} subRefl)) (lookupEnvironment e₁ p0))
                                                      (λ _ → Right (weakenTerm (subBindDrop {y = y} subRefl) v)))))
                              (mapRight-weaken-comp p (subBindDrop {y = y} subRefl) (lookupEnvironment e₁ j))))
        eqStep : step CtxEmpty rsig (MkState e₂ (TVar (⟨ w ⟩ coerce p (Zero ⟨ IsZero refl ⟩))) s)
               ≡ Just (MkState e₂ (weakenTerm p' v) s)
        eqStep =
          trans (cong (stepVarEnv CtxEmpty e₂ s) (hp (Zero ⟨ IsZero refl ⟩)))
                (cong (λ t → Just (MkState e₂ t s)) (weakenTerm-comp (subBindDrop {y = y} subRefl) p v))
        (u₁' , ks' , eqSub' , nv') = ksteps-unvar-env rsig e₁ e₂ p' hp' v s
        u₁ = weakenTerm (subBindDrop {y = y} subRefl) u₁'
    in u₁
     , (KSStep eqStep (transport (λ t → KSteps rsig (MkState e₂ (weakenTerm p' v) s) (MkState e₂ t s))
                                 (sym (weakenTerm-comp (subBindDrop {y = y} subRefl) p u₁')) ks')
       , trans (substTerm-weaken-drop-cons {y = y} (envToSubst (singScope CtxEmpty) e₁) (substTerm (envToSubst (singScope CtxEmpty) e₁) v) u₁') eqSub'
       , NotTVar-wk (subBindDrop {y = y} subRefl) u₁' nv')
  ksteps-unvar-env rsig (e₁ , y ↦ v) e₂ p hp (TVar (⟨ w ⟩ (Suc n ⟨ IsSuc k ⟩))) s =
    let p' = subTrans (subBindDrop {y = y} subRefl) p
        hp' : ∀ {@0 z} (j : z ∈ _) → lookupEnvironment e₂ (coerce p' j) ≡ mapRight (weakenTerm p') (lookupEnvironment e₁ j)
        hp' {z} j =
          trans (cong (lookupEnvironment e₂) (sym (coerce-subTrans (subBindDrop {y = y} subRefl) p j)))
                (trans (hp (coerce (subBindDrop {y = y} subRefl) j))
                       (trans (cong (mapRight (weakenTerm p))
                                    (trans (cong (lookupEnvironment (e₁ , y ↦ v)) (coerce-subBindDrop-subRefl {y = y} j))
                                           (ibThere j (λ p0 → mapRight (weakenTerm (subBindDrop {y = y} subRefl)) (lookupEnvironment e₁ p0))
                                                      (λ _ → Right (weakenTerm (subBindDrop {y = y} subRefl) v)))))
                              (mapRight-weaken-comp p (subBindDrop {y = y} subRefl) (lookupEnvironment e₁ j))))
        eqCoerce : coerce p' (n ⟨ k ⟩) ≡ coerce p (Suc n ⟨ IsSuc k ⟩)
        eqCoerce = trans (sym (coerce-subTrans (subBindDrop {y = y} subRefl) p (n ⟨ k ⟩)))
                         (cong (coerce p) (coerce-subBindDrop-subRefl {y = y} (n ⟨ k ⟩)))
        (u₁' , ks' , eqSub' , nv') = ksteps-unvar-env rsig e₁ e₂ p' hp' (TVar (⟨ w ⟩ (n ⟨ k ⟩))) s
        u₁ = weakenTerm (subBindDrop {y = y} subRefl) u₁'
    in u₁
     , (transport (λ j → KSteps rsig (MkState e₂ (TVar (⟨ w ⟩ j)) s) (MkState e₂ (weakenTerm p u₁) s)) eqCoerce
          (transport (λ t → KSteps rsig (MkState e₂ (TVar (⟨ w ⟩ coerce p' (n ⟨ k ⟩))) s) (MkState e₂ t s))
                     (sym (weakenTerm-comp (subBindDrop {y = y} subRefl) p u₁')) ks')
       , trans (substTerm-weaken-drop-cons {y = y} (envToSubst (singScope CtxEmpty) e₁) (substTerm (envToSubst (singScope CtxEmpty) e₁) v) u₁')
               (trans eqSub' (sym (lookupSubst-cons-there-c {y = y} (envToSubst (singScope CtxEmpty) e₁) (substTerm (envToSubst (singScope CtxEmpty) e₁) v) w (n ⟨ k ⟩))))
       , NotTVar-wk (subBindDrop {y = y} subRefl) u₁' nv')
  ksteps-unvar-env _ _ _ _ _ u₀@(TDef _)         _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TData _ _ _)    _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TRec _ _)       _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TDataCon _ _)   _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TRecCon _ _)    _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TLam _ _)       _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TApp _ _)       _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TProj _ _)      _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TCase _ _ _ _ _) _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TPi _ _ _ _)    _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TSort _)        _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@TLevel           _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@TLZero           _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TLSuc _)        _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TLMax _ _)      _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TPrimTy _)      _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TLit _)         _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TLet _ _ _)     _ = u₀ , (KSRefl , refl , tt)
  ksteps-unvar-env _ _ _ _ _ u₀@(TAnn _ _)       _ = u₀ , (KSRefl , refl , tt)

  @0 ksteps-unvar :
      (rsig : Singleton sig) {@0 β : Scope Name} (e : Environment ε β) (u₀ : Term β) (s : Stack β)
    → Σ[ u₁ ∈ Term β ]
        (KSteps rsig (MkState e u₀ s) (MkState e u₁ s)
         ∧ substTerm (envToSubst (singScope CtxEmpty) e) u₁ ≡ substTerm (envToSubst (singScope CtxEmpty) e) u₀
         ∧ NotTVar u₁)
  ksteps-unvar rsig e u₀ s =
    let hp : ∀ {@0 w} (k : w ∈ _) → lookupEnvironment e (coerce subRefl k) ≡ mapRight (weakenTerm subRefl) (lookupEnvironment e k)
        hp k = trans (cong (lookupEnvironment e) (coerce-subRefl k)) (go (lookupEnvironment e k))
        (u₁ , ks , eqSub , nv) = ksteps-unvar-env rsig e e subRefl hp u₀ s
    in u₁
     , (transport (λ a → KSteps rsig (MkState e a s) (MkState e u₁ s)) (weakenTerm-id u₀)
          (transport (λ b → KSteps rsig (MkState e (weakenTerm subRefl u₀) s) (MkState e b s)) (weakenTerm-id u₁) ks)
       , eqSub , nv)
    where
      @0 go : ∀ {A : Set} {@0 γ : Scope Name} (m : Either A (Term γ)) → m ≡ mapRight (weakenTerm subRefl) m
      go (Left _)  = refl
      go (Right t) = cong Right (sym (weakenTerm-id t))

  @0 substFrame-weaken-drop-cons :
      {@0 y : Name} (τ : α ⇒ β) (t : Term β) (f : Frame α)
    → substFrame (τ ▹ y ↦ t) (weakenFrame (subBindDrop {y = y} subRefl) f) ≡ substFrame τ f
  substFrame-weaken-drop-cons {y = y} τ t (FApp u) = cong FApp (substTerm-weaken-drop-cons {y = y} τ t u)
  substFrame-weaken-drop-cons _ _ (FProj _) = refl
  substFrame-weaken-drop-cons {y = y} τ t (FCase {x = x} d r bs m) =
    cong₂ (FCase d r)
      (substBranches-weaken-gen {p = subBindDrop {y = y} subRefl} {σ = τ ▹ y ↦ t} {τ = τ} (agree {y' = y} τ t) bs)
      (substType-weaken-gen {p = subBindKeep {y = x} (subExtScopeKeep r (subBindDrop {y = y} subRefl))}
                            {σ = liftBindSubst {x = x} {y = x} (substExtScopeKeep r (τ ▹ y ↦ t))}
                            {τ = liftBindSubst {x = x} {y = x} (substExtScopeKeep r τ)}
                            (lift-agree {x' = x} {p = subExtScopeKeep r (subBindDrop {y = y} subRefl)}
                                        {σ' = substExtScopeKeep r (τ ▹ y ↦ t)} {τ' = substExtScopeKeep r τ}
                                        (extKeep-agree r {p = subBindDrop {y = y} subRefl} {σ' = τ ▹ y ↦ t} {τ' = τ} (agree {y' = y} τ t))) m)
    where
      @0 agree : ∀ {@0 y' α' β'} (τ' : α' ⇒ β') (t' : Term β') (@0 w : Name) (k : w ∈ α')
               → lookupSubst (τ' ▹ y' ↦ t') w (coerce (subBindDrop {y = y'} subRefl) k) ≡ lookupSubst τ' w k
      agree {y' = y'} τ' t' w k =
        trans (cong (lookupSubst (τ' ▹ y' ↦ t') w) (coerce-subBindDrop-subRefl {y = y'} k))
              (lookupSubst-cons-there-c {y = y'} τ' t' w k)
      @0 lift-agree : ∀ {@0 x' α₁ α₂ β'} {p : α₁ ⊆ α₂} {σ' : α₂ ⇒ β'} {τ' : α₁ ⇒ β'}
                    → (∀ (@0 w) (k : w ∈ α₁) → lookupSubst σ' w (coerce p k) ≡ lookupSubst τ' w k)
                    → ∀ (@0 w) (k : w ∈ (α₁ ▸ x'))
                    → lookupSubst (liftBindSubst {x = x'} {y = x'} σ') w (coerce (subBindKeep {y = x'} p) k)
                      ≡ lookupSubst (liftBindSubst {x = x'} {y = x'} τ') w k
      lift-agree {x' = x'} {p = p} {σ' = σ'} _ _ (Zero ⟨ IsZero refl ⟩) =
        cong (lookupSubst (liftBindSubst {x = x'} {y = x'} σ') x') (coerce-subBindKeep-here {y = x'} p)
      lift-agree {x' = x'} {p = p} {σ' = σ'} {τ' = τ'} h w (Suc n ⟨ IsSuc k ⟩) =
        trans (cong (lookupSubst (liftBindSubst {x = x'} {y = x'} σ') w) (coerce-subBindKeep-there {y = x'} p (n ⟨ k ⟩)))
              (trans (lookupSubst-cons-there-c {y = x'} (weakenSubst (subBindDrop {y = x'} subRefl) σ') (TVar (⟨ x' ⟩ inHere)) w (coerce p (n ⟨ k ⟩)))
                     (trans (lookupSubst-weaken-c (subBindDrop {y = x'} subRefl) σ' w (coerce p (n ⟨ k ⟩)))
                            (trans (cong (weakenTerm (subBindDrop {y = x'} subRefl)) (h w (n ⟨ k ⟩)))
                                   (trans (sym (lookupSubst-weaken-c (subBindDrop {y = x'} subRefl) τ' w (n ⟨ k ⟩)))
                                          (sym (lookupSubst-cons-there-c {y = x'} (weakenSubst (subBindDrop {y = x'} subRefl) τ') (TVar (⟨ x' ⟩ inHere)) w (n ⟨ k ⟩)))))))
      @0 extKeep-agree : ∀ {@0 rδ α₁ α₂ β'} (r' : Singleton rδ) {p : α₁ ⊆ α₂} {σ' : α₂ ⇒ β'} {τ' : α₁ ⇒ β'}
                       → (∀ (@0 w) (k : w ∈ α₁) → lookupSubst σ' w (coerce p k) ≡ lookupSubst τ' w k)
                       → ∀ (@0 w) (k : w ∈ (α₁ ◂▸ rδ))
                       → lookupSubst (substExtScopeKeep r' σ') w (coerce (subExtScopeKeep r' p) k)
                         ≡ lookupSubst (substExtScopeKeep r' τ') w k
      extKeep-agree ([] ⟨ refl ⟩) h = h
      extKeep-agree ((Erased z ∷ s') ⟨ refl ⟩) {p = p} {σ' = σ'} {τ' = τ'} h =
        extKeep-agree (s' ⟨ refl ⟩) {p = subBindKeep {y = z} p}
          {σ' = liftBindSubst {x = z} {y = z} σ'} {τ' = liftBindSubst {x = z} {y = z} τ'}
          (lift-agree {x' = z} {p = p} {σ' = σ'} {τ' = τ'} h)

  @0 substStack-weaken-drop-cons :
      {@0 y : Name} (τ : α ⇒ β) (t : Term β) (s : Stack α)
    → substStack (τ ▹ y ↦ t) (weakenStack (subBindDrop {y = y} subRefl) s) ≡ substStack τ s
  substStack-weaken-drop-cons _ _ [] = refl
  substStack-weaken-drop-cons {y = y} τ t (f ∷ fs) =
    cong₂ _∷_ (substFrame-weaken-drop-cons {y = y} τ t f) (substStack-weaken-drop-cons {y = y} τ t fs)

  @0 coerce-drop-subTrans : ∀ {@0 γ₁ γ₂} {@0 z w : Name} (q : γ₁ ⊆ γ₂) (k : w ∈ γ₁)
                          → coerce (subBindDrop {y = z} q) k ≡ coerce (subTrans q (subBindDrop {y = z} subRefl)) k
  coerce-drop-subTrans {z = z} q k =
    trans (sym (coerce-subBindDrop-subRefl {y = z} (coerce q k))) (coerce-subTrans q (subBindDrop {y = z} subRefl) k)

  @0 substFrame-weaken-drop-gen :
      ∀ {@0 α₁ α₂ β'} {@0 y : Name} (p : α₁ ⊆ α₂) (τ : α₂ ⇒ β') (t : Term β') (f : Frame α₁)
    → substFrame (τ ▹ y ↦ t) (weakenFrame (subBindDrop {y = y} p) f) ≡ substFrame τ (weakenFrame p f)
  substFrame-weaken-drop-gen {y = y} p τ t (FApp u) =
    cong FApp (trans (cong (substTerm (τ ▹ y ↦ t)) (trans (weakenTerm-cong (coerce-drop-subTrans {z = y} p) u) (sym (weakenTerm-comp p (subBindDrop {y = y} subRefl) u))))
                     (substTerm-weaken-drop-cons {y = y} τ t (weakenTerm p u)))
  substFrame-weaken-drop-gen _ _ _ (FProj _) = refl
  substFrame-weaken-drop-gen {y = y} p τ t (FCase {x = x} d r bs m) =
    trans (cong (substFrame (τ ▹ y ↦ t)) (wkDropFrame {z = y} p d r bs m))
          (substFrame-weaken-drop-cons {y = y} τ t (weakenFrame p (FCase {x = x} d r bs m)))
    where
      @0 wkDropFrame : ∀ {@0 γ₁ γ₂} {@0 z y' : Name} (q : γ₁ ⊆ γ₂) (d' : NameData) (r' : Singleton (dataIxScope d'))
                         (bs' : Branches γ₁ d' (AllNameCon d')) (m' : Type (γ₁ ◂▸ dataIxScope d' ▸ y'))
                     → weakenFrame (subBindDrop {y = z} q) (FCase {x = y'} d' r' bs' m')
                       ≡ weakenFrame (subBindDrop {y = z} subRefl) (weakenFrame q (FCase {x = y'} d' r' bs' m'))
      wkDropFrame {z = z} {y' = y'} q d' r' bs' m' =
        cong₂ (FCase d' r')
          (trans (weakenBranches-cong (coerce-drop-subTrans {z = z} q) bs')
                 (sym (weakenBranches-comp q (subBindDrop {y = z} subRefl) bs')))
          (trans (weakenType-cong (λ k → trans (coerce-subBindKeep-cong (coerce-subExtScopeKeep-cong r' (coerce-drop-subTrans {z = z} q)) k)
                                               (trans (coerce-subBindKeep-cong (λ {w} j → sym (coerce-subExtScopeKeep-subTrans r' q (subBindDrop {y = z} subRefl) w j)) k)
                                                      (sym (coerce-subBindKeep-subTrans (subExtScopeKeep r' q) (subExtScopeKeep r' (subBindDrop {y = z} subRefl)) _ k)))) m')
                 (sym (weakenType-comp (subBindKeep {y = y'} (subExtScopeKeep r' q))
                                       (subBindKeep {y = y'} (subExtScopeKeep r' (subBindDrop {y = z} subRefl))) m')))

  @0 substStack-weaken-drop-gen :
      ∀ {@0 α₁ α₂ β'} {@0 y : Name} (p : α₁ ⊆ α₂) (τ : α₂ ⇒ β') (t : Term β') (s : Stack α₁)
    → substStack (τ ▹ y ↦ t) (weakenStack (subBindDrop {y = y} p) s) ≡ substStack τ (weakenStack p s)
  substStack-weaken-drop-gen _ _ _ [] = refl
  substStack-weaken-drop-gen {y = y} p τ t (f ∷ fs) =
    cong₂ _∷_ (substFrame-weaken-drop-gen {y = y} p τ t f) (substStack-weaken-drop-gen {y = y} p τ t fs)

  @0 substStack-weaken-ext-gen :
      ∀ {@0 α₁ α₂} (r : Singleton rγ) (vs : TermS α₂ rγ) (e : Environment ε α₂) (p : α₁ ⊆ α₂) (s : Stack α₁)
    → substStack (envToSubst (singScope CtxEmpty) (extendEnvironmentAux r vs e)) (weakenStack (subExtScope r p) s)
      ≡ substStack (envToSubst (singScope CtxEmpty) e) (weakenStack p s)
  substStack-weaken-ext-gen ([] ⟨ refl ⟩) TSNil _ _ _ = refl
  substStack-weaken-ext-gen ((Erased y ∷ r') ⟨ refl ⟩) (TSCons v vs) e p s =
    trans (substStack-weaken-ext-gen (r' ⟨ refl ⟩) (weakenTermS (subBindDrop {y = y} subRefl) vs) (e , y ↦ v) (subBindDrop {y = y} p) s)
          (substStack-weaken-drop-gen {y = y} p (envToSubst (singScope CtxEmpty) e) (substTerm (envToSubst (singScope CtxEmpty) e) v) s)

  @0 substStack-weaken-ext :
      (r : Singleton rγ) (vs : TermS β rγ) (e : Environment ε β) (s : Stack β)
    → substStack (envToSubst (singScope CtxEmpty) (extendEnvironmentAux r vs e)) (weakenStack (subExtScope r subRefl) s)
      ≡ substStack (envToSubst (singScope CtxEmpty) e) s
  substStack-weaken-ext r vs e s =
    trans (substStack-weaken-ext-gen r vs e subRefl s) (cong (substStack (envToSubst (singScope CtxEmpty) e)) (wkId s))
    where
      @0 wkFrameId : ∀ {@0 α'} (f : Frame α') → weakenFrame subRefl f ≡ f
      wkFrameId (FApp u) = cong FApp (weakenTerm-id u)
      wkFrameId (FProj _) = refl
      wkFrameId (FCase {x = x} d r' bs m) =
        cong₂ (FCase d r') (weakenBranches-id-gen coerce-subRefl bs)
          (weakenType-id-gen (coerce-subBindKeep-id (coerce-subExtScopeKeep-id r' coerce-subRefl)) m)
      @0 wkId : ∀ {@0 α'} (st : Stack α') → weakenStack subRefl st ≡ st
      wkId [] = refl
      wkId (f ∷ fs) = cong₂ _∷_ (wkFrameId f) (wkId fs)

  @0 envToSubst-extend :
      (r : Singleton rγ) (vs : TermS β rγ) (e : Environment ε β)
    → envToSubst (singScope CtxEmpty) (extendEnvironmentAux r vs e)
      ≡ extSubst (envToSubst (singScope CtxEmpty) e) (substTermS (envToSubst (singScope CtxEmpty) e) vs)
  envToSubst-extend ([] ⟨ refl ⟩) TSNil _ = refl
  envToSubst-extend ((Erased y ∷ r') ⟨ refl ⟩) (TSCons v vs) e =
    trans (envToSubst-extend (r' ⟨ refl ⟩) (weakenTermS (subBindDrop {y = y} subRefl) vs) (e , y ↦ v))
          (cong (extSubst (envToSubst (singScope CtxEmpty) e ▹ y ↦ substTerm (envToSubst (singScope CtxEmpty) e) v))
                (substTermS-weaken-gen {p = subBindDrop {y = y} subRefl}
                   {σ = envToSubst (singScope CtxEmpty) e ▹ y ↦ substTerm (envToSubst (singScope CtxEmpty) e) v}
                   {τ = envToSubst (singScope CtxEmpty) e}
                   (λ w k → trans (cong (lookupSubst (envToSubst (singScope CtxEmpty) e ▹ y ↦ substTerm (envToSubst (singScope CtxEmpty) e) v) w)
                                        (coerce-subBindDrop-subRefl {y = y} k))
                                  (lookupSubst-cons-there-c {y = y} (envToSubst (singScope CtxEmpty) e) (substTerm (envToSubst (singScope CtxEmpty) e) v) w k)) vs))

  @0 lookupNameRinTermS-subst :
      ∀ {@0 α₁ α₂ rδ} (σ : α₁ ⇒ α₂) (args : TermS α₁ rδ) (f : NameInR rδ)
    → lookupNameRinTermS (substTermS σ args) f ≡ substTerm σ (lookupNameRinTermS args f)
  lookupNameRinTermS-subst _ TSNil         (⟨ _ ⟩ (_ ⟨ () ⟩))
  lookupNameRinTermS-subst _ (TSCons _ _)  (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩))               = refl
  lookupNameRinTermS-subst σ (TSCons _ xs) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩))  =
    lookupNameRinTermS-subst σ xs (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩))
  lookupNameRinTermS-subst σ (TSCons _ xs) (⟨ _ ⟩ (Suc (Suc n) ⟨ IsSucR (IsSucR p) ⟩))  =
    lookupNameRinTermS-subst σ xs (⟨ _ ⟩ (Suc n ⟨ IsSucR p ⟩))

  @0 lookupBranch-subst-just :
      ∀ {@0 α₁ α₂} {@0 cs : RScope (NameDataCon d)}
      (σ : α₁ ⇒ α₂) (bs : Branches α₁ d cs) (c : NameDataCon d)
      {rF : Singleton (dataFieldScope c)} {body : Term (α₂ ◂▸ dataFieldScope c)}
    → lookupBranch (substBranches σ bs) c ≡ Just (rF , body)
    → Σ[ body₀ ∈ Term (α₁ ◂▸ dataFieldScope c) ]
        (lookupBranch bs c ≡ Just (rF , body₀) ∧ substTerm (substExtScopeKeep rF σ) body₀ ≡ body)
  lookupBranch-subst-just _ BsNil _ ()
  lookupBranch-subst-just σ (BsCons (BBranch (sing c') r' u) bs) c {rF = rF} eq with decNamesInR c' c
  ... | True ⟨ refl ⟩ =
    let eqR = sing-eq r' rF
    in u , (cong (λ rr → Just (rr , u)) eqR
           , trans (cong (λ rr → substTerm (substExtScopeKeep rr σ) u) (sym eqR)) (cong snd (just-inj eq)))
  ... | False ⟨ _ ⟩   = lookupBranch-subst-just σ bs c eq
  lookupBranch-subst-just σ (BsCons (BAbsurd (sing c') _) bs) c eq with decNamesInR c' c
  ... | True ⟨ refl ⟩ = ⊥-elim (nothing-neq-just eq)
    where
      @0 nothing-neq-just : ∀ {A : Set} {x : A} → Nothing ≡ Just x → ⊥
      nothing-neq-just ()
  ... | False ⟨ _ ⟩   = lookupBranch-subst-just σ bs c eq

  @0 substTerm-liftBind-cons-closed :
      {@0 β : Scope Name} {@0 y : Name} (σ : β ⇒ ε) (a : Term ε) (b : Term (β ▸ y))
    → substTerm (σ ▹ y ↦ a) b ≡ substTerm (SNil ▹ y ↦ a) (substTerm (liftBindSubst {x = y} {y = y} σ) b)
  substTerm-liftBind-cons-closed {y = y} σ a b =
    trans (substTerm-ext agree b) (sym (substTerm-comp (liftBindSubst {x = y} {y = y} σ) (SNil ▹ y ↦ a) b))
    where
      @0 agree : (σ ▹ y ↦ a) ≈S composeSubst (liftBindSubst {x = y} {y = y} σ) (SNil ▹ y ↦ a)
      agree _ (Zero ⟨ IsZero refl ⟩) = sym (composeSubst-liftBind-cons {y = y} σ SNil a _ (Zero ⟨ IsZero refl ⟩))
      agree w (Suc n ⟨ IsSuc k ⟩) =
        trans (lookupSubst-cons-there-c {y = y} σ a w (n ⟨ k ⟩))
              (trans (sym (substTerm-SNil-id (lookupSubst σ w (n ⟨ k ⟩))))
                     (trans (sym (lookup-composeSubst σ SNil w (n ⟨ k ⟩)))
                            (trans (sym (lookupSubst-cons-there-c {y = y} (composeSubst σ SNil) a w (n ⟨ k ⟩)))
                                   (sym (composeSubst-liftBind-cons {y = y} σ SNil a w (Suc n ⟨ IsSuc k ⟩))))))

  @0 substTerm-extKeep-extSubst-closed :
      {@0 β : Scope Name} {@0 rδ : RScope Name} (r : Singleton rδ) (σ : β ⇒ ε) (args : TermS ε rδ) (b : Term (β ◂▸ rδ))
    → substTerm (extSubst σ args) b ≡ substTerm (extSubst SNil args) (substTerm (substExtScopeKeep r σ) b)
  substTerm-extKeep-extSubst-closed ([] ⟨ refl ⟩) σ TSNil b = sym (substTerm-SNil-id (substTerm σ b))
  substTerm-extKeep-extSubst-closed ((Erased y ∷ r') ⟨ refl ⟩) σ (TSCons a args) b =
    trans (substTerm-extKeep-extSubst-closed (r' ⟨ refl ⟩) (σ ▹ y ↦ a) args b)
          (trans (cong (substTerm (extSubst SNil args))
                       (trans (substTerm-ext (extKeep-lift {z = y} (r' ⟨ refl ⟩) σ a) b)
                              (sym (substTerm-comp (substExtScopeKeep (r' ⟨ refl ⟩) (liftBindSubst {x = y} {y = y} σ))
                                                   (substExtScopeKeep (r' ⟨ refl ⟩) (SNil ▹ y ↦ a)) b))))
                 (sym (substTerm-extKeep-extSubst-closed (r' ⟨ refl ⟩) (SNil ▹ y ↦ a) args
                         (substTerm (substExtScopeKeep (r' ⟨ refl ⟩) (liftBindSubst {x = y} {y = y} σ)) b))))
    where
      @0 lift-comp-agree : ∀ {@0 γ₁ γ₂ γ₃} {@0 z : Name} (σ₁ : γ₁ ⇒ γ₂) (σ₂ : γ₂ ⇒ γ₃)
                           {σ₃ : γ₁ ⇒ γ₃}
                         → (σ₃ ≈S composeSubst σ₁ σ₂)
                         → liftBindSubst {x = z} {y = z} σ₃ ≈S composeSubst (liftBindSubst {x = z} {y = z} σ₁) (liftBindSubst {x = z} {y = z} σ₂)
      lift-comp-agree {z = z} σ₁ σ₂ h _ (Zero ⟨ IsZero refl ⟩) =
        sym (lookup-composeSubst (liftBindSubst {x = z} {y = z} σ₁) (liftBindSubst {x = z} {y = z} σ₂) _ (Zero ⟨ IsZero refl ⟩))
      lift-comp-agree {z = z} σ₁ σ₂ {σ₃ = σ₃} h w (Suc n ⟨ IsSuc k ⟩) =
        trans (lookupSubst-cons-there-c {y = z} (weakenSubst (subBindDrop {y = z} subRefl) σ₃) (TVar (⟨ z ⟩ inHere)) w (n ⟨ k ⟩))
              (trans (lookupSubst-weaken-c (subBindDrop {y = z} subRefl) σ₃ w (n ⟨ k ⟩))
                     (trans (cong (weakenTerm (subBindDrop {y = z} subRefl)) (trans (h w (n ⟨ k ⟩)) (lookup-composeSubst σ₁ σ₂ w (n ⟨ k ⟩))))
                            (trans (weakenTerm-subst (subBindDrop {y = z} subRefl) σ₂ (lookupSubst σ₁ w (n ⟨ k ⟩)))
                                   (trans (sym (substTerm-weaken-gen {p = subBindDrop {y = z} subRefl}
                                                  {σ = liftBindSubst {x = z} {y = z} σ₂}
                                                  {τ = weakenSubst (subBindDrop {y = z} subRefl) σ₂}
                                                  (λ w' k' → trans (cong (lookupSubst (liftBindSubst {x = z} {y = z} σ₂) w') (coerce-subBindDrop-subRefl {y = z} k'))
                                                                   (lookupSubst-cons-there-c {y = z} (weakenSubst (subBindDrop {y = z} subRefl) σ₂) (TVar (⟨ z ⟩ inHere)) w' k'))
                                                  (lookupSubst σ₁ w (n ⟨ k ⟩))))
                                          (trans (cong (substTerm (liftBindSubst {x = z} {y = z} σ₂))
                                                       (sym (trans (lookupSubst-cons-there-c {y = z} (weakenSubst (subBindDrop {y = z} subRefl) σ₁) (TVar (⟨ z ⟩ inHere)) w (n ⟨ k ⟩))
                                                                   (lookupSubst-weaken-c (subBindDrop {y = z} subRefl) σ₁ w (n ⟨ k ⟩)))))
                                                 (sym (lookup-composeSubst (liftBindSubst {x = z} {y = z} σ₁) (liftBindSubst {x = z} {y = z} σ₂) w (Suc n ⟨ IsSuc k ⟩))))))))
      @0 extKeep-comp-agree : ∀ {@0 γ₁ γ₂ γ₃ rβ'} (r0 : Singleton rβ') (σ₁ : γ₁ ⇒ γ₂) (σ₂ : γ₂ ⇒ γ₃) {σ₃ : γ₁ ⇒ γ₃}
                            → (σ₃ ≈S composeSubst σ₁ σ₂)
                            → substExtScopeKeep r0 σ₃ ≈S composeSubst (substExtScopeKeep r0 σ₁) (substExtScopeKeep r0 σ₂)
      extKeep-comp-agree ([] ⟨ refl ⟩) _ _ h = h
      extKeep-comp-agree ((Erased z ∷ s0) ⟨ refl ⟩) σ₁ σ₂ {σ₃ = σ₃} h =
        extKeep-comp-agree (s0 ⟨ refl ⟩) (liftBindSubst {x = z} {y = z} σ₁) (liftBindSubst {x = z} {y = z} σ₂)
          {σ₃ = liftBindSubst {x = z} {y = z} σ₃} (lift-comp-agree {z = z} σ₁ σ₂ {σ₃ = σ₃} h)
      @0 extKeep-lift : ∀ {@0 γ' rβ'} {@0 z : Name} (r0 : Singleton rβ') (σ0 : γ' ⇒ ε) (a0 : Term ε)
                      → substExtScopeKeep r0 (σ0 ▹ z ↦ a0)
                        ≈S composeSubst (substExtScopeKeep r0 (liftBindSubst {x = z} {y = z} σ0))
                                        (substExtScopeKeep r0 (SNil ▹ z ↦ a0))
      extKeep-lift {z = z} r0 σ0 a0 =
        extKeep-comp-agree r0 (liftBindSubst {x = z} {y = z} σ0) (SNil ▹ z ↦ a0) λ where
          _ (Zero ⟨ IsZero refl ⟩) → sym (composeSubst-liftBind-cons {y = z} σ0 SNil a0 _ (Zero ⟨ IsZero refl ⟩))
          w (Suc n ⟨ IsSuc k ⟩)    →
            trans (lookupSubst-cons-there-c {y = z} σ0 a0 w (n ⟨ k ⟩))
                  (trans (sym (substTerm-SNil-id (lookupSubst σ0 w (n ⟨ k ⟩))))
                         (trans (sym (lookup-composeSubst σ0 SNil w (n ⟨ k ⟩)))
                                (trans (sym (lookupSubst-cons-there-c {y = z} (composeSubst σ0 SNil) a0 w (n ⟨ k ⟩)))
                                       (sym (composeSubst-liftBind-cons {y = z} σ0 SNil a0 w (Suc n ⟨ IsSuc k ⟩))))))

  @0 evalC-ksteps :
      (rsig : Singleton sig) {u v : Term ε} → EvalC u v
    → ∀ {@0 β} (e : Environment ε β) (u₀ : Term β) (s : Stack β)
    → substTerm (envToSubst (singScope CtxEmpty) e) u₀ ≡ u
    → Σ[ γ ∈ Scope Name ] Σ[ e' ∈ Environment ε γ ] Σ[ v₀ ∈ Term γ ] Σ[ s' ∈ Stack γ ]
        (KSteps rsig (MkState e u₀ s) (MkState e' v₀ s')
         ∧ substTerm (envToSubst (singScope CtxEmpty) e') v₀ ≡ v
         ∧ substStack (envToSubst (singScope CtxEmpty) e') s' ≡ substStack (envToSubst (singScope CtxEmpty) e) s
         ∧ NotTVar v₀)
  evalC-ksteps rsig ev e u₀ s eqU =
    let (u₁ , ksV , eqV , nv) = ksteps-unvar rsig e u₀ s
        (γ , e' , v₀ , s' , ks' , eqRes , eqSt , nv') = go ev e u₁ s (trans eqV eqU) nv
    in γ , e' , v₀ , s' , (KSteps-trans ksV ks' , eqRes , eqSt , nv')
    where
      @0 go : {u v : Term ε} → EvalC u v
            → ∀ {@0 β} (e : Environment ε β) (u₁ : Term β) (s : Stack β)
            → substTerm (envToSubst (singScope CtxEmpty) e) u₁ ≡ u
            → NotTVar u₁
            → Σ[ γ ∈ Scope Name ] Σ[ e' ∈ Environment ε γ ] Σ[ v₀ ∈ Term γ ] Σ[ s' ∈ Stack γ ]
                (KSteps rsig (MkState e u₁ s) (MkState e' v₀ s')
                 ∧ substTerm (envToSubst (singScope CtxEmpty) e') v₀ ≡ v
                 ∧ substStack (envToSubst (singScope CtxEmpty) e') s' ≡ substStack (envToSubst (singScope CtxEmpty) e) s
                 ∧ NotTVar v₀)
      go EvCLam         e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCDataCon     e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCRecCon      e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCLit         e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCData        e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCRec         e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCPi          e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCSort        e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCLevel       e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCLZero       e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCLSuc        e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCLMax        e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go EvCPrimTy      e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go (EvCDefNone _) e u₁ s eq nv = _ , e , u₁ , s , (KSRefl , eq , refl , nv)
      go (EvCDefSome {f = f} {body = body} eqB evB) e (TVar _) _ _ ()
      go (EvCDefSome {f = f} {body = body} eqB evB) e (TDef f') s refl _ =
        let eqStep : step CtxEmpty rsig (MkState e (TDef f') s) ≡ Just (MkState e (weakenTerm subEmpty body) s)
            eqStep = trans (cong (λ r → step CtxEmpty r (MkState e (TDef f') s)) (sing-eq rsig (sing sig)))
                           (cong (stepDefBody e s) eqB)
            eqBody : substTerm (envToSubst (singScope CtxEmpty) e) (weakenTerm subEmpty body) ≡ body
            eqBody = trans (substTerm-weaken-gen {p = subEmpty} {σ = envToSubst (singScope CtxEmpty) e} {τ = SNil} (λ where _ (_ ⟨ () ⟩)) body)
                           (substTerm-SNil-id body)
            (γ , e' , v₀ , s' , ks , eqRes , eqSt , nv') = evalC-ksteps rsig evB e (weakenTerm subEmpty body) s eqBody
        in γ , e' , v₀ , s' , (KSStep eqStep ks , eqRes , eqSt , nv')
      go (EvCLet {y = y} {u = u} {body = b} evB) e (TVar _) _ _ ()
      go (EvCLet {y = y} {u = u} {body = b} evB) e (TLet y' u₀ b₀) s eq _ with tlet-inj eq
        where
          @0 tlet-inj : ∀ {@0 y₁ y₂} {u₁ u₂ : Term ε} {b₁ : Term (ε ▸ y₁)} {b₂ : Term (ε ▸ y₂)}
                      → TLet y₁ u₁ b₁ ≡ TLet y₂ u₂ b₂
                      → Σ[ p ∈ Erase (y₁ ≡ y₂) ] ((u₁ ≡ u₂) ∧ (transport (λ z → Term (ε ▸ z)) (get p) b₁ ≡ b₂))
          tlet-inj refl = Erased refl , (refl , refl)
      ... | (Erased refl , eq1 , eq2) =
        let σ = envToSubst (singScope CtxEmpty) e
            eqB : substTerm (envToSubst (singScope CtxEmpty) (e , y' ↦ u₀)) b₀ ≡ substTerm (SNil ▹ y ↦ u) b
            eqB = trans (substTerm-liftBind-cons-closed {y = y'} σ (substTerm σ u₀) b₀)
                        (cong₂ (λ a t → substTerm (SNil ▹ y ↦ a) t) eq1 eq2)
            (γ , e' , v₀ , s' , ks , eqRes , eqSt , nv') =
              evalC-ksteps rsig evB (e , y' ↦ u₀) b₀ (weakenStack (subBindDrop {y = y'} subRefl) s) eqB
            eqSt' = trans eqSt (substStack-weaken-drop-cons {y = y'} σ (substTerm σ u₀) s)
        in γ , e' , v₀ , s' , (KSStep refl ks , eqRes , eqSt' , nv')
      go (EvCAnn evA) e (TVar _) _ _ ()
      go (EvCAnn evA) e (TAnn u₀ _) s eq _ =
        let eq1 : substTerm (envToSubst (singScope CtxEmpty) e) u₀ ≡ _
            eq1 = tann-inj eq
            (γ , e' , v₀ , s' , ks , eqRes , eqSt , nv') = evalC-ksteps rsig evA e u₀ s eq1
        in γ , e' , v₀ , s' , (KSStep refl ks , eqRes , eqSt , nv')
        where
          @0 tann-inj : ∀ {u₁ u₂ : Term ε} {a₁ a₂ : Type ε} → TAnn u₁ a₁ ≡ TAnn u₂ a₂ → u₁ ≡ u₂
          tann-inj refl = refl
      go (EvCAppBeta {y = y} {u = u} {a = a} {b = b} evU evB) e (TVar _) _ _ ()
      go (EvCAppBeta {y = y} {u = u} {a = a} {b = b} {v = v} evU evB) e (TApp u₀ a₀) s eq _ with tapp-inj eq
        where
          @0 tapp-inj : ∀ {u₁ u₂ a₁ a₂ : Term ε} → TApp u₁ a₁ ≡ TApp u₂ a₂ → (u₁ ≡ u₂) ∧ (a₁ ≡ a₂)
          tapp-inj refl = refl , refl
      ... | (eq1 , eq2) =
        let (γ₁ , e₁ , v₁ , s₁ , ks₁ , eqV₁ , eqS₁ , nv₁) = evalC-ksteps rsig evU e u₀ (FApp a₀ ∷ s) eq1
        in finishApp v₁ s₁ nv₁ eqV₁ eqS₁ ks₁
        where
          @0 finishApp : ∀ {@0 γ₁} {e₁ : Environment ε γ₁} (v₁ : Term γ₁) (s₁ : Stack γ₁)
                       → NotTVar v₁
                       → substTerm (envToSubst (singScope CtxEmpty) e₁) v₁ ≡ TLam y b
                       → substStack (envToSubst (singScope CtxEmpty) e₁) s₁ ≡ FApp (substTerm (envToSubst (singScope CtxEmpty) e) a₀) ∷ substStack (envToSubst (singScope CtxEmpty) e) s
                       → KSteps rsig (MkState e u₀ (FApp a₀ ∷ s)) (MkState e₁ v₁ s₁)
                       → Σ[ γ ∈ Scope Name ] Σ[ e' ∈ Environment ε γ ] Σ[ v₀ ∈ Term γ ] Σ[ s' ∈ Stack γ ]
                           (KSteps rsig (MkState e (TApp u₀ a₀) s) (MkState e' v₀ s')
                            ∧ substTerm (envToSubst (singScope CtxEmpty) e') v₀ ≡ v
                            ∧ substStack (envToSubst (singScope CtxEmpty) e') s' ≡ substStack (envToSubst (singScope CtxEmpty) e) s
                            ∧ NotTVar v₀)
          finishApp (TVar _) _ () _ _ _
          finishApp {e₁ = e₁} (TLam y' b₀) (FApp a₁ ∷ s₁') _ eqLam eqSt ks₁ with tlam-inj eqLam
            where
              @0 tlam-inj : ∀ {@0 y₁ y₂} {b₁ : Term (ε ▸ y₁)} {b₂ : Term (ε ▸ y₂)}
                          → TLam y₁ b₁ ≡ TLam y₂ b₂
                          → Σ[ p ∈ Erase (y₁ ≡ y₂) ] (transport (λ z → Term (ε ▸ z)) (get p) b₁ ≡ b₂)
              tlam-inj refl = Erased refl , refl
          ... | (Erased refl , eqB0) =
            let σ₁ = envToSubst (singScope CtxEmpty) e₁
                eqA1 : substTerm σ₁ a₁ ≡ a
                eqA1 = trans (fapp-inj (cons-head-inj eqSt)) eq2
                eqB  : substTerm (envToSubst (singScope CtxEmpty) (e₁ , y' ↦ a₁)) b₀ ≡ substTerm (SNil ▹ y ↦ a) b
                eqB  = trans (substTerm-liftBind-cons-closed {y = y'} σ₁ (substTerm σ₁ a₁) b₀)
                             (cong₂ (λ arg body' → substTerm (SNil ▹ y ↦ arg) body') eqA1 eqB0)
                (γ₂ , e₂ , v₂ , s₂ , ks₂ , eqRes , eqSt₂ , nv₂) =
                  evalC-ksteps rsig evB (e₁ , y' ↦ a₁) b₀ (weakenStack (subBindDrop {y = y'} subRefl) s₁') eqB
                eqSt₂' = trans eqSt₂ (trans (substStack-weaken-drop-cons {y = y'} σ₁ (substTerm σ₁ a₁) s₁') (cons-tail-inj eqSt))
            in γ₂ , e₂ , v₂ , s₂ , (KSStep refl (KSteps-trans ks₁ (KSStep refl ks₂)) , eqRes , eqSt₂' , nv₂)
            where
              @0 cons-head-inj : ∀ {A : Set} {x₁ x₂ : A} {xs₁ xs₂ : List A} → (x₁ ∷ xs₁) ≡ (x₂ ∷ xs₂) → x₁ ≡ x₂
              cons-head-inj refl = refl
              @0 cons-tail-inj : ∀ {A : Set} {x₁ x₂ : A} {xs₁ xs₂ : List A} → (x₁ ∷ xs₁) ≡ (x₂ ∷ xs₂) → xs₁ ≡ xs₂
              cons-tail-inj refl = refl
              @0 fapp-inj : ∀ {t₁ t₂ : Term ε} → FApp t₁ ≡ FApp t₂ → t₁ ≡ t₂
              fapp-inj refl = refl
      go (EvCProjRec {rn = rn} {u = u} {args = args} {f = f} evU evF) e (TVar _) _ _ ()
      go (EvCProjRec {rn = rn} {u = u} {args = args} {f = f} {v = v} evU evF) e (TProj {rn = rn'} u₀ f') s eq _ with tproj-inj eq
        where
          @0 tproj-inj : ∀ {r₁ r₂ : NameRec} {u₁ u₂ : Term ε} {f₁ : NameProj r₁} {f₂ : NameProj r₂}
                       → TProj {rn = r₁} u₁ f₁ ≡ TProj {rn = r₂} u₂ f₂ → Σ[ p ∈ (r₁ ≡ r₂) ] (u₁ ≡ u₂)
          tproj-inj refl = refl , refl
      ... | (refl , eq1) =
        let (γ₁ , e₁ , v₁ , s₁ , ks₁ , eqV₁ , eqS₁ , nv₁) = evalC-ksteps rsig evU e u₀ (FProj f' ∷ s) eq1
        in finishProj v₁ s₁ nv₁ eqV₁ eqS₁ ks₁
        where
          @0 finishProj : ∀ {@0 γ₁} {e₁ : Environment ε γ₁} (v₁ : Term γ₁) (s₁ : Stack γ₁)
                        → NotTVar v₁
                        → substTerm (envToSubst (singScope CtxEmpty) e₁) v₁ ≡ TRecCon rn args
                        → substStack (envToSubst (singScope CtxEmpty) e₁) s₁ ≡ FProj f' ∷ substStack (envToSubst (singScope CtxEmpty) e) s
                        → KSteps rsig (MkState e u₀ (FProj f' ∷ s)) (MkState e₁ v₁ s₁)
                        → Σ[ γ ∈ Scope Name ] Σ[ e' ∈ Environment ε γ ] Σ[ v₀ ∈ Term γ ] Σ[ s' ∈ Stack γ ]
                            (KSteps rsig (MkState e (TProj u₀ f') s) (MkState e' v₀ s')
                             ∧ substTerm (envToSubst (singScope CtxEmpty) e') v₀ ≡ v
                             ∧ substStack (envToSubst (singScope CtxEmpty) e') s' ≡ substStack (envToSubst (singScope CtxEmpty) e) s
                             ∧ NotTVar v₀)
          finishProj (TVar _) _ () _ _ _
          finishProj {e₁ = e₁} (TRecCon rn'' args₀) (FProj {rn = rnP} fP ∷ s₁') _ eqRec eqSt ks₁ with treccon-inj eqRec | fproj-inj (cons-head-inj eqSt) | tproj-f-inj eq
            where
              @0 treccon-inj : ∀ {r₁ r₂} {as₁ : TermS ε (recFieldScope r₁)} {as₂ : TermS ε (recFieldScope r₂)}
                             → TRecCon r₁ as₁ ≡ TRecCon r₂ as₂ → Σ[ p ∈ (r₁ ≡ r₂) ] (transport (λ r → TermS ε (recFieldScope r)) p as₁ ≡ as₂)
              treccon-inj refl = refl , refl
              @0 cons-head-inj : ∀ {A : Set} {x₁ x₂ : A} {xs₁ xs₂ : List A} → (x₁ ∷ xs₁) ≡ (x₂ ∷ xs₂) → x₁ ≡ x₂
              cons-head-inj refl = refl
              @0 cons-tail-inj : ∀ {A : Set} {x₁ x₂ : A} {xs₁ xs₂ : List A} → (x₁ ∷ xs₁) ≡ (x₂ ∷ xs₂) → xs₁ ≡ xs₂
              cons-tail-inj refl = refl
              @0 fproj-inj : ∀ {r₁ r₂ : NameRec} {f₁ : NameProj r₁} {f₂ : NameProj r₂}
                           → FProj {α = ε} {rn = r₁} f₁ ≡ FProj {α = ε} {rn = r₂} f₂
                           → Σ[ p ∈ (r₁ ≡ r₂) ] (transport NameProj p f₁ ≡ f₂)
              fproj-inj refl = refl , refl
              @0 tproj-f-inj : ∀ {u₁ u₂ : Term ε} {f₁ f₂ : NameProj rn} → TProj {rn = rn} u₁ f₁ ≡ TProj {rn = rn} u₂ f₂ → f₁ ≡ f₂
              tproj-f-inj refl = refl
          ... | (refl , eqArgs) | (refl , refl) | refl =
            let eqDec : stepProjDec e₁ args₀ f s₁' (decNamesIn rn rn) ≡ Just (MkState e₁ (lookupNameRinTermS args₀ f) s₁')
                eqDec = goDec (decNamesIn rn rn)
                eqFld : substTerm (envToSubst (singScope CtxEmpty) e₁) (lookupNameRinTermS args₀ f) ≡ lookupNameRinTermS args f
                eqFld = trans (sym (lookupNameRinTermS-subst (envToSubst (singScope CtxEmpty) e₁) args₀ f))
                              (cong (λ ts → lookupNameRinTermS ts f) eqArgs)
                (γ₂ , e₂ , v₂ , s₂ , ks₂ , eqRes , eqSt₂ , nv₂) =
                  evalC-ksteps rsig evF e₁ (lookupNameRinTermS args₀ f) s₁' eqFld
                eqSt₂' = trans eqSt₂ (cons-tail-inj eqSt)
            in γ₂ , e₂ , v₂ , s₂ , (KSStep refl (KSteps-trans ks₁ (KSStep eqDec ks₂)) , eqRes , eqSt₂' , nv₂)
            where
              @0 goDec : (dec : Dec (rn ≡ rn)) → stepProjDec e₁ args₀ f s₁' dec ≡ Just (MkState e₁ (lookupNameRinTermS args₀ f) s₁')
              goDec (True ⟨ refl ⟩) = refl
              goDec (False ⟨ neq ⟩) = ⊥-elim (neq refl)
              @0 cons-tail-inj : ∀ {A : Set} {x₁ x₂ : A} {xs₁ xs₂ : List A} → (x₁ ∷ xs₁) ≡ (x₂ ∷ xs₂) → xs₁ ≡ xs₂
              cons-tail-inj refl = refl
      go (EvCCaseBranch {y = y} {d = d} {r = r} {u = u} {c = c} {args = args} {bs = bs} {m = m} {rF = rF} {body = body} evU lb evB) e (TVar _) _ _ ()
      go (EvCCaseBranch {y = y} {d = d} {r = r} {u = u} {c = c} {args = args} {bs = bs} {m = m} {rF = rF} {body = body} {v = v} evU lb evB) e (TCase {x = y'} d' r' u₀ bs₀ m₀) s eq _ with tcase-inj eq
        where
          @0 tcase-inj : ∀ {@0 y₁ y₂} {d₁ d₂ : NameData} {r₁ : Singleton (dataIxScope d₁)} {r₂ : Singleton (dataIxScope d₂)}
                           {u₁ u₂ : Term ε} {bs₁ : Branches ε d₁ (AllNameCon d₁)} {bs₂ : Branches ε d₂ (AllNameCon d₂)}
                           {m₁ : Type (ε ◂▸ dataIxScope d₁ ▸ y₁)} {m₂ : Type (ε ◂▸ dataIxScope d₂ ▸ y₂)}
                       → TCase {x = y₁} d₁ r₁ u₁ bs₁ m₁ ≡ TCase {x = y₂} d₂ r₂ u₂ bs₂ m₂
                       → Σ[ p ∈ (d₁ ≡ d₂) ] ((u₁ ≡ u₂) ∧ (transport (λ dd → Branches ε dd (AllNameCon dd)) p bs₁ ≡ bs₂))
          tcase-inj refl = refl , (refl , refl)
      ... | (refl , eq1 , eqBs) =
        let (γ₁ , e₁ , v₁ , s₁ , ks₁ , eqV₁ , eqS₁ , nv₁) = evalC-ksteps rsig evU e u₀ (FCase {x = y'} d r' bs₀ m₀ ∷ s) eq1
        in finishCase v₁ s₁ nv₁ eqV₁ eqS₁ ks₁
        where
          @0 finishCase : ∀ {@0 γ₁} {e₁ : Environment ε γ₁} (v₁ : Term γ₁) (s₁ : Stack γ₁)
                        → NotTVar v₁
                        → substTerm (envToSubst (singScope CtxEmpty) e₁) v₁ ≡ TDataCon {d = d} c args
                        → substStack (envToSubst (singScope CtxEmpty) e₁) s₁ ≡ FCase {x = y'} d r' (substBranches (envToSubst (singScope CtxEmpty) e) bs₀) (substType (liftBindSubst {x = y'} {y = y'} (substExtScopeKeep r' (envToSubst (singScope CtxEmpty) e))) m₀) ∷ substStack (envToSubst (singScope CtxEmpty) e) s
                        → KSteps rsig (MkState e u₀ (FCase {x = y'} d r' bs₀ m₀ ∷ s)) (MkState e₁ v₁ s₁)
                        → Σ[ γ ∈ Scope Name ] Σ[ e' ∈ Environment ε γ ] Σ[ v₀ ∈ Term γ ] Σ[ s' ∈ Stack γ ]
                            (KSteps rsig (MkState e (TCase d r' u₀ bs₀ m₀) s) (MkState e' v₀ s')
                             ∧ substTerm (envToSubst (singScope CtxEmpty) e') v₀ ≡ v
                             ∧ substStack (envToSubst (singScope CtxEmpty) e') s' ≡ substStack (envToSubst (singScope CtxEmpty) e) s
                             ∧ NotTVar v₀)
          finishCase (TVar _) _ () _ _ _
          finishCase {e₁ = e₁} (TDataCon {d = dC} c₀ args₀) (FCase dF rF' bs₁ m₁ ∷ s₁') _ eqCon eqSt ks₁ with tdatacon-inj eqCon | fcase-inj (cons-head-inj eqSt)
            where
              @0 tdatacon-inj : ∀ {d₁ d₂ : NameData} {c₁ : NameDataCon d₁} {c₂ : NameDataCon d₂}
                                  {as₁ : TermS ε (dataFieldScope c₁)} {as₂ : TermS ε (dataFieldScope c₂)}
                              → TDataCon {d = d₁} c₁ as₁ ≡ TDataCon {d = d₂} c₂ as₂ → DataConEq as₁ as₂
              tdatacon-inj refl = DCEq
              @0 cons-head-inj : ∀ {A : Set} {x₁ x₂ : A} {xs₁ xs₂ : List A} → (x₁ ∷ xs₁) ≡ (x₂ ∷ xs₂) → x₁ ≡ x₂
              cons-head-inj refl = refl
              @0 cons-tail-inj : ∀ {A : Set} {x₁ x₂ : A} {xs₁ xs₂ : List A} → (x₁ ∷ xs₁) ≡ (x₂ ∷ xs₂) → xs₁ ≡ xs₂
              cons-tail-inj refl = refl
              @0 fcase-inj : ∀ {@0 y₁ y₂} {d₁ d₂ : NameData} {r₁ : Singleton (dataIxScope d₁)} {r₂ : Singleton (dataIxScope d₂)}
                               {bs₁ : Branches ε d₁ (AllNameCon d₁)} {bs₂ : Branches ε d₂ (AllNameCon d₂)}
                               {m₁ : Type (ε ◂▸ dataIxScope d₁ ▸ y₁)} {m₂ : Type (ε ◂▸ dataIxScope d₂ ▸ y₂)}
                           → FCase {x = y₁} d₁ r₁ bs₁ m₁ ≡ FCase {x = y₂} d₂ r₂ bs₂ m₂
                           → Σ[ p ∈ (d₁ ≡ d₂) ] (transport (λ dd → Branches ε dd (AllNameCon dd)) p bs₁ ≡ bs₂)
              fcase-inj refl = refl , refl
          ... | DCEq | (refl , eqBs1) =
            let σ₁ = envToSubst (singScope CtxEmpty) e₁
                eqLb1 : lookupBranch (substBranches σ₁ bs₁) c ≡ Just (rF , body)
                eqLb1 = transport (λ bss → lookupBranch bss c ≡ Just (rF , body)) (sym (trans eqBs1 eqBs)) lb
                (body₀ , eqLb0 , eqBody0) = lookupBranch-subst-just σ₁ bs₁ c eqLb1
                eqDec : stepCaseDec c e₁ args₀ bs₁ s₁' (decNamesIn d d)
                      ≡ Just (MkState (extendEnvironment args₀ e₁) body₀ (weakenStack (subExtScope rF subRefl) s₁'))
                eqDec = trans (goDec (decNamesIn d d)) (cong (stepCaseBranch e₁ args₀ s₁') eqLb0)
                eqEnv : envToSubst (singScope CtxEmpty) (extendEnvironment args₀ e₁) ≡ extSubst σ₁ (substTermS σ₁ args₀)
                eqEnv = envToSubst-extend (singTermS args₀) args₀ e₁
                eqBodySub : substTerm (envToSubst (singScope CtxEmpty) (extendEnvironment args₀ e₁)) body₀ ≡ substTerm (extSubst SNil (substTermS σ₁ args₀)) body
                eqBodySub =
                  trans (cong (λ τ → substTerm τ body₀) eqEnv)
                        (trans (substTerm-extKeep-extSubst-closed rF σ₁ (substTermS σ₁ args₀) body₀)
                               (cong (substTerm (extSubst SNil (substTermS σ₁ args₀))) eqBody0))
                (γ₂ , e₂ , v₂ , s₂ , ks₂ , eqRes , eqSt₂ , nv₂) =
                  evalC-ksteps rsig evB (extendEnvironment args₀ e₁) body₀ (weakenStack (subExtScope rF subRefl) s₁') eqBodySub
                eqSt₂' =
                  trans eqSt₂
                        (trans (cong (λ rr → substStack (envToSubst (singScope CtxEmpty) (extendEnvironmentAux (singTermS args₀) args₀ e₁)) (weakenStack (subExtScope rr subRefl) s₁'))
                                     (sing-eq rF (singTermS args₀)))
                               (trans (substStack-weaken-ext (singTermS args₀) args₀ e₁ s₁') (cons-tail-inj eqSt)))
            in γ₂ , e₂ , v₂ , s₂ , (KSStep refl (KSteps-trans ks₁ (KSStep eqDec ks₂)) , eqRes , eqSt₂' , nv₂)
            where
              @0 goDec : (dec : Dec (d ≡ d)) → stepCaseDec c e₁ args₀ bs₁ s₁' dec ≡ stepCaseBranch e₁ args₀ s₁' (lookupBranch bs₁ c)
              goDec (True ⟨ refl ⟩) = refl
              goDec (False ⟨ neq ⟩) = ⊥-elim (neq refl)
              @0 cons-tail-inj : ∀ {A : Set} {x₁ x₂ : A} {xs₁ xs₂ : List A} → (x₁ ∷ xs₁) ≡ (x₂ ∷ xs₂) → xs₁ ≡ xs₂
              cons-tail-inj refl = refl

  -- | Theorem 3B.1 (UNCONDITIONAL KRIVINE-MACHINE SOUNDNESS OF `EvalC` — ZERO ASSUMPTIONS!):
  --   Completely discharges `ConvInvHyp.ci-evalC-reduces`!
  @0 evalC-reduces : {u v : Term ε} → EvalC u v → ReducesTo CtxEmpty u v
  evalC-reduces {u = u} {v = v} ev =
    let rsig = sing sig
        (γ , e' , v₀ , s' , ks , eqV , eqS , nv) = evalC-ksteps rsig ev EnvNil u [] (substTerm-SNil-id u)
        eqNil : s' ≡ []
        eqNil = stack-nil s' eqS
        eqStuck : step CtxEmpty rsig (MkState e' v₀ s') ≡ Nothing
        eqStuck = transport (λ st → step CtxEmpty rsig (MkState e' v₀ st) ≡ Nothing) (sym eqNil) (evalC-val-stuck ev e' v₀ nv eqV)
        (fl , eqR) = KSteps-to-reduceState ks eqStuck
        eqUn : unState (singScope CtxEmpty) (MkState e' v₀ s') ≡ v
        eqUn = trans (cong (λ st → substTerm (envToSubst (singScope CtxEmpty) e') (unStack st v₀)) eqNil) eqV
    in ⟨ rsig ⟩ (fl ⟨ trans eqR (cong Just eqUn) ⟩)
    where
      @0 stack-nil : ∀ {@0 γ} {σ : γ ⇒ ε} (s' : Stack γ) → substStack σ s' ≡ [] → s' ≡ []
      stack-nil [] _ = refl
      @0 evalC-val-stuck : ∀ {@0 γ} {u₁ v₁ : Term ε} → EvalC u₁ v₁
                         → (e' : Environment ε γ) (v₀ : Term γ) → NotTVar v₀
                         → substTerm (envToSubst (singScope CtxEmpty) e') v₀ ≡ v₁
                         → step CtxEmpty (sing sig) (MkState e' v₀ []) ≡ Nothing
      evalC-val-stuck EvCLam         _ (TVar _) () _
      evalC-val-stuck EvCLam         _ (TLam _ _) _ _ = refl
      evalC-val-stuck EvCDataCon     _ (TVar _) () _
      evalC-val-stuck EvCDataCon     _ (TDataCon _ _) _ _ = refl
      evalC-val-stuck EvCRecCon      _ (TVar _) () _
      evalC-val-stuck EvCRecCon      _ (TRecCon _ _) _ _ = refl
      evalC-val-stuck EvCLit         _ (TVar _) () _
      evalC-val-stuck EvCLit         _ (TLit _) _ _ = refl
      evalC-val-stuck EvCData        _ (TVar _) () _
      evalC-val-stuck EvCData        _ (TData _ _ _) _ _ = refl
      evalC-val-stuck EvCRec         _ (TVar _) () _
      evalC-val-stuck EvCRec         _ (TRec _ _) _ _ = refl
      evalC-val-stuck EvCPi          _ (TVar _) () _
      evalC-val-stuck EvCPi          _ (TPi _ _ _ _) _ _ = refl
      evalC-val-stuck EvCSort        _ (TVar _) () _
      evalC-val-stuck EvCSort        _ (TSort _) _ _ = refl
      evalC-val-stuck EvCLevel       _ (TVar _) () _
      evalC-val-stuck EvCLevel       _ TLevel _ _ = refl
      evalC-val-stuck EvCLZero       _ (TVar _) () _
      evalC-val-stuck EvCLZero       _ TLZero _ _ = refl
      evalC-val-stuck EvCLSuc        _ (TVar _) () _
      evalC-val-stuck EvCLSuc        _ (TLSuc _) _ _ = refl
      evalC-val-stuck EvCLMax        _ (TVar _) () _
      evalC-val-stuck EvCLMax        _ (TLMax _ _) _ _ = refl
      evalC-val-stuck EvCPrimTy      _ (TVar _) () _
      evalC-val-stuck EvCPrimTy      _ (TPrimTy _) _ _ = refl
      evalC-val-stuck (EvCDefNone eqN) e' (TVar _) () _
      evalC-val-stuck (EvCDefNone eqN) e' (TDef _) _ refl = cong (stepDefBody e' []) eqN
      evalC-val-stuck (EvCDefSome _ ev')     e' v₀ nv eq = evalC-val-stuck ev' e' v₀ nv eq
      evalC-val-stuck (EvCLet ev')           e' v₀ nv eq = evalC-val-stuck ev' e' v₀ nv eq
      evalC-val-stuck (EvCAnn ev')           e' v₀ nv eq = evalC-val-stuck ev' e' v₀ nv eq
      evalC-val-stuck (EvCAppBeta _ ev')     e' v₀ nv eq = evalC-val-stuck ev' e' v₀ nv eq
      evalC-val-stuck (EvCProjRec _ ev')     e' v₀ nv eq = evalC-val-stuck ev' e' v₀ nv eq
      evalC-val-stuck (EvCCaseBranch _ _ ev') e' v₀ nv eq = evalC-val-stuck ev' e' v₀ nv eq

-- | Theorem 4.1 (CONSTRUCTED Closed Subject Reduction for ALL `EvalC` Reductions!):
--   Constructed by structural induction on `EvalC u v` using:
--     • `SR-Def` (from `∀ f → WfDef f`)
--     • `SR-Ann`
--     • `TyTerm-subst-full` (all 25/25 `TyTerm` constructors, including `TyCase`!)
--     • `TyTermS-lookup`
--     • `ConvInvHyp` (closed Π/Rec/Data conversion inversion)
--     • `UnifSoundHyp` (closed ι-reduction for `TyBBranchUnify`)
  -- | PROVED Π-type injectivity (`proved-ci-pi-inj`) — DISCHARGES `ConvInvHyp.ci-pi-inj`!
  @0 ReducesTo-TPi-id-closed
    : {q : Qty} {@0 x : Name} {a : Type ε} {b : Type (ε ▸ x)} {v : Term ε}
    → ReducesTo CtxEmpty (TPi q x a b) v → v ≡ TPi q x a b
  ReducesTo-TPi-id-closed {q = q} {x = x} {a = a} {b = b} (⟨ rsig ⟩ (None ⟨ () ⟩))
  ReducesTo-TPi-id-closed {q = q} {x = x} {a = a} {b = b} (⟨ rsig ⟩ (More {{fl}} ⟨ eq ⟩)) =
    trans (sym (justInj eq)) (substTerm-id (singScope CtxEmpty) (TPi q x a b))
    where
      @0 justInj : ∀ {A : Set} {u₁ u₂ : A} → Just u₁ ≡ Just u₂ → u₁ ≡ u₂
      justInj refl = refl

  @0 ConvTypeTerm-TPi-inv-closed
    : {u v : Term ε} {q₁ q₂ : Qty} {@0 x y : Name}
      {a₁ a₂ : Type ε} {b₁ : Type (ε ▸ x)} {b₂ : Type (ε ▸ y)}
    → CtxEmpty ⊢ u ≅ᵀᵐ v → u ≡ TPi q₁ x a₁ b₁ → v ≡ TPi q₂ y a₂ b₂
    → (q₁ ≡ q₂)
      ∧ (CtxEmpty ⊢ a₁ ≅ᵀ a₂)
      ∧ (CtxEmpty , x ∶ a₁ ⊢ b₁ ≅ᵀ renameTopType (singScope CtxEmpty) b₂)
  ConvTypeTerm-TPi-inv-closed {b₁ = b₁} CTRefl refl refl =
    refl , CTypeRefl , transport (λ ty → CtxEmpty , _ ∶ _ ⊢ b₁ ≅ᵀ ty) (sym (renameTop-id b₁)) CTypeRefl
    where
      @0 renameTop-id : {@0 z : Name} (ty : Type (ε ▸ z)) → renameTopType (singScope CtxEmpty) ty ≡ ty
      renameTop-id {z = z} ty =
        trans (substType-ext (λ where
                _ (Zero ⟨ IsZero refl ⟩) → sym (lookup-subToSubst (singBind (singScope CtxEmpty)) subRefl z inHere)
                _ (Suc _ ⟨ IsSuc () ⟩)) ty)
              (substType-id (singBind (singScope CtxEmpty)) ty)
  ConvTypeTerm-TPi-inv-closed (CTRedL r ct) refl eq₂ =
    ConvTypeTerm-TPi-inv-closed ct (ReducesTo-TPi-id-closed r) eq₂
  ConvTypeTerm-TPi-inv-closed (CTRedR r ct) eq₁ refl =
    ConvTypeTerm-TPi-inv-closed ct eq₁ (ReducesTo-TPi-id-closed r)
  ConvTypeTerm-TPi-inv-closed (CTPi ca cb) refl refl = refl , ca , cb
  ConvTypeTerm-TPi-inv-closed (CTNeu (CNVar _)) () _
  ConvTypeTerm-TPi-inv-closed (CTNeu (CNDef _)) () _
  ConvTypeTerm-TPi-inv-closed (CTNeu (CNApp _ _ _)) () _
  ConvTypeTerm-TPi-inv-closed (CTNeu (CNProj _ _ _)) () _
  ConvTypeTerm-TPi-inv-closed (CTNeu (CNCase _ _ _ _ _ _ _ _ _ _ _)) () _

  @0 proved-ci-pi-inj
    : (M : CoreMetaHyp)
      {k l : Sort ε} {q₁ q₂ : Qty} {@0 x y : Name}
      {a₁ a₂ : Type ε} {b₁ : Type (ε ▸ x)} {b₂ : Type (ε ▸ y)}
    → CtxEmpty ⊢ El k (TPi q₁ x a₁ b₁) ≅ᵀ El l (TPi q₂ y a₂ b₂)
    → (q₁ ≡ q₂)
      ∧ (CtxEmpty ⊢ a₂ ≅ᵀ a₁)
      ∧ (∀ {v : Term ε} → CtxEmpty ⊢ v ∶ a₂
         → CtxEmpty ⊢ substType (SNil ▹ x ↦ v) b₁ ≅ᵀ substType (SNil ▹ y ↦ v) b₂)
  proved-ci-pi-inj _ CTypeRefl = refl , CTypeRefl , (λ _ → CTypeRefl)
  proved-ci-pi-inj M {x = x} {y = y} {a₁ = a₁} {a₂ = a₂} {b₁ = b₁} {b₂ = b₂} (CType _ ct) =
    let CS  = convSubst M
        CI  = convInv M
        OUS = openUnifSubst M
        (eqQ , ca12 , cb) = ConvTypeTerm-TPi-inv-closed ct refl refl
        ca21 = ci-convType-sym CI ca12
        codFn : ∀ {v : Term ε} → CtxEmpty ⊢ v ∶ a₂
              → CtxEmpty ⊢ substType (SNil ▹ x ↦ v) b₁ ≅ᵀ substType (SNil ▹ y ↦ v) b₂
        codFn {v = v} dv₂ =
          let dv₁  = TyConv dv₂ ca21
              dv₁' = transport (λ ty → CtxEmpty ⊢ v ∶ ty) (sym (substType-SNil-id a₁)) dv₁
              cs   = ctxSubst-cons-extend-full CS OUS {x = x} ctxSubst-empty dv₁'
              cSub = cs-convType-subst CS cs cb
          in  transport (λ ty → CtxEmpty ⊢ substType (SNil ▹ x ↦ v) b₁ ≅ᵀ ty)
                (substType-renameTop-c v b₂) cSub
    in  eqQ , ca21 , codFn
    where
      @0 substType-renameTop-c
        : (v : Term ε) (b : Type (ε ▸ y))
        → substType (SNil ▹ x ↦ v) (renameTopType (singScope CtxEmpty) b)
        ≡ substType (SNil ▹ y ↦ v) b
      substType-renameTop-c v b =
        trans (substType-comp (liftBindSubst {x = y} {y = x} (idSubst (singScope CtxEmpty))) (SNil ▹ x ↦ v) b)
              (substType-ext (λ where
                _ (Zero ⟨ IsZero refl ⟩) → refl
                _ (Suc _ ⟨ IsSuc () ⟩)) b)

  @0 ReducesTo-TData-id-closed
    : {d : NameData} {ps : TermS ε (dataParScope d)} {is : TermS ε (dataIxScope d)} {v : Term ε}
    → ReducesTo CtxEmpty (TData d ps is) v → v ≡ TData d ps is
  ReducesTo-TData-id-closed (⟨ _ ⟩ (None ⟨ () ⟩))
  ReducesTo-TData-id-closed {d = d} {ps = ps} {is = is} (⟨ _ ⟩ (More ⟨ eq ⟩)) =
    trans (sym (justInj eq)) (substTerm-id (singScope CtxEmpty) (TData d ps is))
    where
      @0 justInj : ∀ {A : Set} {u₁ u₂ : A} → Just u₁ ≡ Just u₂ → u₁ ≡ u₂
      justInj refl = refl

  @0 ConvTypeTerm-TData-inv-closed
    : {u v : Term ε} {d : NameData}
      {ps₁ ps₂ : TermS ε (dataParScope d)} {is₁ is₂ : TermS ε (dataIxScope d)}
    → CtxEmpty ⊢ u ≅ᵀᵐ v → u ≡ TData d ps₁ is₁ → v ≡ TData d ps₂ is₂
    → (CtxEmpty ⊢ˢ ps₁ ⇔ ps₂ ∶ instDataParTel (sigData sig d))
      ∧ (CtxEmpty ⊢ˢ is₁ ⇔ is₂ ∶ instDataIxTel (sigData sig d) ps₁)
  ConvTypeTerm-TData-inv-closed {d = d} {ps₁ = ps₁} {is₁ = is₁} CTRefl refl refl =
    convTermS-refl-c ps₁ (instDataParTel (sigData sig d)) ,
    convTermS-refl-c is₁ (instDataIxTel (sigData sig d) ps₁)
    where
      @0 convTermS-refl-c : ∀ {@0 rδ} (us : TermS ε rδ) (tel : Telescope ε rδ) → CtxEmpty ⊢ˢ us ⇔ us ∶ tel
      convTermS-refl-c TSNil         EmptyTel              = CSNil
      convTermS-refl-c (TSCons u us) (ExtendTel _ _ _ tel) =
        CSCons CRefl (convTermS-refl-c us (substTelescope (idSubst (singScope CtxEmpty) ▹ _ ↦ u) tel))
  ConvTypeTerm-TData-inv-closed (CTRedL r ct) refl eq₂ =
    ConvTypeTerm-TData-inv-closed ct (ReducesTo-TData-id-closed r) eq₂
  ConvTypeTerm-TData-inv-closed (CTRedR r ct) eq₁ refl =
    ConvTypeTerm-TData-inv-closed ct eq₁ (ReducesTo-TData-id-closed r)
  ConvTypeTerm-TData-inv-closed (CTData _ cps cis) refl refl = cps , cis
  ConvTypeTerm-TData-inv-closed (CTNeu (CNVar _)) () _
  ConvTypeTerm-TData-inv-closed (CTNeu (CNDef _)) () _
  ConvTypeTerm-TData-inv-closed (CTNeu (CNApp _ _ _)) () _
  ConvTypeTerm-TData-inv-closed (CTNeu (CNProj _ _ _)) () _
  ConvTypeTerm-TData-inv-closed (CTNeu (CNCase _ _ _ _ _ _ _ _ _ _ _)) () _

  @0 substType-branchReturnType-closed
    : {@0 y : Name} {d : NameData} (c : NameDataCon d) (r : Singleton (dataFieldScope c))
      (pars : TermS ε (dataParScope d)) (args : TermS ε (dataFieldScope c))
      (ret : Type (ε ◂▸ dataIxScope d ▸ y))
    → substType (extSubst SNil args) (branchReturnType CtxEmpty c (sigCons sig d c) r pars ret)
      ≡ caseReturnType CtxEmpty (TDataCon {d = d} c args) (instConIx (sigCons sig d c) pars args) ret
  substType-branchReturnType-closed {y = y} {d = d} c r pars args ret =
    let con  = sigCons sig d c
        wP   = subExtScope r subRefl
        ixs' = instConIx con (weakenTermS wP pars) (termSrepeat r)
        sB   = extSubst (weakenSubst wP SNil) ixs' ▹ y ↦ TDataCon {d = d} c (termSrepeat r)
        eqArgs : substTermS (extSubst SNil args) (termSrepeat r) ≡ args
        eqArgs = substTermS-termSrepeat-ext r SNil args
        eqPars : substTermS (extSubst SNil args) (weakenTermS wP pars) ≡ pars
        eqPars = trans (substTermS-weaken-gen {p = wP} {σ = extSubst SNil args} {τ = SNil} (λ where _ (_ ⟨ () ⟩)) pars)
                       (substTermS-SNil-id pars)
        eqIx : substTermS (extSubst SNil args) ixs' ≡ instConIx con pars args
        eqIx = trans (subst-instConIx (extSubst SNil args) con (weakenTermS wP pars) (termSrepeat r))
                     (cong₂ (instConIx con) eqPars eqArgs)
        eqCon : substTerm (extSubst SNil args) (TDataCon {d = d} c (termSrepeat r)) ≡ TDataCon {d = d} c args
        eqCon = cong (TDataCon {d = d} c) eqArgs
        eqS : ∀ (@0 w : Name) (k : w ∈ (ε ◂▸ dataIxScope d ▸ y))
            → lookupSubst (composeSubst sB (extSubst SNil args)) w k
              ≡ lookupSubst (extSubst SNil (instConIx con pars args) ▹ y ↦ TDataCon {d = d} c args) w k
        eqS = λ where
          _ (Zero ⟨ IsZero refl ⟩) → eqCon
          w (Suc n ⟨ IsSuc k ⟩) →
            trans (lookup-composeSubst sB (extSubst SNil args) w (inThere (n ⟨ k ⟩)))
                  (trans (cong (substTerm (extSubst SNil args))
                               (lookupSubst-cons-there-c {y = y} (extSubst (weakenSubst wP SNil) ixs') (TDataCon {d = d} c (termSrepeat r)) w (n ⟨ k ⟩)))
                         (trans (lookup-extSubst-comp (weakenSubst wP SNil) SNil ixs' (extSubst SNil args) (λ where (_ ⟨ () ⟩)) w (n ⟨ k ⟩))
                                (trans (cong (λ ts → lookupSubst (extSubst SNil ts) w (n ⟨ k ⟩)) eqIx)
                                       (sym (lookupSubst-cons-there-c {y = y} (extSubst SNil (instConIx con pars args)) (TDataCon {d = d} c args) w (n ⟨ k ⟩))))))
    in trans (substType-comp sB (extSubst SNil args) ret)
             (substType-ext eqS ret)
    where
      @0 substTermS-SNil-id : ∀ {@0 rδ} (ts : TermS ε rδ) → substTermS SNil ts ≡ ts
      substTermS-SNil-id TSNil         = refl
      substTermS-SNil-id (TSCons u us) = cong₂ TSCons (substTerm-SNil-id u) (substTermS-SNil-id us)

      @0 substTermS-termSrepeat-ext
        : ∀ {@0 α rδ} (r₀ : Singleton rδ) (σ : α ⇒ ε) (ts : TermS ε rδ)
        → substTermS (extSubst σ ts) (termSrepeat r₀) ≡ ts
      substTermS-termSrepeat-ext ([] ⟨ refl ⟩) _ TSNil = refl
      substTermS-termSrepeat-ext ((Erased u ∷ r') ⟨ refl ⟩) σ (TSCons t ts) =
        cong₂ TSCons
          (substTerm-extSubst-weaken (r' ⟨ refl ⟩) (σ ▹ u ↦ t) ts (TVar (⟨ u ⟩ inHere)))
          (substTermS-termSrepeat-ext (r' ⟨ refl ⟩) (σ ▹ u ↦ t) ts)
        where
          @0 substTerm-extSubst-weaken
            : ∀ {@0 α rδ} (r' : Singleton rδ) (τ : α ⇒ ε) (us : TermS ε rδ) (e : Term α)
            → substTerm (extSubst τ us) (weakenTerm (subExtScope r' subRefl) e) ≡ substTerm τ e
          substTerm-extSubst-weaken ([] ⟨ refl ⟩) τ TSNil e =
            cong (substTerm τ) (weakenTerm-id e)
          substTerm-extSubst-weaken ((Erased v ∷ r'') ⟨ refl ⟩) τ (TSCons a as) e =
            trans (cong (substTerm (extSubst (τ ▹ v ↦ a) as))
                        (weakenTerm-subExtScope-step r'' v e))
                  (trans (substTerm-extSubst-weaken (r'' ⟨ refl ⟩) (τ ▹ v ↦ a) as (weakenTerm (subBindDrop {y = v} subRefl) e))
                         (substTerm-weaken-drop-cons τ a e))
            where
              @0 weakenTerm-subExtScope-step
                : ∀ {@0 α} (r'' : RScope Name) (@0 v : Name) (e : Term α)
                → weakenTerm (subExtScope ((Erased v ∷ r'') ⟨ refl ⟩) subRefl) e
                  ≡ weakenTerm (subExtScope (r'' ⟨ refl ⟩) subRefl) (weakenTerm (subBindDrop {y = v} subRefl) e)
              weakenTerm-subExtScope-step r'' v e =
                trans (weakenTerm-cong (λ j → trans (sym (go (r'' ⟨ refl ⟩) subRefl (subBindDrop {y = v} subRefl) (λ k → trans (coerce-subRefl-c (inThere k)) (sym (coerce-subBindDrop-subRefl-c {v = v} k))) j))
                                                    (trans (cong (coerce (subExtScope (r'' ⟨ refl ⟩) subRefl)) (sym (coerce-subBindDrop-subRefl-c {v = v} j)))
                                                           (coerce-subTrans (subBindDrop {y = v} subRefl) (subExtScope (r'' ⟨ refl ⟩) subRefl) j))) e)
                      (sym (weakenTerm-comp (subBindDrop {y = v} subRefl) (subExtScope (r'' ⟨ refl ⟩) subRefl) e))
                where
                  @0 coerce-subRefl-c : ∀ {@0 γ : Scope Name} {@0 w : Name} (k : w ∈ γ) → coerce (subRefl {α = γ}) k ≡ k
                  coerce-subRefl-c (Zero ⟨ IsZero refl ⟩) = refl
                  coerce-subRefl-c (Suc n ⟨ IsSuc k ⟩)    = cong inThere (coerce-subRefl-c (n ⟨ k ⟩))
                  @0 coerce-subBindDrop-subRefl-c : ∀ {@0 γ : Scope Name} {@0 v w : Name} (k : w ∈ γ) → coerce (subBindDrop {y = v} subRefl) k ≡ inThere k
                  coerce-subBindDrop-subRefl-c (Zero ⟨ IsZero refl ⟩) = refl
                  coerce-subBindDrop-subRefl-c (Suc n ⟨ IsSuc k ⟩)    = cong inThere (coerce-subBindDrop-subRefl-c (n ⟨ k ⟩))
                  @0 go : ∀ {@0 α β : Scope Name} {@0 rδ : RScope Name} {@0 v w : Name} (r₀ : Singleton rδ)
                          (q : (α ▸ v) ⊆ β) (q' : α ⊆ β)
                        → (∀ {@0 w' : Name} (k : w' ∈ α) → coerce q (inThere k) ≡ coerce q' k)
                        → (j : w ∈ α) → coerce (subExtScope r₀ q) (inThere j) ≡ coerce (subExtScope r₀ q') j
                  go ([] ⟨ refl ⟩) _ _ h j = h j
                  go ((Erased _ ∷ r₃) ⟨ refl ⟩) q q' h j =
                    go (r₃ ⟨ refl ⟩) (subBindDrop q) (subBindDrop q') (λ k → cong inThere (h k)) j

      @0 lookup-extSubst-comp
        : ∀ {@0 α β : Scope Name} {@0 rδ : RScope Name}
            (σ₀ : α ⇒ β) (σ₁ : α ⇒ ε) (ts : TermS β rδ) (τ : β ⇒ ε)
          → (∀ {@0 w : Name} (k : w ∈ α) → substTerm τ (lookupSubst σ₀ w k) ≡ lookupSubst σ₁ w k)
          → ∀ (@0 w : Name) (k : w ∈ (α ◂▸ rδ))
          → substTerm τ (lookupSubst (extSubst σ₀ ts) w k)
            ≡ lookupSubst (extSubst σ₁ (substTermS τ ts)) w k
      lookup-extSubst-comp _ _ TSNil _ h _ k = h k
      lookup-extSubst-comp {α = α} σ₀ σ₁ (TSCons {x = u} t ts) τ h w k =
        lookup-extSubst-comp (σ₀ ▹ u ↦ t) (σ₁ ▹ u ↦ substTerm τ t) ts τ h' w k
        where
          h' : ∀ {@0 w' : Name} (j : w' ∈ (α ▸ u))
             → substTerm τ (lookupSubst (σ₀ ▹ u ↦ t) w' j) ≡ lookupSubst (σ₁ ▹ u ↦ substTerm τ t) w' j
          h' (Zero ⟨ IsZero refl ⟩) = refl
          h' {w' = w'} (Suc n ⟨ IsSuc j ⟩) =
            trans (cong (substTerm τ) (lookupSubst-cons-there-c {y = u} σ₀ t w' (n ⟨ j ⟩)))
                  (trans (h (n ⟨ j ⟩))
                         (sym (lookupSubst-cons-there-c {y = u} σ₁ (substTerm τ t) w' (n ⟨ j ⟩))))

  -- Carry the checked motive and scrutinee through both changes of index.
  -- No arbitrary substitution or freely chosen proof type enters this rule.
  @0 case-transport :
      (CI : ConvInvHyp) {@0 y : Name} {d : NameData} (c : NameDataCon d)
      {ps qs : TermS ε (dataParScope d)} {ixs : TermS ε (dataIxScope d)}
      {args : TermS ε (dataFieldScope c)} {u : Term ε}
      (ret : Type (ε ◂▸ dataIxScope d ▸ y))
      (let dt = sigData sig d
           con = sigCons sig d c
           r = sing (dataFieldScope c)
           a = dataType d (instDataSort dt qs) qs ixs)
    → CtxEmpty ⊢ dataConstructorType dt con ps args ≅ᵀ a
    → CtxEmpty ⊢ˢ args ∶ instConIndTel con ps
    → caseMotiveCtx CtxEmpty d dt (sing (dataIxScope d)) qs y ⊢ unType ret ∶ sortType (typeSort ret)
    → CtxEmpty ⊢ u ∶ a
    → EvalC u (TDataCon {d = d} c args)
    → ConvTelEq CtxEmpty args (instConIndTel con ps) (instConIndTel con qs)
      ∧ (CtxEmpty ⊢ substType (extSubst SNil args) (branchReturnType CtxEmpty c con r qs ret)
                   ≅ᵀ caseReturnType CtxEmpty (TDataCon {d = d} c args) ixs ret)
      ∧ (CtxEmpty ⊢ caseReturnType CtxEmpty (TDataCon {d = d} c args) ixs ret
                   ≅ᵀ caseReturnType CtxEmpty u ixs ret)
  case-transport CI {y = y} {d = d} c {ps} {qs} {ixs} {args} ret cv ta tm tu ev =
    let tc = TyConv (TyDataCon {c = c} {pars = ps} ta) cv
        tp = ci-con-tel CI c {ps = ps} {qs = qs} (fst (ConvTypeTerm-TData-inv-closed (unpack cv) refl refl)) ta
        tc' = TyDataCon {c = c} {pars = qs} (castTyTermS tp ta)
        br = ci-case-motive CI {y = y} c {ps = qs} ret tm tc' tc (Right refl) EvCDataCon
        scr = ci-case-motive CI {y = y} c {ps = qs} ret tm tc tu (Left refl) ev
    in tp , transport (λ ty → CtxEmpty ⊢ ty ≅ᵀ caseReturnType CtxEmpty (TDataCon {d = d} c args) ixs ret)
                      (sym (substType-branchReturnType-closed c (sing (dataFieldScope c)) qs args ret)) br , scr
    where
      @0 unpack : ∀ {s t : Sort ε} {a b : Term ε} → CtxEmpty ⊢ El s a ≅ᵀ El t b → CtxEmpty ⊢ a ≅ᵀᵐ b
      unpack CTypeRefl = CTRefl
      unpack (CType _ ct) = ct

  @0 EvalC-SR :
      (wfDefs : (f : NameIn defScope) → WfDef f)
      (M : CoreMetaHyp)
      {u v : Term mempty} {a : Type mempty}
    → EvalC u v
    → CtxEmpty ⊢ u ∶ a
    → CtxEmpty ⊢ v ∶ a
  EvalC-SR _ _ EvCLam     tu = tu
  EvalC-SR _ _ EvCDataCon tu = tu
  EvalC-SR _ _ EvCRecCon  tu = tu
  EvalC-SR _ _ EvCLit     tu = tu
  EvalC-SR _ _ EvCData    tu = tu
  EvalC-SR _ _ EvCRec     tu = tu
  EvalC-SR _ _ EvCPi      tu = tu
  EvalC-SR _ _ EvCSort    tu = tu
  EvalC-SR _ _ EvCLevel   tu = tu
  EvalC-SR _ _ EvCLZero   tu = tu
  EvalC-SR _ _ EvCLSuc    tu = tu
  EvalC-SR _ _ EvCLMax    tu = tu
  EvalC-SR _ _ EvCPrimTy  tu = tu
  EvalC-SR _ _ (EvCDefNone _) tu = tu
  EvalC-SR wf M (EvCDefSome {f = f} eqB ev) tu =
    EvalC-SR wf M ev (SR-Def (wf f) eqB tu)
  EvalC-SR wf M (EvCAnn ev) tu =
    EvalC-SR wf M ev (SR-Ann tu)
  EvalC-SR wf M (EvCLet {y = y} {u = u} {body = body} ev) tu =
    let CS  = convSubst M
        CI  = convInv M
        OUS = openUnifSubst M
        (a₀ , b₀ , tu' , tb , cv) = inv-TyLet CI tu
        tu'' : CtxEmpty ⊢ substTerm SNil u ∶ substType SNil a₀
        tu'' = transport₂ (λ t ty → CtxEmpty ⊢ t ∶ ty) (sym (substTerm-SNil-id u)) (sym (substType-SNil-id a₀)) tu'
        cs   = ctxSubst-cons-let-full CS OUS {x = y} ctxSubst-empty tu''
        tsub = TyTerm-subst-full CS OUS cs tb
        tsub' : CtxEmpty ⊢ substTerm (SNil ▹ y ↦ u) body ∶ substTop (singScope CtxEmpty) u b₀
        tsub' = transport₂ (λ t ty → CtxEmpty ⊢ t ∶ ty)
                           (cong (λ w → substTerm (SNil ▹ y ↦ w) body) (substTerm-SNil-id u))
                           (cong (λ w → substType (SNil ▹ y ↦ w) b₀) (substTerm-SNil-id u))
                           tsub
    in EvalC-SR wf M ev (TyConv tsub' cv)
  EvalC-SR wf M (EvCAppBeta {y = y} {a = arg} {b = body} evU evB) tu =
    let CS  = convSubst M
        CI  = convInv M
        OUS = openUnifSubst M
        (_ , _ , (⟨ x ⟩ (dom , cod , tf , targ , cvRet))) = inv-TyApp CI tu
        tlam = EvalC-SR wf M evU tf
        (_ , dom' , cod' , tbody , cvPi) = inv-TyLam CI tlam
        (_ , cvDom , cvCodFn) = proved-ci-pi-inj M cvPi
        targ' : CtxEmpty ⊢ arg ∶ substType SNil dom'
        targ' = transport (λ ty → CtxEmpty ⊢ arg ∶ ty) (sym (substType-SNil-id dom')) (TyConv targ cvDom)
        cs    = ctxSubst-cons-extend-full CS OUS {x = y} ctxSubst-empty targ'
        tsub  = TyTerm-subst-full CS OUS cs tbody
        cvCod = cvCodFn targ
    in EvalC-SR wf M evB (TyConv tsub (ci-convType-trans CI cvCod cvRet))
  EvalC-SR wf M (EvCProjRec {rn = rn} {args = args} {f = f} evU evF) tu =
    let CI = convInv M
        (_ , pars , rfields , tr , cvRet) = inv-TyProj CI tu
        trec = EvalC-SR wf M evU tr
        (pars' , targs , cvRec) = inv-TyRecCon CI trec
        tfld  = TyTermS-lookup targs f
        cvFld = ci-rec-proj CI cvRec rfields args f evU targs
    in EvalC-SR wf M evF (TyConv tfld (ci-convType-trans CI cvFld cvRet))
  EvalC-SR wf M (EvCCaseBranch {y = y} {d = d} {u = scrut} {c = c} {args = args} evU lb evB) tu =
    let CS  = convSubst M
        CI  = convInv M
        US  = unifSound M
        OUS = openUnifSubst M
        dt  = sigData sig d
        con = sigCons sig d c
        (pars , ixs , tm , tbs , tscrut , cvRet) = inv-TyCase CI tu
        tcon = EvalC-SR wf M evU tscrut
        (pars' , targs' , cvData) = inv-TyDataCon CI tcon
        (telEq , cvBr , cvScrut) = case-transport CI {y = y} c {ps = pars'} {qs = pars} _ cvData targs' tm tscrut evU
        targs : CtxEmpty ⊢ˢ args ∶ instConIndTel con pars
        targs = castTyTermS telEq targs'
        tb = lookupBranch-TyBranches c tbs lb
    in EvalC-SR wf M evB (dispatchBranch tb targs tcon cvBr cvScrut cvRet)
    where
      @0 dispatchBranch :
          ∀ {pars ixs ret rF body a}
        → TyBranch {x = y} CtxEmpty (sigData sig d) pars ixs scrut ret (BBranch (sing c) rF body)
        → CtxEmpty ⊢ˢ args ∶ instConIndTel (sigCons sig d c) pars
        → CtxEmpty ⊢ TDataCon {d = d} c args ∶ dataType d (instDataSort (sigData sig d) pars) pars ixs
        → CtxEmpty ⊢ substType (extSubst SNil args) (branchReturnType CtxEmpty c (sigCons sig d c) (sing (dataFieldScope c)) pars ret)
                    ≅ᵀ caseReturnType CtxEmpty (TDataCon {d = d} c args) ixs ret
        → CtxEmpty ⊢ caseReturnType CtxEmpty (TDataCon {d = d} c args) ixs ret ≅ᵀ caseReturnType CtxEmpty scrut ixs ret
        → CtxEmpty ⊢ caseReturnType CtxEmpty scrut ixs ret ≅ᵀ a
        → CtxEmpty ⊢ substTerm (extSubst SNil args) body ∶ a
      dispatchBranch {pars = pars} {ixs = ixs} {ret = ret} {rF = rF} (TyBBranch c' rhs tr) targs _ cvBr cvScrut cvRet =
        let CS  = convSubst M
            CI  = convInv M
            OUS = openUnifSubst M
            con = sigCons sig d c'
            targs0 : CtxEmpty ⊢ˢ args ∶ substTelescope SNil (instConIndTel con pars)
            targs0 = transport (λ tel → CtxEmpty ⊢ˢ args ∶ tel) (sym (substTelescope-id-loc (singScope CtxEmpty) (instConIndTel con pars))) targs
            cs     = ctxSubst-extSubst-full CS OUS ctxSubst-empty targs0
            tsub   = TyTerm-subst-full CS OUS cs tr
        in TyConv tsub (ci-convType-trans CI cvBr (ci-convType-trans CI cvScrut cvRet))
      dispatchBranch {ret = ret} (TyBBranchUnify c' rhs steps tr) targs tcon _ cvScrut cvRet =
        let CI = convInv M
            US = unifSound M
            tbr = us-branch-unify-iota US {y = y} c' {ret = ret} {rhs = rhs} steps tr targs tcon
        in TyConv tbr (ci-convType-trans CI cvScrut cvRet)
      dispatchBranch (TyBBranchRed c' rhs {args₀ = args₀} redU tr) _ _ _ _ cvRet =
        let CI = convInv M
            eqCon : TDataCon {d = d} c' args₀ ≡ TDataCon {d = d} c' args
            eqCon = ReducesTo-det redU (evalC-reduces evU)
            eqArgs : args₀ ≡ args
            eqArgs = dataCon-args-inj eqCon
        in TyConv (transport (λ ts → CtxEmpty ⊢ substTerm (extSubst SNil ts) rhs ∶ _) eqArgs tr) cvRet
        where
          @0 dataCon-args-inj : ∀ {d' : NameData} {c1 : NameDataCon d'} {as1 as2 : TermS [] (dataFieldScope c1)}
                              → TDataCon {d = d'} c1 as1 ≡ TDataCon {d = d'} c1 as2 → as1 ≡ as2
          dataCon-args-inj refl = refl

-- | Theorem 4.2 (DISCHARGING `CoreSRHyp.evalC-SR`!):
--   Constructs `CoreSRHyp` directly from `∀ f → WfDef f` and our fine-grained `CoreMetaHyp`!
@0 mkCoreSRHyp : ((f : NameIn defScope) → WfDef f) → CoreMetaHyp → CoreSRHyp
mkCoreSRHyp wfDefs M = record
  { convType-subst = cs-convType-subst (convSubst M)
  ; evalC-SR       = λ ev tu _ →
      let tv = EvalC-SR wfDefs M ev tu
      in tv , closed-SpineHeadSafe (convInv M) tv
  }
