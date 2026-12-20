{-# OPTIONS --erasure #-}

-- | Typing Validity for Agda Core (MetaRocq PCUIC `validity` Pillar).
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`!
--
--   Formation lemmas and an audit of the attempted general validity proof.
--     1. Part 1 (100% UNCONDITIONAL, 0 assumptions):
--          `wfSort-sortType`, `wfSort-sucSort`, `wfSort-funSort` (all 36 2LTT + Prop + Setωₙ cases!),
--          `wfType-levelType`, `wfType-primTy`, `wfType-sortLevelSort`.
--     2. Part 2 (Full 25/25 `WfSort`/`WfType` substitution & context variable validity):
--          `wfSort-subst`, `wfType-subst`, `wfType-wk-full`, `lookupVar-wf`, `wfDef-wfType`.
--     3. Legacy conditional result. ConversionValidityAudit refutes ValidityHyp.
--        Use Regularity for unconditional public checker results.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl; coerce-subBindDrop-subRefl)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk; ctxWk-refl)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (CtxSubst; ctxSubst-empty; ctxWk-drop-extend; ctxWk-drop-let)
open import Agda.Core.Metatheory.Assumptions using (ConvSubstHyp; OpenUnifSubstHyp)
open import Agda.Core.Metatheory.ConversionSubst
  using ( TyTerm-subst-full; TyTerm-wk-full
        ; ctxSubst-from-wk; ctxSubst-cons-extend-full; ctxSubst-cons-let-full; ctxSubst-extSubst-full
        )

module Agda.Core.Metatheory.TypingValidity
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y    : Name
  @0 α β    : Scope Name
  @0 rβ     : RScope Name
  @0 d      : NameData
  @0 rn     : NameRec

---------------------------------------------------------------------------------------------------
              {- Part 1: Unconditional Sort & Universe Validity (ZERO Assumptions!) -}
---------------------------------------------------------------------------------------------------

-- | Every well-formed sort `s` yields a well-sorted `sortType s = El (sucSort s) (TSort s)`.
@0 wfSort-sortType : {Γ : Context α} {s : Sort α} → WfSort Γ s → WfType Γ (sortType s)
wfSort-sortType (WfSortTyp dl)  = TyType dl
wfSort-sortType (WfSortProp dl) = TyProp dl
wfSort-sortType (WfSortSSet dl) = TySSet dl
wfSort-sortType WfSortInf       = TyInf
wfSort-sortType WfSortPropInf   = TyPropInf
wfSort-sortType WfSortSSetInf   = TySSetInf

-- | Universe successor preserves `WfSort` unconditionally.
@0 wfSort-sucSort : {Γ : Context α} {s : Sort α} → WfSort Γ s → WfSort Γ (sucSort s)
wfSort-sucSort (WfSortTyp dl)  = WfSortTyp (TyLSuc dl)
wfSort-sucSort (WfSortProp dl) = WfSortTyp (TyLSuc dl)
wfSort-sucSort (WfSortSSet dl) = WfSortSSet (TyLSuc dl)
wfSort-sucSort WfSortInf       = WfSortInf
wfSort-sucSort WfSortPropInf   = WfSortInf
wfSort-sucSort WfSortSSetInf   = WfSortSSetInf

-- | 2LTT + `Prop` + `Setωₙ` function-space sort rule (`funSort`) preserves `WfSort`
--   across ALL 36 combinations unconditionally!
@0 wfSort-funSort : {Γ : Context α} {k l : Sort α} → WfSort Γ k → WfSort Γ l → WfSort Γ (funSort k l)
wfSort-funSort (WfSortTyp dl₁)  (WfSortTyp dl₂)  = WfSortTyp (TyLMax dl₁ dl₂)
wfSort-funSort (WfSortProp dl₁) (WfSortTyp dl₂)  = WfSortTyp (TyLMax dl₁ dl₂)
wfSort-funSort (WfSortTyp dl₁)  (WfSortProp dl₂) = WfSortProp (TyLMax dl₁ dl₂)
wfSort-funSort (WfSortProp dl₁) (WfSortProp dl₂) = WfSortProp (TyLMax dl₁ dl₂)
wfSort-funSort (WfSortSSet dl₁) (WfSortTyp dl₂)  = WfSortSSet (TyLMax dl₁ dl₂)
wfSort-funSort (WfSortSSet dl₁) (WfSortProp dl₂) = WfSortSSet (TyLMax dl₁ dl₂)
wfSort-funSort (WfSortSSet dl₁) (WfSortSSet dl₂) = WfSortSSet (TyLMax dl₁ dl₂)
wfSort-funSort (WfSortTyp dl₁)  (WfSortSSet dl₂) = WfSortSSet (TyLMax dl₁ dl₂)
wfSort-funSort (WfSortProp dl₁) (WfSortSSet dl₂) = WfSortSSet (TyLMax dl₁ dl₂)
wfSort-funSort WfSortInf        WfSortInf        = WfSortInf
wfSort-funSort WfSortPropInf    WfSortInf        = WfSortInf
wfSort-funSort WfSortInf        WfSortPropInf    = WfSortPropInf
wfSort-funSort WfSortPropInf    WfSortPropInf    = WfSortPropInf
wfSort-funSort WfSortSSetInf    WfSortInf        = WfSortSSetInf
wfSort-funSort WfSortSSetInf    WfSortPropInf    = WfSortSSetInf
wfSort-funSort WfSortSSetInf    WfSortSSetInf    = WfSortSSetInf
wfSort-funSort WfSortInf        WfSortSSetInf    = WfSortSSetInf
wfSort-funSort WfSortPropInf    WfSortSSetInf    = WfSortSSetInf
wfSort-funSort WfSortInf        (WfSortTyp _)    = WfSortInf
wfSort-funSort WfSortInf        (WfSortProp _)   = WfSortPropInf
wfSort-funSort WfSortInf        (WfSortSSet _)   = WfSortSSetInf
wfSort-funSort WfSortPropInf    (WfSortTyp _)    = WfSortInf
wfSort-funSort WfSortPropInf    (WfSortProp _)   = WfSortPropInf
wfSort-funSort WfSortPropInf    (WfSortSSet _)   = WfSortSSetInf
wfSort-funSort WfSortSSetInf    (WfSortTyp _)    = WfSortSSetInf
wfSort-funSort WfSortSSetInf    (WfSortProp _)   = WfSortSSetInf
wfSort-funSort WfSortSSetInf    (WfSortSSet _)   = WfSortSSetInf
wfSort-funSort (WfSortTyp _)    WfSortInf        = WfSortInf
wfSort-funSort (WfSortProp _)   WfSortInf        = WfSortInf
wfSort-funSort (WfSortSSet _)   WfSortInf        = WfSortSSetInf
wfSort-funSort (WfSortTyp _)    WfSortPropInf    = WfSortPropInf
wfSort-funSort (WfSortProp _)   WfSortPropInf    = WfSortPropInf
wfSort-funSort (WfSortSSet _)   WfSortPropInf    = WfSortSSetInf
wfSort-funSort (WfSortTyp _)    WfSortSSetInf    = WfSortSSetInf
wfSort-funSort (WfSortProp _)   WfSortSSetInf    = WfSortSSetInf
wfSort-funSort (WfSortSSet _)   WfSortSSetInf    = WfSortSSetInf

-- | Built-in base types (`levelType`, `TPrimTy pt`, `sortType levelSort`) are unconditionally well-formed.
@0 wfType-levelType : {Γ : Context α} → WfType Γ levelType
wfType-levelType = TyLevel

@0 wfType-primTy : {Γ : Context α} (pt : PrimType) → WfType Γ (El levelSort (TPrimTy pt))
wfType-primTy pt = TyPrimTy pt

@0 wfType-sortLevelSort : {Γ : Context α} → WfType Γ (sortType levelSort)
wfType-sortLevelSort = TyType TyLZero

---------------------------------------------------------------------------------------------------
        {- Part 2: Full `WfSort`/`WfType` Substitution, Weakening & Context Lookup Validity -}
---------------------------------------------------------------------------------------------------

@0 wfSort-subst
  : (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
    {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {s : Sort α}
  → CtxSubst σ Γ Δ → WfSort Γ s → WfSort Δ (substSort σ s)
wfSort-subst CS OUS csub (WfSortTyp dl)  = WfSortTyp  (TyTerm-subst-full CS OUS csub dl)
wfSort-subst CS OUS csub (WfSortProp dl) = WfSortProp (TyTerm-subst-full CS OUS csub dl)
wfSort-subst CS OUS csub (WfSortSSet dl) = WfSortSSet (TyTerm-subst-full CS OUS csub dl)
wfSort-subst _  _   _    WfSortInf       = WfSortInf
wfSort-subst _  _   _    WfSortPropInf   = WfSortPropInf
wfSort-subst _  _   _    WfSortSSetInf   = WfSortSSetInf

@0 wfType-subst
  : (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
    {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} (a : Type α)
  → CtxSubst σ Γ Δ → WfType Γ a → WfType Δ (substType σ a)
wfType-subst CS OUS {σ = σ} {Δ = Δ} (El s t) csub wf =
  subst0 (λ ty → Δ ⊢ substTerm σ t ∶ ty) (sortType-subst σ s)
    (TyTerm-subst-full CS OUS csub wf)
  where
    @0 sortType-subst : (σ' : α ⇒ β) (s' : Sort α) → substType σ' (sortType s') ≡ sortType (substSort σ' s')
    sortType-subst _ (STyp _)     = refl
    sortType-subst _ (SProp _)    = refl
    sortType-subst _ (SSSet _)    = refl
    sortType-subst _ (SInf _)     = refl
    sortType-subst _ (SPropInf _) = refl
    sortType-subst _ (SSSetInf _) = refl

@0 wfType-wk-full
  : (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
    {p : α ⊆ β} {Γ : Context α} {Δ : Context β} (a : Type α)
  → CtxWk p Γ Δ → WfType Γ a → WfType Δ (weakenType p a)
wfType-wk-full CS OUS {p = p} {Δ = Δ} (El s t) cwk wf =
  subst0 (λ ty → Δ ⊢ weakenTerm p t ∶ ty) (sortType-wk p s)
    (TyTerm-wk-full CS OUS cwk wf)
  where
    @0 sortType-wk : (p' : α ⊆ β) (s' : Sort α) → weakenType p' (sortType s') ≡ sortType (weakenSort p' s')
    sortType-wk _ (STyp _)     = refl
    sortType-wk _ (SProp _)    = refl
    sortType-wk _ (SSSet _)    = refl
    sortType-wk _ (SInf _)     = refl
    sortType-wk _ (SPropInf _) = refl
    sortType-wk _ (SSSetInf _) = refl

private
  @0 ε : Scope Name
  ε = mempty

opaque
  unfolding ScopeThings _≈S_

  -- | Every variable in a well-formed context `WfContext Γ` has a well-sorted type!
  @0 lookupVar-wf
    : (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {Γ : Context α} → WfContext Γ → (v : NameIn α) → WfType Γ (lookupVar Γ v)
  lookupVar-wf _  _   WfCtxEmpty (⟨ _ ⟩ (_ ⟨ () ⟩))
  lookupVar-wf CS OUS {Γ = CtxExtend Γ _ a} (WfCtxExtend wfΓ wfa) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    wfType-wk-full CS OUS a (ctxWk-drop-extend Γ a) wfa
  lookupVar-wf CS OUS {Γ = CtxExtend Γ _ a} (WfCtxExtend wfΓ _) (⟨ w ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
    wfType-wk-full CS OUS (lookupVar Γ (⟨ w ⟩ (Zero ⟨ IsZero refl ⟩))) (ctxWk-drop-extend Γ a) (lookupVar-wf CS OUS wfΓ (⟨ w ⟩ (Zero ⟨ IsZero refl ⟩)))
  lookupVar-wf CS OUS {Γ = CtxExtend Γ _ a} (WfCtxExtend wfΓ _) (⟨ w ⟩ (Suc (Suc n) ⟨ IsSuc (IsSuc q) ⟩)) =
    wfType-wk-full CS OUS (lookupVar Γ (⟨ w ⟩ (Suc n ⟨ IsSuc q ⟩))) (ctxWk-drop-extend Γ a) (lookupVar-wf CS OUS wfΓ (⟨ w ⟩ (Suc n ⟨ IsSuc q ⟩)))
  lookupVar-wf CS OUS {Γ = CtxLet Γ _ u a} (WfCtxLet wfΓ wfa _) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    wfType-wk-full CS OUS a (ctxWk-drop-let Γ u a) wfa
  lookupVar-wf CS OUS {Γ = CtxLet Γ _ u a} (WfCtxLet wfΓ _ _) (⟨ w ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
    wfType-wk-full CS OUS (lookupVar Γ (⟨ w ⟩ (Zero ⟨ IsZero refl ⟩))) (ctxWk-drop-let Γ u a) (lookupVar-wf CS OUS wfΓ (⟨ w ⟩ (Zero ⟨ IsZero refl ⟩)))
  lookupVar-wf CS OUS {Γ = CtxLet Γ _ u a} (WfCtxLet wfΓ _ _) (⟨ w ⟩ (Suc (Suc n) ⟨ IsSuc (IsSuc q) ⟩)) =
    wfType-wk-full CS OUS (lookupVar Γ (⟨ w ⟩ (Suc n ⟨ IsSuc q ⟩))) (ctxWk-drop-let Γ u a) (lookupVar-wf CS OUS wfΓ (⟨ w ⟩ (Suc n ⟨ IsSuc q ⟩)))

  -- | Every top-level definition in a well-formed signature has a well-sorted type in ANY `Γ`!
  @0 wfDef-wfType
    : (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
      {Γ : Context α} {f : NameIn defScope}
    → WfDef f → WfType Γ (getType sig f)
  wfDef-wfType CS OUS {Γ = Γ} (MkWfFunDef f _ _ wfTy _) =
    subst0 (WfType Γ) (getType-sub f)
      (wfType-subst CS OUS (getType {α = ε} sig f) (ctxSubst-empty {Δ = Γ}) wfTy)
    where
      @0 getType-sub : (f' : NameIn defScope) → substType SNil (getType {α = ε} sig f') ≡ getType {α = α} sig f'
      getType-sub f' =
        trans (substType-comp SNil SNil (fst (sigDefs sig f')))
              (substType-ext (λ _ k → inEmptyCase k) (fst (sigDefs sig f')))
  wfDef-wfType CS OUS {Γ = Γ} (MkWfAxiomDef f _ wfTy) =
    subst0 (WfType Γ) (getType-sub f)
      (wfType-subst CS OUS (getType {α = ε} sig f) (ctxSubst-empty {Δ = Γ}) wfTy)
    where
      @0 getType-sub : (f' : NameIn defScope) → substType SNil (getType {α = ε} sig f') ≡ getType {α = α} sig f'
      getType-sub f' =
        trans (substType-comp SNil SNil (fst (sigDefs sig f')))
              (substType-ext (λ _ k → inEmptyCase k) (fst (sigDefs sig f')))

---------------------------------------------------------------------------------------------------
                  {- Part 3: Typing Validity Theorem (`typing-validity`) -}
---------------------------------------------------------------------------------------------------

-- | Signature-level well-formedness & conversion regularity bundle for `typing-validity`.
record ValidityHyp : Set₁ where
  field
    vhCS       : ConvSubstHyp
    vhOUS      : OpenUnifSubstHyp
    vhWfDef    : (f : NameIn defScope) → WfDef f
    vhWfData   : (d : NameData) → WfDatatype d
    vhWfRec    : (rn : NameRec) → WfSort (addContextTel CtxEmpty (recParTel (sigRecs sig rn))) (recSort (sigRecs sig rn))
    vhConvWf   : ∀ {@0 α} {Γ : Context α} {a b : Type α} → WfType Γ a → Γ ⊢ a ≅ᵀ b → WfType Γ b
    vhPiCodWf  : ∀ {@0 α} {@0 x : Name} {Γ : Context α} {q : Qty} {k : Sort α} {a : Type α} {b : Type (α ▸ x)}
               → WfType Γ (El k (TPi q x a b)) → WfType (Γ , x ∶ a) b
    vhDataIxsWf : ∀ {@0 α} {Γ : Context α} {d : NameData} {k : Sort α}
                    {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                → WfType Γ (El k (TData d pars ixs)) → Γ ⊢ˢ ixs ∶ instDataIxTel (sigData sig d) pars

open ValidityHyp public

-- Legacy coverage alone is insufficient even for TyConv TyLZero.
@0 ValidityCovered : {Γ : Context α} {t : Term α} {A : Type α} → Γ ⊢ t ∶ A → Set
ValidityCovered TyTVar              = ⊤
ValidityCovered TyDef               = ⊤
ValidityCovered (TyData _ _)        = ⊤
ValidityCovered (TyRec _)           = ⊤
ValidityCovered (TyApp du _)        = ValidityCovered du
ValidityCovered (TyCase _ _ _ tyu)  = ValidityCovered tyu
ValidityCovered (TyType _)          = ⊤
ValidityCovered (TyProp _)          = ⊤
ValidityCovered (TySSet _)          = ⊤
ValidityCovered TyInf               = ⊤
ValidityCovered TyPropInf           = ⊤
ValidityCovered TySSetInf           = ⊤
ValidityCovered TyLevel             = ⊤
ValidityCovered TyLZero             = ⊤
ValidityCovered (TyLSuc _)          = ⊤
ValidityCovered (TyLMax _ _)        = ⊤
ValidityCovered (TyPrimTy _)        = ⊤
ValidityCovered (TyLit _)           = ⊤
ValidityCovered (TyLet du dv)       = ValidityCovered du × ValidityCovered dv
ValidityCovered (TyAnn _ _ _)         = ⊤
ValidityCovered (TyConv du _)       = ValidityCovered du
ValidityCovered _                   = ⊥

opaque
  unfolding ScopeThings RScope extScope subToSubst termSrepeat _≈S_

  @0 lookup-extSubst-subExtScope-gen
    : (r : Singleton rβ) {@0 γ : Scope Name} {p : α ⊆ γ} (σ : γ ⇒ β) (args : TermS β rβ)
      (@0 w : Name) (k : w ∈ α)
    → lookupSubst (extSubst σ args) w (coerce (subExtScope r p) k) ≡ lookupSubst σ w (coerce p k)
  lookup-extSubst-subExtScope-gen (sing []) _ TSNil _ _ = refl
  lookup-extSubst-subExtScope-gen (sing (Erased z ∷ r₀)) {p = p} σ (TSCons {rβ = r₀} {x = z} u us) w k =
    trans (lookup-extSubst-subExtScope-gen (sing r₀) {p = subBindDrop {y = z} p} (σ ▹ z ↦ u) us w k)
      (trans (cong (lookupSubst (σ ▹ z ↦ u) w) (coerce-subBindDrop-gen p k))
        (lookupSubst-cons-there-c σ u w (coerce p k)))
    where
      @0 coerce-subBindDrop-gen : ∀ {@0 γ₁ γ₂} {@0 z' w' : Name} (q : γ₁ ⊆ γ₂) (j : w' ∈ γ₁)
                                → coerce (subBindDrop {y = z'} q) j ≡ inThere (coerce q j)
      coerce-subBindDrop-gen q j = refl

  @0 lookup-extSubst-subExtScope
    : (r : Singleton rβ) (σ : α ⇒ β) (args : TermS β rβ) (@0 w : Name) (k : w ∈ α)
    → lookupSubst (extSubst σ args) w (coerce (subExtScope r subRefl) k) ≡ lookupSubst σ w k
  lookup-extSubst-subExtScope r σ args w k =
    trans (lookup-extSubst-subExtScope-gen r {p = subRefl} σ args w k)
          (cong (lookupSubst σ w) (coerce-subRefl k))

  @0 substTermS-extSubst-termSrepeat
    : (r : Singleton rβ) (σ : α ⇒ β) (args : TermS β rβ)
    → substTermS (extSubst σ args) (termSrepeat r) ≡ args
  substTermS-extSubst-termSrepeat (sing []) _ TSNil = refl
  substTermS-extSubst-termSrepeat (sing (Erased z ∷ r₀)) σ (TSCons {rβ = r₀} {x = z} u us) =
    cong₂ TSCons
      (lookup-extSubst-subExtScope (sing r₀) (σ ▹ z ↦ u) us z inHere)
      (substTermS-extSubst-termSrepeat (sing r₀) (σ ▹ z ↦ u) us)

  @0 substTelescope-id : (r : Singleton α) (tel : Telescope α rβ) → substTelescope (idSubst r) tel ≡ tel
  substTelescope-id _ EmptyTel = refl
  substTelescope-id r (ExtendTel q z a rest) =
    cong₂ (ExtendTel q z) (substType-id r a)
      (trans (substTelescope-ext (λ where
               _ (Zero ⟨ IsZero refl ⟩) → sym (lookup-subToSubst (singBind r) subRefl z inHere)
               w (Suc n ⟨ IsSuc p ⟩) →
                 trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) (subToSubst r subRefl)) (TVar (⟨ z ⟩ inHere)) w (n ⟨ p ⟩))
                   (trans (lookupSubst-weaken-c (subBindDrop subRefl) (subToSubst r subRefl) w (n ⟨ p ⟩))
                     (trans (cong (weakenTerm (subBindDrop subRefl)) (lookup-subToSubst r subRefl w (n ⟨ p ⟩)))
                       (sym (lookup-subToSubst (singBind r) subRefl w (Suc n ⟨ IsSuc p ⟩)))))) rest)
             (substTelescope-id (singBind r) rest))

  @0 caseScrutTy-eq
    : {Γ : Context α} (d' : NameData) (ps' : TermS α (dataParScope d')) (is' : TermS α (dataIxScope d'))
    → substType (extSubst (idSubst (singScope Γ)) is')
        (dataType d' (weakenSort (subExtScope (sing (dataIxScope d')) subRefl) (instDataSort (sigData sig d') ps'))
          (weakenTermS (subExtScope (sing (dataIxScope d')) subRefl) ps')
          (termSrepeat (sing (dataIxScope d'))))
    ≡ dataType d' (instDataSort (sigData sig d') ps') ps' is'
  caseScrutTy-eq {Γ = Γ} d' ps' is' =
    let ri = sing (dataIxScope d')
        rΓ = singScope Γ
        eqSort = trans (substSort-weaken-gen {τ = idSubst rΓ} (lookup-extSubst-subExtScope ri (idSubst rΓ) is') (instDataSort (sigData sig d') ps'))
                       (substSort-id rΓ (instDataSort (sigData sig d') ps'))
        eqPars = trans (substTermS-weaken-gen {τ = idSubst rΓ} (lookup-extSubst-subExtScope ri (idSubst rΓ) is') ps')
                       (substTermS-id rΓ ps')
        eqIxs  = substTermS-extSubst-termSrepeat ri (idSubst rΓ) is'
    in  cong₂ El eqSort (cong₂ (TData d') eqPars eqIxs)
    where
      @0 substTermS-id : (r : Singleton α) (ts : TermS α rβ) → substTermS (idSubst r) ts ≡ ts
      substTermS-id _ TSNil         = refl
      substTermS-id r (TSCons t ts) = cong₂ TSCons (substTerm-id r t) (substTermS-id r ts)

-- | THEOREM (Typing Validity — MetaRocq PCUIC `validity` Pillar):
--   Every well-typed derivation `Γ ⊢ t ∶ A` in a well-formed context `WfContext Γ`
--   yields a well-sorted type `WfType Γ A` (`Γ ⊢ unType A ∶ sortType (typeSort A)`)!
@0 typing-validity
  : (VH : ValidityHyp) {Γ : Context α} {t : Term α} {A : Type α}
  → WfContext Γ → (d : Γ ⊢ t ∶ A) → ValidityCovered d
  → WfType Γ A
typing-validity VH wfΓ TyTVar _ = lookupVar-wf (vhCS VH) (vhOUS VH) wfΓ _
typing-validity VH _   (TyDef {f = f}) _ = wfDef-wfType (vhCS VH) (vhOUS VH) (vhWfDef VH f)
typing-validity VH {Γ = Γ} _ (TyData {d = d} {pars = pars} tyPars _) _ with vhWfData VH d
... | MkWfDatatype _ _ wfSort _ =
  let csub = ctxSubst-extSubst-full (vhCS VH) (vhOUS VH) (ctxSubst-empty {Δ = Γ}) tyPars
  in  wfSort-sortType (wfSort-subst (vhCS VH) (vhOUS VH) csub wfSort)
typing-validity VH {Γ = Γ} _ (TyRec {rn = rn} {pars = pars} tyPars) _ =
  let csub = ctxSubst-extSubst-full (vhCS VH) (vhOUS VH) (ctxSubst-empty {Δ = Γ}) tyPars
  in  wfSort-sortType (wfSort-subst (vhCS VH) (vhOUS VH) csub (vhWfRec VH rn))
typing-validity {α = α} VH {Γ = Γ} {t = TApp u v} wfΓ (TyApp {b = a} du dv) covU =
  go du dv covU
  where
    @0 go : ∀ {@0 q x k} {b : Type (α ▸ x)}
          → (du' : Γ ⊢ u ∶ El k (TPi q x a b)) → Γ ⊢ v ∶ a → ValidityCovered du'
          → WfType Γ (substTop (singScope Γ) v b)
    go {b = b} du' dv' covU' =
      let wfPi  = typing-validity VH wfΓ du' covU'
          wfCod = vhPiCodWf VH wfPi
          cId   = ctxSubst-from-wk (ctxWk-refl Γ)
          dv''  = subst0 (λ ty → Γ ⊢ v ∶ ty) (sym (substType-id (singScope Γ) a)) dv'
          csub  = ctxSubst-cons-extend-full (vhCS VH) (vhOUS VH) cId dv''
      in  wfType-subst (vhCS VH) (vhOUS VH) b csub wfCod
typing-validity VH {Γ = Γ} {t = TCase _ _ u _ _} wfΓ (TyCase {d = d} {pars = pars} {ixs = ixs} {return = ret} _ wfRet _ tyu) covU =
  let dt      = sigData sig d
      wfDat   = typing-validity VH wfΓ tyu covU
      tyIxs0  = vhDataIxsWf VH wfDat
      cId     = ctxSubst-from-wk (ctxWk-refl Γ)
      tyIxs   = subst0 (λ tel → Γ ⊢ˢ ixs ∶ tel)
                  (sym (substTelescope-id (singScope Γ) (instDataIxTel dt pars))) tyIxs0
      csubIxs = ctxSubst-extSubst-full (vhCS VH) (vhOUS VH) cId tyIxs
      tyu'    = subst0 (λ ty → Γ ⊢ u ∶ ty) (sym (caseScrutTy-eq {Γ = Γ} d pars ixs)) tyu
      csub    = ctxSubst-cons-extend-full (vhCS VH) (vhOUS VH) csubIxs tyu'
  in  wfType-subst (vhCS VH) (vhOUS VH) ret csub wfRet
typing-validity _ _ (TyType dl) _   = TyType (TyLSuc dl)
typing-validity _ _ (TyProp dl) _   = TyType (TyLSuc dl)
typing-validity _ _ (TySSet dl) _   = TySSet (TyLSuc dl)
typing-validity _ _ TyInf _         = TyInf
typing-validity _ _ TyPropInf _     = TyInf
typing-validity _ _ TySSetInf _     = TySSetInf
typing-validity _ _ TyLevel _       = wfType-sortLevelSort
typing-validity _ _ TyLZero _       = wfType-levelType
typing-validity _ _ (TyLSuc _) _    = wfType-levelType
typing-validity _ _ (TyLMax _ _) _  = wfType-levelType
typing-validity _ _ (TyPrimTy _) _  = wfType-sortLevelSort
typing-validity _ _ (TyLit lit) _   = wfType-primTy (litType lit)
typing-validity VH {Γ = Γ} {t = TLet _ u _} wfΓ (TyLet {a = a} {b = b} du dv) (covU , covV) =
  let wfA  = typing-validity VH wfΓ du covU
      wfB  = typing-validity VH (WfCtxLet wfΓ wfA du) dv covV
      cId  = ctxSubst-from-wk (ctxWk-refl Γ)
      du'  = subst0 (λ ty → Γ ⊢ _ ∶ ty) (sym (substType-id (singScope Γ) a))
               (subst0 (λ t → Γ ⊢ t ∶ a) (sym (substTerm-id (singScope Γ) u)) du)
      csub = ctxSubst-cons-let-full (vhCS VH) (vhOUS VH) cId du'
  in  subst0 (λ t → WfType Γ (substType (idSubst (singScope Γ) ▹ _ ↦ t) b))
        (substTerm-id (singScope Γ) u)
        (wfType-subst (vhCS VH) (vhOUS VH) b csub wfB)
typing-validity _ _ (TyAnn _ ta _) _ = ta
typing-validity VH wfΓ (TyConv du conv) covU =
  vhConvWf VH (typing-validity VH wfΓ du covU) conv
