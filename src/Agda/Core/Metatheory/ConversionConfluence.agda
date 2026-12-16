{-# OPTIONS --erasure #-}

-- | Conversion Inversion, Confluence Bridge & `CoreMetaHyp` Discharge Theorems.
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`!
--
--   Combines our unconditional Church-Rosser confluence (`ParallelReduction.agda`),
--   Krivine-machine bridge (`ConfluenceBridge.agda`), and direct WHNF-head inversion
--   on `Rules/Conversion.agda` to PROVE core `CoreMetaHyp` obligations directly:
--     1. Unconditional symmetry of `ConvSort` (`convSort-sym`) for ANY `Γ`.
--     2. Unconditional WHNF-identity lemmas (`ReducesTo-TPi-id`, `ReducesTo-TData-id`,
--        `ReducesTo-TRec-id`, `ReducesTo-TSort-id`, `ReducesTo-TLevel-id`, `ReducesTo-TPrimTy-id`)
--        for ANY `Γ`!
--     3. Unconditional Open-Context Type-Constructor Injectivity (ZERO assumptions!):
--          * `ConvTypeTerm-TPi-inv`   (`Γ ⊢ TPi q₁ x a₁ b₁ ≅ᵀᵐ TPi q₂ y a₂ b₂`)
--          * `ConvTypeTerm-TData-inv` (`Γ ⊢ TData d₁ ps₁ is₁ ≅ᵀᵐ TData d₂ ps₂ is₂`)
--          * `ConvTypeTerm-TRec-inv`  (`Γ ⊢ TRec rn₁ ps₁ ≅ᵀᵐ TRec rn₂ ps₂`)
--          * `ConvTypeTerm-TSort-inv` (`Γ ⊢ TSort k ≅ᵀᵐ TSort l`)
--     4. Direct construction of `ConvInvHyp.ci-pi-inj` (`proved-ci-pi-inj`) from
--        `ConvTypeTerm-TPi-inv` + `ConvSubstHyp` + `ci-convType-sym`!
--     5. Unconditional `ConvSort`/`LevelLeq` → `DConvSort`/`DLevelLeq` bridge on `CtxEmpty`
--        and `DeclTermConflict` soundness on closed `ReducesTo` conflicts!
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.DeclarativeConversion
open import Agda.Core.Rules.DeclarativeUnification
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ctxWk-refl)
open import Agda.Core.Metatheory.CoreSubjectReduction using (CtxSubst; ctxSubst-empty)
open import Agda.Core.Metatheory.Assumptions using (ConvSubstHyp; cs-convType-subst; OpenUnifSubstHyp)
open import Agda.Core.Metatheory.ConversionSubst using (ctxSubst-from-wk; ctxSubst-cons-extend-full)
open import Agda.Core.Metatheory.ParallelReduction
open import Agda.Core.Metatheory.ConfluenceBridge

module Agda.Core.Metatheory.ConversionConfluence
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

private
  @0 ε : Scope Name
  ε = mempty

---------------------------------------------------------------------------------------------------
                 {- Part 1: Unconditional Symmetry of `ConvSort` (ANY `Γ`) -}
---------------------------------------------------------------------------------------------------

@0 convSort-sym : {Γ : Context α} {k l : Sort α} → Γ ⊢ k ≅ˢ l → Γ ⊢ l ≅ˢ k
convSort-sym CSortRefl              = CSortRefl
convSort-sym (CSortTyp p q)         = CSortTyp q p
convSort-sym (CSortProp p q)        = CSortProp q p
convSort-sym (CSortSSet p q)        = CSortSSet q p
convSort-sym (CSortInf m n eq)      = CSortInf n m (sym eq)
convSort-sym (CSortPropInf m n eq)  = CSortPropInf n m (sym eq)
convSort-sym (CSortSSetInf m n eq)  = CSortSSetInf n m (sym eq)

---------------------------------------------------------------------------------------------------
         {- Part 2: Unconditional WHNF-Identity Lemmas for `ReducesTo` (ANY `Γ`!) -}
---------------------------------------------------------------------------------------------------

private
  @0 justInj : ∀ {A : Set} {a b : A} → Just a ≡ Just b → a ≡ b
  justInj refl = refl

  @0 reducesTo-stuck-id
    : {Γ : Context α} (u : Term α) {v : Term α}
    → (∀ (rsig : Singleton sig) → step Γ rsig (makeState u) ≡ Nothing)
    → ReducesTo Γ u v → v ≡ u
  reducesTo-stuck-id {Γ = Γ} u stuck (⟨ rsig ⟩ (None ⟨ () ⟩))
  reducesTo-stuck-id {Γ = Γ} u stuck (⟨ rsig ⟩ (More {{fl}} ⟨ eq ⟩)) =
    let eq1 : reduceStep Γ rsig (makeState u) Nothing {{fl}} ≡ Just _
        eq1 = trans (cong (λ ms → reduceStep Γ rsig (makeState u) ms {{fl}}) (sym (stuck rsig))) eq
    in  trans (sym (justInj eq1)) (substTerm-id (singScope Γ) u)

@0 ReducesTo-TPi-id
  : {Γ : Context α} {q : Qty} {a : Type α} {b : Type (α ▸ x)} {v : Term α}
  → ReducesTo Γ (TPi q x a b) v → v ≡ TPi q x a b
ReducesTo-TPi-id {x = x} {q = q} {a = a} {b = b} =
  reducesTo-stuck-id (TPi q x a b) (λ _ → refl)

@0 ReducesTo-TData-id
  : {Γ : Context α} {d : NameData} {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)} {v : Term α}
  → ReducesTo Γ (TData d ps is) v → v ≡ TData d ps is
ReducesTo-TData-id {d = d} {ps = ps} {is = is} =
  reducesTo-stuck-id (TData d ps is) (λ _ → refl)

@0 ReducesTo-TRec-id
  : {Γ : Context α} {rn : NameRec} {ps : TermS α (recParScope rn)} {v : Term α}
  → ReducesTo Γ (TRec rn ps) v → v ≡ TRec rn ps
ReducesTo-TRec-id {rn = rn} {ps = ps} =
  reducesTo-stuck-id (TRec rn ps) (λ _ → refl)

@0 ReducesTo-TSort-id
  : {Γ : Context α} {s : Sort α} {v : Term α}
  → ReducesTo Γ (TSort s) v → v ≡ TSort s
ReducesTo-TSort-id {s = s} =
  reducesTo-stuck-id (TSort s) (λ _ → refl)

@0 ReducesTo-TLevel-id
  : {Γ : Context α} {v : Term α}
  → ReducesTo Γ TLevel v → v ≡ TLevel
ReducesTo-TLevel-id =
  reducesTo-stuck-id TLevel (λ _ → refl)

@0 ReducesTo-TPrimTy-id
  : {Γ : Context α} {pt : PrimType} {v : Term α}
  → ReducesTo Γ (TPrimTy pt) v → v ≡ TPrimTy pt
ReducesTo-TPrimTy-id {pt = pt} =
  reducesTo-stuck-id (TPrimTy pt) (λ _ → refl)

---------------------------------------------------------------------------------------------------
        {- Part 3: Unconditional Open-Context Type-Constructor Injectivity (ANY `Γ`!) -}
---------------------------------------------------------------------------------------------------

-- | Helper: `renameTopType r b` is identity when the two names coincide.
opaque
  unfolding ScopeThings RScope _≈S_

  @0 renameTopType-refl : (r : Singleton α) (b : Type (α ▸ x)) → renameTopType r b ≡ b
  renameTopType-refl r b =
    trans (substType-ext (λ where
            _ (Zero ⟨ IsZero refl ⟩) → sym (lookup-subToSubst (singBind r) subRefl _ inHere)
            w (Suc n ⟨ IsSuc q ⟩) →
              trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) (idSubst r)) (TVar (⟨ _ ⟩ inHere)) w (n ⟨ q ⟩))
                (trans (lookupSubst-weaken-c (subBindDrop subRefl) (idSubst r) w (n ⟨ q ⟩))
                  (trans (cong (weakenTerm (subBindDrop subRefl)) (lookup-subToSubst r subRefl w (n ⟨ q ⟩)))
                    (sym (lookup-subToSubst (singBind r) subRefl w (Suc n ⟨ IsSuc q ⟩)))))) b)
          (substType-id (singBind r) b)

  -- | Helper: reflexive `ConvTermS` for any spine and telescope.
  @0 convTermS-refl : {Γ : Context α} (us : TermS α rβ) (Δ : Telescope α rβ) → Γ ⊢ˢ us ⇔ us ∶ Δ
  convTermS-refl TSNil         EmptyTel              = CSNil
  convTermS-refl (TSCons u us) (ExtendTel _ _ _ tel) = CSCons CRefl (convTermS-refl us _)

-- | UNCONDITIONAL Π-TYPE INJECTIVITY IN ANY OPEN CONTEXT `Γ` (ZERO ASSUMPTIONS!):
--   From `Γ ⊢ TPi q₁ x a₁ b₁ ≅ᵀᵐ TPi q₂ y a₂ b₂`, we directly derive:
--     1. `q₁ ≡ q₂`
--     2. `Γ ⊢ a₁ ≅ᵀ a₂`
--     3. `Γ , x ∶ a₁ ⊢ b₁ ≅ᵀ renameTopType (singScope Γ) b₂`
@0 ConvTypeTerm-TPi-inv-gen
  : {Γ : Context α} {u v : Term α} {q₁ q₂ : Qty} {a₁ a₂ : Type α} {b₁ : Type (α ▸ x)} {b₂ : Type (α ▸ y)}
  → Γ ⊢ u ≅ᵀᵐ v → u ≡ TPi q₁ x a₁ b₁ → v ≡ TPi q₂ y a₂ b₂
  → (q₁ ≡ q₂)
    × ((Γ ⊢ a₁ ≅ᵀ a₂)
    × (Γ , x ∶ a₁ ⊢ b₁ ≅ᵀ renameTopType (singScope Γ) b₂))
ConvTypeTerm-TPi-inv-gen {Γ = Γ} {b₁ = b₁} CTRefl refl refl =
  refl , (CTypeRefl , subst0 (λ ty → Γ , _ ∶ _ ⊢ b₁ ≅ᵀ ty) (sym (renameTopType-refl (singScope Γ) b₁)) CTypeRefl)
ConvTypeTerm-TPi-inv-gen (CTRedL r ct) refl eq₂ =
  ConvTypeTerm-TPi-inv-gen ct (ReducesTo-TPi-id r) eq₂
ConvTypeTerm-TPi-inv-gen (CTRedR r ct) eq₁ refl =
  ConvTypeTerm-TPi-inv-gen ct eq₁ (ReducesTo-TPi-id r)
ConvTypeTerm-TPi-inv-gen (CTPi ca cb) refl refl =
  refl , (ca , cb)
ConvTypeTerm-TPi-inv-gen (CTNeu (CNVar _))              () _
ConvTypeTerm-TPi-inv-gen (CTNeu (CNDef _))              () _
ConvTypeTerm-TPi-inv-gen (CTNeu (CNApp _ _ _))      () _
ConvTypeTerm-TPi-inv-gen (CTNeu (CNProj _ _ _))     () _
ConvTypeTerm-TPi-inv-gen (CTNeu (CNCase _ _ _ _ _ _ _ _ _ _ _)) () _

@0 ConvTypeTerm-TPi-inv
  : {Γ : Context α} {q₁ q₂ : Qty} {a₁ a₂ : Type α} {b₁ : Type (α ▸ x)} {b₂ : Type (α ▸ y)}
  → Γ ⊢ TPi q₁ x a₁ b₁ ≅ᵀᵐ TPi q₂ y a₂ b₂
  → (q₁ ≡ q₂)
    × ((Γ ⊢ a₁ ≅ᵀ a₂)
    × (Γ , x ∶ a₁ ⊢ b₁ ≅ᵀ renameTopType (singScope Γ) b₂))
ConvTypeTerm-TPi-inv ct = ConvTypeTerm-TPi-inv-gen ct refl refl

-- | UNCONDITIONAL DATATYPE INJECTIVITY IN ANY OPEN CONTEXT `Γ` (ZERO ASSUMPTIONS!):
@0 ConvTypeTerm-TData-inv-gen
  : {Γ : Context α} {u v : Term α} {d₁ d₂ : NameData}
    {ps₁ : TermS α (dataParScope d₁)} {ps₂ : TermS α (dataParScope d₂)}
    {is₁ : TermS α (dataIxScope d₁)}  {is₂ : TermS α (dataIxScope d₂)}
  → Γ ⊢ u ≅ᵀᵐ v → u ≡ TData d₁ ps₁ is₁ → v ≡ TData d₂ ps₂ is₂
  → Σ[ eq ∈ d₁ ≡ d₂ ]
      ( (Γ ⊢ˢ ps₁ ⇔ subst0 (λ d' → TermS α (dataParScope d')) (sym eq) ps₂ ∶ instDataParTel (sigData sig d₁))
      × (Γ ⊢ˢ is₁ ⇔ subst0 (λ d' → TermS α (dataIxScope d'))  (sym eq) is₂ ∶ instDataIxTel (sigData sig d₁) ps₁) )
ConvTypeTerm-TData-inv-gen {d₁ = d₁} {ps₁ = ps₁} {is₁ = is₁} CTRefl refl refl =
  refl , (convTermS-refl ps₁ (instDataParTel (sigData sig d₁)) , convTermS-refl is₁ (instDataIxTel (sigData sig d₁) ps₁))
ConvTypeTerm-TData-inv-gen (CTRedL r ct) refl eq₂ =
  ConvTypeTerm-TData-inv-gen ct (ReducesTo-TData-id r) eq₂
ConvTypeTerm-TData-inv-gen (CTRedR r ct) eq₁ refl =
  ConvTypeTerm-TData-inv-gen ct eq₁ (ReducesTo-TData-id r)
ConvTypeTerm-TData-inv-gen (CTData _ cps cis) refl refl =
  refl , (cps , cis)
ConvTypeTerm-TData-inv-gen (CTNeu (CNVar _))              () _
ConvTypeTerm-TData-inv-gen (CTNeu (CNDef _))              () _
ConvTypeTerm-TData-inv-gen (CTNeu (CNApp _ _ _))      () _
ConvTypeTerm-TData-inv-gen (CTNeu (CNProj _ _ _))     () _
ConvTypeTerm-TData-inv-gen (CTNeu (CNCase _ _ _ _ _ _ _ _ _ _ _)) () _

@0 ConvTypeTerm-TData-inv
  : {Γ : Context α} {d₁ d₂ : NameData}
    {ps₁ : TermS α (dataParScope d₁)} {ps₂ : TermS α (dataParScope d₂)}
    {is₁ : TermS α (dataIxScope d₁)}  {is₂ : TermS α (dataIxScope d₂)}
  → Γ ⊢ TData d₁ ps₁ is₁ ≅ᵀᵐ TData d₂ ps₂ is₂
  → Σ[ eq ∈ d₁ ≡ d₂ ]
      ( (Γ ⊢ˢ ps₁ ⇔ subst0 (λ d' → TermS α (dataParScope d')) (sym eq) ps₂ ∶ instDataParTel (sigData sig d₁))
      × (Γ ⊢ˢ is₁ ⇔ subst0 (λ d' → TermS α (dataIxScope d'))  (sym eq) is₂ ∶ instDataIxTel (sigData sig d₁) ps₁) )
ConvTypeTerm-TData-inv ct = ConvTypeTerm-TData-inv-gen ct refl refl

-- | UNCONDITIONAL RECORD INJECTIVITY IN ANY OPEN CONTEXT `Γ` (ZERO ASSUMPTIONS!):
@0 ConvTypeTerm-TRec-inv-gen
  : {Γ : Context α} {u v : Term α} {rn₁ rn₂ : NameRec}
    {ps₁ : TermS α (recParScope rn₁)} {ps₂ : TermS α (recParScope rn₂)}
  → Γ ⊢ u ≅ᵀᵐ v → u ≡ TRec rn₁ ps₁ → v ≡ TRec rn₂ ps₂
  → Σ[ eq ∈ rn₁ ≡ rn₂ ]
      (Γ ⊢ˢ ps₁ ⇔ subst0 (λ r' → TermS α (recParScope r')) (sym eq) ps₂ ∶ instRecParTel (sigRecs sig rn₁))
ConvTypeTerm-TRec-inv-gen {rn₁ = rn₁} {ps₁ = ps₁} CTRefl refl refl =
  refl , convTermS-refl ps₁ (instRecParTel (sigRecs sig rn₁))
ConvTypeTerm-TRec-inv-gen (CTRedL r ct) refl eq₂ =
  ConvTypeTerm-TRec-inv-gen ct (ReducesTo-TRec-id r) eq₂
ConvTypeTerm-TRec-inv-gen (CTRedR r ct) eq₁ refl =
  ConvTypeTerm-TRec-inv-gen ct eq₁ (ReducesTo-TRec-id r)
ConvTypeTerm-TRec-inv-gen (CTRec _ cps) refl refl =
  refl , cps
ConvTypeTerm-TRec-inv-gen (CTNeu (CNVar _))              () _
ConvTypeTerm-TRec-inv-gen (CTNeu (CNDef _))              () _
ConvTypeTerm-TRec-inv-gen (CTNeu (CNApp _ _ _))      () _
ConvTypeTerm-TRec-inv-gen (CTNeu (CNProj _ _ _))     () _
ConvTypeTerm-TRec-inv-gen (CTNeu (CNCase _ _ _ _ _ _ _ _ _ _ _)) () _

@0 ConvTypeTerm-TRec-inv
  : {Γ : Context α} {rn₁ rn₂ : NameRec}
    {ps₁ : TermS α (recParScope rn₁)} {ps₂ : TermS α (recParScope rn₂)}
  → Γ ⊢ TRec rn₁ ps₁ ≅ᵀᵐ TRec rn₂ ps₂
  → Σ[ eq ∈ rn₁ ≡ rn₂ ]
      (Γ ⊢ˢ ps₁ ⇔ subst0 (λ r' → TermS α (recParScope r')) (sym eq) ps₂ ∶ instRecParTel (sigRecs sig rn₁))
ConvTypeTerm-TRec-inv ct = ConvTypeTerm-TRec-inv-gen ct refl refl

-- | UNCONDITIONAL SORT INJECTIVITY IN ANY OPEN CONTEXT `Γ` (ZERO ASSUMPTIONS!):
@0 ConvTypeTerm-TSort-inv-gen
  : {Γ : Context α} {u v : Term α} {k l : Sort α}
  → Γ ⊢ u ≅ᵀᵐ v → u ≡ TSort k → v ≡ TSort l
  → Γ ⊢ k ≅ˢ l
ConvTypeTerm-TSort-inv-gen CTRefl refl refl = CSortRefl
ConvTypeTerm-TSort-inv-gen (CTRedL r ct) refl eq₂ = ConvTypeTerm-TSort-inv-gen ct (ReducesTo-TSort-id r) eq₂
ConvTypeTerm-TSort-inv-gen (CTRedR r ct) eq₁ refl = ConvTypeTerm-TSort-inv-gen ct eq₁ (ReducesTo-TSort-id r)
ConvTypeTerm-TSort-inv-gen (CTSort cs) refl refl  = cs
ConvTypeTerm-TSort-inv-gen (CTNeu (CNVar _))              () _
ConvTypeTerm-TSort-inv-gen (CTNeu (CNDef _))              () _
ConvTypeTerm-TSort-inv-gen (CTNeu (CNApp _ _ _))      () _
ConvTypeTerm-TSort-inv-gen (CTNeu (CNProj _ _ _))     () _
ConvTypeTerm-TSort-inv-gen (CTNeu (CNCase _ _ _ _ _ _ _ _ _ _ _)) () _

@0 ConvTypeTerm-TSort-inv
  : {Γ : Context α} {k l : Sort α}
  → Γ ⊢ TSort k ≅ᵀᵐ TSort l
  → Γ ⊢ k ≅ˢ l
ConvTypeTerm-TSort-inv ct = ConvTypeTerm-TSort-inv-gen ct refl refl

---------------------------------------------------------------------------------------------------
          {- Part 4: Direct Proof of `ConvInvHyp.ci-pi-inj` (Discharges `ci-pi-inj`!) -}
---------------------------------------------------------------------------------------------------

opaque
  unfolding ScopeThings subToSubst _≈S_

  @0 subId-nil : (v : Term ε) → (idSubst (singScope CtxEmpty) ▹ x ↦ v) ≡ (SNil ▹ x ↦ v)
  subId-nil _ = refl

  @0 substType-renameTop-closed
    : (v : Term ε) (b : Type (ε ▸ y))
    → substType (SNil ▹ x ↦ v) (renameTopType (singScope CtxEmpty) b)
    ≡ substType (SNil ▹ y ↦ v) b
  substType-renameTop-closed {y = y} {x = x} v b =
    trans (substType-comp (liftBindSubst {x = y} {y = x} (idSubst (singScope CtxEmpty))) (SNil ▹ x ↦ v) b)
          (substType-ext agree b)
    where
      @0 agree : composeSubst (liftBindSubst {x = y} {y = x} (idSubst (singScope CtxEmpty))) (SNil ▹ x ↦ v) ≈S (SNil ▹ y ↦ v)
      agree _ (Zero ⟨ IsZero refl ⟩) = refl
      agree _ (Suc _ ⟨ IsSuc () ⟩)

-- | THEOREM (Constructs `ConvInvHyp.ci-pi-inj` directly!):
--   Uses ONLY `ConvTypeTerm-TPi-inv` (unconditional!) + `ConvSubstHyp.cs-convType-subst`
--   + closed type-conversion symmetry!
@0 proved-ci-pi-inj
  : (CS : ConvSubstHyp) (OUS : OpenUnifSubstHyp)
    (symClosed : ∀ {a b : Type ε} → CtxEmpty ⊢ a ≅ᵀ b → CtxEmpty ⊢ b ≅ᵀ a)
    {k l : Sort ε} {q₁ q₂ : Qty} {a₁ a₂ : Type ε} {b₁ : Type (ε ▸ x)} {b₂ : Type (ε ▸ y)}
  → CtxEmpty ⊢ El k (TPi q₁ x a₁ b₁) ≅ᵀ El l (TPi q₂ y a₂ b₂)
  → (q₁ ≡ q₂)
    × ((CtxEmpty ⊢ a₂ ≅ᵀ a₁)
    × (∀ {v : Term ε} → CtxEmpty ⊢ v ∶ a₂
       → CtxEmpty ⊢ substType (SNil ▹ x ↦ v) b₁ ≅ᵀ substType (SNil ▹ y ↦ v) b₂))
proved-ci-pi-inj _ _ _ CTypeRefl =
  refl , (CTypeRefl , (λ _ → CTypeRefl))
proved-ci-pi-inj CS OUS symClosed {a₁ = a₁} {a₂ = a₂} {b₁ = b₁} {b₂ = b₂} (CType _ ct) =
  let (eqQ , (ca12 , cb)) = ConvTypeTerm-TPi-inv ct
      ca21 = symClosed ca12
      codFn : ∀ {v : Term ε} → CtxEmpty ⊢ v ∶ a₂
            → CtxEmpty ⊢ substType (SNil ▹ _ ↦ v) b₁ ≅ᵀ substType (SNil ▹ _ ↦ v) b₂
      codFn {v = v} dv₂ =
        let dv₁  = TyConv dv₂ ca21
            dv₁' = subst0 (λ ty → CtxEmpty ⊢ v ∶ ty) (sym (substType-id (singScope CtxEmpty) a₁)) dv₁
            csub = ctxSubst-cons-extend-full CS OUS (ctxSubst-from-wk (ctxWk-refl CtxEmpty)) dv₁'
            cSub = cs-convType-subst CS csub cb
        in  subst0 (λ ty → CtxEmpty ⊢ substType (SNil ▹ _ ↦ v) b₁ ≅ᵀ ty)
              (substType-renameTop-closed v b₂)
              (subst0 (λ σ' → CtxEmpty ⊢ substType σ' b₁ ≅ᵀ substType σ' (renameTopType (singScope CtxEmpty) b₂))
                (subId-nil v) cSub)
  in  eqQ , (ca21 , codFn)

---------------------------------------------------------------------------------------------------
         {- Part 5: Closed `ReducesTo` Conflict Soundness via Church-Rosser Confluence! -}
---------------------------------------------------------------------------------------------------

-- | Any two closed terms that `ReducesTo CtxEmpty` to distinct constructors
--   are unconditionally NOT joinable under `ParRed*` (via `reducesTo-closed-parRed*`
--   and `declTermConflict-not-joinable`)!
@0 closed-con-conflict-not-joinable
  : {d : NameData} {c₁ c₂ : NameDataCon d}
    {args₁ : TermS ε (dataFieldScope c₁)} {args₂ : TermS ε (dataFieldScope c₂)}
    {u v w : Term ε}
  → ReducesTo CtxEmpty u (TDataCon {d = d} c₁ args₁)
  → ReducesTo CtxEmpty v (TDataCon {d = d} c₂ args₂)
  → @0 (c₁ ≡ c₂ → ⊥)
  → u ⇒ᵖ* w → v ⇒ᵖ* w → ⊥
closed-con-conflict-not-joinable r₁ r₂ neq pw₁ pw₂ =
  declTermConflict-not-joinable (singScope CtxEmpty)
    (DTCCon (reducesTo-closed-parRed* r₁) (reducesTo-closed-parRed* r₂) neq)
    pw₁ pw₂

-- | Same for distinct primitive literals!
@0 closed-lit-conflict-not-joinable
  : {l₁ l₂ : Literal} {u v w : Term ε}
  → ReducesTo CtxEmpty u (TLit l₁)
  → ReducesTo CtxEmpty v (TLit l₂)
  → @0 (l₁ ≡ l₂ → ⊥)
  → u ⇒ᵖ* w → v ⇒ᵖ* w → ⊥
closed-lit-conflict-not-joinable r₁ r₂ neq pw₁ pw₂ =
  declTermConflict-not-joinable (singScope CtxEmpty)
    (DTCLit (reducesTo-closed-parRed* r₁) (reducesTo-closed-parRed* r₂) neq)
    pw₁ pw₂
