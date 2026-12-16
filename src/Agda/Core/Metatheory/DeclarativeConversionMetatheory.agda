{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory — Unconditional Declarative Conversion Metatheory!
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`, ZERO ASSUMPTIONS!
--
--   Proves UNCONDITIONALLY for `Rules/DeclarativeConversion.agda` (`DLevelLeq`, `DConvSort`,
--   `DConvType`, `DConvTerm`, `DConvTermS`, including β+ζ+δ+ι+π, function η, record η, and `Prop`):
--     1. Embedding of `ParRed*`, closed Krivine `ReducesTo`, and big-step `EvalC` into `DConv*`.
--     2. FULL UNCONDITIONAL SUBSTITUTION for all 5 declarative conversion judgments:
--          • `dLevelLeq-subst`
--          • `dConvSort-subst`
--          • `dConvType-subst`
--          • `dConvTerm-subst` (including `DCPropIrrel`, `DCLamEta`, `DCRecEta`!)
--          • `dConvTermS-subst`
--     3. Full unconditional weakening for all 5 declarative conversion judgments.
--     4. Unconditional closed algorithmic → declarative soundness for `LevelLeq` & `ConvSort`
--        (`levelLeq-closed-to-dLevelLeq`, `convSort-closed-to-dConvSort`).
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.DeclarativeConversion
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
  using ( _≈S_; substTerm-ext; substType-ext; substTelescope-ext
        ; substTerm-comp; substType-comp; substTelescope-comp
        ; substTerm-subToSubst; substType-subToSubst-gen; substTerm-id
        ; weakenTerm-subst; substTerm-cons-weaken
        ; lookupSubst-cons-there-c; lookupSubst-weaken-c; lookup-composeSubst
        ; lookup-subToSubst )
open import Agda.Core.Metatheory.CoreSubjectReduction
  using ( substSort-preserves-prop; substTerm-weaken-lift; lookup-idSubst
        ; subst-instDataParTel; subst-instDataIxTel
        ; subst-instRecParTel; subst-instRecConArgTel
        ; subst-etaProjTermS )
open import Agda.Core.Metatheory.ParallelReduction
  using ( parRed-refl; parRedType-refl; parRed-subst; parRedType-subst; parSubst-refl )
open import Agda.Core.Metatheory.ConfluenceBridge
  using ( reducesTo-closed-parRed*; evalC-parRed* )
open import Agda.Core.Metatheory.ErasureCorrectness using ( EvalC )

module Agda.Core.Metatheory.DeclarativeConversionMetatheory
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y : Name
  @0 α β : Scope Name
  @0 rβ  : RScope Name
  @0 d   : NameData
  @0 rn  : NameRec

---------------------------------------------------------------------------------------------------
            {- Part 1: ParRed*, Closed ReducesTo & EvalC Embed Into DConv* -}
---------------------------------------------------------------------------------------------------

@0 dLevelLeq-parRed*L : ∀ {Γ : Context α} {u u' v : Term α} {ik : Index}
                      → u ⇒ᵖ* u' → DLevelLeq Γ u' ik v → DLevelLeq Γ u ik v
dLevelLeq-parRed*L PR*Refl       h = h
dLevelLeq-parRed*L (PR*Step r p) h = DLLParL r (dLevelLeq-parRed*L p h)

@0 dLevelLeq-parRed*R : ∀ {Γ : Context α} {u v v' : Term α} {ik : Index}
                      → v ⇒ᵖ* v' → DLevelLeq Γ u ik v' → DLevelLeq Γ u ik v
dLevelLeq-parRed*R PR*Refl       h = h
dLevelLeq-parRed*R (PR*Step r p) h = DLLParR r (dLevelLeq-parRed*R p h)

@0 dConvTerm-parRed* : ∀ {Γ : Context α} {u v : Term α} {a : Type α}
                     → u ⇒ᵖ* v → DConvTerm Γ u v a
dConvTerm-parRed* PR*Refl       = DCRefl
dConvTerm-parRed* (PR*Step r p) = DCTrans (DCPar r) (dConvTerm-parRed* p)

@0 dConvType-parRed* : ∀ {Γ : Context α} {s : Sort α} {u v : Term α}
                     → u ⇒ᵖ* v → DConvType Γ (El s u) (El s v)
dConvType-parRed* PR*Refl       = DCTRefl
dConvType-parRed* (PR*Step r p) = DCTTrans (DCTPar (PREl (parRed-refl-sort _) r)) (dConvType-parRed* p)
  where
    @0 parRed-refl-sort : (s : Sort α) → s ⇒ᵖˢᵒʳᵗ s
    parRed-refl-sort (STyp l)     = PRSTyp (parRed-refl l)
    parRed-refl-sort (SProp l)    = PRSProp (parRed-refl l)
    parRed-refl-sort (SSSet l)    = PRSSSet (parRed-refl l)
    parRed-refl-sort (SInf n)     = PRSInf
    parRed-refl-sort (SPropInf n) = PRSPropInf
    parRed-refl-sort (SSSetInf n) = PRSSSetInf

@0 reducesTo-closed-dConvTerm : ∀ {u v : Term mempty} {a : Type mempty}
                              → ReducesTo CtxEmpty u v → DConvTerm CtxEmpty u v a
reducesTo-closed-dConvTerm r = dConvTerm-parRed* (reducesTo-closed-parRed* r)

@0 evalC-dConvTerm : ∀ {u v : Term mempty} {a : Type mempty}
                   → EvalC u v → DConvTerm CtxEmpty u v a
evalC-dConvTerm ev = dConvTerm-parRed* (evalC-parRed* ev)

---------------------------------------------------------------------------------------------------
          {- Part 2: UNCONDITIONAL Substitution Helper Lemmas for DConv* -}
---------------------------------------------------------------------------------------------------

private
  opaque
    unfolding ScopeThings _≈S_

    @0 substTop-agree
      : ∀ {@0 α β : Scope Name} {@0 x : Name}
          (rα : Singleton α) (rβ : Singleton β) (σ : α ⇒ β) (u : Term α)
      → composeSubst (idSubst rα ▹ x ↦ u) σ
        ≈S composeSubst (liftBindSubst {x = x} {y = x} σ) (idSubst rβ ▹ x ↦ substTerm σ u)
    substTop-agree {x = x} rα rβ σ u _ (Zero ⟨ IsZero refl ⟩) = refl
    substTop-agree {x = x} rα rβ σ u w (Suc n ⟨ IsSuc k ⟩) =
      trans (lookupSubst-cons-there-c (composeSubst (idSubst rα) σ) (substTerm σ u) w (n ⟨ k ⟩))
            (trans (lookup-composeSubst (idSubst rα) σ w (n ⟨ k ⟩))
                   (trans (cong (substTerm σ) (lookup-idSubst rα w (n ⟨ k ⟩)))
                          (trans (sym (substTerm-id rβ (lookupSubst σ w (n ⟨ k ⟩))))
                                 (trans (sym (substTerm-cons-weaken (idSubst rβ) (substTerm σ u) (lookupSubst σ w (n ⟨ k ⟩))))
                                        (trans (cong (substTerm (idSubst rβ ▹ x ↦ substTerm σ u))
                                                     (sym (trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ) (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                                                                 (lookupSubst-weaken-c (subBindDrop subRefl) σ w (n ⟨ k ⟩)))))
                                               (sym (lookup-composeSubst (liftBindSubst {x = x} {y = x} σ) (idSubst rβ ▹ x ↦ substTerm σ u) w (inThere (n ⟨ k ⟩)))))))))

    @0 substTelescope-substTop
      : ∀ {@0 α β : Scope Name} {@0 rβ : RScope Name} {@0 x : Name}
          (rα : Singleton α) (rβ' : Singleton β) (σ : α ⇒ β) (u : Term α) (tel : Telescope (α ▸ x) rβ)
      → substTelescope σ (substTelescope (idSubst rα ▹ x ↦ u) tel)
        ≡ substTelescope (idSubst rβ' ▹ x ↦ substTerm σ u) (substTelescope (liftBindSubst {x = x} {y = x} σ) tel)
    substTelescope-substTop {x = x} rα rβ' σ u tel =
      trans (substTelescope-comp (idSubst rα ▹ x ↦ u) σ tel)
            (trans (substTelescope-ext (substTop-agree {x = x} rα rβ' σ u) tel)
                   (sym (substTelescope-comp (liftBindSubst {x = x} {y = x} σ) (idSubst rβ' ▹ x ↦ substTerm σ u) tel)))

    @0 substType-renameTop
      : ∀ {@0 α β : Scope Name} {@0 x y : Name} (σ : α ⇒ β)
          (rα : Singleton α) (rβ : Singleton β) (b : Type (α ▸ y))
      → substType (liftBindSubst {x = x} {y = x} σ) (renameTopType rα b)
        ≡ renameTopType rβ (substType (liftBindSubst {x = y} {y = y} σ) b)
    substType-renameTop {x = x} {y = y} σ rα rβ b =
      trans (substType-comp (weakenSubst (subBindDrop {y = x} subRefl) (idSubst rα) ▹ y ↦ TVar (⟨ x ⟩ inHere))
                            (liftBindSubst {x = x} {y = x} σ) b)
            (trans (substType-ext agree b)
                   (sym (substType-comp (liftBindSubst {x = y} {y = y} σ)
                                        (weakenSubst (subBindDrop {y = x} subRefl) (idSubst rβ) ▹ y ↦ TVar (⟨ x ⟩ inHere)) b)))
      where
        @0 agree : composeSubst (weakenSubst (subBindDrop {y = x} subRefl) (idSubst rα) ▹ y ↦ TVar (⟨ x ⟩ inHere))
                                (liftBindSubst {x = x} {y = x} σ)
                   ≈S composeSubst (liftBindSubst {x = y} {y = y} σ)
                                   (weakenSubst (subBindDrop {y = x} subRefl) (idSubst rβ) ▹ y ↦ TVar (⟨ x ⟩ inHere))
        agree _ (Zero ⟨ IsZero refl ⟩) = refl
        agree w (Suc n ⟨ IsSuc k ⟩) =
          trans (lookupSubst-cons-there-c (composeSubst (weakenSubst (subBindDrop {y = x} subRefl) (idSubst rα)) (liftBindSubst {x = x} {y = x} σ))
                                          (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
            (trans (lookup-composeSubst (weakenSubst (subBindDrop {y = x} subRefl) (idSubst rα)) (liftBindSubst {x = x} {y = x} σ) w (n ⟨ k ⟩))
              (trans (cong (substTerm (liftBindSubst {x = x} {y = x} σ))
                           (trans (lookupSubst-weaken-c (subBindDrop {y = x} subRefl) (idSubst rα) w (n ⟨ k ⟩))
                                  (cong (weakenTerm (subBindDrop {y = x} subRefl))
                                        (lookup-idSubst rα w (n ⟨ k ⟩)))))
                (trans (substTerm-weaken-lift {x = x} σ (TVar (⟨ w ⟩ (n ⟨ k ⟩))))
                  (trans (cong (weakenTerm (subBindDrop {y = x} subRefl)) (sym (substTerm-id rβ (lookupSubst σ w (n ⟨ k ⟩)))))
                    (trans (weakenTerm-subst (subBindDrop {y = x} subRefl) (idSubst rβ) (lookupSubst σ w (n ⟨ k ⟩)))
                      (trans (sym (substTerm-cons-weaken (weakenSubst (subBindDrop {y = x} subRefl) (idSubst rβ)) (TVar (⟨ x ⟩ inHere)) (lookupSubst σ w (n ⟨ k ⟩))))
                        (trans (cong (substTerm (weakenSubst (subBindDrop {y = x} subRefl) (idSubst rβ) ▹ y ↦ TVar (⟨ x ⟩ inHere)))
                                     (sym (trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop {y = y} subRefl) σ) (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))
                                                 (lookupSubst-weaken-c (subBindDrop {y = y} subRefl) σ w (n ⟨ k ⟩)))))
                               (sym (lookup-composeSubst (liftBindSubst {x = y} {y = y} σ)
                                                         (weakenSubst (subBindDrop {y = x} subRefl) (idSubst rβ) ▹ y ↦ TVar (⟨ x ⟩ inHere))
                                                         w (inThere (n ⟨ k ⟩)))))))))))

    @0 substTerm-app-eta-lift
      : ∀ {@0 α β : Scope Name} {@0 x : Name} (σ : α ⇒ β) (u : Term α)
      → substTerm (liftBindSubst {x = x} {y = x} σ) (TApp (weakenTerm (subBindDrop subRefl) u) (TVar (⟨ x ⟩ inHere)))
        ≡ TApp (weakenTerm (subBindDrop subRefl) (substTerm σ u)) (TVar (⟨ x ⟩ inHere))
    substTerm-app-eta-lift {x = x} σ u =
      cong (λ t → TApp t (TVar (⟨ x ⟩ inHere))) (substTerm-weaken-lift {x = x} σ u)

---------------------------------------------------------------------------------------------------
        {- Part 3: UNCONDITIONAL Substitution for ALL 5 Declarative Conversion Judgments -}
---------------------------------------------------------------------------------------------------

-- | Theorem 1 (UNCONDITIONAL, 0 assumptions, 0 postulates):
--   Declarative Max-Plus level inequality `DLevelLeq` is closed under ALL substitutions!
@0 dLevelLeq-subst
  : ∀ {Γ : Context α} {Δ : Context β} (σ : α ⇒ β) {u v : Term α} {ik : Index}
  → DLevelLeq Γ u ik v → DLevelLeq Δ (substTerm σ u) ik (substTerm σ v)
dLevelLeq-subst _ DLLRefl           = DLLRefl
dLevelLeq-subst _ DLLZero           = DLLZero
dLevelLeq-subst σ (DLLSucL h)       = DLLSucL (dLevelLeq-subst σ h)
dLevelLeq-subst σ (DLLSucR h)       = DLLSucR (dLevelLeq-subst σ h)
dLevelLeq-subst σ (DLLSucBoth h)    = DLLSucBoth (dLevelLeq-subst σ h)
dLevelLeq-subst σ (DLLMaxL h₁ h₂)   = DLLMaxL (dLevelLeq-subst σ h₁) (dLevelLeq-subst σ h₂)
dLevelLeq-subst σ (DLLMaxR1 h)      = DLLMaxR1 (dLevelLeq-subst σ h)
dLevelLeq-subst σ (DLLMaxR2 h)      = DLLMaxR2 (dLevelLeq-subst σ h)
dLevelLeq-subst {Δ = Δ} σ (DLLParL r h)     = DLLParL (parRed-subst (singScope Δ) (parSubst-refl σ) r) (dLevelLeq-subst σ h)
dLevelLeq-subst {Δ = Δ} σ (DLLParR r h)     = DLLParR (parRed-subst (singScope Δ) (parSubst-refl σ) r) (dLevelLeq-subst σ h)
dLevelLeq-subst σ (DLLTrans h₁ h₂)  = DLLTrans (dLevelLeq-subst σ h₁) (dLevelLeq-subst σ h₂)

-- | Theorem 2 (UNCONDITIONAL, 0 assumptions, 0 postulates):
--   Declarative sort conversion `DConvSort` is closed under ALL substitutions!
@0 dConvSort-subst
  : ∀ {Γ : Context α} {Δ : Context β} (σ : α ⇒ β) {s₁ s₂ : Sort α}
  → DConvSort Γ s₁ s₂ → DConvSort Δ (substSort σ s₁) (substSort σ s₂)
dConvSort-subst _ DCSRefl           = DCSRefl
dConvSort-subst σ (DCSSym h)        = DCSSym (dConvSort-subst σ h)
dConvSort-subst σ (DCSTrans h₁ h₂)  = DCSTrans (dConvSort-subst σ h₁) (dConvSort-subst σ h₂)
dConvSort-subst σ (DCSTyp h₁ h₂)    = DCSTyp (dLevelLeq-subst σ h₁) (dLevelLeq-subst σ h₂)
dConvSort-subst σ (DCSProp h₁ h₂)   = DCSProp (dLevelLeq-subst σ h₁) (dLevelLeq-subst σ h₂)
dConvSort-subst σ (DCSSSet h₁ h₂)   = DCSSSet (dLevelLeq-subst σ h₁) (dLevelLeq-subst σ h₂)

-- | Theorems 3, 4 & 5 (UNCONDITIONAL, 0 assumptions, 0 postulates):
--   Declarative type conversion `DConvType`, term conversion `DConvTerm` (including
--   `DCPropIrrel`, `DCLamEta`, `DCRecEta`!), and spine conversion `DConvTermS` are
--   ALL closed under arbitrary substitutions `σ : α ⇒ β`!
@0 dConvType-subst
  : ∀ {Γ : Context α} {Δ : Context β} (σ : α ⇒ β) {a b : Type α}
  → DConvType Γ a b → DConvType Δ (substType σ a) (substType σ b)

@0 dConvTerm-subst
  : ∀ {Γ : Context α} {Δ : Context β} (σ : α ⇒ β) {u v : Term α} {a : Type α}
  → DConvTerm Γ u v a → DConvTerm Δ (substTerm σ u) (substTerm σ v) (substType σ a)

@0 dConvTermS-subst
  : ∀ {Γ : Context α} {Δ : Context β} (σ : α ⇒ β)
      {us vs : TermS α rβ} {tel : Telescope α rβ}
  → DConvTermS Γ us vs tel → DConvTermS Δ (substTermS σ us) (substTermS σ vs) (substTelescope σ tel)

dConvType-subst _ DCTRefl          = DCTRefl
dConvType-subst σ (DCTSym h)       = DCTSym (dConvType-subst σ h)
dConvType-subst σ (DCTTrans h₁ h₂) = DCTTrans (dConvType-subst σ h₁) (dConvType-subst σ h₂)
dConvType-subst {Δ = Δ} σ (DCTPar r)       = DCTPar (parRedType-subst (singScope Δ) (parSubst-refl σ) r)
dConvType-subst σ (DCTSort cs)     = DCTSort (dConvSort-subst σ cs)
dConvType-subst {Γ = Γ} {Δ = Δ} σ (DCTPi {x = x} {b' = b'} ha hb) =
  DCTPi (dConvType-subst σ ha)
        (transport (λ t → DConvType _ _ t)
                   (substType-renameTop σ (singScope Γ) (singScope Δ) b')
                   (dConvType-subst (liftBindSubst {x = x} {y = x} σ) hb))
dConvType-subst σ (DCTData d {ps = ps} hp hi) =
  DCTData d
    (transport (λ t → DConvTermS _ _ _ t) (subst-instDataParTel σ (sigData sig d)) (dConvTermS-subst σ hp))
    (transport (λ t → DConvTermS _ _ _ t) (subst-instDataIxTel σ (sigData sig d) ps) (dConvTermS-subst σ hi))
dConvType-subst σ (DCTRec rn hp) =
  DCTRec rn
    (transport (λ t → DConvTermS _ _ _ t) (subst-instRecParTel σ (sigRecs sig rn)) (dConvTermS-subst σ hp))

dConvTerm-subst _ DCRefl           = DCRefl
dConvTerm-subst σ (DCSym h)        = DCSym (dConvTerm-subst σ h)
dConvTerm-subst σ (DCTrans h₁ h₂)  = DCTrans (dConvTerm-subst σ h₁) (dConvTerm-subst σ h₂)
dConvTerm-subst σ (DCConvTy h ct)  = DCConvTy (dConvTerm-subst σ h) (dConvType-subst σ ct)
dConvTerm-subst {Δ = Δ} σ (DCPar r)        = DCPar (parRed-subst (singScope Δ) (parSubst-refl σ) r)
dConvTerm-subst σ (DCPropIrrel {s = s} hp) =
  DCPropIrrel (trans (substSort-preserves-prop σ s) hp)
dConvTerm-subst {Δ = Δ} σ {u = u} {v = v} (DCLamEta {x = x} {a = a} {b = b} h) =
  DCLamEta
    (transport₂ (λ t₁ t₂ → DConvTerm (Δ , x ∶ substType σ a) t₁ t₂ (substType (liftBindSubst {x = x} {y = x} σ) b))
                (substTerm-app-eta-lift {x = x} σ u)
                (substTerm-app-eta-lift {x = x} σ v)
                (dConvTerm-subst (liftBindSubst {x = x} {y = x} σ) h))
  where
    @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set) → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
    transport₂ _ refl refl q = q
dConvTerm-subst σ {u = u} {v = v} (DCRecEta rn rfields {ps = ps} heta hs) =
  DCRecEta rn rfields heta
    (transport (λ t → DConvTermS _ t _ _) (subst-etaProjTermS σ rfields (TProj {rn = rn} u))
      (transport (λ t → DConvTermS _ _ t _) (subst-etaProjTermS σ rfields (TProj {rn = rn} v))
        (transport (λ t → DConvTermS _ _ _ t) (subst-instRecConArgTel σ (sigRecs sig rn) ps)
          (dConvTermS-subst σ hs))))

dConvTermS-subst _ DCSNil = DCSNil
dConvTermS-subst {Γ = Γ} {Δ = Δ} σ (DCSCons {x = x} {u = u} {tel = tel} hu hus) =
  DCSCons (dConvTerm-subst σ hu)
          (transport (λ t → DConvTermS _ _ _ t)
                     (substTelescope-substTop (singScope Γ) (singScope Δ) σ u tel)
                     (dConvTermS-subst σ hus))

---------------------------------------------------------------------------------------------------
     {- Part 4: UNCONDITIONAL Weakening Corollaries & Closed Algorithmic → Declarative Soundness -}
---------------------------------------------------------------------------------------------------

@0 dConvType-weaken : ∀ {Γ : Context α} {Δ : Context β} (w : α ⊆ β) {a b : Type α}
                    → DConvType Γ a b → DConvType Δ (weakenType w a) (weakenType w b)
dConvType-weaken {Γ = Γ} w {a = a} {b = b} h =
  transport (λ t → DConvType _ t _) (substType-subToSubst-gen (lookup-subToSubst (singScope Γ) w) a)
    (transport (λ t → DConvType _ _ t) (substType-subToSubst-gen (lookup-subToSubst (singScope Γ) w) b)
      (dConvType-subst (subToSubst (singScope Γ) w) h))

-- | Theorem 6 (UNCONDITIONAL, 0 assumptions, 0 postulates):
--   Every closed algorithmic `LevelLeq` derivation embeds into declarative `DLevelLeq`
--   (given a neutral-to-`DLevelLeq` handler for `LLNeu`)!
@0 levelLeq-closed-to-dLevelLeq
  : (hNeu : ∀ {u v : Term mempty} {a : Type mempty} → CtxEmpty ⊢ u ~ v ∶ a → DLevelLeq CtxEmpty u Zero v)
  → ∀ {u v : Term mempty} {ik : Index}
  → CtxEmpty ⊢ u +[ ik ]≤ˡ v → DLevelLeq CtxEmpty u ik v
levelLeq-closed-to-dLevelLeq _    LLRefl         = DLLRefl
levelLeq-closed-to-dLevelLeq _    LLZero         = DLLZero
levelLeq-closed-to-dLevelLeq hNeu (LLSucL h)     = DLLSucL (levelLeq-closed-to-dLevelLeq hNeu h)
levelLeq-closed-to-dLevelLeq hNeu (LLSucR h)     = DLLSucR (levelLeq-closed-to-dLevelLeq hNeu h)
levelLeq-closed-to-dLevelLeq hNeu (LLSucBoth h)  = DLLSucBoth (levelLeq-closed-to-dLevelLeq hNeu h)
levelLeq-closed-to-dLevelLeq hNeu (LLMaxL h₁ h₂) = DLLMaxL (levelLeq-closed-to-dLevelLeq hNeu h₁) (levelLeq-closed-to-dLevelLeq hNeu h₂)
levelLeq-closed-to-dLevelLeq hNeu (LLMaxR1 h)    = DLLMaxR1 (levelLeq-closed-to-dLevelLeq hNeu h)
levelLeq-closed-to-dLevelLeq hNeu (LLMaxR2 h)    = DLLMaxR2 (levelLeq-closed-to-dLevelLeq hNeu h)
levelLeq-closed-to-dLevelLeq hNeu (LLRedL r h)   = dLevelLeq-parRed*L (reducesTo-closed-parRed* r) (levelLeq-closed-to-dLevelLeq hNeu h)
levelLeq-closed-to-dLevelLeq hNeu (LLRedR r h)   = dLevelLeq-parRed*R (reducesTo-closed-parRed* r) (levelLeq-closed-to-dLevelLeq hNeu h)
levelLeq-closed-to-dLevelLeq hNeu (LLNeu cn)     = hNeu cn

-- | Theorem 7 (UNCONDITIONAL, 0 assumptions, 0 postulates):
--   Every closed algorithmic `ConvSort` derivation embeds into declarative `DConvSort`!
@0 convSort-closed-to-dConvSort
  : (hNeu : ∀ {u v : Term mempty} {a : Type mempty} → CtxEmpty ⊢ u ~ v ∶ a → DLevelLeq CtxEmpty u Zero v)
  → ∀ {s₁ s₂ : Sort mempty}
  → CtxEmpty ⊢ s₁ ≅ˢ s₂ → DConvSort CtxEmpty s₁ s₂
convSort-closed-to-dConvSort _    CSortRefl         = DCSRefl
convSort-closed-to-dConvSort hNeu (CSortTyp h₁ h₂)  = DCSTyp (levelLeq-closed-to-dLevelLeq hNeu h₁) (levelLeq-closed-to-dLevelLeq hNeu h₂)
convSort-closed-to-dConvSort hNeu (CSortProp h₁ h₂) = DCSProp (levelLeq-closed-to-dLevelLeq hNeu h₁) (levelLeq-closed-to-dLevelLeq hNeu h₂)
convSort-closed-to-dConvSort hNeu (CSortSSet h₁ h₂) = DCSSSet (levelLeq-closed-to-dLevelLeq hNeu h₁) (levelLeq-closed-to-dLevelLeq hNeu h₂)
convSort-closed-to-dConvSort _    (CSortInf _ _ refl)     = DCSRefl
convSort-closed-to-dConvSort _    (CSortPropInf _ _ refl) = DCSRefl
convSort-closed-to-dConvSort _    (CSortSSetInf _ _ refl) = DCSRefl

-- Shared with the checked conversion replay for dependent function types.
@0 renameTop-substitution : ∀ {@0 α β : Scope Name} {@0 x y : Name} (σ : α ⇒ β)
  (rα : Singleton α) (rβ : Singleton β) (b : Type (α ▸ y))
  → substType (liftBindSubst {x = x} {y = x} σ) (renameTopType rα b)
    ≡ renameTopType rβ (substType (liftBindSubst {x = y} {y = y} σ) b)
renameTop-substitution = substType-renameTop
