{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory (Stage 3B):
--   Production Core Telescope & Signature Algebra, `piSort` Weakening & 2LTT/Prop Laws,
--   Production Krivine Machine (`Reduce.agda`) Determinism & Exact Weakening,
--   Full Weakening of ALL 10 Core Conversion & Subtyping Judgments (`Rules/Conversion.agda` + `SortLeq`),
--   Unification Guard Soundness (`IsCtxVar-not-let`, `swapTopSubst-inv`),
--   and Core Typing Weakening (`TyTerm-wk`, `TyTermS-wk`, `WfSort-wk`, `WfType-wk`).
--
--   Zero postulates, zero `trustMe`, zero `{-# TERMINATING #-}`, zero warnings.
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
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreMetatheory
  using ( funSort-strict-dominant-L; funSort-strict-dominant-R
        ; funSort-fibrant-closed; funSort-prop-codomain
        ; weakenSort-preserves-strict; weakenSort-preserves-prop )

module Agda.Core.Metatheory.CoreTypingMetatheory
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

---------------------------------------------------------------------------------------------------
                               {- 0. Small Equality & Scope Helpers -}
---------------------------------------------------------------------------------------------------

@0 sing-eq : ∀ {A : Set} {@0 a : A} (r1 r2 : Singleton a) → r1 ≡ r2
sing-eq (x ⟨ refl ⟩) (.x ⟨ refl ⟩) = refl

@0 just-inj : ∀ {A : Set} {a b : A} → Just a ≡ Just b → a ≡ b
just-inj refl = refl

@0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂}
         → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
cong₃ _ refl refl refl = refl

opaque
  unfolding ScopeThings RScope extScope subToSubst substExtScopeKeep
            etaProjTermS lookupNameRinTel termSrepeat addTel

  -------------------------------------------------------------------------------------------------
               {- PART 1: Core Telescope, Signature Instantiation, & `piSort` Algebra -}
  -------------------------------------------------------------------------------------------------

  -- 1.1 Telescope Weakening & Substitution Laws

  @0 weakenTel-subst : (p : β ⊆ γ) (σ : α ⇒ β) (tel : Telescope α rβ)
                     → weakenTel p (substTelescope σ tel) ≡ substTelescope (weakenSubst p σ) tel
  weakenTel-subst _ _ EmptyTel              = refl
  weakenTel-subst p σ (ExtendTel qt w a tel) =
    cong₂ (ExtendTel qt w) (weakenType-subst p σ a)
          (trans (weakenTel-subst (subBindKeep p) (liftBindSubst σ) tel)
                 (substTelescope-ext (weakenSubst-liftBind p σ) tel))

  -- 1.2 `weakenSubst` over `extSubst` & `idSubst`

  @0 weakenSubst-extSubst : (p : β ⊆ γ) (σ : α ⇒ β) (ts : TermS β rβ)
                          → weakenSubst p (extSubst σ ts) ≡ extSubst (weakenSubst p σ) (weakenTermS p ts)
  weakenSubst-extSubst _ _ TSNil         = refl
  weakenSubst-extSubst p σ (TSCons u us) = weakenSubst-extSubst p (σ ▹ _ ↦ u) us

  @0 lookup-weakenSubst-idSubst : (p : α ⊆ β) (rα : Singleton α)
                                → ∀ (@0 w) (k : w ∈ α)
                                → lookupSubst (weakenSubst p (idSubst rα)) w k ≡ TVar (⟨ w ⟩ coerce p k)
  lookup-weakenSubst-idSubst p rα w k =
    trans (lookupSubst-weaken-c p (idSubst rα) w k)
          (trans (cong (weakenTerm p) (trans (lookup-subToSubst rα subRefl w k)
                                             (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subRefl k))))
                 refl)

  -- 1.3 Signature Instantiation Weakening Commutation

  @0 weaken-getType : (p : α ⊆ β) (f : NameIn defScope)
                    → weakenType p (getType sig f) ≡ getType sig f
  weaken-getType p f = weakenType-subst p ⌈⌉ (fst (sigDefs sig f))

  @0 weaken-instDataParTel : (p : α ⊆ β) (dt : Datatype d)
                           → weakenTel p (instDataParTel dt) ≡ instDataParTel dt
  weaken-instDataParTel p dt = weakenTel-subst p ⌈⌉ (dataParTel dt)

  @0 weaken-instDataIxTel : (p : α ⊆ β) (dt : Datatype d) (pars : TermS α (dataParScope d))
                          → weakenTel p (instDataIxTel dt pars) ≡ instDataIxTel dt (weakenTermS p pars)
  weaken-instDataIxTel p dt pars =
    trans (weakenTel-subst p (extSubst ⌈⌉ pars) (dataIxTel dt))
          (cong (λ σ → substTelescope σ (dataIxTel dt)) (weakenSubst-extSubst p ⌈⌉ pars))

  @0 weaken-instDataSort : (p : α ⊆ β) (dt : Datatype d) (pars : TermS α (dataParScope d))
                         → weakenSort p (instDataSort dt pars) ≡ instDataSort dt (weakenTermS p pars)
  weaken-instDataSort p dt pars =
    trans (weakenSort-subst p (extSubst ⌈⌉ pars) (dataSort dt))
          (cong (λ σ → substSort σ (dataSort dt)) (weakenSubst-extSubst p ⌈⌉ pars))

  @0 weaken-instConIndTel : {@0 d : NameData} {@0 c : NameDataCon d}
                            (p : α ⊆ β) (con : DataConstructor c) (pars : TermS α (dataParScope d))
                          → weakenTel p (instConIndTel con pars) ≡ instConIndTel con (weakenTermS p pars)
  weaken-instConIndTel p con pars =
    trans (weakenTel-subst p (extSubst ⌈⌉ pars) (conIndTel con))
          (cong (λ σ → substTelescope σ (conIndTel con)) (weakenSubst-extSubst p ⌈⌉ pars))

  @0 weaken-instConIx : {@0 d : NameData} {@0 c : NameDataCon d}
                        (p : α ⊆ β) (con : DataConstructor c)
                        (pars : TermS α (dataParScope d)) (us : TermS α (dataFieldScope c))
                      → weakenTermS p (instConIx con pars us) ≡ instConIx con (weakenTermS p pars) (weakenTermS p us)
  weaken-instConIx p con pars us =
    trans (weakenTermS-subst p (extSubst (extSubst ⌈⌉ pars) us) (conIx con))
          (cong (λ σ → substTermS σ (conIx con))
                (trans (weakenSubst-extSubst p (extSubst ⌈⌉ pars) us)
                       (cong (λ σ → extSubst σ (weakenTermS p us)) (weakenSubst-extSubst p ⌈⌉ pars))))

  @0 weaken-instRecParTel : (p : α ⊆ β) (rt : Record rn)
                          → weakenTel p (instRecParTel rt) ≡ instRecParTel rt
  weaken-instRecParTel p rt = weakenTel-subst p ⌈⌉ (recParTel rt)

  @0 weaken-instRecConArgTel : (p : α ⊆ β) (rt : Record rn) (pars : TermS α (recParScope rn))
                             → weakenTel p (instRecConArgTel rt pars) ≡ instRecConArgTel rt (weakenTermS p pars)
  weaken-instRecConArgTel p rt pars =
    trans (weakenTel-subst p (extSubst ⌈⌉ pars) (recConArgTel rt))
          (cong (λ σ → substTelescope σ (recConArgTel rt)) (weakenSubst-extSubst p ⌈⌉ pars))

  @0 weaken-instRecSort : (p : α ⊆ β) (rt : Record rn) (pars : TermS α (recParScope rn))
                        → weakenSort p (instRecSort rt pars) ≡ instRecSort rt (weakenTermS p pars)
  weaken-instRecSort p rt pars =
    trans (weakenSort-subst p (extSubst ⌈⌉ pars) (recSort rt))
          (cong (λ σ → substSort σ (recSort rt)) (weakenSubst-extSubst p ⌈⌉ pars))

  @0 weaken-dataConstructorType :
       {@0 d : NameData} {@0 c : NameDataCon d}
       (p : α ⊆ β) (dt : Datatype d) (con : DataConstructor c)
       (pars : TermS α (dataParScope d)) (us : TermS α (dataFieldScope c))
     → weakenType p (dataConstructorType dt con pars us)
       ≡ dataConstructorType dt con (weakenTermS p pars) (weakenTermS p us)
  weaken-dataConstructorType p dt con pars us =
    cong₂ El (weaken-instDataSort p dt pars)
             (cong (TData _ (weakenTermS p pars)) (weaken-instConIx p con pars us))

  @0 weaken-recordConstructorType :
       (p : α ⊆ β) (rt : Record rn) (pars : TermS α (recParScope rn))
     → weakenType p (recordConstructorType rt pars)
       ≡ recordConstructorType rt (weakenTermS p pars)
  weaken-recordConstructorType p rt pars =
    cong (λ s → El s (TRec _ (weakenTermS p pars))) (weaken-instRecSort p rt pars)

  -- 1.4 `substTop`, `renameTopType`, `etaProjTermS`, `lookupNameRinTermS`, `lookupNameRinTel`, `termSrepeat`

  @0 weakenType-substTop :
       (p : α ⊆ β) (rα : Singleton α) (rβ : Singleton β)
       (u : Term α) (b : Type (α ▸ x))
     → weakenType p (substTop rα u b)
       ≡ substTop rβ (weakenTerm p u) (weakenType (subBindKeep {y = x} p) b)
  weakenType-substTop {α = α} {x = x} p rα rβ u b =
    trans (weakenType-subst p (idSubst rα ▹ x ↦ u) b)
          (sym (substType-weaken-gen {p = subBindKeep {y = x} p}
                                     {σ = idSubst rβ ▹ x ↦ weakenTerm p u}
                                     {τ = weakenSubst p (idSubst rα ▹ x ↦ u)}
                                     agree b))
    where
      @0 agree : ∀ (@0 w) (k : w ∈ (α ▸ x))
               → lookupSubst (idSubst rβ ▹ x ↦ weakenTerm p u) w (coerce (subBindKeep {y = x} p) k)
                 ≡ lookupSubst (weakenSubst p (idSubst rα ▹ x ↦ u)) w k
      agree _ (Zero ⟨ IsZero refl ⟩) = refl
      agree w (Suc n ⟨ IsSuc k ⟩) =
        trans (cong (lookupSubst (idSubst rβ ▹ x ↦ weakenTerm p u) w) (coerce-subBindKeep-there p (n ⟨ k ⟩)))
              (trans (lookupSubst-cons-there-c (idSubst rβ) (weakenTerm p u) w (coerce p (n ⟨ k ⟩)))
                     (trans (lookup-subToSubst rβ subRefl w (coerce p (n ⟨ k ⟩)))
                            (trans (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subRefl (coerce p (n ⟨ k ⟩))))
                                   (trans (sym (lookup-weakenSubst-idSubst p rα w (n ⟨ k ⟩)))
                                          (sym (lookupSubst-cons-there-c (weakenSubst p (idSubst rα)) (weakenTerm p u) w (n ⟨ k ⟩)))))))

  @0 weakenTel-substTop :
       (p : α ⊆ β) (rα : Singleton α) (sβ : Singleton β)
       (u : Term α) (tel : Telescope (α ▸ x) rβ)
     → weakenTel p (substTelescope (idSubst rα ▹ x ↦ u) tel)
       ≡ substTelescope (idSubst sβ ▹ x ↦ weakenTerm p u) (weakenTel (subBindKeep {y = x} p) tel)
  weakenTel-substTop {α = α} {x = x} p rα sβ u tel =
    trans (weakenTel-subst p (idSubst rα ▹ x ↦ u) tel)
          (sym (substTel-wk-gen (subBindKeep {y = x} p) (idSubst sβ ▹ x ↦ weakenTerm p u)
                                (weakenSubst p (idSubst rα ▹ x ↦ u)) agree tel))
    where
      @0 agree : ∀ (@0 w) (k : w ∈ (α ▸ x))
               → lookupSubst (idSubst sβ ▹ x ↦ weakenTerm p u) w (coerce (subBindKeep {y = x} p) k)
                 ≡ lookupSubst (weakenSubst p (idSubst rα ▹ x ↦ u)) w k
      agree _ (Zero ⟨ IsZero refl ⟩) = refl
      agree w (Suc n ⟨ IsSuc k ⟩) =
        trans (cong (lookupSubst (idSubst sβ ▹ x ↦ weakenTerm p u) w) (coerce-subBindKeep-there p (n ⟨ k ⟩)))
              (trans (lookupSubst-cons-there-c (idSubst sβ) (weakenTerm p u) w (coerce p (n ⟨ k ⟩)))
                     (trans (lookup-subToSubst sβ subRefl w (coerce p (n ⟨ k ⟩)))
                            (trans (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subRefl (coerce p (n ⟨ k ⟩))))
                                   (trans (sym (lookup-weakenSubst-idSubst p rα w (n ⟨ k ⟩)))
                                          (sym (lookupSubst-cons-there-c (weakenSubst p (idSubst rα)) (weakenTerm p u) w (n ⟨ k ⟩)))))))

      @0 substTel-wk-gen : ∀ {@0 α₁ α₂ β₁ rδ} (q : α₁ ⊆ α₂) (σ : α₂ ⇒ β₁) (τ : α₁ ⇒ β₁)
                         → (∀ (@0 w) (k : w ∈ α₁) → lookupSubst σ w (coerce q k) ≡ lookupSubst τ w k)
                         → (t : Telescope α₁ rδ)
                         → substTelescope σ (weakenTel q t) ≡ substTelescope τ t
      substTel-wk-gen _ _ _ _ EmptyTel              = refl
      substTel-wk-gen q σ τ h (ExtendTel qt w a ts) =
        cong₂ (ExtendTel qt w) (substType-weaken-gen {p = q} {σ = σ} {τ = τ} h a)
              (substTel-wk-gen (subBindKeep q) (liftBindSubst σ) (liftBindSubst τ)
                               (lift-compSub-agree {p = q} {σ = σ} {τ = τ} h) ts)

  @0 weaken-renameTopType :
       {@0 x y : Name}
       (p : α ⊆ β) (rα : Singleton α) (sβ : Singleton β) (b : Type (α ▸ y))
     → weakenType (subBindKeep {y = x} p) (renameTopType {x = y} {y = x} rα b)
       ≡ renameTopType {x = y} {y = x} sβ (weakenType (subBindKeep {y = y} p) b)
  weaken-renameTopType {α = α} {x = x} {y = y} p rα sβ b =
    trans (weakenType-subst (subBindKeep {y = x} p) (liftBindSubst {x = y} {y = x} (idSubst rα)) b)
          (sym (substType-weaken-gen {p = subBindKeep {y = y} p}
                                     {σ = liftBindSubst {x = y} {y = x} (idSubst sβ)}
                                     {τ = weakenSubst (subBindKeep {y = x} p) (liftBindSubst {x = y} {y = x} (idSubst rα))}
                                     agree b))
    where
      @0 agree : ∀ (@0 w) (k : w ∈ (α ▸ y))
               → lookupSubst (liftBindSubst {x = y} {y = x} (idSubst sβ)) w (coerce (subBindKeep {y = y} p) k)
                 ≡ lookupSubst (weakenSubst (subBindKeep {y = x} p) (liftBindSubst {x = y} {y = x} (idSubst rα))) w k
      agree _ (Zero ⟨ IsZero refl ⟩) = refl
      agree w (Suc n ⟨ IsSuc k ⟩) =
        trans (cong (lookupSubst (liftBindSubst {x = y} {y = x} (idSubst sβ)) w) (coerce-subBindKeep-there p (n ⟨ k ⟩)))
              (trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) (idSubst sβ)) (TVar (⟨ x ⟩ inHere)) w (coerce p (n ⟨ k ⟩)))
                     (trans (lookup-weakenSubst-idSubst (subBindDrop subRefl) sβ w (coerce p (n ⟨ k ⟩)))
                            (trans (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subBindDrop-subRefl {y = x} (coerce p (n ⟨ k ⟩))))
                                   (trans (cong (λ j → TVar (⟨ w ⟩ j)) (sym (coerce-subBindKeep-there {y = x} p (n ⟨ k ⟩))))
                                          (trans (cong (λ j → TVar (⟨ w ⟩ coerce (subBindKeep {y = x} p) j)) (sym (coerce-subBindDrop-subRefl {y = x} (n ⟨ k ⟩))))
                                                 (trans (cong (weakenTerm (subBindKeep {y = x} p))
                                                              (sym (lookup-weakenSubst-idSubst (subBindDrop subRefl) rα w (n ⟨ k ⟩))))
                                                        (trans (cong (weakenTerm (subBindKeep {y = x} p))
                                                                     (sym (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) (idSubst rα)) (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))))
                                                               (sym (lookupSubst-weaken-c (subBindKeep {y = x} p) (liftBindSubst {x = y} {y = x} (idSubst rα)) w (inThere (n ⟨ k ⟩)))))))))))

  @0 weaken-etaProjTermS : (p : α ⊆ β) (r : Singleton rβ) (f : NameInR rβ → Term α)
                         → weakenTermS p (etaProjTermS r f)
                           ≡ etaProjTermS r (λ k → weakenTerm p (f k))
  weaken-etaProjTermS _ ([] ⟨ refl ⟩)          _ = refl
  weaken-etaProjTermS p ((Erased _ ∷ s) ⟨ refl ⟩) f =
    cong (TSCons _) (weaken-etaProjTermS p (s ⟨ refl ⟩) (λ where (⟨ y ⟩ q) → f (⟨ y ⟩ inRThere q)))

  @0 lookupNameRinTermS-there : (u : Term α) (us : TermS α rγ) (@0 z : Name) (q : rγ ∋ z)
                              → lookupNameRinTermS (TSCons {x = y} u us) (⟨ z ⟩ (Suc (value q) ⟨ IsSucR (proof q) ⟩))
                                ≡ lookupNameRinTermS us (⟨ z ⟩ q)
  lookupNameRinTermS-there _ _ _ (Zero  ⟨ IsZeroR refl ⟩) = refl
  lookupNameRinTermS-there _ _ _ (Suc _ ⟨ IsSucR _ ⟩)     = refl

  @0 weaken-lookupNameRinTermS : (p : α ⊆ β) (ts : TermS α rβ) (f : NameInR rβ)
                               → lookupNameRinTermS (weakenTermS p ts) f
                                 ≡ weakenTerm p (lookupNameRinTermS ts f)
  weaken-lookupNameRinTermS _ (TSCons _ _)  (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) = refl
  weaken-lookupNameRinTermS p (TSCons u ts) (⟨ y ⟩ (Suc n ⟨ IsSucR q ⟩))    =
    trans (lookupNameRinTermS-there (weakenTerm p u) (weakenTermS p ts) y (n ⟨ q ⟩))
          (trans (weaken-lookupNameRinTermS p ts (⟨ y ⟩ (n ⟨ q ⟩)))
                 (cong (weakenTerm p) (sym (lookupNameRinTermS-there u ts y (n ⟨ q ⟩)))))

  @0 lookupNameRinTel-there : (rα : Singleton α) (u : Term α) (us : TermS α rγ)
                              (qt : Qty) (ty : Type α) (tel : Telescope (α ▸ y) rγ)
                              (@0 z : Name) (q : rγ ∋ z)
                            → lookupNameRinTel rα (TSCons {x = y} u us) (ExtendTel qt y ty tel)
                                               (⟨ z ⟩ (Suc (value q) ⟨ IsSucR (proof q) ⟩))
                              ≡ substTop rα u (lookupNameRinTel (singBind rα) (weakenTermS (subBindDrop subRefl) us) tel (⟨ z ⟩ q))
  lookupNameRinTel-there _ _ _ _ _ _ _ (Zero  ⟨ IsZeroR refl ⟩) = refl
  lookupNameRinTel-there _ _ _ _ _ _ _ (Suc _ ⟨ IsSucR _ ⟩)     = refl

  @0 weaken-lookupNameRinTel : (p : α ⊆ β) (rα : Singleton α) (sβ : Singleton β)
                               (cargs : TermS α rβ) (tel : Telescope α rβ) (f : NameInR rβ)
                             → weakenType p (lookupNameRinTel rα cargs tel f)
                               ≡ lookupNameRinTel sβ (weakenTermS p cargs) (weakenTel p tel) f
  weaken-lookupNameRinTel p rα sβ (TSCons u us) (ExtendTel _ z ty tel) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) =
    trans (weakenType-substTop p rα sβ u (weakenType (subBindDrop subRefl) ty))
          (cong (substTop sβ (weakenTerm p u))
                (trans (weakenType-comp (subBindDrop subRefl) (subBindKeep p) ty)
                       (trans (weakenType-cong (λ j →
                                 trans (sym (coerce-subTrans (subBindDrop subRefl) (subBindKeep p) j))
                                       (trans (cong (coerce (subBindKeep p)) (coerce-subBindDrop-subRefl {y = z} j))
                                              (trans (coerce-subBindKeep-there {y = z} p j)
                                                     (trans (sym (coerce-subBindDrop-subRefl {y = z} (coerce p j)))
                                                            (coerce-subTrans p (subBindDrop subRefl) j))))) ty)
                              (sym (weakenType-comp p (subBindDrop subRefl) ty)))))
  weaken-lookupNameRinTel p rα sβ (TSCons u us) (ExtendTel qt z ty tel) (⟨ w ⟩ (Suc n ⟨ IsSucR q ⟩)) =
    trans (cong (weakenType p) (lookupNameRinTel-there rα u us qt ty tel w (n ⟨ q ⟩)))
          (trans (weakenType-substTop p rα sβ u
                    (lookupNameRinTel (singBind rα) (weakenTermS (subBindDrop subRefl) us) tel (⟨ w ⟩ (n ⟨ q ⟩))))
                 (trans (cong (substTop sβ (weakenTerm p u))
                              (trans (weaken-lookupNameRinTel (subBindKeep p) (singBind rα) (singBind sβ)
                                        (weakenTermS (subBindDrop subRefl) us) tel (⟨ w ⟩ (n ⟨ q ⟩)))
                                     (cong (λ ts → lookupNameRinTel (singBind sβ) ts (weakenTel (subBindKeep p) tel) (⟨ w ⟩ (n ⟨ q ⟩)))
                                           (trans (weakenTermS-comp (subBindDrop subRefl) (subBindKeep p) us)
                                                  (trans (weakenTermS-cong (λ j →
                                                            trans (sym (coerce-subTrans (subBindDrop subRefl) (subBindKeep p) j))
                                                                  (trans (cong (coerce (subBindKeep p)) (coerce-subBindDrop-subRefl {y = z} j))
                                                                         (trans (coerce-subBindKeep-there {y = z} p j)
                                                                                (trans (sym (coerce-subBindDrop-subRefl {y = z} (coerce p j)))
                                                                                       (coerce-subTrans p (subBindDrop subRefl) j))))) us)
                                                         (sym (weakenTermS-comp p (subBindDrop subRefl) us)))))))
                        (sym (lookupNameRinTel-there sβ (weakenTerm p u) (weakenTermS p us) qt (weakenType p ty) (weakenTel (subBindKeep p) tel) w (n ⟨ q ⟩)))))

  @0 weaken-projectionType :
       (p : α ⊆ β) (Γ : Context α) (Δ : Context β)
       (cargs : TermS α (recFieldScope rn)) (rt : Record rn)
       (pars : TermS α (recParScope rn)) (f : NameProj rn)
     → weakenType p (projectionType Γ cargs rt pars f)
       ≡ projectionType Δ (weakenTermS p cargs) rt (weakenTermS p pars) f
  weaken-projectionType p Γ Δ cargs rt pars f =
    trans (weaken-lookupNameRinTel p (singScope Γ) (singScope Δ) cargs (instRecConArgTel rt pars) f)
          (cong (λ tel → lookupNameRinTel (singScope Δ) (weakenTermS p cargs) tel f)
                (weaken-instRecConArgTel p rt pars))

  @0 extSubst-wk-agree :
       ∀ {@0 rδ} (p : α ⊆ β) (σ : β ⇒ γ) (τ : α ⇒ γ) (ts : TermS γ rδ)
     → (∀ {@0 w} (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k)
     → (r : Singleton rδ)
     → ∀ {@0 w} (k : w ∈ (α ◂▸ rδ))
     → lookupSubst (extSubst σ ts) w (coerce (subExtScopeKeep r p) k)
       ≡ lookupSubst (extSubst τ ts) w k
  extSubst-wk-agree _ _ _ TSNil h ([] ⟨ refl ⟩) k = h k
  extSubst-wk-agree {α = α} p σ τ (TSCons {x = y} u us) h ((Erased .y ∷ s) ⟨ refl ⟩) k =
    extSubst-wk-agree (subBindKeep {y = y} p) (σ ▹ y ↦ u) (τ ▹ y ↦ u) us stepAgree (s ⟨ refl ⟩) k
    where
      @0 stepAgree : ∀ {@0 w} (j : w ∈ (α ▸ y))
                   → lookupSubst (σ ▹ y ↦ u) w (coerce (subBindKeep {y = y} p) j)
                     ≡ lookupSubst (τ ▹ y ↦ u) w j
      stepAgree (Zero ⟨ IsZero refl ⟩) = refl
      stepAgree {w} (Suc n ⟨ IsSuc j ⟩) =
        trans (cong (lookupSubst (σ ▹ y ↦ u) w) (coerce-subBindKeep-there p (n ⟨ j ⟩)))
              (trans (lookupSubst-cons-there-c σ u w (coerce p (n ⟨ j ⟩)))
                     (trans (h (n ⟨ j ⟩))
                            (sym (lookupSubst-cons-there-c τ u w (n ⟨ j ⟩)))))

  @0 weaken-caseReturnType :
       (p : α ⊆ β) (Γ : Context α) (Δ : Context β)
       (r : Singleton (dataIxScope d))
       (u : Term α) (ixs : TermS α (dataIxScope d))
       (ret : Type (α ◂▸ dataIxScope d ▸ x))
     → weakenType p (caseReturnType Γ u ixs ret)
       ≡ caseReturnType Δ (weakenTerm p u) (weakenTermS p ixs)
                        (weakenType (subBindKeep {y = x} (subExtScopeKeep r p)) ret)
  weaken-caseReturnType {α = α} {d = d} {x = x} p Γ Δ r u ixs ret =
    trans (weakenType-subst p (extSubst (idSubst (singScope Γ)) ixs ▹ x ↦ u) ret)
          (sym (substType-weaken-gen
                  {p = subBindKeep {y = x} (subExtScopeKeep r p)}
                  {σ = extSubst (idSubst (singScope Δ)) (weakenTermS p ixs) ▹ x ↦ weakenTerm p u}
                  {τ = weakenSubst p (extSubst (idSubst (singScope Γ)) ixs ▹ x ↦ u)}
                  agree ret))
    where
      @0 baseAgree : ∀ {@0 w} (k : w ∈ α)
                   → lookupSubst (idSubst (singScope Δ)) w (coerce p k)
                     ≡ lookupSubst (weakenSubst p (idSubst (singScope Γ))) w k
      baseAgree {w} k =
        trans (lookup-subToSubst (singScope Δ) subRefl w (coerce p k))
              (trans (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subRefl (coerce p k)))
                     (sym (lookup-weakenSubst-idSubst p (singScope Γ) w k)))

      @0 agree : ∀ (@0 w) (k : w ∈ (α ◂▸ dataIxScope d ▸ x))
               → lookupSubst (extSubst (idSubst (singScope Δ)) (weakenTermS p ixs) ▹ x ↦ weakenTerm p u) w
                             (coerce (subBindKeep {y = x} (subExtScopeKeep r p)) k)
                 ≡ lookupSubst (weakenSubst p (extSubst (idSubst (singScope Γ)) ixs ▹ x ↦ u)) w k
      agree _ (Zero ⟨ IsZero refl ⟩) = refl
      agree w (Suc n ⟨ IsSuc k ⟩) =
        trans (cong (lookupSubst (extSubst (idSubst (singScope Δ)) (weakenTermS p ixs) ▹ x ↦ weakenTerm p u) w)
                    (coerce-subBindKeep-there (subExtScopeKeep r p) (n ⟨ k ⟩)))
              (trans (lookupSubst-cons-there-c (extSubst (idSubst (singScope Δ)) (weakenTermS p ixs))
                                               (weakenTerm p u) w (coerce (subExtScopeKeep r p) (n ⟨ k ⟩)))
                     (trans (extSubst-wk-agree p (idSubst (singScope Δ)) (weakenSubst p (idSubst (singScope Γ)))
                                               (weakenTermS p ixs) baseAgree r (n ⟨ k ⟩))
                            (trans (cong (λ σ → lookupSubst σ w (n ⟨ k ⟩))
                                         (sym (weakenSubst-extSubst p (idSubst (singScope Γ)) ixs)))
                                   (sym (lookupSubst-cons-there-c (weakenSubst p (extSubst (idSubst (singScope Γ)) ixs))
                                                                  (weakenTerm p u) w (n ⟨ k ⟩))))))

  -- Helper: `coerce (subExtScopeKeep r p) (inScopeInExtScope r k) ≡ inScopeInExtScope r (coerce p k)`
  @0 coerce-subBindDrop : (q : α ⊆ β) {@0 w : Name} (k : w ∈ α)
                        → coerce (subBindDrop {y = y} q) k ≡ inThere (coerce q k)
  coerce-subBindDrop (⟨ _ ⟩ _) _ = refl

  @0 coerce-subExtScope-gen :
       {@0 α₀ α₁ β₀ β₁ : Scope Name} {@0 rδ : RScope Name}
       (r : Singleton rδ) (p₀ : α₀ ⊆ β₀) (p : α₁ ⊆ β₁)
       (q₁ : α₀ ⊆ α₁) (q₂ : β₀ ⊆ β₁)
     → (∀ {@0 w : Name} (k : w ∈ α₀) → coerce p (coerce q₁ k) ≡ coerce q₂ (coerce p₀ k))
     → ∀ {@0 w : Name} (k : w ∈ α₀)
     → coerce (subExtScopeKeep r p) (coerce (subExtScope r q₁) k)
       ≡ coerce (subExtScope r q₂) (coerce p₀ k)
  coerce-subExtScope-gen ([] ⟨ refl ⟩) _ _ _ _ h k = h k
  coerce-subExtScope-gen ((Erased y ∷ s) ⟨ refl ⟩) p₀ p q₁ q₂ h k =
    coerce-subExtScope-gen (s ⟨ refl ⟩) p₀ (subBindKeep {y = y} p)
      (subBindDrop {y = y} q₁) (subBindDrop {y = y} q₂)
      (λ j → trans (cong (coerce (subBindKeep {y = y} p)) (coerce-subBindDrop q₁ j))
                   (trans (coerce-subBindKeep-there {y = y} p (coerce q₁ j))
                          (trans (cong inThere (h j))
                                 (sym (coerce-subBindDrop q₂ (coerce p₀ j)))))) k

  @0 coerce-subExtScope-comm :
       ∀ {@0 rδ} (r : Singleton rδ) (p : α ⊆ β) {@0 w} (k : w ∈ α)
     → coerce (subExtScopeKeep r p) (coerce (subExtScope r subRefl) k)
       ≡ coerce (subExtScope r subRefl) (coerce p k)
  coerce-subExtScope-comm {α = α} {β = β} {rδ = rδ} r p {w = w} k =
    coerce-subExtScope-gen {α₀ = α} {α₁ = α} {β₀ = β} {β₁ = β} {rδ = rδ} r p p (subRefl {α = α}) (subRefl {α = β})
      (λ {w'} j → trans (cong (coerce p) (coerce-subRefl j)) (sym (coerce-subRefl (coerce p j)))) {w = w} k

  @0 weaken-termSrepeat :
       ∀ {@0 rδ} (r : Singleton rδ) (p : α ⊆ β)
     → weakenTermS (subExtScopeKeep r p) (termSrepeat {α = α} r)
       ≡ termSrepeat {α = β} r
  weaken-termSrepeat ([] ⟨ refl ⟩) _ = refl
  weaken-termSrepeat ((Erased y ∷ s) ⟨ refl ⟩) p =
    cong₂ TSCons
          (cong (λ j → TVar (⟨ y ⟩ j))
                (trans (coerce-subExtScope-comm (s ⟨ refl ⟩) (subBindKeep {y = y} p) inHere)
                       (cong (coerce (subExtScope (s ⟨ refl ⟩) subRefl))
                             (coerce-subBindKeep-here {y = y} p))))
          (weaken-termSrepeat (s ⟨ refl ⟩) (subBindKeep {y = y} p))

  @0 weaken-branchReturnType :
       {@0 d : NameData}
       (p : α ⊆ β) (Γ : Context α) (Δ : Context β)
       (c : NameDataCon d) (con : DataConstructor c)
       (rf : Singleton (dataFieldScope c))
       (ri : Singleton (dataIxScope d))
       (pars : TermS α (dataParScope d))
       (ret : Type (α ◂▸ dataIxScope d ▸ x))
     → weakenType (subExtScopeKeep rf p) (branchReturnType Γ c con rf pars ret)
       ≡ branchReturnType Δ c con rf (weakenTermS p pars)
                          (weakenType (subBindKeep {y = x} (subExtScopeKeep ri p)) ret)
  weaken-branchReturnType {α = α} {x = x} {d = d} p Γ Δ c con rf ri pars ret =
    let pf     = subExtScopeKeep rf p
        cargs1 = termSrepeat rf
        cargs2 = termSrepeat rf
        pars1  = weakenTermS (subExtScope rf subRefl) pars
        pars2  = weakenTermS (subExtScope rf subRefl) (weakenTermS p pars)
        ixs1   = instConIx con pars1 cargs1
        ixs2   = instConIx con pars2 cargs2
        as1    = weakenSubst (subExtScope rf subRefl) (idSubst (singScope Γ))
        as2    = weakenSubst (subExtScope rf subRefl) (idSubst (singScope Δ))
        parsEq : weakenTermS pf pars1 ≡ pars2
        parsEq = trans (weakenTermS-comp (subExtScope rf subRefl) pf pars)
                       (trans (weakenTermS-cong (λ j →
                                 trans (sym (coerce-subTrans (subExtScope rf subRefl) pf j))
                                       (trans (coerce-subExtScope-comm rf p j)
                                              (coerce-subTrans p (subExtScope rf subRefl) j))) pars)
                              (sym (weakenTermS-comp p (subExtScope rf subRefl) pars)))
        ixsEq  : weakenTermS pf ixs1 ≡ ixs2
        ixsEq  = trans (weaken-instConIx pf con pars1 cargs1)
                       (cong₂ (instConIx con) parsEq (weaken-termSrepeat rf p))
        conEq  : weakenTerm pf (TDataCon c cargs1) ≡ TDataCon c cargs2
        conEq  = cong (TDataCon c) (weaken-termSrepeat rf p)
        asEq   : ∀ {@0 w} (k : w ∈ α) → lookupSubst as2 w (coerce p k) ≡ lookupSubst (weakenSubst pf as1) w k
        asEq {w} k =
          trans (lookup-weakenSubst-idSubst (subExtScope rf subRefl) (singScope Δ) w (coerce p k))
                (trans (cong (λ j → TVar (⟨ w ⟩ j)) (sym (coerce-subExtScope-comm rf p k)))
                       (trans (cong (weakenTerm pf) (sym (lookup-weakenSubst-idSubst (subExtScope rf subRefl) (singScope Γ) w k)))
                              (sym (lookupSubst-weaken-c pf as1 w k))))
    in trans (weakenType-subst pf (extSubst as1 ixs1 ▹ x ↦ TDataCon c cargs1) ret)
             (sym (substType-weaken-gen
                     {p = subBindKeep {y = x} (subExtScopeKeep ri p)}
                     {σ = extSubst as2 ixs2 ▹ x ↦ TDataCon c cargs2}
                     {τ = weakenSubst pf (extSubst as1 ixs1 ▹ x ↦ TDataCon c cargs1)}
                     (agree asEq ixsEq conEq) ret))
    where
      @0 agree  : (∀ {@0 w} (k : w ∈ α) → lookupSubst (weakenSubst (subExtScope rf subRefl) (idSubst (singScope Δ))) w (coerce p k)
                                          ≡ lookupSubst (weakenSubst (subExtScopeKeep rf p) (weakenSubst (subExtScope rf subRefl) (idSubst (singScope Γ)))) w k)
                → weakenTermS (subExtScopeKeep rf p) (instConIx con (weakenTermS (subExtScope rf subRefl) pars) (termSrepeat rf))
                  ≡ instConIx con (weakenTermS (subExtScope rf subRefl) (weakenTermS p pars)) (termSrepeat rf)
                → weakenTerm (subExtScopeKeep rf p) (TDataCon c (termSrepeat rf)) ≡ TDataCon c (termSrepeat rf)
                → ∀ (@0 w) (k : w ∈ (α ◂▸ dataIxScope d ▸ x))
                → lookupSubst (extSubst (weakenSubst (subExtScope rf subRefl) (idSubst (singScope Δ)))
                                        (instConIx con (weakenTermS (subExtScope rf subRefl) (weakenTermS p pars)) (termSrepeat rf))
                               ▹ x ↦ TDataCon c (termSrepeat rf)) w
                              (coerce (subBindKeep {y = x} (subExtScopeKeep ri p)) k)
                  ≡ lookupSubst (weakenSubst (subExtScopeKeep rf p)
                                             (extSubst (weakenSubst (subExtScope rf subRefl) (idSubst (singScope Γ)))
                                                       (instConIx con (weakenTermS (subExtScope rf subRefl) pars) (termSrepeat rf))
                                              ▹ x ↦ TDataCon c (termSrepeat rf))) w k
      agree _ _ conEq _ (Zero ⟨ IsZero refl ⟩) = sym conEq
      agree asEq ixsEq _ w (Suc n ⟨ IsSuc k ⟩) =
        let pf     = subExtScopeKeep rf p
            cargs1 = termSrepeat rf
            cargs2 = termSrepeat rf
            ixs1   = instConIx con (weakenTermS (subExtScope rf subRefl) pars) cargs1
            ixs2   = instConIx con (weakenTermS (subExtScope rf subRefl) (weakenTermS p pars)) cargs2
            as1    = weakenSubst (subExtScope rf subRefl) (idSubst (singScope Γ))
            as2    = weakenSubst (subExtScope rf subRefl) (idSubst (singScope Δ))
        in trans (cong (lookupSubst (extSubst as2 ixs2 ▹ x ↦ TDataCon c cargs2) w)
                       (coerce-subBindKeep-there (subExtScopeKeep ri p) (n ⟨ k ⟩)))
                 (trans (lookupSubst-cons-there-c (extSubst as2 ixs2) (TDataCon c cargs2) w
                                                  (coerce (subExtScopeKeep ri p) (n ⟨ k ⟩)))
                        (trans (extSubst-wk-agree p as2 (weakenSubst pf as1) ixs2 asEq ri (n ⟨ k ⟩))
                               (trans (cong (λ ts → lookupSubst (extSubst (weakenSubst pf as1) ts) w (n ⟨ k ⟩)) (sym ixsEq))
                                      (trans (cong (λ σ → lookupSubst σ w (n ⟨ k ⟩)) (sym (weakenSubst-extSubst pf as1 ixs1)))
                                             (sym (lookupSubst-cons-there-c (weakenSubst pf (extSubst as1 ixs1))
                                                                            (weakenTerm pf (TDataCon c cargs1)) w (n ⟨ k ⟩)))))))

-- 1.5 Strengthening & `piSort` Weakening + 2LTT/Prop Soundness

@0 StrComm : ∀ {@0 α₁ β₁ α₂ β₂} → α₁ ⊆ β₁ → α₂ ⊆ β₂ → α₁ ⊆ α₂ → β₁ ⊆ β₂ → Set
StrComm d₁ d₂ wα wβ =
  ∀ {@0 w} (k : w ∈ _)
  → diffCase d₂ (coerce wβ k) (λ k' → Just (TVar (⟨ w ⟩ k'))) (λ _ → Nothing)
    ≡ fmap (weakenTerm wα) (diffCase d₁ k (λ k' → Just (TVar (⟨ w ⟩ k'))) (λ _ → Nothing))

opaque
  unfolding ScopeThings RScope extScope
  @0 strComm-base : (p : α ⊆ β)
                  → StrComm (subBindDrop {y = x} subRefl) (subBindDrop {y = x} subRefl)
                            p (subBindKeep {y = x} p)
  strComm-base _ (Zero ⟨ IsZero refl ⟩) = refl
  strComm-base {x = x} p {w = w} (Suc n ⟨ IsSuc k ⟩) =
    trans (cong (λ j → diffCase (subBindDrop {y = x} subRefl) j (λ k' → Just (TVar (⟨ w ⟩ k'))) (λ _ → Nothing))
                (coerce-subBindKeep-there {y = x} p (n ⟨ k ⟩)))
          (trans (diffDrop-there (coerce p (n ⟨ k ⟩)))
                 (cong (fmap (weakenTerm p)) (sym (diffDrop-there (n ⟨ k ⟩)))))
    where
      @0 diffDrop-there : ∀ {@0 γ₁} (j : w ∈ γ₁)
                        → diffCase (subBindDrop {y = x} subRefl) (inThere j) (λ k' → Just (TVar (⟨ w ⟩ k'))) (λ _ → Nothing)
                          ≡ Just (TVar (⟨ w ⟩ j))
      diffDrop-there (Zero  ⟨ IsZero refl ⟩) = refl
      diffDrop-there (Suc _ ⟨ IsSuc _ ⟩)     = refl

  @0 strComm-keep : ∀ {@0 α₁ β₁ α₂ β₂} {d₁ : α₁ ⊆ β₁} {d₂ : α₂ ⊆ β₂} {wα : α₁ ⊆ α₂} {wβ : β₁ ⊆ β₂}
                  → StrComm d₁ d₂ wα wβ
                  → StrComm (subBindKeep {y = y} d₁) (subBindKeep {y = y} d₂)
                            (subBindKeep {y = y} wα) (subBindKeep {y = y} wβ)
  strComm-keep _ (Zero ⟨ IsZero refl ⟩) = refl
  strComm-keep {y = y} {α₁ = α₁} {d₁ = d₁} {d₂ = d₂} {wα = wα} {wβ = wβ} h {w = w} (Suc n ⟨ IsSuc k ⟩) =
    trans (cong (λ j → diffCase (subBindKeep {y = y} d₂) j (λ k' → Just (TVar (⟨ w ⟩ k'))) (λ _ → Nothing))
                (coerce-subBindKeep-there {y = y} wβ (n ⟨ k ⟩)))
          (trans (diffCase-keep-there d₂ (coerce wβ (n ⟨ k ⟩)))
                 (trans (cong (fmap (weakenTerm (subBindDrop {y = y} subRefl))) (h (n ⟨ k ⟩)))
                        (trans (fmap-weaken-comm (diffCase d₁ (n ⟨ k ⟩) (λ k' → Just (TVar (⟨ w ⟩ k'))) (λ _ → Nothing)))
                               (cong (fmap (weakenTerm (subBindKeep {y = y} wα)))
                                     (sym (diffCase-keep-there d₁ (n ⟨ k ⟩)))))))
    where
      @0 diffCase-keep-there : ∀ {@0 γ₁ γ₂} (d' : γ₁ ⊆ γ₂) (j : w ∈ γ₂)
                             → diffCase (subBindKeep {y = y} d') (inThere j) (λ k' → Just (TVar (⟨ w ⟩ k'))) (λ _ → Nothing)
                               ≡ fmap (weakenTerm (subBindDrop {y = y} subRefl))
                                      (diffCase d' j (λ k' → Just (TVar (⟨ w ⟩ k'))) (λ _ → Nothing))
      diffCase-keep-there (⟨ _ ⟩ sp) j = aux sp j (λ z → z)
        where
          @0 aux : ∀ {@0 a b c e} (s' : a ⋈ b ≡ c) (j' : w ∈ c) (g : w ∈ a → w ∈ e)
                 → inSplitCase s' j' (λ k' → Just (TVar (⟨ w ⟩ inThere (g k')))) (λ _ → Nothing)
                   ≡ fmap (weakenTerm (subBindDrop {y = y} subRefl))
                          (inSplitCase s' j' (λ k' → Just (TVar (⟨ w ⟩ g k'))) (λ _ → Nothing))
          aux EmptyL       (Zero ⟨ IsZero refl ⟩) _ = refl
          aux EmptyL       (Suc _ ⟨ IsSuc _ ⟩)    _ = refl
          aux EmptyR       (Zero ⟨ IsZero refl ⟩) g =
            cong (λ r → Just (TVar (⟨ w ⟩ r))) (sym (coerce-subBindDrop-subRefl {y = y} (g inHere)))
          aux EmptyR       (Suc m ⟨ IsSuc q ⟩)    g =
            cong (λ r → Just (TVar (⟨ w ⟩ r))) (sym (coerce-subBindDrop-subRefl {y = y} (g (inThere (m ⟨ q ⟩)))))
          aux (ConsL _ _)   (Zero ⟨ IsZero refl ⟩) g =
            cong (λ r → Just (TVar (⟨ w ⟩ r))) (sym (coerce-subBindDrop-subRefl {y = y} (g inHere)))
          aux (ConsL _ s')  (Suc m ⟨ IsSuc q ⟩)    g = aux s' (m ⟨ q ⟩) (λ z → g (inThere z))
          aux (ConsR _ _)   (Zero ⟨ IsZero refl ⟩) _ = refl
          aux (ConsR _ s')  (Suc m ⟨ IsSuc q ⟩)    g = aux s' (m ⟨ q ⟩) g

      @0 fmap-weaken-comm : (mt : Maybe (Term α₁))
                          → fmap (weakenTerm (subBindDrop {y = y} subRefl)) (fmap (weakenTerm wα) mt)
                            ≡ fmap (weakenTerm (subBindKeep {y = y} wα)) (fmap (weakenTerm (subBindDrop {y = y} subRefl)) mt)
      fmap-weaken-comm Nothing  = refl
      fmap-weaken-comm (Just t) =
        cong Just (trans (weakenTerm-comp wα (subBindDrop {y = y} subRefl) t)
                         (trans (weakenTerm-cong {p = subTrans wα (subBindDrop {y = y} subRefl)}
                                                 {q = subTrans (subBindDrop {y = y} subRefl) (subBindKeep {y = y} wα)}
                                                 (λ j →
                                   trans (sym (coerce-subTrans wα (subBindDrop {y = y} subRefl) j))
                                         (trans (coerce-subBindDrop-subRefl {y = y} (coerce wα j))
                                                (trans (sym (coerce-subBindKeep-there {y = y} wα j))
                                                       (trans (cong (coerce (subBindKeep {y = y} wα)) (sym (coerce-subBindDrop-subRefl {y = y} j)))
                                                              (coerce-subTrans (subBindDrop {y = y} subRefl) (subBindKeep {y = y} wα) j))))) t)
                                (sym (weakenTerm-comp (subBindDrop {y = y} subRefl) (subBindKeep {y = y} wα) t))))

  @0 strComm-extKeep : ∀ {@0 α₁ β₁ α₂ β₂ rδ} {d₁ : α₁ ⊆ β₁} {d₂ : α₂ ⊆ β₂} {wα : α₁ ⊆ α₂} {wβ : β₁ ⊆ β₂}
                     → (r : Singleton rδ) → StrComm d₁ d₂ wα wβ
                     → StrComm (subExtScopeKeep r d₁) (subExtScopeKeep r d₂)
                               (subExtScopeKeep r wα) (subExtScopeKeep r wβ)
  strComm-extKeep ([] ⟨ refl ⟩)          h = h
  strComm-extKeep ((Erased y ∷ s) ⟨ refl ⟩) h = strComm-extKeep (s ⟨ refl ⟩) (strComm-keep {y = y} h)

@0 fmap-map : ∀ {A B C : Set} (f : B → C) (g : A → B) (mx : Maybe A)
            → fmap f (fmap g mx) ≡ fmap (λ x → f (g x)) mx
fmap-map _ _ Nothing  = refl
fmap-map _ _ (Just _) = refl

@0 fmap-ap2 : ∀ {A1 B1 A2 B2 C1 C2 : Set}
                (f1 : A1 → B1 → C1) (f2 : A2 → B2 → C2)
                (gA : A1 → A2) (gB : B1 → B2) (gC : C1 → C2)
              → (∀ a b → gC (f1 a b) ≡ f2 (gA a) (gB b))
              → (ma : Maybe A1) (mb : Maybe B1)
              → (f2 <$> fmap gA ma <*> fmap gB mb) ≡ fmap gC (f1 <$> ma <*> mb)
fmap-ap2 _ _ _ _ _ _ Nothing  _        = refl
fmap-ap2 _ _ _ _ _ _ (Just _) Nothing  = refl
fmap-ap2 _ _ _ _ _ h (Just a) (Just b) = cong Just (sym (h a b))

@0 fmap-ap3-eq : ∀ {A1 B1 C1 A2 B2 C2 D1 D2 : Set}
                   (f1 : A1 → B1 → C1 → D1) (f2 : A2 → B2 → C2 → D2)
                   (gA : A1 → A2) (gB : B1 → B2) (gC : C1 → C2) (gD : D1 → D2)
                 → (∀ a b c → gD (f1 a b c) ≡ f2 (gA a) (gB b) (gC c))
                 → {ma₁ : Maybe A2} (ma₂ : Maybe A1) → ma₁ ≡ fmap gA ma₂
                 → {mb₁ : Maybe B2} (mb₂ : Maybe B1) → mb₁ ≡ fmap gB mb₂
                 → {mc₁ : Maybe C2} (mc₂ : Maybe C1) → mc₁ ≡ fmap gC mc₂
                 → (f2 <$> ma₁ <*> mb₁ <*> mc₁) ≡ fmap gD (f1 <$> ma₂ <*> mb₂ <*> mc₂)
fmap-ap3-eq _ _ _ _ _ _ _ Nothing  refl _        refl _        refl = refl
fmap-ap3-eq _ _ _ _ _ _ _ (Just _) refl Nothing  refl _        refl = refl
fmap-ap3-eq _ _ _ _ _ _ _ (Just _) refl (Just _) refl Nothing  refl = refl
fmap-ap3-eq _ _ _ _ _ _ h (Just a) refl (Just b) refl (Just c) refl = cong Just (sym (h a b c))

@0 fmap-ap1 : ∀ {A1 A2 B1 B2 : Set} (f1 : A1 → B1) (f2 : A2 → B2) (gA : A1 → A2) (gB : B1 → B2)
              → (∀ a → gB (f1 a) ≡ f2 (gA a))
              → (ma : Maybe A1)
              → (f2 <$> fmap gA ma) ≡ fmap gB (f1 <$> ma)
fmap-ap1 _ _ _ _ _ Nothing  = refl
fmap-ap1 _ _ _ _ h (Just a) = cong Just (sym (h a))

@0 strengthenTerm-weaken-comm     : ∀ {@0 α₁ β₁ α₂ β₂} {d₁ : α₁ ⊆ β₁} {d₂ : α₂ ⊆ β₂} {wα : α₁ ⊆ α₂} {wβ : β₁ ⊆ β₂}
                                  → StrComm d₁ d₂ wα wβ → (t : Term β₁)
                                  → strengthenTerm d₂ (weakenTerm wβ t) ≡ fmap (weakenTerm wα) (strengthenTerm d₁ t)
@0 strengthenTermS-weaken-comm    : ∀ {@0 α₁ β₁ α₂ β₂ rδ} {d₁ : α₁ ⊆ β₁} {d₂ : α₂ ⊆ β₂} {wα : α₁ ⊆ α₂} {wβ : β₁ ⊆ β₂}
                                  → StrComm d₁ d₂ wα wβ → (ts : TermS β₁ rδ)
                                  → strengthenTermS d₂ (weakenTermS wβ ts) ≡ fmap (weakenTermS wα) (strengthenTermS d₁ ts)
@0 strengthenSort-weaken-comm     : ∀ {@0 α₁ β₁ α₂ β₂} {d₁ : α₁ ⊆ β₁} {d₂ : α₂ ⊆ β₂} {wα : α₁ ⊆ α₂} {wβ : β₁ ⊆ β₂}
                                  → StrComm d₁ d₂ wα wβ → (s : Sort β₁)
                                  → strengthenSort d₂ (weakenSort wβ s) ≡ fmap (weakenSort wα) (strengthenSort d₁ s)
@0 strengthenType-weaken-comm     : ∀ {@0 α₁ β₁ α₂ β₂} {d₁ : α₁ ⊆ β₁} {d₂ : α₂ ⊆ β₂} {wα : α₁ ⊆ α₂} {wβ : β₁ ⊆ β₂}
                                  → StrComm d₁ d₂ wα wβ → (a : Type β₁)
                                  → strengthenType d₂ (weakenType wβ a) ≡ fmap (weakenType wα) (strengthenType d₁ a)
@0 strengthenBranch-weaken-comm   : ∀ {@0 α₁ β₁ α₂ β₂} {d₁ : α₁ ⊆ β₁} {d₂ : α₂ ⊆ β₂} {wα : α₁ ⊆ α₂} {wβ : β₁ ⊆ β₂}
                                  → StrComm d₁ d₂ wα wβ → (b : Branch β₁ {d = d} c)
                                  → strengthenBranch d₂ (weakenBranch wβ b) ≡ fmap (weakenBranch wα) (strengthenBranch d₁ b)
@0 strengthenBranches-weaken-comm : ∀ {@0 α₁ β₁ α₂ β₂} {d₁ : α₁ ⊆ β₁} {d₂ : α₂ ⊆ β₂} {wα : α₁ ⊆ α₂} {wβ : β₁ ⊆ β₂}
                                  → StrComm d₁ d₂ wα wβ → (bs : Branches β₁ d cs)
                                  → strengthenBranches d₂ (weakenBranches wβ bs) ≡ fmap (weakenBranches wα) (strengthenBranches d₁ bs)

strengthenTerm-weaken-comm h (TVar (⟨ _ ⟩ k)) = h k
strengthenTerm-weaken-comm _ (TDef _)         = refl
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TData d ps is) =
  trans (cong₂ (λ a b → TData d <$> a <*> b) (strengthenTermS-weaken-comm h ps) (strengthenTermS-weaken-comm h is))
        (fmap-ap2 (TData d) (TData d) (weakenTermS wα) (weakenTermS wα) (weakenTerm wα) (λ _ _ → refl)
                  (strengthenTermS d₁ ps) (strengthenTermS d₁ is))
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TRec rn ps) =
  trans (cong (TRec rn <$>_) (strengthenTermS-weaken-comm h ps))
        (fmap-ap1 (TRec rn) (TRec rn) (weakenTermS wα) (weakenTerm wα) (λ _ → refl) (strengthenTermS d₁ ps))
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TDataCon c vs) =
  trans (cong (TDataCon c <$>_) (strengthenTermS-weaken-comm h vs))
        (fmap-ap1 (TDataCon c) (TDataCon c) (weakenTermS wα) (weakenTerm wα) (λ _ → refl) (strengthenTermS d₁ vs))
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TRecCon rn vs) =
  trans (cong (TRecCon rn <$>_) (strengthenTermS-weaken-comm h vs))
        (fmap-ap1 (TRecCon rn) (TRecCon rn) (weakenTermS wα) (weakenTerm wα) (λ _ → refl) (strengthenTermS d₁ vs))
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TLam w b) =
  trans (cong (TLam w <$>_) (strengthenTerm-weaken-comm (strComm-keep h) b))
        (fmap-ap1 (TLam w) (TLam w) (weakenTerm (subBindKeep wα)) (weakenTerm wα) (λ _ → refl)
                  (strengthenTerm (subBindKeep d₁) b))
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TApp u v) =
  trans (cong₂ (λ a b → TApp <$> a <*> b) (strengthenTerm-weaken-comm h u) (strengthenTerm-weaken-comm h v))
        (fmap-ap2 TApp TApp (weakenTerm wα) (weakenTerm wα) (weakenTerm wα) (λ _ _ → refl)
                  (strengthenTerm d₁ u) (strengthenTerm d₁ v))
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TProj u f) =
  trans (cong ((λ v → TProj v f) <$>_) (strengthenTerm-weaken-comm h u))
        (fmap-ap1 (λ v → TProj v f) (λ v → TProj v f) (weakenTerm wα) (weakenTerm wα) (λ _ → refl)
                  (strengthenTerm d₁ u))
strengthenTerm-weaken-comm {d₁ = d₁} {d₂ = d₂} {wα = wα} {wβ = wβ} h (TCase {x = x} d r u bs m) =
  fmap-ap3-eq (TCase {x = x} d r) (TCase {x = x} d r) (weakenTerm wα) (weakenBranches wα)
              (weakenType (subBindKeep {y = x} (subExtScopeKeep r wα))) (weakenTerm wα)
              (λ _ _ _ → refl)
              (strengthenTerm d₁ u) (strengthenTerm-weaken-comm h u)
              (strengthenBranches d₁ bs) (strengthenBranches-weaken-comm h bs)
              (strengthenType (subBindKeep {y = x} (subExtScopeKeep r d₁)) m)
              (strengthenType-weaken-comm
                 {d₁ = subBindKeep {y = x} (subExtScopeKeep r d₁)}
                 {d₂ = subBindKeep {y = x} (subExtScopeKeep r d₂)}
                 {wα = subBindKeep {y = x} (subExtScopeKeep r wα)}
                 {wβ = subBindKeep {y = x} (subExtScopeKeep r wβ)}
                 (strComm-keep {y = x} (strComm-extKeep r h)) m)
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TPi q w a b) =
  trans (cong₂ (λ x y → TPi q w <$> x <*> y)
               (strengthenType-weaken-comm h a)
               (strengthenType-weaken-comm (strComm-keep h) b))
        (fmap-ap2 (TPi q w) (TPi q w) (weakenType wα) (weakenType (subBindKeep wα)) (weakenTerm wα) (λ _ _ → refl)
                  (strengthenType d₁ a) (strengthenType (subBindKeep d₁) b))
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TSort s) =
  trans (cong (TSort <$>_) (strengthenSort-weaken-comm h s))
        (fmap-ap1 TSort TSort (weakenSort wα) (weakenTerm wα) (λ _ → refl) (strengthenSort d₁ s))
strengthenTerm-weaken-comm _ TLevel = refl
strengthenTerm-weaken-comm _ TLZero = refl
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TLSuc l) =
  trans (cong (TLSuc <$>_) (strengthenTerm-weaken-comm h l))
        (fmap-ap1 TLSuc TLSuc (weakenTerm wα) (weakenTerm wα) (λ _ → refl) (strengthenTerm d₁ l))
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TLMax l1 l2) =
  trans (cong₂ (λ a b → TLMax <$> a <*> b) (strengthenTerm-weaken-comm h l1) (strengthenTerm-weaken-comm h l2))
        (fmap-ap2 TLMax TLMax (weakenTerm wα) (weakenTerm wα) (weakenTerm wα) (λ _ _ → refl)
                  (strengthenTerm d₁ l1) (strengthenTerm d₁ l2))
strengthenTerm-weaken-comm _ (TPrimTy _) = refl
strengthenTerm-weaken-comm _ (TLit _)    = refl
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TLet w u v) =
  trans (cong₂ (λ x y → TLet w <$> x <*> y)
               (strengthenTerm-weaken-comm h u)
               (strengthenTerm-weaken-comm (strComm-keep h) v))
        (fmap-ap2 (TLet w) (TLet w) (weakenTerm wα) (weakenTerm (subBindKeep wα)) (weakenTerm wα) (λ _ _ → refl)
                  (strengthenTerm d₁ u) (strengthenTerm (subBindKeep d₁) v))
strengthenTerm-weaken-comm {d₁ = d₁} {wα = wα} h (TAnn u a) =
  trans (cong₂ (λ x y → TAnn <$> x <*> y) (strengthenTerm-weaken-comm h u) (strengthenType-weaken-comm h a))
        (fmap-ap2 TAnn TAnn (weakenTerm wα) (weakenType wα) (weakenTerm wα) (λ _ _ → refl)
                  (strengthenTerm d₁ u) (strengthenType d₁ a))

strengthenTermS-weaken-comm _ TSNil = refl
strengthenTermS-weaken-comm {d₁ = d₁} {wα = wα} h (TSCons u us) =
  trans (cong₂ (λ a b → TSCons <$> a <*> b) (strengthenTerm-weaken-comm h u) (strengthenTermS-weaken-comm h us))
        (fmap-ap2 TSCons TSCons (weakenTerm wα) (weakenTermS wα) (weakenTermS wα) (λ _ _ → refl)
                  (strengthenTerm d₁ u) (strengthenTermS d₁ us))

strengthenSort-weaken-comm {d₁ = d₁} {wα = wα} h (STyp l) =
  trans (cong (STyp <$>_) (strengthenTerm-weaken-comm h l))
        (fmap-ap1 STyp STyp (weakenTerm wα) (weakenSort wα) (λ _ → refl) (strengthenTerm d₁ l))
strengthenSort-weaken-comm {d₁ = d₁} {wα = wα} h (SProp l) =
  trans (cong (SProp <$>_) (strengthenTerm-weaken-comm h l))
        (fmap-ap1 SProp SProp (weakenTerm wα) (weakenSort wα) (λ _ → refl) (strengthenTerm d₁ l))
strengthenSort-weaken-comm {d₁ = d₁} {wα = wα} h (SSSet l) =
  trans (cong (SSSet <$>_) (strengthenTerm-weaken-comm h l))
        (fmap-ap1 SSSet SSSet (weakenTerm wα) (weakenSort wα) (λ _ → refl) (strengthenTerm d₁ l))
strengthenSort-weaken-comm _ (SInf _)     = refl
strengthenSort-weaken-comm _ (SPropInf _) = refl
strengthenSort-weaken-comm _ (SSSetInf _) = refl

strengthenType-weaken-comm {d₁ = d₁} {wα = wα} h (El s t) =
  trans (cong₂ (λ a b → El <$> a <*> b) (strengthenSort-weaken-comm h s) (strengthenTerm-weaken-comm h t))
        (fmap-ap2 El El (weakenSort wα) (weakenTerm wα) (weakenType wα) (λ _ _ → refl)
                  (strengthenSort d₁ s) (strengthenTerm d₁ t))

strengthenBranch-weaken-comm {d₁ = d₁} {wα = wα} h (BBranch rc r b) =
  trans (cong (BBranch rc r <$>_) (strengthenTerm-weaken-comm (strComm-extKeep r h) b))
        (fmap-ap1 (BBranch rc r) (BBranch rc r) (weakenTerm (subExtScopeKeep r wα)) (weakenBranch wα) (λ _ → refl)
                  (strengthenTerm (subExtScopeKeep r d₁) b))
strengthenBranch-weaken-comm _ (BAbsurd _ _) = refl

strengthenBranches-weaken-comm _ BsNil = refl
strengthenBranches-weaken-comm {d₁ = d₁} {wα = wα} h (BsCons b bs) =
  trans (cong₂ (λ x y → BsCons <$> x <*> y) (strengthenBranch-weaken-comm h b) (strengthenBranches-weaken-comm h bs))
        (fmap-ap2 BsCons BsCons (weakenBranch wα) (weakenBranches wα) (weakenBranches wα) (λ _ _ → refl)
                  (strengthenBranch d₁ b) (strengthenBranches d₁ bs))

@0 weakenSort-funSort : (p : α ⊆ β) (s₁ s₂ : Sort α)
                      → weakenSort p (funSort s₁ s₂) ≡ funSort (weakenSort p s₁) (weakenSort p s₂)
weakenSort-funSort _ (STyp _)     (STyp _)     = refl
weakenSort-funSort _ (SProp _)    (STyp _)     = refl
weakenSort-funSort _ (STyp _)     (SProp _)    = refl
weakenSort-funSort _ (SProp _)    (SProp _)    = refl
weakenSort-funSort _ (SSSet _)    (STyp _)     = refl
weakenSort-funSort _ (SSSet _)    (SProp _)    = refl
weakenSort-funSort _ (SSSet _)    (SSSet _)    = refl
weakenSort-funSort _ (STyp _)     (SSSet _)    = refl
weakenSort-funSort _ (SProp _)    (SSSet _)    = refl
weakenSort-funSort _ (SInf _)     (SInf _)     = refl
weakenSort-funSort _ (SPropInf _) (SInf _)     = refl
weakenSort-funSort _ (SInf _)     (SPropInf _) = refl
weakenSort-funSort _ (SPropInf _) (SPropInf _) = refl
weakenSort-funSort _ (SSSetInf _) (SInf _)     = refl
weakenSort-funSort _ (SSSetInf _) (SPropInf _) = refl
weakenSort-funSort _ (SSSetInf _) (SSSetInf _) = refl
weakenSort-funSort _ (SInf _)     (SSSetInf _) = refl
weakenSort-funSort _ (SPropInf _) (SSSetInf _) = refl
weakenSort-funSort _ (SInf _)     (STyp _)     = refl
weakenSort-funSort _ (SInf _)     (SProp _)    = refl
weakenSort-funSort _ (SInf _)     (SSSet _)    = refl
weakenSort-funSort _ (SPropInf _) (STyp _)     = refl
weakenSort-funSort _ (SPropInf _) (SProp _)    = refl
weakenSort-funSort _ (SPropInf _) (SSSet _)    = refl
weakenSort-funSort _ (SSSetInf _) (STyp _)     = refl
weakenSort-funSort _ (SSSetInf _) (SProp _)    = refl
weakenSort-funSort _ (SSSetInf _) (SSSet _)    = refl
weakenSort-funSort _ (STyp _)     (SInf _)     = refl
weakenSort-funSort _ (SProp _)    (SInf _)     = refl
weakenSort-funSort _ (SSSet _)    (SInf _)     = refl
weakenSort-funSort _ (STyp _)     (SPropInf _) = refl
weakenSort-funSort _ (SProp _)    (SPropInf _) = refl
weakenSort-funSort _ (SSSet _)    (SPropInf _) = refl
weakenSort-funSort _ (STyp _)     (SSSetInf _) = refl
weakenSort-funSort _ (SProp _)    (SSSetInf _) = refl
weakenSort-funSort _ (SSSet _)    (SSSetInf _) = refl

@0 weakenSort-sucSort : (p : α ⊆ β) (s : Sort α) → weakenSort p (sucSort s) ≡ sucSort (weakenSort p s)
weakenSort-sucSort _ (STyp _)     = refl
weakenSort-sucSort _ (SProp _)    = refl
weakenSort-sucSort _ (SSSet _)    = refl
weakenSort-sucSort _ (SInf _)     = refl
weakenSort-sucSort _ (SPropInf _) = refl
weakenSort-sucSort _ (SSSetInf _) = refl

-- | Theorem 1.1 (Exact Weakening of Dependent Universe-Polymorphic `piSort`):
@0 weakenSort-piSort : (p : α ⊆ β) (k : Sort α) (l : Sort (α ▸ x))
                     → weakenSort p (piSort k l)
                       ≡ piSort (weakenSort p k) (weakenSort (subBindKeep {y = x} p) l)
weakenSort-piSort {α = α} {x = x} p k l =
  trans (aux (strengthenSort (subBindDrop {y = x} subRefl) l))
        (cong (piSortAux (weakenSort p k) (weakenSort (subBindKeep {y = x} p) l))
              (sym (strengthenSort-weaken-comm (strComm-base {x = x} p) l)))
  where
    @0 aux : (ms : Maybe (Sort α))
           → weakenSort p (piSortAux k l ms)
             ≡ piSortAux (weakenSort p k) (weakenSort (subBindKeep {y = x} p) l) (fmap (weakenSort p) ms)
    aux (Just l') = weakenSort-funSort p k l'
    aux Nothing = auxBool l
      where
        @0 auxBool : (s' : Sort (α ▸ x))
                   → weakenSort p (piSortAux k s' Nothing)
                     ≡ piSortAux (weakenSort p k) (weakenSort (subBindKeep {y = x} p) s') Nothing
        auxBool (STyp _)     = weakenSort-funSort p k (SInf 0)
        auxBool (SProp _)    = weakenSort-funSort p k (SPropInf 0)
        auxBool (SSSet _)    = weakenSort-funSort p k (SSSetInf 0)
        auxBool (SInf _)     = weakenSort-funSort p k (SInf 0)
        auxBool (SPropInf _) = weakenSort-funSort p k (SPropInf 0)
        auxBool (SSSetInf _) = weakenSort-funSort p k (SSSetInf 0)

-- | Theorem 1.2 (Dependent `piSort` 2LTT & `Prop` Soundness):
@0 piSort-strict-dominant-L : (k : Sort α) (l : Sort (α ▸ x))
                            → isStrictSort k ≡ True → isStrictSort (piSort k l) ≡ True
piSort-strict-dominant-L k l hk = aux (strengthenSort (subBindDrop subRefl) l)
  where
    @0 aux : (ms : Maybe (Sort _)) → isStrictSort (piSortAux k l ms) ≡ True
    aux (Just l') = funSort-strict-dominant-L k l' hk
    aux Nothing   = auxS l
      where
        @0 auxS : (s' : Sort _) → isStrictSort (piSortAux k s' Nothing) ≡ True
        auxS (STyp _)     = funSort-strict-dominant-L k (SInf 0) hk
        auxS (SProp _)    = funSort-strict-dominant-L k (SPropInf 0) hk
        auxS (SSSet _)    = funSort-strict-dominant-L k (SSSetInf 0) hk
        auxS (SInf _)     = funSort-strict-dominant-L k (SInf 0) hk
        auxS (SPropInf _) = funSort-strict-dominant-L k (SPropInf 0) hk
        auxS (SSSetInf _) = funSort-strict-dominant-L k (SSSetInf 0) hk

@0 piSort-strict-dominant-R : (k : Sort α) (l : Sort (α ▸ x))
                            → isStrictSort l ≡ True → isStrictSort (piSort k l) ≡ True
piSort-strict-dominant-R k (SSSet l) _ = aux (strengthenTerm (subBindDrop subRefl) l)
  where
    @0 aux : (mt : Maybe (Term _)) → isStrictSort (piSortAux k (SSSet l) (SSSet <$> mt)) ≡ True
    aux (Just l') = funSort-strict-dominant-R k (SSSet l') refl
    aux Nothing   = funSort-strict-dominant-R k (SSSetInf 0) refl
piSort-strict-dominant-R k (SSSetInf n) _ = funSort-strict-dominant-R k (SSSetInf n) refl

@0 piSort-fibrant-closed : (k : Sort α) (l : Sort (α ▸ x))
                         → isStrictSort k ≡ False → isStrictSort l ≡ False
                         → isStrictSort (piSort k l) ≡ False
piSort-fibrant-closed k (STyp l) hk _ = aux (strengthenTerm (subBindDrop subRefl) l)
  where
    @0 aux : (mt : Maybe (Term _)) → isStrictSort (piSortAux k (STyp l) (STyp <$> mt)) ≡ False
    aux (Just l') = funSort-fibrant-closed k (STyp l') hk refl
    aux Nothing   = funSort-fibrant-closed k (SInf 0) hk refl
piSort-fibrant-closed k (SProp l) hk _ = aux (strengthenTerm (subBindDrop subRefl) l)
  where
    @0 aux : (mt : Maybe (Term _)) → isStrictSort (piSortAux k (SProp l) (SProp <$> mt)) ≡ False
    aux (Just l') = funSort-fibrant-closed k (SProp l') hk refl
    aux Nothing   = funSort-fibrant-closed k (SPropInf 0) hk refl
piSort-fibrant-closed k (SInf n)     hk _ = funSort-fibrant-closed k (SInf n) hk refl
piSort-fibrant-closed k (SPropInf n) hk _ = funSort-fibrant-closed k (SPropInf n) hk refl

@0 piSort-prop-codomain : (k : Sort α) (l : Sort (α ▸ x))
                        → isStrictSort k ≡ False → isPropSort l ≡ True
                        → isPropSort (piSort k l) ≡ True
piSort-prop-codomain k (SProp l) hk _ = aux (strengthenTerm (subBindDrop subRefl) l)
  where
    @0 aux : (mt : Maybe (Term _)) → isPropSort (piSortAux k (SProp l) (SProp <$> mt)) ≡ True
    aux (Just l') = funSort-prop-codomain k (SProp l') hk refl
    aux Nothing   = funSort-prop-codomain k (SPropInf 0) hk refl
piSort-prop-codomain k (SPropInf n) hk _ = funSort-prop-codomain k (SPropInf n) hk refl

---------------------------------------------------------------------------------------------------
         {- PART 2: Production Krivine Machine (`Reduce.agda`) Determinism & Weakening -}
---------------------------------------------------------------------------------------------------

-- 2.1 Exact Determinism of `reduceState` and `ReducesTo`

@0 reduceState-det : {Γ : Context α} {rsig : Singleton sig} {s : State α}
                     {f₁ f₂ : Fuel} {w₁ w₂ : Term α}
                   → reduceState Γ rsig s {{f₁}} ≡ Just w₁
                   → reduceState Γ rsig s {{f₂}} ≡ Just w₂
                   → w₁ ≡ w₂
reduceState-det {Γ = Γ} {rsig = rsig} {s = s} {f₁ = More {{fl₁}}} {f₂ = More {{fl₂}}} {w₁ = w₁} {w₂ = w₂} h₁ h₂ =
  go (step Γ rsig s) h₁ h₂
  where
    @0 go : (ms : Maybe (State _))
          → reduceStep Γ rsig s ms {{fl₁}} ≡ Just w₁
          → reduceStep Γ rsig s ms {{fl₂}} ≡ Just w₂
          → w₁ ≡ w₂
    go (Just s') p₁ p₂ = reduceState-det {f₁ = fl₁} {f₂ = fl₂} p₁ p₂
    go Nothing   p₁ p₂ = just-inj (trans (sym p₁) p₂)

-- | Theorem 2.1 (Determinism of Production Core WHNF Reduction `ReducesTo`):
@0 ReducesTo-det : {Γ : Context α} {u w₁ w₂ : Term α}
                 → ReducesTo Γ u w₁ → ReducesTo Γ u w₂ → w₁ ≡ w₂
ReducesTo-det {Γ = Γ} {u = u} {w₂ = w₂} (⟨ rsig₁ ⟩ (f₁ ⟨ h₁ ⟩)) (⟨ rsig₂ ⟩ (f₂ ⟨ h₂ ⟩)) =
  reduceState-det {f₁ = f₁} {f₂ = f₂} h₁
                  (transport (λ r → reduceState Γ r (makeState u) {{f₂}} ≡ Just w₂)
                             (sing-eq rsig₂ rsig₁) h₂)

-- 2.2 WHNF Normal Forms & Stuck-State Uniqueness

@0 ReducesTo-stuck-refl : {Γ : Context α} {u : Term α}
                        → (∀ (rsig : Singleton sig) → step Γ rsig (makeState u) ≡ Nothing)
                        → ReducesTo Γ u u
ReducesTo-stuck-refl {Γ = Γ} {u = u} hStuck =
  ⟨ sing sig ⟩ ((More {{None}}) ⟨
    trans (cong (λ ms → reduceStep Γ (sing sig) (makeState u) ms {{None}}) (hStuck (sing sig)))
          (cong Just (substTerm-id (singScope Γ) u)) ⟩)

@0 ReducesTo-stuck-unique : {Γ : Context α} {u w : Term α}
                          → (∀ (rsig : Singleton sig) → step Γ rsig (makeState u) ≡ Nothing)
                          → ReducesTo Γ u w → w ≡ u
ReducesTo-stuck-unique hStuck red = ReducesTo-det red (ReducesTo-stuck-refl hStuck)

-- Concrete canonical WHNF uniqueness corollaries:
@0 ReducesTo-Lam     : {Γ : Context α} {b : Term (α ▸ x)} {w : Term α} → ReducesTo Γ (TLam x b) w → w ≡ TLam x b
ReducesTo-Lam     = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-Pi      : {Γ : Context α} {q : Qty} {a : Type α} {b : Type (α ▸ x)} {w : Term α} → ReducesTo Γ (TPi q x a b) w → w ≡ TPi q x a b
ReducesTo-Pi      = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-Sort    : {Γ : Context α} {s : Sort α} {w : Term α} → ReducesTo Γ (TSort s) w → w ≡ TSort s
ReducesTo-Sort    = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-Level   : {Γ : Context α} {w : Term α} → ReducesTo Γ TLevel w → w ≡ TLevel
ReducesTo-Level   = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-LZero   : {Γ : Context α} {w : Term α} → ReducesTo Γ TLZero w → w ≡ TLZero
ReducesTo-LZero   = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-LSuc    : {Γ : Context α} {l w : Term α} → ReducesTo Γ (TLSuc l) w → w ≡ TLSuc l
ReducesTo-LSuc    = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-LMax    : {Γ : Context α} {l1 l2 w : Term α} → ReducesTo Γ (TLMax l1 l2) w → w ≡ TLMax l1 l2
ReducesTo-LMax    = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-PrimTy  : {Γ : Context α} {pt : PrimType} {w : Term α} → ReducesTo Γ (TPrimTy pt) w → w ≡ TPrimTy pt
ReducesTo-PrimTy  = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-Lit     : {Γ : Context α} {lit : Literal} {w : Term α} → ReducesTo Γ (TLit lit) w → w ≡ TLit lit
ReducesTo-Lit     = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-Data    : {Γ : Context α} {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)} {w : Term α} → ReducesTo Γ (TData d ps is) w → w ≡ TData d ps is
ReducesTo-Data    = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-Rec     : {Γ : Context α} {ps : TermS α (recParScope rn)} {w : Term α} → ReducesTo Γ (TRec rn ps) w → w ≡ TRec rn ps
ReducesTo-Rec     = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-DataCon : {@0 d : NameData} {c : NameDataCon d} {Γ : Context α} {vs : TermS α (dataFieldScope c)} {w : Term α} → ReducesTo Γ (TDataCon c vs) w → w ≡ TDataCon c vs
ReducesTo-DataCon = ReducesTo-stuck-unique (λ _ → refl)
@0 ReducesTo-RecCon  : {Γ : Context α} {vs : TermS α (recFieldScope rn)} {w : Term α} → ReducesTo Γ (TRecCon rn vs) w → w ≡ TRecCon rn vs
ReducesTo-RecCon  = ReducesTo-stuck-unique (λ _ → refl)

-- 2.3 Context Weakening `CtxWk` & Combinators

record CtxWk (p : α ⊆ β) (Γ : Context α) (Δ : Context β) : Set where
  constructor MkCtxWk
  field
    @0 wkVar : ∀ {@0 w} (k : w ∈ α) → lookupVar Δ (⟨ w ⟩ coerce p k) ≡ weakenType p (lookupVar Γ (⟨ w ⟩ k))
    @0 wkLet : ∀ {@0 w} (k : w ∈ α) → lookupLet Δ (coerce p k) ≡ fmap (weakenTerm p) (lookupLet Γ k)
open CtxWk public

data EnvWk (p : α ⊆ β) : {@0 γ₁ γ₂ : Scope Name} → Environment α γ₁ → Environment β γ₂ → γ₁ ⊆ γ₂ → Set where
  EWNil  : EnvWk p EnvNil EnvNil p
  EWCons : ∀ {@0 γ₁ γ₂} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {q : γ₁ ⊆ γ₂}
           (ew : EnvWk p e₁ e₂ q) (@0 w : Name) (v : Term γ₁)
         → EnvWk p (e₁ , w ↦ v) (e₂ , w ↦ weakenTerm q v) (subBindKeep {y = w} q)

data StateWk (p : α ⊆ β) : State α → State β → Set where
  MkStateWk : ∀ {@0 γ₁ γ₂} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {q : γ₁ ⊆ γ₂}
              {t : Term γ₁} {st : Stack γ₁}
            → EnvWk p e₁ e₂ q
            → StateWk p (MkState e₁ t st) (MkState e₂ (weakenTerm q t) (weakenStack q st))

data StepWkRel (p : α ⊆ β) : Maybe (State α) → Maybe (State β) → Set where
  SWNothing : StepWkRel p Nothing Nothing
  SWJust    : {s₁ : State α} {s₂ : State β} → StateWk p s₁ s₂ → StepWkRel p (Just s₁) (Just s₂)

opaque
  unfolding ScopeThings RScope extScope subToSubst substExtScopeKeep
            extendEnvironment extendEnvironmentAux

  @0 ctxWk-refl : (Γ : Context α) → CtxWk subRefl Γ Γ
  ctxWk-refl {α = α} Γ = MkCtxWk
    (λ {w} k → trans (cong (λ j → lookupVar Γ (⟨ w ⟩ j)) (coerce-subRefl k)) (sym (weakenType-id _)))
    (λ k → trans (cong (lookupLet Γ) (coerce-subRefl k)) (sym (fmap-id (lookupLet Γ k))))
    where
      @0 fmap-id : (mt : Maybe (Term α)) → fmap (weakenTerm subRefl) mt ≡ mt
      fmap-id Nothing  = refl
      fmap-id (Just t) = cong Just (weakenTerm-id t)

  @0 inBindCase-there : ∀ {A : Set} {@0 w : Name} (k : w ∈ α) (f : w ∈ α → A) (g : @0 w ≡ x → A)
                      → inBindCase {x = w} {y = x} (inThere k) f g ≡ f k
  inBindCase-there (Zero  ⟨ IsZero refl ⟩) _ _ = refl
  inBindCase-there (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

  @0 ctxWk-extend : (Γ : Context α) (a : Type α)
                  → CtxWk (subBindDrop {y = x} subRefl) Γ (Γ , x ∶ a)
  ctxWk-extend {x = x} Γ a = MkCtxWk
    (λ {w} k → trans (cong (λ j → lookupVar (Γ , x ∶ a) (⟨ w ⟩ j)) (coerce-subBindDrop-subRefl {y = x} k))
                     (inBindCase-there {x = x} k (λ q → weakenType (subBindDrop {y = x} subRefl) (lookupVar Γ (⟨ w ⟩ q))) _))
    (λ k → trans (cong (lookupLet (Γ , x ∶ a)) (coerce-subBindDrop-subRefl {y = x} k))
                 (inBindCase-there {x = x} k (λ q → weakenTerm (subBindDrop {y = x} subRefl) <$> lookupLet Γ q) _))

  @0 ctxWk-let : (Γ : Context α) (u : Term α) (a : Type α)
               → CtxWk (subBindDrop {y = x} subRefl) Γ (CtxLet Γ x u a)
  ctxWk-let {x = x} Γ u a = MkCtxWk
    (λ {w} k → trans (cong (λ j → lookupVar (CtxLet Γ x u a) (⟨ w ⟩ j)) (coerce-subBindDrop-subRefl {y = x} k))
                     (inBindCase-there {x = x} k (λ q → weakenType (subBindDrop {y = x} subRefl) (lookupVar Γ (⟨ w ⟩ q))) _))
    (λ k → trans (cong (lookupLet (CtxLet Γ x u a)) (coerce-subBindDrop-subRefl {y = x} k))
                 (inBindCase-there {x = x} k (λ q → weakenTerm (subBindDrop {y = x} subRefl) <$> lookupLet Γ q) _))

  @0 drop-keep-comm-type : (p : α ⊆ β) (a : Type α)
                         → weakenType (subBindDrop {y = x} subRefl) (weakenType p a)
                           ≡ weakenType (subBindKeep {y = x} p) (weakenType (subBindDrop {y = x} subRefl) a)
  drop-keep-comm-type {x = x} p a =
    trans (weakenType-comp p (subBindDrop {y = x} subRefl) a)
          (trans (weakenType-cong (λ j →
                    trans (sym (coerce-subTrans p (subBindDrop {y = x} subRefl) j))
                          (trans (coerce-subBindDrop-subRefl {y = x} (coerce p j))
                                 (trans (sym (coerce-subBindKeep-there {y = x} p j))
                                        (trans (cong (coerce (subBindKeep {y = x} p)) (sym (coerce-subBindDrop-subRefl {y = x} j)))
                                               (coerce-subTrans (subBindDrop {y = x} subRefl) (subBindKeep {y = x} p) j))))) a)
                 (sym (weakenType-comp (subBindDrop {y = x} subRefl) (subBindKeep {y = x} p) a)))

  @0 drop-keep-comm-term : (p : α ⊆ β) (t : Term α)
                         → weakenTerm (subBindDrop {y = x} subRefl) (weakenTerm p t)
                           ≡ weakenTerm (subBindKeep {y = x} p) (weakenTerm (subBindDrop {y = x} subRefl) t)
  drop-keep-comm-term {x = x} p t =
    trans (weakenTerm-comp p (subBindDrop {y = x} subRefl) t)
          (trans (weakenTerm-cong (λ j →
                    trans (sym (coerce-subTrans p (subBindDrop {y = x} subRefl) j))
                          (trans (coerce-subBindDrop-subRefl {y = x} (coerce p j))
                                 (trans (sym (coerce-subBindKeep-there {y = x} p j))
                                        (trans (cong (coerce (subBindKeep {y = x} p)) (sym (coerce-subBindDrop-subRefl {y = x} j)))
                                               (coerce-subTrans (subBindDrop {y = x} subRefl) (subBindKeep {y = x} p) j))))) t)
                 (sym (weakenTerm-comp (subBindDrop {y = x} subRefl) (subBindKeep {y = x} p) t)))

  @0 fmap-drop-keep : (p : α ⊆ β) (mt : Maybe (Term α))
                    → fmap {{iFunctorMaybe}} (weakenTerm (subBindDrop {y = x} subRefl)) (fmap {{iFunctorMaybe}} (weakenTerm p) mt)
                      ≡ fmap {{iFunctorMaybe}} (weakenTerm (subBindKeep {y = x} p)) (fmap {{iFunctorMaybe}} (weakenTerm (subBindDrop {y = x} subRefl)) mt)
  fmap-drop-keep _ Nothing  = refl
  fmap-drop-keep p (Just t) = cong Just (drop-keep-comm-term p t)

  @0 ctxWk-keep-extend : {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                       → CtxWk p Γ Δ → (a : Type α)
                       → CtxWk (subBindKeep {y = x} p) (Γ , x ∶ a) (Δ , x ∶ weakenType p a)
  ctxWk-keep-extend {α = α} {x = x} {p = p} {Γ = Γ} {Δ = Δ} cw a = MkCtxWk varF letF
    where
      @0 varF : ∀ {@0 w} (k : w ∈ (α ▸ x))
              → lookupVar (Δ , x ∶ weakenType p a) (⟨ w ⟩ coerce (subBindKeep {y = x} p) k)
                ≡ weakenType (subBindKeep {y = x} p) (lookupVar (Γ , x ∶ a) (⟨ w ⟩ k))
      varF (Zero ⟨ IsZero refl ⟩) = drop-keep-comm-type {x = x} p a
      varF {w} (Suc n ⟨ IsSuc k ⟩) =
        trans (cong (λ j → lookupVar (Δ , x ∶ weakenType p a) (⟨ w ⟩ j)) (coerce-subBindKeep-there {y = x} p (n ⟨ k ⟩)))
              (trans (inBindCase-there {x = x} (coerce p (n ⟨ k ⟩)) (λ q → weakenType (subBindDrop {y = x} subRefl) (lookupVar Δ (⟨ w ⟩ q))) _)
                     (trans (cong (weakenType (subBindDrop {y = x} subRefl)) (wkVar cw (n ⟨ k ⟩)))
                            (trans (drop-keep-comm-type {x = x} p (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩))))
                                   (cong (weakenType (subBindKeep {y = x} p))
                                         (sym (inBindCase-there {x = x} (n ⟨ k ⟩) (λ q → weakenType (subBindDrop {y = x} subRefl) (lookupVar Γ (⟨ w ⟩ q))) _))))))

      @0 letF : ∀ {@0 w} (k : w ∈ (α ▸ x))
              → lookupLet (Δ , x ∶ weakenType p a) (coerce (subBindKeep {y = x} p) k)
                ≡ fmap (weakenTerm (subBindKeep {y = x} p)) (lookupLet (Γ , x ∶ a) k)
      letF (Zero ⟨ IsZero refl ⟩) = refl
      letF (Suc n ⟨ IsSuc k ⟩) =
        trans (cong (lookupLet (Δ , x ∶ weakenType p a)) (coerce-subBindKeep-there {y = x} p (n ⟨ k ⟩)))
              (trans (inBindCase-there {x = x} (coerce p (n ⟨ k ⟩)) (λ q → weakenTerm (subBindDrop {y = x} subRefl) <$> lookupLet Δ q) _)
                     (trans (cong (fmap (weakenTerm (subBindDrop {y = x} subRefl))) (wkLet cw (n ⟨ k ⟩)))
                            (trans (fmap-drop-keep {x = x} p (lookupLet Γ (n ⟨ k ⟩)))
                                   (cong (fmap (weakenTerm (subBindKeep {y = x} p)))
                                         (sym (inBindCase-there {x = x} (n ⟨ k ⟩) (λ q → weakenTerm (subBindDrop {y = x} subRefl) <$> lookupLet Γ q) _))))))

  @0 ctxWk-keep-let : {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                    → CtxWk p Γ Δ → (u : Term α) (a : Type α)
                    → CtxWk (subBindKeep {y = x} p) (CtxLet Γ x u a) (CtxLet Δ x (weakenTerm p u) (weakenType p a))
  ctxWk-keep-let {α = α} {x = x} {p = p} {Γ = Γ} {Δ = Δ} cw u a = MkCtxWk varF letF
    where
      @0 varF : ∀ {@0 w} (k : w ∈ (α ▸ x))
              → lookupVar (CtxLet Δ x (weakenTerm p u) (weakenType p a)) (⟨ w ⟩ coerce (subBindKeep {y = x} p) k)
                ≡ weakenType (subBindKeep {y = x} p) (lookupVar (CtxLet Γ x u a) (⟨ w ⟩ k))
      varF (Zero ⟨ IsZero refl ⟩) = drop-keep-comm-type {x = x} p a
      varF {w} (Suc n ⟨ IsSuc k ⟩) =
        trans (cong (λ j → lookupVar (CtxLet Δ x (weakenTerm p u) (weakenType p a)) (⟨ w ⟩ j))
                    (coerce-subBindKeep-there {y = x} p (n ⟨ k ⟩)))
              (trans (inBindCase-there {x = x} (coerce p (n ⟨ k ⟩)) (λ q → weakenType (subBindDrop {y = x} subRefl) (lookupVar Δ (⟨ w ⟩ q))) _)
                     (trans (cong (weakenType (subBindDrop {y = x} subRefl)) (wkVar cw (n ⟨ k ⟩)))
                            (trans (drop-keep-comm-type {x = x} p (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩))))
                                   (cong (weakenType (subBindKeep {y = x} p))
                                         (sym (inBindCase-there {x = x} (n ⟨ k ⟩) (λ q → weakenType (subBindDrop {y = x} subRefl) (lookupVar Γ (⟨ w ⟩ q))) _))))))

      @0 letF : ∀ {@0 w} (k : w ∈ (α ▸ x))
              → lookupLet (CtxLet Δ x (weakenTerm p u) (weakenType p a)) (coerce (subBindKeep {y = x} p) k)
                ≡ fmap (weakenTerm (subBindKeep {y = x} p)) (lookupLet (CtxLet Γ x u a) k)
      letF (Zero ⟨ IsZero refl ⟩) = cong Just (drop-keep-comm-term {x = x} p u)
      letF (Suc n ⟨ IsSuc k ⟩) =
        trans (cong (lookupLet (CtxLet Δ x (weakenTerm p u) (weakenType p a))) (coerce-subBindKeep-there {y = x} p (n ⟨ k ⟩)))
              (trans (inBindCase-there {x = x} (coerce p (n ⟨ k ⟩)) (λ q → weakenTerm (subBindDrop {y = x} subRefl) <$> lookupLet Δ q) _)
                     (trans (cong (fmap (weakenTerm (subBindDrop {y = x} subRefl))) (wkLet cw (n ⟨ k ⟩)))
                            (trans (fmap-drop-keep {x = x} p (lookupLet Γ (n ⟨ k ⟩)))
                                   (cong (fmap (weakenTerm (subBindKeep {y = x} p)))
                                         (sym (inBindCase-there {x = x} (n ⟨ k ⟩) (λ q → weakenTerm (subBindDrop {y = x} subRefl) <$> lookupLet Γ q) _))))))

  @0 ctxWk-addTel : ∀ {@0 rδ} {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                  → CtxWk p Γ Δ → (r : Singleton rδ) (tel : Telescope α rδ)
                  → CtxWk (subExtScopeKeep r p) (addContextTel Γ tel) (addContextTel Δ (weakenTel p tel))
  ctxWk-addTel cw ([] ⟨ refl ⟩) EmptyTel = cw
  ctxWk-addTel cw ((Erased y ∷ s) ⟨ refl ⟩) (ExtendTel _ .y a tel) =
    ctxWk-addTel (ctxWk-keep-extend {x = y} cw a) (s ⟨ refl ⟩) tel

  @0 ctxWk-branchCtx : {@0 d : NameData} {@0 c : NameDataCon d}
                       {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                     → CtxWk p Γ Δ → (con : DataConstructor c)
                     → (rf : Singleton (dataFieldScope c)) (pars : TermS α (dataParScope d))
                     → CtxWk (subExtScopeKeep rf p) (branchCtx Γ con pars) (branchCtx Δ con (weakenTermS p pars))
  ctxWk-branchCtx {p = p} {Δ = Δ} cw con rf pars =
    transport (λ tel → CtxWk (subExtScopeKeep rf p) (branchCtx _ con pars) (addContextTel Δ tel))
              (weaken-instConIndTel p con pars)
              (ctxWk-addTel cw rf (instConIndTel con pars))

  @0 ctxWk-caseMotiveCtx : {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                         → CtxWk p Γ Δ → (d : NameData) (dt : Datatype d)
                         → (ri : Singleton (dataIxScope d)) (pars : TermS α (dataParScope d))
                         → CtxWk (subBindKeep {y = x} (subExtScopeKeep ri p))
                                 (caseMotiveCtx Γ d dt ri pars x)
                                 (caseMotiveCtx Δ d dt ri (weakenTermS p pars) x)
  ctxWk-caseMotiveCtx {x = x} {p = p} {Γ = Γ} {Δ = Δ} cw d dt ri pars =
    let cwIx : CtxWk (subExtScopeKeep ri p)
                     (addContextTel Γ (instDataIxTel dt pars))
                     (addContextTel Δ (instDataIxTel dt (weakenTermS p pars)))
        cwIx = transport (λ tel → CtxWk (subExtScopeKeep ri p) (addContextTel Γ (instDataIxTel dt pars)) (addContextTel Δ tel))
                         (weaken-instDataIxTel p dt pars)
                         (ctxWk-addTel cw ri (instDataIxTel dt pars))
        pf   = subExtScopeKeep ri p
        dsEq : weakenSort pf (weakenSort (subExtScope ri subRefl) (instDataSort dt pars))
               ≡ weakenSort (subExtScope ri subRefl) (instDataSort dt (weakenTermS p pars))
        dsEq = trans (weakenSort-comp (subExtScope ri subRefl) pf (instDataSort dt pars))
                     (trans (weakenSort-cong (λ j →
                               trans (sym (coerce-subTrans (subExtScope ri subRefl) pf j))
                                     (trans (coerce-subExtScope-comm ri p j)
                                            (coerce-subTrans p (subExtScope ri subRefl) j)))
                               (instDataSort dt pars))
                            (trans (sym (weakenSort-comp p (subExtScope ri subRefl) (instDataSort dt pars)))
                                   (cong (weakenSort (subExtScope ri subRefl)) (weaken-instDataSort p dt pars))))
        psEq : weakenTermS pf (weakenTermS (subExtScope ri subRefl) pars)
               ≡ weakenTermS (subExtScope ri subRefl) (weakenTermS p pars)
        psEq = trans (weakenTermS-comp (subExtScope ri subRefl) pf pars)
                     (trans (weakenTermS-cong (λ j →
                               trans (sym (coerce-subTrans (subExtScope ri subRefl) pf j))
                                     (trans (coerce-subExtScope-comm ri p j)
                                            (coerce-subTrans p (subExtScope ri subRefl) j))) pars)
                            (sym (weakenTermS-comp p (subExtScope ri subRefl) pars)))
        txEq : weakenType pf (dataType d (weakenSort (subExtScope ri subRefl) (instDataSort dt pars))
                                         (weakenTermS (subExtScope ri subRefl) pars)
                                         (termSrepeat ri))
               ≡ dataType d (weakenSort (subExtScope ri subRefl) (instDataSort dt (weakenTermS p pars)))
                            (weakenTermS (subExtScope ri subRefl) (weakenTermS p pars))
                            (termSrepeat ri)
        txEq = cong₂ El dsEq (cong₂ (TData d) psEq (weaken-termSrepeat ri p))
    in transport (λ ty → CtxWk (subBindKeep {y = x} pf) (caseMotiveCtx Γ d dt ri pars x)
                               (addContextTel Δ (instDataIxTel dt (weakenTermS p pars)) , x ∶ ty))
                 txEq
                 (ctxWk-keep-extend {x = x} cwIx _)

  -- 2.4 Krivine Machine Weakening (`EnvWk`, `StateWk`, `step-wk`, `unState-wk`, `ReducesTo-wk`)

  @0 weakenFrame-comp : (p : α ⊆ β) (q : β ⊆ γ) (fr : Frame α)
                      → weakenFrame q (weakenFrame p fr) ≡ weakenFrame (subTrans p q) fr
  weakenFrame-comp p q (FApp u)         = cong FApp (weakenTerm-comp p q u)
  weakenFrame-comp _ _ (FProj _)        = refl
  weakenFrame-comp p q (FCase d r bs m) =
    cong₂ (FCase d r) (weakenBranches-comp p q bs)
          (trans (weakenType-comp (subBindKeep (subExtScopeKeep r p)) (subBindKeep (subExtScopeKeep r q)) m)
                 (weakenType-cong (λ {w} j →
                    trans (coerce-subBindKeep-subTrans (subExtScopeKeep r p) (subExtScopeKeep r q) w j)
                          (coerce-subBindKeep-cong (λ {w'} k → coerce-subExtScopeKeep-subTrans r p q w' k) j)) m))

  @0 weakenFrame-cong : ∀ {p q : α ⊆ β} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ coerce q k)
                      → (fr : Frame α) → weakenFrame p fr ≡ weakenFrame q fr
  weakenFrame-cong h (FApp u)         = cong FApp (weakenTerm-cong h u)
  weakenFrame-cong _ (FProj _)        = refl
  weakenFrame-cong h (FCase d r bs m) =
    cong₂ (FCase d r) (weakenBranches-cong h bs)
          (weakenType-cong (coerce-subBindKeep-cong (coerce-subExtScopeKeep-cong r h)) m)

  @0 weakenStack-comp : (p : α ⊆ β) (q : β ⊆ γ) (st : Stack α)
                      → weakenStack q (weakenStack p st) ≡ weakenStack (subTrans p q) st
  weakenStack-comp _ _ []        = refl
  weakenStack-comp p q (fr ∷ fs) = cong₂ _∷_ (weakenFrame-comp p q fr) (weakenStack-comp p q fs)

  @0 weakenStack-cong : ∀ {p q : α ⊆ β} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ coerce q k)
                      → (st : Stack α) → weakenStack p st ≡ weakenStack q st
  weakenStack-cong _ []        = refl
  weakenStack-cong h (fr ∷ fs) = cong₂ _∷_ (weakenFrame-cong h fr) (weakenStack-cong h fs)

  @0 weakenStack-drop-keep : (p : α ⊆ β) (st : Stack α)
                           → weakenStack (subBindDrop {y = x} subRefl) (weakenStack p st)
                             ≡ weakenStack (subBindKeep {y = x} p) (weakenStack (subBindDrop {y = x} subRefl) st)
  weakenStack-drop-keep {x = x} p st =
    trans (weakenStack-comp p (subBindDrop {y = x} subRefl) st)
          (trans (weakenStack-cong (λ j →
                    trans (sym (coerce-subTrans p (subBindDrop {y = x} subRefl) j))
                          (trans (coerce-subBindDrop-subRefl {y = x} (coerce p j))
                                 (trans (sym (coerce-subBindKeep-there {y = x} p j))
                                        (trans (cong (coerce (subBindKeep {y = x} p)) (sym (coerce-subBindDrop-subRefl {y = x} j)))
                                               (coerce-subTrans (subBindDrop {y = x} subRefl) (subBindKeep {y = x} p) j))))) st)
                 (sym (weakenStack-comp (subBindDrop {y = x} subRefl) (subBindKeep {y = x} p) st)))

  @0 weakenStack-ext-comm : ∀ {@0 rδ} (r : Singleton rδ) (p : α ⊆ β) (st : Stack α)
                          → weakenStack (subExtScope r subRefl) (weakenStack p st)
                            ≡ weakenStack (subExtScopeKeep r p) (weakenStack (subExtScope r subRefl) st)
  weakenStack-ext-comm r p st =
    trans (weakenStack-comp p (subExtScope r subRefl) st)
          (trans (weakenStack-cong (λ j →
                    trans (sym (coerce-subTrans p (subExtScope r subRefl) j))
                          (trans (sym (coerce-subExtScope-comm r p j))
                                 (coerce-subTrans (subExtScope r subRefl) (subExtScopeKeep r p) j))) st)
                 (sym (weakenStack-comp (subExtScope r subRefl) (subExtScopeKeep r p) st)))

  @0 wkLookupRes : ∀ {@0 γ₁ γ₂ w} → (p : α ⊆ β) → (q : γ₁ ⊆ γ₂)
                 → Either (w ∈ α) (Term γ₁) → Either (w ∈ β) (Term γ₂)
  wkLookupRes p _ (Left k') = Left (coerce p k')
  wkLookupRes _ q (Right v) = Right (weakenTerm q v)

  @0 envWk-envToSub : ∀ {@0 γ₁ γ₂} {p : α ⊆ β} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {q : γ₁ ⊆ γ₂}
                    → EnvWk p e₁ e₂ q
                    → ∀ {@0 w} (k : w ∈ α)
                    → coerce q (coerce (envToSub e₁) k) ≡ coerce (envToSub e₂) (coerce p k)
  envWk-envToSub {p = p} EWNil k =
    trans (cong (coerce p) (coerce-subRefl k)) (sym (coerce-subRefl (coerce p k)))
  envWk-envToSub (EWCons {e₁ = e₁} {e₂ = e₂} {q = q} ew w _) k =
    trans (cong (coerce (subBindKeep {y = w} q)) (coerce-subBindDrop {y = w} (envToSub e₁) k))
          (trans (coerce-subBindKeep-there {y = w} q (coerce (envToSub e₁) k))
                 (trans (cong inThere (envWk-envToSub ew k))
                        (sym (coerce-subBindDrop {y = w} (envToSub e₂) (coerce _ k)))))

  @0 envWk-lookup : ∀ {@0 γ₁ γ₂} {p : α ⊆ β} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {q : γ₁ ⊆ γ₂}
                  → EnvWk p e₁ e₂ q
                  → ∀ {@0 w} (k : w ∈ γ₁)
                  → lookupEnvironment e₂ (coerce q k)
                    ≡ wkLookupRes p q (lookupEnvironment e₁ k)
  envWk-lookup EWNil _ = refl
  envWk-lookup (EWCons {q = q} _ w v) (Zero ⟨ IsZero refl ⟩) =
    cong Right (drop-keep-comm-term {x = w} q v)
  envWk-lookup {α = α} {p = p} (EWCons {e₁ = e₁} {e₂ = e₂} {q = q} ew w v) (Suc n ⟨ IsSuc k ⟩) =
    trans (cong (lookupEnvironment (e₂ , w ↦ weakenTerm q v)) (coerce-subBindKeep-there {y = w} q (n ⟨ k ⟩)))
          (trans (inBindCase-there {x = w} (coerce q (n ⟨ k ⟩)) (λ j → mapRight (weakenTerm (subBindDrop {y = w} subRefl)) (lookupEnvironment e₂ j)) _)
                 (trans (cong (mapRight (weakenTerm (subBindDrop {y = w} subRefl))) (envWk-lookup ew (n ⟨ k ⟩)))
                        (trans (mapRight-comm (lookupEnvironment e₁ (n ⟨ k ⟩)))
                               (cong (wkLookupRes p (subBindKeep {y = w} q))
                                     (sym (inBindCase-there {x = w} (n ⟨ k ⟩) (λ j → mapRight (weakenTerm (subBindDrop {y = w} subRefl)) (lookupEnvironment e₁ j)) _))))))
    where
      @0 mapRight-comm : ∀ {@0 w'} (res : Either (w' ∈ α) (Term _))
                       → mapRight (weakenTerm (subBindDrop {y = w} subRefl)) (wkLookupRes p q res)
                         ≡ wkLookupRes p (subBindKeep {y = w} q) (mapRight (weakenTerm (subBindDrop {y = w} subRefl)) res)
      mapRight-comm (Left _)  = refl
      mapRight-comm (Right t) = cong Right (drop-keep-comm-term {x = w} q t)

  @0 envWk-extendAux : ∀ {@0 γ₁ γ₂ rδ} {p : α ⊆ β} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {q : γ₁ ⊆ γ₂}
                     → EnvWk p e₁ e₂ q → (r : Singleton rδ) (vs : TermS γ₁ rδ)
                     → EnvWk p (extendEnvironmentAux r vs e₁)
                               (extendEnvironmentAux r (weakenTermS q vs) e₂)
                               (subExtScopeKeep r q)
  envWk-extendAux ew ([] ⟨ refl ⟩) TSNil = ew
  envWk-extendAux {q = q} ew ((Erased y ∷ s) ⟨ refl ⟩) (TSCons v vs) =
    transport (λ ts → EnvWk _ (extendEnvironmentAux (s ⟨ refl ⟩) (weakenTermS (subBindDrop {y = y} subRefl) vs) (_ , y ↦ v))
                              (extendEnvironmentAux (s ⟨ refl ⟩) ts (_ , y ↦ weakenTerm q v))
                              (subExtScopeKeep (s ⟨ refl ⟩) (subBindKeep {y = y} q)))
              (sym (trans (weakenTermS-comp q (subBindDrop {y = y} subRefl) vs)
                          (trans (weakenTermS-cong (λ j →
                                    trans (sym (coerce-subTrans q (subBindDrop {y = y} subRefl) j))
                                          (trans (coerce-subBindDrop-subRefl {y = y} (coerce q j))
                                                 (trans (sym (coerce-subBindKeep-there {y = y} q j))
                                                        (trans (cong (coerce (subBindKeep {y = y} q)) (sym (coerce-subBindDrop-subRefl {y = y} j)))
                                                               (coerce-subTrans (subBindDrop {y = y} subRefl) (subBindKeep {y = y} q) j))))) vs)
                                 (sym (weakenTermS-comp (subBindDrop {y = y} subRefl) (subBindKeep {y = y} q) vs)))))
              (envWk-extendAux (EWCons ew y v) (s ⟨ refl ⟩) (weakenTermS (subBindDrop {y = y} subRefl) vs))

  @0 envWk-extend : ∀ {@0 γ₁ γ₂ rδ} {p : α ⊆ β} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {q : γ₁ ⊆ γ₂}
                  → EnvWk p e₁ e₂ q → (r : Singleton rδ) (vs : TermS γ₁ rδ)
                  → EnvWk p (extendEnvironment vs e₁)
                            (extendEnvironment (weakenTermS q vs) e₂)
                            (subExtScopeKeep r q)
  envWk-extend ew r vs =
    transport₂ (λ r1 r2 → EnvWk _ (extendEnvironmentAux r1 vs _) (extendEnvironmentAux r2 (weakenTermS _ vs) _) (subExtScopeKeep r _))
               (sing-eq r (singTermS vs))
               (sing-eq r (singTermS (weakenTermS _ vs)))
               (envWk-extendAux ew r vs)
    where
      @0 transport₂ : ∀ {A : Set} {x1 y1 x2 y2 : A} (P : A → A → Set) → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
      transport₂ _ refl refl p = p

  @0 envWk-envToSubst : ∀ {@0 γ₁ γ₂} {p : α ⊆ β} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {q : γ₁ ⊆ γ₂}
                      → EnvWk p e₁ e₂ q → (rα : Singleton α) (rβ : Singleton β)
                      → ∀ {@0 w} (k : w ∈ γ₁)
                      → lookupSubst (envToSubst rβ e₂) w (coerce q k)
                        ≡ weakenTerm p (lookupSubst (envToSubst rα e₁) w k)
  envWk-envToSubst {p = p} EWNil rα rβ {w} k =
    trans (lookup-subToSubst rβ subRefl w (coerce p k))
          (trans (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subRefl (coerce p k)))
                 (trans (sym (lookup-weakenSubst-idSubst p rα w k))
                        (lookupSubst-weaken-c p (idSubst rα) w k)))
  envWk-envToSubst {p = p} (EWCons {e₁ = e₁} {e₂ = e₂} {q = q} ew y v) rα rβ (Zero ⟨ IsZero refl ⟩) =
    trans (substTerm-weaken-gen {p = q}
                                {σ = envToSubst rβ e₂}
                                {τ = weakenSubst p (envToSubst rα e₁)}
                                (λ w' j → trans (envWk-envToSubst ew rα rβ j)
                                                (sym (lookupSubst-weaken-c p (envToSubst rα e₁) w' j))) v)
          (sym (weakenTerm-subst p (envToSubst rα e₁) v))
  envWk-envToSubst {p = p} (EWCons {e₁ = e₁} {e₂ = e₂} {q = q} ew y v) rα rβ {w} (Suc n ⟨ IsSuc k ⟩) =
    trans (cong (lookupSubst (envToSubst rβ (e₂ , y ↦ weakenTerm q v)) w) (coerce-subBindKeep-there {y = y} q (n ⟨ k ⟩)))
          (trans (lookupSubst-cons-there-c (envToSubst rβ e₂) (substTerm (envToSubst rβ e₂) (weakenTerm q v)) w (coerce q (n ⟨ k ⟩)))
                 (trans (envWk-envToSubst ew rα rβ (n ⟨ k ⟩))
                        (cong (weakenTerm p)
                              (sym (lookupSubst-cons-there-c (envToSubst rα e₁) (substTerm (envToSubst rα e₁) v) w (n ⟨ k ⟩))))))

  @0 weaken-unStack : (p : α ⊆ β) (st : Stack α) (t : Term α)
                    → unStack (weakenStack p st) (weakenTerm p t) ≡ weakenTerm p (unStack st t)
  weaken-unStack _ []        _ = refl
  weaken-unStack {α = α} p (fr ∷ fs) t =
    trans (cong (unStack (weakenStack p fs)) (weaken-unFrame fr))
          (weaken-unStack p fs (unFrame fr t))
    where
      @0 weaken-unFrame : (fr' : Frame α) → unFrame (weakenFrame p fr') (weakenTerm p t) ≡ weakenTerm p (unFrame fr' t)
      weaken-unFrame (FApp _)        = refl
      weaken-unFrame (FProj _)       = refl
      weaken-unFrame (FCase _ _ _ _) = refl

  @0 unState-wk : {p : α ⊆ β} {s₁ : State α} {s₂ : State β}
                → (rα : Singleton α) (rβ : Singleton β)
                → StateWk p s₁ s₂
                → unState rβ s₂ ≡ weakenTerm p (unState rα s₁)
  unState-wk {p = p} rα rβ (MkStateWk {e₁ = e₁} {e₂ = e₂} {q = q} {t = t} {st = st} ew) =
    trans (cong (substTerm (envToSubst rβ e₂)) (weaken-unStack q st t))
          (trans (substTerm-weaken-gen {p = q}
                                       {σ = envToSubst rβ e₂}
                                       {τ = weakenSubst p (envToSubst rα e₁)}
                                       (λ w' j → trans (envWk-envToSubst ew rα rβ j)
                                                       (sym (lookupSubst-weaken-c p (envToSubst rα e₁) w' j)))
                                       (unStack st t))
                 (sym (weakenTerm-subst p (envToSubst rα e₁) (unStack st t))))

  @0 wkBrPair : (p : α ⊆ β)
              → Singleton (dataFieldScope c) × Term (α ◂▸ dataFieldScope c)
              → Singleton (dataFieldScope c) × Term (β ◂▸ dataFieldScope c)
  wkBrPair p (r , body) = (r , weakenTerm (subExtScopeKeep r p) body)

  @0 weaken-lookupBranch : (p : α ⊆ β) (bs : Branches α d cs) (c : NameDataCon d)
                         → lookupBranch (weakenBranches p bs) c
                           ≡ fmap (wkBrPair p) (lookupBranch bs c)
  weaken-lookupBranch _ BsNil _ = refl
  weaken-lookupBranch p (BsCons (BBranch (sing c') r body) bs) c with decNamesInR c' c
  ... | True  ⟨ refl ⟩ = refl
  ... | False ⟨ _    ⟩ = weaken-lookupBranch p bs c
  weaken-lookupBranch p (BsCons (BAbsurd (sing c') _) bs) c with decNamesInR c' c
  ... | True  ⟨ refl ⟩ = refl
  ... | False ⟨ _    ⟩ = weaken-lookupBranch p bs c

  @0 step-wk : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {s₁ : State α} {s₂ : State β}
             → CtxWk p Γ Δ → (rsig : Singleton sig) → StateWk p s₁ s₂
             → StepWkRel p (step Γ rsig s₁) (step Δ rsig s₂)
  step-wk {α = α} {p = p} {Γ = Γ} {Δ = Δ} cw _ (MkStateWk {e₁ = e₁} {e₂ = e₂} {q = q} {t = TVar (⟨ w ⟩ k)} {st = st} ew) =
    goEnv (lookupEnvironment e₁ k) (envWk-lookup ew k)
    where
      @0 goLet : (ml : Maybe (Term α)) (k' : w ∈ α)
               → lookupLet Δ (coerce p k') ≡ fmap (weakenTerm p) ml
               → StepWkRel p (stepVarLet e₁ st ml) (stepVarLet e₂ (weakenStack q st) (lookupLet Δ (coerce p k')))
      goLet Nothing _ eq =
        transport (λ ml → StepWkRel p Nothing (stepVarLet e₂ (weakenStack q st) ml)) (sym eq) SWNothing
      goLet (Just v) _ eq =
        let tEq : weakenTerm (envToSub e₂) (weakenTerm p v) ≡ weakenTerm q (weakenTerm (envToSub e₁) v)
            tEq = trans (weakenTerm-comp p (envToSub e₂) v)
                        (trans (weakenTerm-cong (λ j →
                                  trans (sym (coerce-subTrans p (envToSub e₂) j))
                                        (trans (sym (envWk-envToSub ew j))
                                               (coerce-subTrans (envToSub e₁) q j))) v)
                               (sym (weakenTerm-comp (envToSub e₁) q v)))
        in transport (λ ml → StepWkRel p (Just (MkState e₁ (weakenTerm (envToSub e₁) v) st))
                                         (stepVarLet e₂ (weakenStack q st) ml))
                     (sym eq)
                     (transport (λ u' → StepWkRel p (Just (MkState e₁ (weakenTerm (envToSub e₁) v) st))
                                                    (Just (MkState e₂ u' (weakenStack q st))))
                                (sym tEq) (SWJust (MkStateWk ew)))

      @0 goEnv : (res : Either (w ∈ α) (Term _))
               → lookupEnvironment e₂ (coerce q k) ≡ wkLookupRes p q res
               → StepWkRel p (stepVarEnv Γ e₁ st res) (stepVarEnv Δ e₂ (weakenStack q st) (lookupEnvironment e₂ (coerce q k)))
      goEnv (Left k') eq =
        transport (λ r → StepWkRel p (stepVarLet e₁ st (lookupLet Γ k')) (stepVarEnv Δ e₂ (weakenStack q st) r))
                  (sym eq) (goLet (lookupLet Γ k') k' (wkLet cw k'))
      goEnv (Right v) eq =
        transport (λ r → StepWkRel p (Just (MkState e₁ v st)) (stepVarEnv Δ e₂ (weakenStack q st) r))
                  (sym eq) (SWJust (MkStateWk ew))
  step-wk _ _ (MkStateWk {t = TApp _ _} ew)      = SWJust (MkStateWk ew)
  step-wk _ _ (MkStateWk {t = TProj _ _} ew)     = SWJust (MkStateWk ew)
  step-wk _ _ (MkStateWk {t = TCase _ _ _ _ _} ew) = SWJust (MkStateWk ew)
  step-wk _ _ (MkStateWk {e₁ = e₁} {e₂ = e₂} {q = q} {t = TLam w v} {st = FApp u ∷ fs} ew) =
    transport (λ st' → StepWkRel _ (Just (MkState (e₁ , w ↦ u) v (weakenStack (subBindDrop {y = w} subRefl) fs)))
                                   (Just (MkState (e₂ , w ↦ weakenTerm q u) (weakenTerm (subBindKeep {y = w} q) v) st')))
              (sym (weakenStack-drop-keep {x = w} q fs))
              (SWJust (MkStateWk (EWCons ew w u)))
  step-wk _ _ (MkStateWk {t = TLam _ _} {st = []} _)         = SWNothing
  step-wk _ _ (MkStateWk {t = TLam _ _} {st = FProj _ ∷ _} _) = SWNothing
  step-wk _ _ (MkStateWk {t = TLam _ _} {st = FCase _ _ _ _ ∷ _} _) = SWNothing
  step-wk _ _ (MkStateWk {e₁ = e₁} {e₂ = e₂} {q = q} {t = TLet w u v} {st = fs} ew) =
    transport (λ st' → StepWkRel _ (Just (MkState (e₁ , w ↦ u) v (weakenStack (subBindDrop {y = w} subRefl) fs)))
                                   (Just (MkState (e₂ , w ↦ weakenTerm q u) (weakenTerm (subBindKeep {y = w} q) v) st')))
              (sym (weakenStack-drop-keep {x = w} q fs))
              (SWJust (MkStateWk (EWCons ew w u)))
  step-wk {p = p} _ (sing sig') (MkStateWk {e₁ = e₁} {e₂ = e₂} {q = q} {t = TDef f} {st = st} ew) =
    go (getBody sig' f)
    where
      @0 go : (mb : Maybe (Term []))
            → StepWkRel p (stepDefBody e₁ st mb) (stepDefBody e₂ (weakenStack q st) mb)
      go Nothing  = SWNothing
      go (Just v) =
        let eq : weakenTerm q (weakenTerm subEmpty v) ≡ weakenTerm subEmpty v
            eq = trans (weakenTerm-comp subEmpty q v) (weakenTerm-cong (λ k → inEmptyCase k) v)
        in transport (λ t' → StepWkRel p (Just (MkState e₁ (weakenTerm subEmpty v) st))
                                         (Just (MkState e₂ t' (weakenStack q st))))
                     eq (SWJust (MkStateWk ew))
  step-wk {p = p} _ _ (MkStateWk {e₁ = e₁} {e₂ = e₂} {q = q} {t = TDataCon {d = d'} c vs} {st = FCase d r bs _ ∷ fs} ew) =
    goDec (decNamesIn d' d)
    where
      @0 goBr : {d₁ : NameData} (c₁ : NameDataCon d₁) (vs₁ : TermS _ (dataFieldScope c₁))
                (bs₁ : Branches _ d₁ (AllNameCon d₁))
                (mb : Maybe (Singleton (dataFieldScope c₁) × Term (_ ◂▸ dataFieldScope c₁)))
              → lookupBranch (weakenBranches q bs₁) c₁ ≡ fmap (wkBrPair q) mb
              → StepWkRel p (stepCaseBranch e₁ vs₁ fs mb)
                            (stepCaseBranch e₂ (weakenTermS q vs₁) (weakenStack q fs) (lookupBranch (weakenBranches q bs₁) c₁))
      goBr _ vs₁ _ Nothing eq =
        transport (λ m → StepWkRel p Nothing (stepCaseBranch e₂ (weakenTermS q vs₁) (weakenStack q fs) m))
                  (sym eq) SWNothing
      goBr _ vs₁ _ (Just (rf , v)) eq =
        transport (λ m → StepWkRel p (Just (MkState (extendEnvironment vs₁ e₁) v (weakenStack (subExtScope rf subRefl) fs)))
                                     (stepCaseBranch e₂ (weakenTermS q vs₁) (weakenStack q fs) m))
                  (sym eq)
                  (transport (λ st' → StepWkRel p (Just (MkState (extendEnvironment vs₁ e₁) v (weakenStack (subExtScope rf subRefl) fs)))
                                                  (Just (MkState (extendEnvironment (weakenTermS q vs₁) e₂) (weakenTerm (subExtScopeKeep rf q) v) st')))
                             (sym (weakenStack-ext-comm rf q fs))
                             (SWJust (MkStateWk (envWk-extend ew rf vs₁))))

      @0 goDec : (res : Dec (d' ≡ d))
               → StepWkRel p (stepCaseDec c e₁ vs bs fs res)
                             (stepCaseDec c e₂ (weakenTermS q vs) (weakenBranches q bs) (weakenStack q fs) res)
      goDec (True ⟨ refl ⟩) = goBr c vs bs (lookupBranch bs c) (weaken-lookupBranch q bs c)
      goDec (False ⟨ _ ⟩)   = SWNothing
  step-wk _ _ (MkStateWk {t = TDataCon _ _} {st = []} _)          = SWNothing
  step-wk _ _ (MkStateWk {t = TDataCon _ _} {st = FApp _ ∷ _} _)  = SWNothing
  step-wk _ _ (MkStateWk {t = TDataCon _ _} {st = FProj _ ∷ _} _) = SWNothing
  step-wk {p = p} _ _ (MkStateWk {e₁ = e₁} {e₂ = e₂} {q = q} {t = TRecCon rn' args} {st = FProj {rn = rn} f ∷ fs} ew) =
    goDec (decNamesIn rn' rn)
    where
      @0 goDec : (res : Dec (rn' ≡ rn))
               → StepWkRel p (stepProjDec e₁ args f fs res)
                             (stepProjDec e₂ (weakenTermS q args) f (weakenStack q fs) res)
      goDec (True ⟨ refl ⟩) =
        transport (λ t' → StepWkRel p (Just (MkState e₁ (lookupNameRinTermS args f) fs))
                                      (Just (MkState e₂ t' (weakenStack q fs))))
                  (sym (weaken-lookupNameRinTermS q args f))
                  (SWJust (MkStateWk ew))
      goDec (False ⟨ _ ⟩) = SWNothing
  step-wk _ _ (MkStateWk {t = TRecCon _ _} {st = []} _)              = SWNothing
  step-wk _ _ (MkStateWk {t = TRecCon _ _} {st = FApp _ ∷ _} _)      = SWNothing
  step-wk _ _ (MkStateWk {t = TRecCon _ _} {st = FCase _ _ _ _ ∷ _} _) = SWNothing
  step-wk _ _ (MkStateWk {t = TData _ _ _} _)  = SWNothing
  step-wk _ _ (MkStateWk {t = TRec _ _} _)     = SWNothing
  step-wk _ _ (MkStateWk {t = TPi _ _ _ _} _)  = SWNothing
  step-wk _ _ (MkStateWk {t = TSort _} _)      = SWNothing
  step-wk _ _ (MkStateWk {t = TLevel} _)       = SWNothing
  step-wk _ _ (MkStateWk {t = TLZero} _)       = SWNothing
  step-wk _ _ (MkStateWk {t = TLSuc _} _)      = SWNothing
  step-wk _ _ (MkStateWk {t = TLMax _ _} _)    = SWNothing
  step-wk _ _ (MkStateWk {t = TPrimTy _} _)    = SWNothing
  step-wk _ _ (MkStateWk {t = TLit _} _)       = SWNothing
  step-wk _ _ (MkStateWk {t = TAnn _ _} ew)    = SWJust (MkStateWk ew)

  @0 reduceState-wk : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {rsig : Singleton sig}
                      {s₁ : State α} {s₂ : State β} {fl : Fuel} {w : Term α}
                    → CtxWk p Γ Δ → StateWk p s₁ s₂
                    → reduceState Γ rsig s₁ {{fl}} ≡ Just w
                    → reduceState Δ rsig s₂ {{fl}} ≡ Just (weakenTerm p w)
  reduceState-wk {α = α} {β = β} {p = p} {Γ = Γ} {Δ = Δ} {rsig = rsig} {s₁ = s₁} {s₂ = s₂} {fl = More {{fl'}}} {w = w} cw sw h =
    go (step Γ rsig s₁) (step Δ rsig s₂) (step-wk cw rsig sw) h
    where
      @0 go : (m₁ : Maybe (State α)) (m₂ : Maybe (State β)) → StepWkRel p m₁ m₂
            → reduceStep Γ rsig s₁ m₁ {{fl'}} ≡ Just w
            → reduceStep Δ rsig s₂ m₂ {{fl'}} ≡ Just (weakenTerm p w)
      go _ _ (SWJust sw') h' = reduceState-wk {fl = fl'} cw sw' h'
      go _ _ SWNothing    h' =
        cong Just (trans (unState-wk (singScope Γ) (singScope Δ) sw)
                         (cong (weakenTerm p) (just-inj h')))

  -- | Theorem 2.2 (Exact Weakening of Production Core WHNF Reduction `ReducesTo`):
  @0 ReducesTo-wk : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {u v : Term α}
                  → CtxWk p Γ Δ → ReducesTo Γ u v
                  → ReducesTo Δ (weakenTerm p u) (weakenTerm p v)
  ReducesTo-wk cw (⟨ rsig ⟩ (fl ⟨ h ⟩)) =
    ⟨ rsig ⟩ (fl ⟨ reduceState-wk {fl = fl} cw (MkStateWk EWNil) h ⟩)

---------------------------------------------------------------------------------------------------
   {- PART 3: Full Weakening of ALL 10 Core Conversion & Subtyping Judgments (`Conversion` + `SortLeq`) -}
---------------------------------------------------------------------------------------------------

-- | Theorem 3.1 (Complete Mutual Weakening of Production `Rules/Conversion.agda`):
--   All 9 judgments (`LevelLeq`, `ConvSort`, `ConvType`, `ConvTypeTerm`, `ConvTerm`,
--   `ConvNeutral`, `ConvTermS`, `ConvBranch`, `ConvBranches`) are closed under arbitrary `CtxWk p Γ Δ`!
@0 LevelLeq-wk     : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {u v : Term α} {ik : Index}
                   → CtxWk p Γ Δ → Γ ⊢ u +[ ik ]≤ˡ v
                   → Δ ⊢ weakenTerm p u +[ ik ]≤ˡ weakenTerm p v

@0 ConvSort-wk     : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {k l : Sort α}
                   → CtxWk p Γ Δ → Γ ⊢ k ≅ˢ l
                   → Δ ⊢ weakenSort p k ≅ˢ weakenSort p l

@0 ConvType-wk     : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {a b : Type α}
                   → CtxWk p Γ Δ → Γ ⊢ a ≅ᵀ b
                   → Δ ⊢ weakenType p a ≅ᵀ weakenType p b

@0 ConvTypeTerm-wk : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {u v : Term α}
                   → CtxWk p Γ Δ → Γ ⊢ u ≅ᵀᵐ v
                   → Δ ⊢ weakenTerm p u ≅ᵀᵐ weakenTerm p v

@0 ConvTerm-wk     : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {u v : Term α} {a : Type α}
                   → CtxWk p Γ Δ → Γ ⊢ u ≅ v ∶ a
                   → Δ ⊢ weakenTerm p u ≅ weakenTerm p v ∶ weakenType p a

@0 ConvNeutral-wk  : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {u v : Term α} {a : Type α}
                   → CtxWk p Γ Δ → Γ ⊢ u ~ v ∶ a
                   → Δ ⊢ weakenTerm p u ~ weakenTerm p v ∶ weakenType p a

@0 ConvTermS-wk    : {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                     {us vs : TermS α rβ} {tel : Telescope α rβ}
                   → CtxWk p Γ Δ → Γ ⊢ˢ us ⇔ vs ∶ tel
                   → Δ ⊢ˢ weakenTermS p us ⇔ weakenTermS p vs ∶ weakenTel p tel

@0 ConvBranch-wk   : {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
                     {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                     {dt : Datatype d} {ps : TermS α (dataParScope d)}
                     (ri : Singleton (dataIxScope d))
                     {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                     {b₁ b₂ : Branch α c}
                   → CtxWk p Γ Δ
                   → ConvBranch Γ dt ps rt b₁ b₂
                   → ConvBranch Δ dt (weakenTermS p ps)
                                (weakenType (subBindKeep {y = x} (subExtScopeKeep ri p)) rt)
                                (weakenBranch p b₁) (weakenBranch p b₂)

@0 ConvBranches-wk : {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
                     {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                     {dt : Datatype d} {ps : TermS α (dataParScope d)}
                     (ri : Singleton (dataIxScope d))
                     {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                     {bs₁ bs₂ : Branches α d cs}
                   → CtxWk p Γ Δ
                   → ConvBranches Γ dt ps rt bs₁ bs₂
                   → ConvBranches Δ dt (weakenTermS p ps)
                                  (weakenType (subBindKeep {y = x} (subExtScopeKeep ri p)) rt)
                                  (weakenBranches p bs₁) (weakenBranches p bs₂)

LevelLeq-wk _  LLRefl        = LLRefl
LevelLeq-wk _  LLZero        = LLZero
LevelLeq-wk cw (LLSucL d)    = LLSucL (LevelLeq-wk cw d)
LevelLeq-wk cw (LLSucR d)    = LLSucR (LevelLeq-wk cw d)
LevelLeq-wk cw (LLSucBoth d) = LLSucBoth (LevelLeq-wk cw d)
LevelLeq-wk cw (LLMaxL d₁ d₂) = LLMaxL (LevelLeq-wk cw d₁) (LevelLeq-wk cw d₂)
LevelLeq-wk cw (LLMaxR1 d)   = LLMaxR1 (LevelLeq-wk cw d)
LevelLeq-wk cw (LLMaxR2 d)   = LLMaxR2 (LevelLeq-wk cw d)
LevelLeq-wk cw (LLRedL r d)  = LLRedL (ReducesTo-wk cw r) (LevelLeq-wk cw d)
LevelLeq-wk cw (LLRedR r d)  = LLRedR (ReducesTo-wk cw r) (LevelLeq-wk cw d)
LevelLeq-wk cw (LLNeu n)     = LLNeu (ConvNeutral-wk cw n)

ConvSort-wk _  CSortRefl             = CSortRefl
ConvSort-wk cw (CSortTyp d₁ d₂)      = CSortTyp (LevelLeq-wk cw d₁) (LevelLeq-wk cw d₂)
ConvSort-wk cw (CSortProp d₁ d₂)     = CSortProp (LevelLeq-wk cw d₁) (LevelLeq-wk cw d₂)
ConvSort-wk cw (CSortSSet d₁ d₂)     = CSortSSet (LevelLeq-wk cw d₁) (LevelLeq-wk cw d₂)
ConvSort-wk _  (CSortInf m n eq)     = CSortInf m n eq
ConvSort-wk _  (CSortPropInf m n eq) = CSortPropInf m n eq
ConvSort-wk _  (CSortSSetInf m n eq) = CSortSSetInf m n eq

ConvType-wk _  CTypeRefl     = CTypeRefl
ConvType-wk cw (CType cs ct) = CType (ConvSort-wk cw cs) (ConvTypeTerm-wk cw ct)

ConvTypeTerm-wk _  CTRefl           = CTRefl
ConvTypeTerm-wk cw (CTRedL r c)     = CTRedL (ReducesTo-wk cw r) (ConvTypeTerm-wk cw c)
ConvTypeTerm-wk cw (CTRedR r c)     = CTRedR (ReducesTo-wk cw r) (ConvTypeTerm-wk cw c)
ConvTypeTerm-wk cw (CTSort cs)      = CTSort (ConvSort-wk cw cs)
ConvTypeTerm-wk _  CTLevel          = CTLevel
ConvTypeTerm-wk _  (CTPrimTy p1 p2 eq) = CTPrimTy p1 p2 eq
ConvTypeTerm-wk {p = p} {Γ = Γ} {Δ = Δ} {u = TPi _ x a _} {v = TPi _ y _ b'} cw (CTPi ca cb) =
  CTPi (ConvType-wk cw ca)
       (transport (λ ty → Δ , x ∶ weakenType p a ⊢ weakenType (subBindKeep {y = x} p) _ ≅ᵀ ty)
                  (weaken-renameTopType {x = x} {y = y} p (singScope Γ) (singScope Δ) b')
                  (ConvType-wk (ctxWk-keep-extend {x = x} cw a) cb))
ConvTypeTerm-wk {p = p} {Δ = Δ} {u = TData _ ps _} cw (CTData d cps cis) =
  CTData d
    (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel) (weaken-instDataParTel p (sigData sig d)) (ConvTermS-wk cw cps))
    (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel) (weaken-instDataIxTel p (sigData sig d) ps) (ConvTermS-wk cw cis))
ConvTypeTerm-wk {p = p} {Δ = Δ} cw (CTRec rn cps) =
  CTRec rn
    (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel) (weaken-instRecParTel p (sigRecs sig rn)) (ConvTermS-wk cw cps))
ConvTypeTerm-wk cw (CTNeu n) = CTNeu (ConvNeutral-wk cw n)

@0 weaken-unType : (p : α ⊆ β) (a : Type α) → weakenTerm p (unType a) ≡ unType (weakenType p a)
weaken-unType _ (El _ _) = refl

@0 weaken-typeSort : (p : α ⊆ β) (a : Type α) → weakenSort p (typeSort a) ≡ typeSort (weakenType p a)
weaken-typeSort _ (El _ _) = refl

ConvTerm-wk _  CRefl = CRefl
ConvTerm-wk {p = p} {a = El s _} _ (CPropIrrel h) =
  CPropIrrel (trans (weakenSort-preserves-prop p s) h)
ConvTerm-wk {a = El _ _} cw (CTyRed r c) = CTyRed (ReducesTo-wk cw r) (ConvTerm-wk cw c)
ConvTerm-wk {p = p} {Δ = Δ} {u = u} {v = v} {a = El _ (TPi _ x a b)} cw (CFunEta c) =
  CFunEta (transport₃ (λ t1 t2 k' → Δ , x ∶ weakenType p a ⊢ TApp t1 (TVar (⟨ x ⟩ k')) ≅ TApp t2 (TVar (⟨ x ⟩ k')) ∶ weakenType (subBindKeep {y = x} p) b)
                      (sym (drop-keep-comm-term {x = x} p u))
                      (sym (drop-keep-comm-term {x = x} p v))
                      (coerce-subBindKeep-here {y = x} p)
                      (ConvTerm-wk (ctxWk-keep-extend {x = x} cw a) c))
  where
    @0 transport₃ : ∀ {A B C : Set} {x1 y1 : A} {x2 y2 : B} {x3 y3 : C} (P : A → B → C → Set)
                  → x1 ≡ y1 → x2 ≡ y2 → x3 ≡ y3 → P x1 x2 x3 → P y1 y2 y3
    transport₃ _ refl refl refl q = q
ConvTerm-wk {p = p} {Δ = Δ} {u = u} {v = v} {a = El _ (TRec _ pars)} cw (CRecEta rn rfields peta cfields) =
  CRecEta rn rfields peta
    (transport₃ (λ ts1 ts2 tel → Δ ⊢ˢ ts1 ⇔ ts2 ∶ tel)
                (weaken-etaProjTermS p rfields (TProj {rn = rn} u))
                (weaken-etaProjTermS p rfields (TProj {rn = rn} v))
                (weaken-instRecConArgTel p (sigRecs sig rn) pars)
                (ConvTermS-wk cw cfields))
  where
    @0 transport₃ : ∀ {A B C : Set} {x1 y1 : A} {x2 y2 : B} {x3 y3 : C} (P : A → B → C → Set)
                  → x1 ≡ y1 → x2 ≡ y2 → x3 ≡ y3 → P x1 x2 x3 → P y1 y2 y3
    transport₃ _ refl refl refl q = q
ConvTerm-wk cw (CRedL r c) = CRedL (ReducesTo-wk cw r) (ConvTerm-wk cw c)
ConvTerm-wk cw (CRedR r c) = CRedR (ReducesTo-wk cw r) (ConvTerm-wk cw c)
ConvTerm-wk {p = p} {Δ = Δ} {a = El _ (TData d pars _)} cw (CDataCon c cus) =
  CDataCon c
    (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel) (weaken-instConIndTel p (sigCons sig d c) pars) (ConvTermS-wk cw cus))
ConvTerm-wk {p = p} {Δ = Δ} {a = El _ (TRec _ pars)} cw (CRecCon rn cus) =
  CRecCon rn
    (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel) (weaken-instRecConArgTel p (sigRecs sig rn) pars) (ConvTermS-wk cw cus))
ConvTerm-wk cw (CTypeTerm ct) = CTypeTerm (ConvTypeTerm-wk cw ct)
ConvTerm-wk cw (CLevel d₁ d₂) = CLevel (LevelLeq-wk cw d₁) (LevelLeq-wk cw d₂)
ConvTerm-wk _  (CLit l1 l2 pt e1 e2) = CLit l1 l2 pt e1 e2
ConvTerm-wk cw (CNeu n) = CNeu (ConvNeutral-wk cw n)

ConvNeutral-wk {p = p} {Δ = Δ} {u = TVar (⟨ w ⟩ k)} cw (CNVar h) =
  transport (λ ty → Δ ⊢ TVar (⟨ w ⟩ coerce p k) ~ TVar (⟨ w ⟩ coerce p k) ∶ ty) (wkVar cw k)
    (CNVar (trans (wkLet cw k) (cong (fmap (weakenTerm p)) h)))
ConvNeutral-wk {p = p} {Δ = Δ} {u = TDef f} _ (CNDef h) =
  transport (λ ty → Δ ⊢ TDef f ~ TDef f ∶ ty) (sym (weaken-getType p f)) (CNDef h)
ConvNeutral-wk {p = p} {Γ = Γ} {Δ = Δ} {u = TApp _ w} cw (CNApp {a = a} {x = x} {c = c} nu ra cw') =
  transport (λ ty → Δ ⊢ TApp _ _ ~ TApp _ _ ∶ ty)
            (sym (weakenType-substTop {x = x} p (singScope Γ) (singScope Δ) w c))
            (CNApp (ConvNeutral-wk cw nu)
                   (transport (λ t → ReducesTo Δ t _) (weaken-unType p a) (ReducesTo-wk cw ra))
                   (ConvTerm-wk cw cw'))
ConvNeutral-wk {p = p} {Γ = Γ} {Δ = Δ} {u = TProj {rn = rn} u f} cw (CNProj {a = a} {pars = pars} rfields nu ra) =
  transport (λ ty → Δ ⊢ TProj _ f ~ TProj _ f ∶ ty)
            (sym (trans (weaken-projectionType p Γ Δ (etaProjTermS rfields (TProj {rn = rn} u)) (sigRecs sig rn) pars f)
                        (cong (λ ts → projectionType Δ ts (sigRecs sig rn) (weakenTermS p pars) f)
                              (weaken-etaProjTermS p rfields (TProj {rn = rn} u)))))
            (CNProj rfields (ConvNeutral-wk cw nu)
                    (transport (λ t → ReducesTo Δ t _) (weaken-unType p a) (ReducesTo-wk cw ra)))
ConvNeutral-wk {p = p} {Γ = Γ} {Δ = Δ} {u = TCase {x = x} _ _ u _ _} {v = TCase {x = y} _ _ _ _ _} cw (CNCase {a = a} d r1 r2 {pars = pars} {ixs = ixs} bs bp ms mp nu ra cm cbs) =
  transport (λ ty → Δ ⊢ TCase {x = x} d r1 _ _ _ ~ TCase {x = y} d r2 _ _ _ ∶ ty)
            (sym (weaken-caseReturnType {x = x} p Γ Δ r1 u ixs ms))
            (CNCase d r1 r2 (weakenBranches p bs) (weakenBranches p bp)
                    (weakenType (subBindKeep {y = x} (subExtScopeKeep r1 p)) ms)
                    (weakenType (subBindKeep {y = y} (subExtScopeKeep r2 p)) mp)
                    (ConvNeutral-wk cw nu)
                    (transport (λ t → ReducesTo Δ t _) (weaken-unType p a) (ReducesTo-wk cw ra))
                    (transport (λ ty → caseMotiveCtx Δ d (sigData sig d) r1 (weakenTermS p pars) x ⊢ _ ≅ᵀ ty)
                               (trans (weaken-renameTopType {x = x} {y = y} (subExtScopeKeep r1 p)
                                         (singExtScope (singScope Γ) r2) (singExtScope (singScope Δ) r2) mp)
                                      (cong (λ r → renameTopType {x = y} {y = x} (singExtScope (singScope Δ) r2)
                                                     (weakenType (subBindKeep {y = y} (subExtScopeKeep r p)) mp))
                                            (sing-eq r1 r2)))
                               (ConvType-wk (ctxWk-caseMotiveCtx {x = x} cw d (sigData sig d) r1 pars) cm))
                    (ConvBranches-wk r1 cw cbs))

ConvTermS-wk _ CSNil = CSNil
ConvTermS-wk {p = p} {Γ = Γ} {Δ = Δ} {us = TSCons u _} {tel = ExtendTel _ x _ tel} cw (CSCons cu cus) =
  CSCons (ConvTerm-wk cw cu)
         (transport (λ tel' → Δ ⊢ˢ _ ⇔ _ ∶ tel')
                    (weakenTel-substTop {x = x} p (singScope Γ) (singScope Δ) u tel)
                    (ConvTermS-wk cw cus))

ConvBranch-wk {d = d} {x = x} {p = p} {Γ = Γ} {Δ = Δ} {ps = ps} ri {rt = rt} cw (CBBranch c rc2 r1 r2 t1 t2 ct) =
  CBBranch c rc2 r1 r2 (weakenTerm (subExtScopeKeep r1 p) t1) (weakenTerm (subExtScopeKeep r2 p) t2)
    (transport (λ r → branchCtx Δ (sigCons sig d c) (weakenTermS p ps) ⊢ weakenTerm (subExtScopeKeep r1 p) t1 ≅ weakenTerm (subExtScopeKeep r p) t2 ∶ branchReturnType Δ c (sigCons sig d c) r1 (weakenTermS p ps) (weakenType (subBindKeep {y = x} (subExtScopeKeep ri p)) rt))
               (sing-eq r1 r2)
               (transport (λ ty → branchCtx Δ (sigCons sig d c) (weakenTermS p ps) ⊢ _ ≅ _ ∶ ty)
                          (weaken-branchReturnType {x = x} p Γ Δ c (sigCons sig d c) r1 ri ps rt)
                          (ConvTerm-wk (ctxWk-branchCtx cw (sigCons sig d c) r1 ps) ct)))
ConvBranch-wk _ _ (CBAbsurd c rc2 r1 r2) = CBAbsurd c rc2 r1 r2

ConvBranches-wk _ _ CBranchesNil = CBranchesNil
ConvBranches-wk ri cw (CBranchesCons b bs) = CBranchesCons (ConvBranch-wk ri cw b) (ConvBranches-wk ri cw bs)

-- | Theorem 3.2 (Weakening of Universe Subtyping `SortLeq` across all 21 rules):
@0 SortLeq-wk : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {k l : Sort α}
              → CtxWk p Γ Δ → Γ ⊢ k ≤ˢ l → Δ ⊢ weakenSort p k ≤ˢ weakenSort p l
SortLeq-wk cw (SLeqTyp d)         = SLeqTyp (LevelLeq-wk cw d)
SortLeq-wk cw (SLeqPropTyp d)     = SLeqPropTyp (LevelLeq-wk cw d)
SortLeq-wk cw (SLeqTypProp d)     = SLeqTypProp (LevelLeq-wk cw d)
SortLeq-wk cw (SLeqProp d)        = SLeqProp (LevelLeq-wk cw d)
SortLeq-wk cw (SLeqTypSSet d)     = SLeqTypSSet (LevelLeq-wk cw d)
SortLeq-wk cw (SLeqPropSSet d)    = SLeqPropSSet (LevelLeq-wk cw d)
SortLeq-wk cw (SLeqSSet d)        = SLeqSSet (LevelLeq-wk cw d)
SortLeq-wk _  SLeqTypInf          = SLeqTypInf
SortLeq-wk _  SLeqPropInf1        = SLeqPropInf1
SortLeq-wk _  SLeqTypPInf         = SLeqTypPInf
SortLeq-wk _  SLeqPropPInf        = SLeqPropPInf
SortLeq-wk _  SLeqTypSInf         = SLeqTypSInf
SortLeq-wk _  SLeqPropSInf        = SLeqPropSInf
SortLeq-wk _  SLeqSSetSInf        = SLeqSSetSInf
SortLeq-wk _  (SLeqInf m n h)     = SLeqInf m n h
SortLeq-wk _  (SLeqPInfInf m n h) = SLeqPInfInf m n h
SortLeq-wk _  (SLeqInfPInf m n h) = SLeqInfPInf m n h
SortLeq-wk _  (SLeqPInf m n h)    = SLeqPInf m n h
SortLeq-wk _  (SLeqInfSInf m n h) = SLeqInfSInf m n h
SortLeq-wk _  (SLeqPInfSInf m n h) = SLeqPInfSInf m n h
SortLeq-wk _  (SLeqSSetInf m n h) = SLeqSSetInf m n h

---------------------------------------------------------------------------------------------------
     {- PART 4: Unification Guard Soundness & Core Typing Weakening (`Typing` + `WellFormed`) -}
---------------------------------------------------------------------------------------------------

-- 4.1 Unification Guard & Context-Swap Soundness (on production `Rules/Unification.agda`)

opaque
  unfolding ScopeThings RScope extScope subToSubst swapTopSubst

  -- | Theorem 4.1 (`IsCtxVar` Protects Local `CtxLet` Definitions):
  --   Any variable witnessed by `IsCtxVar Γ xp` is guaranteed NOT to be a `CtxLet` definition!
  @0 IsCtxVar-not-let : {Γ : Context α} {xp : x ∈ α} → IsCtxVar Γ xp → lookupLet Γ xp ≡ Nothing
  IsCtxVar-not-let IsVarHere            = refl
  IsCtxVar-not-let {Γ = CtxExtend Γ y _} {xp = Suc n ⟨ IsSuc p ⟩} (IsVarThereExt iv) =
    trans (inBindCase-there {x = y} (n ⟨ p ⟩) (λ q → weakenTerm (subBindDrop {y = y} subRefl) <$> lookupLet Γ q) _)
          (cong (fmap {{iFunctorMaybe}} (weakenTerm (subBindDrop {y = y} subRefl))) (IsCtxVar-not-let iv))
  IsCtxVar-not-let {Γ = CtxLet Γ y _ _} {xp = Suc n ⟨ IsSuc p ⟩} (IsVarThereLet iv) =
    trans (inBindCase-there {x = y} (n ⟨ p ⟩) (λ q → weakenTerm (subBindDrop {y = y} subRefl) <$> lookupLet Γ q) _)
          (cong (fmap {{iFunctorMaybe}} (weakenTerm (subBindDrop {y = y} subRefl))) (IsCtxVar-not-let iv))

  -- | Theorem 4.2 (Adjacent Swap Involution):
  --   Applying `swapTopSubst` twice is extensionally equal to `idSubst`!
  @0 swapTopSubst-inv : {@0 x y : Name} (r : Singleton α)
                      → ∀ (@0 w) (k : w ∈ (α ▸ y ▸ x))
                      → lookupSubst (composeSubst (swapTopSubst {y = y} {x = x} r) (swapTopSubst {y = x} {x = y} r)) w k
                        ≡ lookupSubst (idSubst (singBind {x = x} (singBind {x = y} r))) w k
  swapTopSubst-inv {x = x} {y = y} r _ (Zero ⟨ IsZero refl ⟩) =
    let s2 = swapTopSubst {y = x} {x = y} r
        dd2 = subBindDrop {y = x} (subBindDrop {y = y} subRefl)
    in trans (lookupSubst-cons-there-c {y = y} (weakenSubst dd2 (idSubst r) ▹ x ↦ TVar (⟨ x ⟩ inHere))
                                       (TVar (⟨ y ⟩ (inThere inHere))) x inHere)
             (sym (trans (lookup-subToSubst (singBind {x = x} (singBind {x = y} r)) subRefl x inHere)
                         (cong (λ j → TVar (⟨ x ⟩ j)) (coerce-subRefl inHere))))
  swapTopSubst-inv {x = x} {y = y} r _ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩) =
    let s1 = swapTopSubst {y = y} {x = x} r
        s2 = swapTopSubst {y = x} {x = y} r
        dd1 = subBindDrop {y = y} (subBindDrop {y = x} subRefl)
    in trans (lookupSubst-cons-there-c {y = x} (composeSubst (weakenSubst dd1 (idSubst r) ▹ y ↦ TVar (⟨ y ⟩ inHere)) s2)
                                       (substTerm s2 (TVar (⟨ x ⟩ (inThere inHere)))) y inHere)
             (sym (trans (lookup-subToSubst (singBind {x = x} (singBind {x = y} r)) subRefl y (inThere inHere))
                         (cong (λ j → TVar (⟨ y ⟩ j)) (coerce-subRefl (inThere inHere)))))
  swapTopSubst-inv {x = x} {y = y} r w (Suc (Suc n) ⟨ IsSuc (IsSuc k) ⟩) =
    let s1 = swapTopSubst {y = y} {x = x} r
        s2 = swapTopSubst {y = x} {x = y} r
        dd1 = subBindDrop {y = y} (subBindDrop {y = x} subRefl)
        dd2 = subBindDrop {y = x} (subBindDrop {y = y} subRefl)
        step1 : lookupSubst (composeSubst s1 s2) w (inThere (inThere (n ⟨ k ⟩)))
                ≡ substTerm s2 (lookupSubst (weakenSubst dd1 (idSubst r)) w (n ⟨ k ⟩))
        step1 = trans (lookup-composeSubst s1 s2 w (inThere (inThere (n ⟨ k ⟩))))
                      (cong (substTerm s2)
                            (trans (lookupSubst-cons-there-c {y = x} (weakenSubst dd1 (idSubst r) ▹ y ↦ TVar (⟨ y ⟩ inHere))
                                                             (TVar (⟨ x ⟩ (inThere inHere))) w (inThere (n ⟨ k ⟩)))
                                   (lookupSubst-cons-there-c {y = y} (weakenSubst dd1 (idSubst r))
                                                             (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))))
        step2 : lookupSubst (weakenSubst dd1 (idSubst r)) w (n ⟨ k ⟩) ≡ TVar (⟨ w ⟩ inThere (inThere (n ⟨ k ⟩)))
        step2 = trans (lookup-weakenSubst-idSubst dd1 r w (n ⟨ k ⟩))
                      (cong (λ j → TVar (⟨ w ⟩ j))
                            (trans (coerce-subBindDrop {y = y} (subBindDrop {y = x} subRefl) (n ⟨ k ⟩))
                                   (cong inThere (coerce-subBindDrop-subRefl {y = x} (n ⟨ k ⟩)))))
        step3 : lookupSubst s2 w (inThere (inThere (n ⟨ k ⟩))) ≡ TVar (⟨ w ⟩ inThere (inThere (n ⟨ k ⟩)))
        step3 = trans (lookupSubst-cons-there-c {y = y} (weakenSubst dd2 (idSubst r) ▹ x ↦ TVar (⟨ x ⟩ inHere))
                                                (TVar (⟨ y ⟩ (inThere inHere))) w (inThere (n ⟨ k ⟩)))
                      (trans (lookupSubst-cons-there-c {y = x} (weakenSubst dd2 (idSubst r))
                                                        (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                             (trans (lookup-weakenSubst-idSubst dd2 r w (n ⟨ k ⟩))
                                    (cong (λ j → TVar (⟨ w ⟩ j))
                                          (trans (coerce-subBindDrop {y = x} (subBindDrop {y = y} subRefl) (n ⟨ k ⟩))
                                                 (cong inThere (coerce-subBindDrop-subRefl {y = y} (n ⟨ k ⟩)))))))
        rhs : lookupSubst (idSubst (singBind {x = x} (singBind {x = y} r))) w (inThere (inThere (n ⟨ k ⟩)))
              ≡ TVar (⟨ w ⟩ inThere (inThere (n ⟨ k ⟩)))
        rhs = trans (lookup-subToSubst (singBind {x = x} (singBind {x = y} r)) subRefl w (inThere (inThere (n ⟨ k ⟩))))
                    (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subRefl (inThere (inThere (n ⟨ k ⟩)))))
    in trans step1 (trans (cong (substTerm s2) step2) (trans step3 (sym rhs)))

-- 4.2 Core Typing & Well-Formedness Weakening (`TyTerm-wk`, `TyTermS-wk`, `WfSort-wk`, `WfType-wk`)

@0 weaken-allBranchesAbsurd : (p : α ⊆ β) (bs : Branches α d cs)
                            → allBranchesAbsurd (weakenBranches p bs) ≡ allBranchesAbsurd bs
weaken-allBranchesAbsurd _ BsNil                       = refl
weaken-allBranchesAbsurd p (BsCons (BAbsurd _ _) bs)   = weaken-allBranchesAbsurd p bs
weaken-allBranchesAbsurd _ (BsCons (BBranch _ _ _) _)  = refl

@0 weaken-propElimOk : (p : α ⊆ β) (q : γ ⊆ δ) (ds : Sort α) (ms : Sort γ) (bs : Branches α d cs)
                     → propElimOk (weakenSort p ds) (weakenSort q ms) (weakenBranches p bs)
                       ≡ propElimOk ds ms bs
weaken-propElimOk p q ds ms bs =
  cong₃ (λ b1 b2 b3 → not b1 || b2 || b3)
        (weakenSort-preserves-prop p ds)
        (weakenSort-preserves-prop q ms)
        (weaken-allBranchesAbsurd p bs)

@0 weaken-propProjOk : (p : α ⊆ β) (rs fs : Sort α)
                     → propProjOk (weakenSort p rs) (weakenSort p fs) ≡ propProjOk rs fs
weaken-propProjOk p rs fs =
  cong₂ (λ b1 b2 → not b1 || b2) (weakenSort-preserves-prop p rs) (weakenSort-preserves-prop p fs)

opaque
  unfolding ScopeThings RScope extScope subToSubst substExtScopeKeep

  @0 weakenTerm-extSubst : ∀ {@0 rδ} (p : α ⊆ β) (rα : Singleton α) (sβ : Singleton β)
                             (r : Singleton rδ) (args : TermS α rδ) (rhs : Term (α ◂▸ rδ))
                         → weakenTerm p (substTerm (extSubst (idSubst rα) args) rhs)
                           ≡ substTerm (extSubst (idSubst sβ) (weakenTermS p args)) (weakenTerm (subExtScopeKeep r p) rhs)
  weakenTerm-extSubst {α = α} {rδ = rδ} p rα sβ r args rhs =
    trans (weakenTerm-subst p (extSubst (idSubst rα) args) rhs)
          (sym (substTerm-weaken-gen {p = subExtScopeKeep r p}
                                     {σ = extSubst (idSubst sβ) (weakenTermS p args)}
                                     {τ = weakenSubst p (extSubst (idSubst rα) args)}
                                     agree rhs))
    where
      @0 baseAgree : ∀ {@0 w} (k : w ∈ α)
                   → lookupSubst (idSubst sβ) w (coerce p k)
                     ≡ lookupSubst (weakenSubst p (idSubst rα)) w k
      baseAgree {w} k =
        trans (lookup-subToSubst sβ subRefl w (coerce p k))
              (trans (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subRefl (coerce p k)))
                     (sym (lookup-weakenSubst-idSubst p rα w k)))

      @0 agree : ∀ (@0 w) (k : w ∈ (α ◂▸ rδ))
               → lookupSubst (extSubst (idSubst sβ) (weakenTermS p args)) w (coerce (subExtScopeKeep r p) k)
                 ≡ lookupSubst (weakenSubst p (extSubst (idSubst rα) args)) w k
      agree w k =
        trans (extSubst-wk-agree p (idSubst sβ) (weakenSubst p (idSubst rα)) (weakenTermS p args) baseAgree r k)
              (cong (λ σ → lookupSubst σ w k) (sym (weakenSubst-extSubst p (idSubst rα) args)))

-- | Predicate certifying that a typing derivation uses only non-unification `TCase` branches
--   (`TyBBranch`, `TyBBranchRed`, `TyBAbsurdRed` — covers all 25 constructors of `TyTerm`!).
--   Defined recursively (rather than as an indexed `data`) to avoid `no-eta-equality` index
--   unification friction on `Type`.
private
  infixr 4 _∧_
  _∧_ : Set → Set → Set
  A ∧ B = Σ A (λ _ → B)

@0 DirectTy       : {Γ : Context α} {u : Term α} {a : Type α} → Γ ⊢ u ∶ a → Set
@0 DirectTyS      : {Γ : Context α} {us : TermS α rβ} {tel : Telescope α rβ} → Γ ⊢ˢ us ∶ tel → Set
@0 DirectTyBranch : {@0 d : NameData} {@0 x : Name} {Γ : Context α} {dt : Datatype d}
                    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                    {u : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                    {@0 c : NameDataCon d} {b : Branch α c}
                  → TyBranch Γ dt ps ixs u rt b → Set
@0 DirectTyBranches : {@0 d : NameData} {@0 x : Name} {Γ : Context α} {dt : Datatype d}
                      {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
                      {u : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                      {@0 cs : RScope (NameDataCon d)} {bs : Branches α d cs}
                    → TyBranches Γ dt ps ixs u rt bs → Set

DirectTy TyTVar                  = ⊤
DirectTy TyDef                   = ⊤
DirectTy (TyData tp ti)          = DirectTyS tp ∧ DirectTyS ti
DirectTy (TyRec tp)              = DirectTyS tp
DirectTy (TyDataCon tu)          = DirectTyS tu
DirectTy (TyRecCon ta)           = DirectTyS ta
DirectTy (TyLam tu)              = DirectTy tu
DirectTy (TyApp tu tv)           = DirectTy tu ∧ DirectTy tv
DirectTy (TyCase _ tm tbs tu)    = DirectTy tm ∧ DirectTyBranches tbs ∧ DirectTy tu
DirectTy (TyProj _ _ tr)         = DirectTy tr
DirectTy (TyPi lu lv tu tv)            = DirectTy lu ∧ DirectTy lv ∧ DirectTy tu ∧ DirectTy tv
DirectTy (TyType tl)             = DirectTy tl
DirectTy (TyProp tl)             = DirectTy tl
DirectTy (TySSet tl)             = DirectTy tl
DirectTy TyInf                   = ⊤
DirectTy TyPropInf               = ⊤
DirectTy TySSetInf               = ⊤
DirectTy TyLevel                 = ⊤
DirectTy TyLZero                 = ⊤
DirectTy (TyLSuc tu)             = DirectTy tu
DirectTy (TyLMax tu tv)          = DirectTy tu ∧ DirectTy tv
DirectTy (TyPrimTy _)            = ⊤
DirectTy (TyLit _)               = ⊤
DirectTy (TyLet tu tv)           = DirectTy tu ∧ DirectTy tv
DirectTy (TyAnn dl ta tu)           = DirectTy dl ∧ (DirectTy ta ∧ DirectTy tu)
DirectTy (TyConv tu _)           = DirectTy tu

DirectTyS TyNil                  = ⊤
DirectTyS (TyCons tu tus)        = DirectTy tu ∧ DirectTyS tus

DirectTyBranch (TyBBranch _ _ tr)          = DirectTy tr
DirectTyBranch (TyBBranchRed _ _ _ tr)     = DirectTy tr
DirectTyBranch (TyBAbsurdRed _ _ _ _)      = ⊤
DirectTyBranch (TyBBranchUnify _ _ _ _)    = ⊥
DirectTyBranch (TyBAbsurd _ _)             = ⊥

DirectTyBranches TyBsNil            = ⊤
DirectTyBranches (TyBsCons tb tbs)  = DirectTyBranch tb ∧ DirectTyBranches tbs

-- | Theorem 4.3 (Weakening of Core Typing `TyTerm`, `TyTermS`, `TyBranch`, `TyBranches`!):
@0 TyTerm-wk     : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {u : Term α} {a : Type α}
                 → CtxWk p Γ Δ → (tu : Γ ⊢ u ∶ a) → DirectTy tu
                 → Δ ⊢ weakenTerm p u ∶ weakenType p a

@0 TyTermS-wk    : {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                   {us : TermS α rβ} {tel : Telescope α rβ}
                 → CtxWk p Γ Δ → (tus : Γ ⊢ˢ us ∶ tel) → DirectTyS tus
                 → Δ ⊢ˢ weakenTermS p us ∶ weakenTel p tel

@0 TyBranch-wk   : {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
                   {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                   {dt : Datatype d} {pars : TermS α (dataParScope d)}
                   {ixs : TermS α (dataIxScope d)} {u : Term α}
                   (ri : Singleton (dataIxScope d))
                   {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                   {b : Branch α c}
                 → CtxWk p Γ Δ → (tb : TyBranch Γ dt pars ixs u rt b) → DirectTyBranch tb
                 → TyBranch Δ dt (weakenTermS p pars) (weakenTermS p ixs) (weakenTerm p u)
                            (weakenType (subBindKeep {y = x} (subExtScopeKeep ri p)) rt)
                            (weakenBranch p b)

@0 TyBranches-wk : {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
                   {p : α ⊆ β} {Γ : Context α} {Δ : Context β}
                   {dt : Datatype d} {pars : TermS α (dataParScope d)}
                   {ixs : TermS α (dataIxScope d)} {u : Term α}
                   (ri : Singleton (dataIxScope d))
                   {rt : Type (α ◂▸ dataIxScope d ▸ x)}
                   {bs : Branches α d cs}
                 → CtxWk p Γ Δ → (tbs : TyBranches Γ dt pars ixs u rt bs) → DirectTyBranches tbs
                 → TyBranches Δ dt (weakenTermS p pars) (weakenTermS p ixs) (weakenTerm p u)
                              (weakenType (subBindKeep {y = x} (subExtScopeKeep ri p)) rt)
                              (weakenBranches p bs)

@0 weaken-annotationLevel : (p : α ⊆ β) (s : Sort α) → weakenTerm p (annotationLevel s) ≡ annotationLevel (weakenSort p s)
weaken-annotationLevel p (STyp _) = refl
weaken-annotationLevel p (SProp _) = refl
weaken-annotationLevel p (SSSet _) = refl
weaken-annotationLevel p (SInf _) = refl
weaken-annotationLevel p (SPropInf _) = refl
weaken-annotationLevel p (SSSetInf _) = refl

@0 weaken-sortType : (p : α ⊆ β) (s : Sort α) → weakenType p (sortType s) ≡ sortType (weakenSort p s)
weaken-sortType p s = cong (λ s' → El s' (TSort (weakenSort p s))) (weakenSort-sucSort p s)

TyTerm-wk {p = p} {Δ = Δ} {u = TVar (⟨ w ⟩ k)} cw TyTVar _ =
  transport (λ ty → Δ ⊢ TVar (⟨ w ⟩ coerce p k) ∶ ty) (wkVar cw k) TyTVar
TyTerm-wk {p = p} {Δ = Δ} {u = TDef f} _ TyDef _ =
  transport (λ ty → Δ ⊢ TDef f ∶ ty) (sym (weaken-getType p f)) TyDef
TyTerm-wk {p = p} {Δ = Δ} {u = TData d pars ixs} cw (TyData tp ti) (dtp , dti) =
  transport (λ ty → Δ ⊢ TData d (weakenTermS p pars) (weakenTermS p ixs) ∶ ty)
            (sym (trans (weaken-sortType p (instDataSort (sigData sig d) pars))
                        (cong sortType (weaken-instDataSort p (sigData sig d) pars))))
            (TyData (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (weaken-instDataParTel p (sigData sig d)) (TyTermS-wk cw tp dtp))
                    (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (weaken-instDataIxTel p (sigData sig d) pars) (TyTermS-wk cw ti dti)))
TyTerm-wk {p = p} {Δ = Δ} {u = TRec rn pars} cw (TyRec tp) dtp =
  transport (λ ty → Δ ⊢ TRec rn (weakenTermS p pars) ∶ ty)
            (sym (trans (weaken-sortType p (instRecSort (sigRecs sig rn) pars))
                        (cong sortType (weaken-instRecSort p (sigRecs sig rn) pars))))
            (TyRec (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (weaken-instRecParTel p (sigRecs sig rn)) (TyTermS-wk cw tp dtp)))
TyTerm-wk {p = p} {Δ = Δ} {u = TDataCon {d = d} c us} cw (TyDataCon {pars = pars} tu) dtu =
  transport (λ ty → Δ ⊢ TDataCon c (weakenTermS p us) ∶ ty)
            (sym (weaken-dataConstructorType p (sigData sig d) (sigCons sig d c) pars us))
            (TyDataCon (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (weaken-instConIndTel p (sigCons sig d c) pars) (TyTermS-wk cw tu dtu)))
TyTerm-wk {p = p} {Δ = Δ} {u = TRecCon rn args} cw (TyRecCon {pars = pars} ta) dta =
  transport (λ ty → Δ ⊢ TRecCon rn (weakenTermS p args) ∶ ty)
            (sym (weaken-recordConstructorType p (sigRecs sig rn) pars))
            (TyRecCon (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (weaken-instRecConArgTel p (sigRecs sig rn) pars) (TyTermS-wk cw ta dta)))
TyTerm-wk {p = p} {Δ = Δ} {a = El _ (TPi q x a@(El _ _) b@(El _ _))} cw (TyLam tu) dtu =
  transport (λ s → Δ ⊢ TLam x _ ∶ El s (TPi q x (weakenType p a) (weakenType (subBindKeep {y = x} p) b)))
            (sym (weakenSort-piSort {x = x} p (typeSort a) (typeSort b)))
            (TyLam (TyTerm-wk (ctxWk-keep-extend {x = x} cw a) tu dtu))
TyTerm-wk {p = p} {Γ = Γ} {Δ = Δ} {u = TApp _ v} cw (TyApp {x = x} {c = c} tu tv) (dtu , dtv) =
  transport (λ ty → Δ ⊢ TApp _ _ ∶ ty)
            (sym (weakenType-substTop {x = x} p (singScope Γ) (singScope Δ) v c))
            (TyApp (TyTerm-wk cw tu dtu) (TyTerm-wk cw tv dtv))
TyTerm-wk {p = p} {Γ = Γ} {Δ = Δ} {u = TCase {x = x} d _ scrut cases ret@(El sret tret)} cw (TyCase {pars = pars} {ixs = ixs} pe tm tbs tu) (dtm , dtbs , dtu) =
  let dt   = sigData sig d
      ri   = sing (dataIxScope d)
      pe'  : propElimOk (instDataSort dt (weakenTermS p pars))
                        (typeSort (weakenType (subBindKeep {y = x} (subExtScopeKeep ri p)) ret))
                        (weakenBranches p cases) ≡ True
      pe'  = trans (cong (λ s → propElimOk s (typeSort (weakenType (subBindKeep {y = x} (subExtScopeKeep ri p)) ret)) (weakenBranches p cases))
                         (sym (weaken-instDataSort p dt pars)))
                   (trans (weaken-propElimOk p (subBindKeep {y = x} (subExtScopeKeep ri p)) (instDataSort dt pars) sret cases) pe)
      tm'  = transport (λ ty → caseMotiveCtx Δ d dt ri (weakenTermS p pars) x ⊢ weakenTerm (subBindKeep {y = x} (subExtScopeKeep ri p)) tret ∶ ty)
                       (weaken-sortType (subBindKeep {y = x} (subExtScopeKeep ri p)) sret)
                       (TyTerm-wk (ctxWk-caseMotiveCtx {x = x} cw d dt ri pars) tm dtm)
      tu'  = transport (λ s → Δ ⊢ weakenTerm p scrut ∶ El s (TData d (weakenTermS p pars) (weakenTermS p ixs)))
                       (weaken-instDataSort p dt pars)
                       (TyTerm-wk cw tu dtu)
  in transport (λ ty → Δ ⊢ TCase {x = x} d ri (weakenTerm p scrut) (weakenBranches p cases) (weakenType (subBindKeep {y = x} (subExtScopeKeep ri p)) ret) ∶ ty)
               (sym (weaken-caseReturnType {x = x} p Γ Δ ri scrut ixs ret))
               (TyCase pe' tm' (TyBranches-wk ri cw tbs dtbs) tu')
TyTerm-wk {p = p} {Γ = Γ} {Δ = Δ} {u = TProj {rn = rn} u f} cw (TyProj {rsort = rsort} {instPars = pars} rfields pp tr) dtr =
  let rt    = sigRecs sig rn
      pty0  = projectionType Γ (etaProjTermS rfields (TProj {rn = rn} u)) rt pars f
      ptyEq : weakenType p pty0
              ≡ projectionType Δ (etaProjTermS rfields (TProj {rn = rn} (weakenTerm p u))) rt (weakenTermS p pars) f
      ptyEq = trans (weaken-projectionType p Γ Δ (etaProjTermS rfields (TProj {rn = rn} u)) rt pars f)
                    (cong (λ ts → projectionType Δ ts rt (weakenTermS p pars) f)
                          (weaken-etaProjTermS p rfields (TProj {rn = rn} u)))
      pp'   : propProjOk (weakenSort p rsort) (typeSort (projectionType Δ (etaProjTermS rfields (TProj {rn = rn} (weakenTerm p u))) rt (weakenTermS p pars) f)) ≡ True
      pp'   = trans (cong (λ ty → propProjOk (weakenSort p rsort) (typeSort ty)) (sym ptyEq))
                    (trans (cong (propProjOk (weakenSort p rsort)) (sym (weaken-typeSort p pty0)))
                           (trans (weaken-propProjOk p rsort (typeSort pty0)) pp))
  in transport (λ ty → Δ ⊢ TProj (weakenTerm p u) f ∶ ty) (sym ptyEq)
               (TyProj rfields pp' (TyTerm-wk cw tr dtr))
TyTerm-wk {p = p} {Δ = Δ} {u = TPi q x (El k u) (El l v)} cw (TyPi lu lv tu tv) (dlu , dlv , dtu , dtv) =
  let tu' = transport (λ ty → Δ ⊢ weakenTerm p u ∶ ty) (weaken-sortType p k) (TyTerm-wk cw tu dtu)
      tv' = transport (λ ty → Δ , x ∶ El (weakenSort p k) (weakenTerm p u) ⊢ weakenTerm (subBindKeep {y = x} p) v ∶ ty)
                      (weaken-sortType (subBindKeep {y = x} p) l)
                      (TyTerm-wk (ctxWk-keep-extend {x = x} cw (El k u)) tv dtv)
  in transport (λ ty → Δ ⊢ TPi q x (El (weakenSort p k) (weakenTerm p u)) (El (weakenSort (subBindKeep {y = x} p) l) (weakenTerm (subBindKeep {y = x} p) v)) ∶ ty)
               (sym (trans (weaken-sortType p (piSort k l))
                           (cong sortType (weakenSort-piSort {x = x} p k l))))
               (TyPi
                 (transport (λ z → Δ ⊢ z ∶ levelType) (weaken-annotationLevel p k) (TyTerm-wk cw lu dlu))
                 (transport (λ z → Δ , x ∶ El (weakenSort p k) (weakenTerm p u) ⊢ z ∶ levelType)
                   (weaken-annotationLevel (subBindKeep {y = x} p) l) (TyTerm-wk (ctxWk-keep-extend {x = x} cw (El k u)) lv dlv))
                 tu' tv')
TyTerm-wk cw (TyType tl)    dtl         = TyType (TyTerm-wk cw tl dtl)
TyTerm-wk cw (TyProp tl)    dtl         = TyProp (TyTerm-wk cw tl dtl)
TyTerm-wk cw (TySSet tl)    dtl         = TySSet (TyTerm-wk cw tl dtl)
TyTerm-wk _  TyInf          _           = TyInf
TyTerm-wk _  TyPropInf      _           = TyPropInf
TyTerm-wk _  TySSetInf      _           = TySSetInf
TyTerm-wk _  TyLevel        _           = TyLevel
TyTerm-wk _  TyLZero        _           = TyLZero
TyTerm-wk cw (TyLSuc tu)    dtu         = TyLSuc (TyTerm-wk cw tu dtu)
TyTerm-wk cw (TyLMax tu tv) (dtu , dtv) = TyLMax (TyTerm-wk cw tu dtu) (TyTerm-wk cw tv dtv)
TyTerm-wk _  (TyPrimTy pt)  _           = TyPrimTy pt
TyTerm-wk _  (TyLit lit)    _           = TyLit lit
TyTerm-wk {p = p} {Γ = Γ} {Δ = Δ} {u = TLet x u _} cw (TyLet {a = a} {b = b} tu tv) (dtu , dtv) =
  transport (λ ty → Δ ⊢ TLet x _ _ ∶ ty)
            (sym (weakenType-substTop {x = x} p (singScope Γ) (singScope Δ) u b))
            (TyLet (TyTerm-wk cw tu dtu) (TyTerm-wk (ctxWk-keep-let {x = x} cw u a) tv dtv))
TyTerm-wk {p = p} {Δ = Δ} cw (TyAnn {a = El s v} dl ta tu) (dd , da , du) =
  TyAnn (transport (λ l → Δ ⊢ l ∶ levelType) (weaken-annotationLevel p s) (TyTerm-wk cw dl dd))
    (transport (λ ty → Δ ⊢ weakenTerm p v ∶ ty) (weaken-sortType p s) (TyTerm-wk cw ta da))
        (TyTerm-wk cw tu du)
TyTerm-wk cw (TyConv tu cv) dtu         = TyConv (TyTerm-wk cw tu dtu) (ConvType-wk cw cv)

TyTermS-wk _ TyNil _ = TyNil
TyTermS-wk {p = p} {Γ = Γ} {Δ = Δ} {us = TSCons u _} {tel = ExtendTel _ x _ tel} cw (TyCons tu tus) (dtu , dtus) =
  TyCons (TyTerm-wk cw tu dtu)
         (transport (λ tel' → Δ ⊢ˢ _ ∶ tel')
                    (weakenTel-substTop {x = x} p (singScope Γ) (singScope Δ) u tel)
                    (TyTermS-wk cw tus dtus))

TyBranch-wk {d = d} {x = x} {p = p} {Γ = Γ} {Δ = Δ} {pars = pars} ri {rt = rt} cw (TyBBranch c rhs tr) dtr =
  let con = sigCons sig d c
      rf  = sing (dataFieldScope c)
  in TyBBranch c (weakenTerm (subExtScopeKeep rf p) rhs)
       (transport (λ ty → branchCtx Δ con (weakenTermS p pars) ⊢ _ ∶ ty)
                  (weaken-branchReturnType {x = x} p Γ Δ c con rf ri pars rt)
                  (TyTerm-wk (ctxWk-branchCtx cw con rf pars) tr dtr))
TyBranch-wk {d = d} {x = x} {p = p} {Γ = Γ} {Δ = Δ} {ixs = ixs} {u = u} ri {rt = rt} cw (TyBBranchRed c rhs {args₀ = args₀} r tr) dtr =
  let rf = sing (dataFieldScope c)
  in TyBBranchRed c (weakenTerm (subExtScopeKeep rf p) rhs) (ReducesTo-wk cw r)
       (transport₂ (λ t' ty' → Δ ⊢ t' ∶ ty')
                   (weakenTerm-extSubst p (singScope Γ) (singScope Δ) rf args₀ rhs)
                   (weaken-caseReturnType {x = x} p Γ Δ ri u ixs rt)
                   (TyTerm-wk cw tr dtr))
  where
    @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set) → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
    transport₂ _ refl refl q = q
TyBranch-wk _ cw (TyBAbsurdRed c c₀ r neq) _ =
  TyBAbsurdRed c c₀ (ReducesTo-wk cw r) neq
TyBranch-wk _ _ (TyBBranchUnify _ _ _ _) ()
TyBranch-wk _ _ (TyBAbsurd _ _)          ()

TyBranches-wk _ _ TyBsNil _ = TyBsNil
TyBranches-wk ri cw (TyBsCons tb tbs) (dtb , dtbs) =
  TyBsCons (TyBranch-wk ri cw tb dtb) (TyBranches-wk ri cw tbs dtbs)

-- | Theorem 4.4 (Weakening of `WfSort` & `WfType`):
@0 DirectWfSort : {Γ : Context α} {s : Sort α} → WfSort Γ s → Set
DirectWfSort (WfSortTyp tl)  = DirectTy tl
DirectWfSort (WfSortProp tl) = DirectTy tl
DirectWfSort (WfSortSSet tl) = DirectTy tl
DirectWfSort _               = ⊤

@0 WfSort-wk : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {s : Sort α}
             → CtxWk p Γ Δ → (ws : WfSort Γ s) → DirectWfSort ws
             → WfSort Δ (weakenSort p s)
WfSort-wk cw (WfSortTyp tl)  dtl = WfSortTyp (TyTerm-wk cw tl dtl)
WfSort-wk cw (WfSortProp tl) dtl = WfSortProp (TyTerm-wk cw tl dtl)
WfSort-wk cw (WfSortSSet tl) dtl = WfSortSSet (TyTerm-wk cw tl dtl)
WfSort-wk _  WfSortInf       _   = WfSortInf
WfSort-wk _  WfSortPropInf   _   = WfSortPropInf
WfSort-wk _  WfSortSSetInf   _   = WfSortSSetInf

@0 WfType-wk : {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {a : Type α}
             → CtxWk p Γ Δ → (wa : WfType Γ a) → DirectTy wa
             → WfType Δ (weakenType p a)
WfType-wk {p = p} {Δ = Δ} {a = El s t} cw wa dwa =
  transport (λ s' → Δ ⊢ weakenTerm p t ∶ El s' (TSort (weakenSort p s)))
            (weakenSort-sucSort p s)
            (TyTerm-wk cw wa dwa)
