{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory (Iteration 32 — CRITICAL):
--   UNCONDITIONAL Operational Reduction Substitution Under Repaired `CtxSubst`!
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`, ZERO ASSUMPTIONS!
--
--   Directly powered by our Iteration 31 `CtxSubst.substLet` repair, this module proves
--   UNCONDITIONALLY that Krivine-machine reduction (`ReducesTo`) to ANY stable WHNF
--   (`TDataCon`, `TSort`, `TLevel`, `TPi`, `TData`, `TRec`, `TRecCon`, `TLam`, `TLit`,
--   `TPrimTy`) is preserved under EVERY well-typed, let-respecting substitution `CtxSubst σ Γ Δ`!
--
--   Consequence: PERMANENTLY DISCHARGES AND DELETES THREE FIELDS from `ConvSubstHyp`:
--     • `cs-red-con-subst`   (proved as `ReducesTo-subst-TDataCon`)
--     • `cs-red-sort-subst`  (proved as `ReducesTo-subst-TSort`)
--     • `cs-red-level-subst` (proved as `ReducesTo-subst-TLevel`)
--   shrinking `ConvSubstHyp` from 5 fields down to 2 fields, and `CoreMetaHyp` from 15 → 12!
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
  using ( _≈S_; substTerm-ext; substTermS-ext; substType-ext; substBranches-ext
        ; substTerm-comp; substTermS-comp; substType-comp; substBranches-comp
        ; substTerm-id; substTerm-subToSubst; weakenTerm-id; weakenTerm-comp; weakenTerm-cong
        ; weakenTerm-subst; weakenTermS-subst; weakenType-subst; weakenBranches-subst
        ; substTerm-weaken-gen; substType-weaken-gen; substBranches-weaken-gen
        ; substTerm-cons-weaken
        ; lookupSubst-cons-there-c; lookupSubst-weaken-c; lookup-composeSubst
        ; lookup-subToSubst; liftBindSubst-ext; composeSubst-liftBind
        ; substExtScopeKeep-ext; composeSubst-extKeep
        ; weakenSubst-liftBind; weakenSubst-extKeep
        ; lift-compSub-agree; extKeep-compSub-agree )
open import Agda.Core.Metatheory.CoreTypingMetatheory
  using ( CtxWk; inBindCase-there; weakenStack-comp; lookupNameRinTermS-there )
open import Agda.Core.Metatheory.CoreSubjectReduction
  using ( CtxSubst; substLet; ctxWk-refl; substTerm-weaken-lift; lookup-idSubst
        ; substFrame; substStack; substTerm-unStack; lookup-envToSubst-left )

module Agda.Core.Metatheory.ReductionSubst
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z : Name
  @0 α β γ γ₁ γ₂ δ : Scope Name
  @0 rγ : RScope Name
  @0 d  : NameData
  @0 rn : NameRec

---------------------------------------------------------------------------------------------------
            {- Part 1: Environment Substitution Relation (`EnvSubstRel`) -}
---------------------------------------------------------------------------------------------------

-- Inline the equation or keep a variable whose definition is its image.
@0 Link : Context β → (@0 w : Name) → Term β → Term β → Set
Link {β} Δ w u v = Either (u ≡ v)
  (Σ[ j ∈ (w ∈ β) ] (u ≡ TVar (⟨ w ⟩ j)) × (lookupLet Δ j ≡ Just v))

@0 Law : (σ : α ⇒ β) → Context α → Context β → Set
Law {α} σ Γ Δ = ∀ {@0 w} (k : w ∈ α) (v : Term α) → lookupLet Γ k ≡ Just v →
  Link Δ w (lookupSubst σ w k) (substTerm σ v)

@0 from-context : ∀ {σ : α ⇒ β} {Γ Δ} → CtxSubst σ Γ Δ → Law σ Γ Δ
from-context {Δ = Δ} cs k v eq with substLet cs (ctxWk-refl Δ) k v eq
... | Left p = Left (trans (sym (weakenTerm-id _)) (trans p (weakenTerm-id _)))
... | Right (j , p , q) = Right (j , trans (sym (weakenTerm-id _)) p , trans q (cong Just (weakenTerm-id _)))

record Equations (σ : α ⇒ β) (Γ : Context α) (Δ : Context β) : Set where
  constructor equations
  field
    @0 holds : Law σ Γ Δ

data EnvSubstRel {α β : Scope Name} (σ : α ⇒ β)
  : {@0 γ₁ γ₂ : Scope Name} → Environment α γ₁ → Environment β γ₂ → (γ₁ ⇒ γ₂) → Set where
  ESRNil  : EnvSubstRel σ EnvNil EnvNil σ
  ESRCons : ∀ {@0 γ₁ γ₂} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {τ : γ₁ ⇒ γ₂}
            (esr : EnvSubstRel σ e₁ e₂ τ) (@0 w : Name) (v : Term γ₁)
          → EnvSubstRel σ (e₁ , w ↦ v) (e₂ , w ↦ substTerm τ v) (liftBindSubst {x = w} {y = w} τ)

-- | Stable WHNF predicate: stuck in `step` with empty stack, head preserved by every substitution.
@0 IsStableWHNF : Term α → Set
IsStableWHNF (TDataCon _ _) = ⊤
IsStableWHNF (TRecCon _ _)  = ⊤
IsStableWHNF (TData _ _ _)  = ⊤
IsStableWHNF (TRec _ _)     = ⊤
IsStableWHNF (TLam _ _)     = ⊤
IsStableWHNF (TPi _ _ _ _)  = ⊤
IsStableWHNF (TSort _)      = ⊤
IsStableWHNF TLevel         = ⊤
IsStableWHNF TLZero         = ⊤
IsStableWHNF (TLSuc _)      = ⊤
IsStableWHNF (TLMax _ _)    = ⊤
IsStableWHNF (TPrimTy _)    = ⊤
IsStableWHNF (TLit _)       = ⊤
IsStableWHNF _              = ⊥

private
  @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set)
                → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
  transport₂ _ refl refl q = q

  @0 just-inj : ∀ {A : Set} {x y : A} → Just x ≡ Just y → x ≡ y
  just-inj refl = refl

  @0 unStack-cons-not-whnf : (fr : Frame α) (fs : Stack α) (t : Term α) → IsStableWHNF (unStack (fr ∷ fs) t) → ⊥
  unStack-cons-not-whnf (FApp _)        []        _ ()
  unStack-cons-not-whnf (FProj _)       []        _ ()
  unStack-cons-not-whnf (FCase _ _ _ _) []        _ ()
  unStack-cons-not-whnf fr              (f' ∷ fs) t h = unStack-cons-not-whnf f' fs (unFrame fr t) h

@0 isStableWHNF-stuck : ∀ (Δ : Context β) (rsig : Singleton sig)
                          {e : Environment β γ₂} {v : Term γ₂}
                      → IsStableWHNF v
                      → step Δ rsig (MkState e v []) ≡ Nothing
isStableWHNF-stuck _ _ {v = TDataCon _ _} _ = refl
isStableWHNF-stuck _ _ {v = TRecCon _ _}  _ = refl
isStableWHNF-stuck _ _ {v = TData _ _ _}  _ = refl
isStableWHNF-stuck _ _ {v = TRec _ _}     _ = refl
isStableWHNF-stuck _ _ {v = TLam _ _}     _ = refl
isStableWHNF-stuck _ _ {v = TPi _ _ _ _}  _ = refl
isStableWHNF-stuck _ _ {v = TSort _}      _ = refl
isStableWHNF-stuck _ _ {v = TLevel}       _ = refl
isStableWHNF-stuck _ _ {v = TLZero}       _ = refl
isStableWHNF-stuck _ _ {v = TLSuc _}      _ = refl
isStableWHNF-stuck _ _ {v = TLMax _ _}    _ = refl
isStableWHNF-stuck _ _ {v = TPrimTy _}    _ = refl
isStableWHNF-stuck _ _ {v = TLit _}       _ = refl

@0 isStableWHNF-subst : (τ : γ₁ ⇒ γ₂) (v : Term γ₁) → IsStableWHNF v → IsStableWHNF (substTerm τ v)
isStableWHNF-subst _ (TDataCon _ _) _ = tt
isStableWHNF-subst _ (TRecCon _ _)  _ = tt
isStableWHNF-subst _ (TData _ _ _)  _ = tt
isStableWHNF-subst _ (TRec _ _)     _ = tt
isStableWHNF-subst _ (TLam _ _)     _ = tt
isStableWHNF-subst _ (TPi _ _ _ _)  _ = tt
isStableWHNF-subst _ (TSort _)      _ = tt
isStableWHNF-subst _ TLevel         _ = tt
isStableWHNF-subst _ TLZero         _ = tt
isStableWHNF-subst _ (TLSuc _)      _ = tt
isStableWHNF-subst _ (TLMax _ _)    _ = tt
isStableWHNF-subst _ (TPrimTy _)    _ = tt
isStableWHNF-subst _ (TLit _)       _ = tt

---------------------------------------------------------------------------------------------------
                {- Part 2: Stack, Lookup & Environment Algebra Lemmas -}
---------------------------------------------------------------------------------------------------

opaque
  unfolding ScopeThings RScope extScope subToSubst substExtScopeKeep _≈S_
            extendEnvironment extendEnvironmentAux

  @0 singIrrel : ∀ {A : Set} {@0 a : A} (s₁ s₂ : Singleton a) → s₁ ≡ s₂
  singIrrel (x ⟨ refl ⟩) (_ ⟨ refl ⟩) = refl

  @0 coerce-subBindDrop-subRefl : ∀ {@0 α : Scope Name} {@0 y w : Name} (k : w ∈ α) → coerce (subBindDrop {y = y} subRefl) k ≡ inThere k
  coerce-subBindDrop-subRefl (Zero ⟨ IsZero refl ⟩) = refl
  coerce-subBindDrop-subRefl (Suc n ⟨ IsSuc k ⟩)    = cong inThere (coerce-subBindDrop-subRefl (n ⟨ k ⟩))

  @0 lookupNameRinTermS-subst : (τ : α ⇒ β) (args : TermS α rγ) (f : NameInR rγ)
                              → lookupNameRinTermS (substTermS τ args) f ≡ substTerm τ (lookupNameRinTermS args f)
  lookupNameRinTermS-subst _ TSNil         f = nameInRemptyCase f
  lookupNameRinTermS-subst _ (TSCons _ _)  (⟨ _ ⟩ (Zero  ⟨ IsZeroR refl ⟩)) = refl
  lookupNameRinTermS-subst τ (TSCons u us) (⟨ w ⟩ (Suc n ⟨ IsSucR p ⟩))     =
    trans (lookupNameRinTermS-there (substTerm τ u) (substTermS τ us) w (n ⟨ p ⟩))
          (trans (lookupNameRinTermS-subst τ us (⟨ w ⟩ (n ⟨ p ⟩)))
                 (cong (substTerm τ) (sym (lookupNameRinTermS-there u us w (n ⟨ p ⟩)))))

  @0 substFrame-weaken-gen
    : {p : α ⊆ β} {σ : β ⇒ γ} {τ : α ⇒ γ}
    → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k)
    → (fr : Frame α) → substFrame σ (weakenFrame p fr) ≡ substFrame τ fr
  substFrame-weaken-gen h (FApp u) = cong FApp (substTerm-weaken-gen h u)
  substFrame-weaken-gen _ (FProj _) = refl
  substFrame-weaken-gen {p = p} {σ = σ} {τ = τ} h (FCase d r bs m) =
    cong₂ (FCase d r)
      (substBranches-weaken-gen h bs)
      (substType-weaken-gen
        (lift-compSub-agree {p = subExtScopeKeep r p} {σ = substExtScopeKeep r σ} {τ = substExtScopeKeep r τ}
                            (extKeep-compSub-agree r {p = p} {σ = σ} {τ = τ} h)) m)

  @0 weakenFrame-subst
    : (p : β ⊆ γ) (σ : α ⇒ β) (fr : Frame α)
    → weakenFrame p (substFrame σ fr) ≡ substFrame (weakenSubst p σ) fr
  weakenFrame-subst p σ (FApp u) = cong FApp (weakenTerm-subst p σ u)
  weakenFrame-subst _ _ (FProj _) = refl
  weakenFrame-subst p σ (FCase d r bs m) =
    cong₂ (FCase d r)
      (weakenBranches-subst p σ bs)
      (trans (weakenType-subst (subBindKeep (subExtScopeKeep r p)) (liftBindSubst (substExtScopeKeep r σ)) m)
             (trans (substType-ext {σ₁ = weakenSubst (subBindKeep (subExtScopeKeep r p)) (liftBindSubst (substExtScopeKeep r σ))}
                                   {σ₂ = liftBindSubst (weakenSubst (subExtScopeKeep r p) (substExtScopeKeep r σ))}
                                   (weakenSubst-liftBind (subExtScopeKeep r p) (substExtScopeKeep r σ)) m)
                    (substType-ext {σ₁ = liftBindSubst (weakenSubst (subExtScopeKeep r p) (substExtScopeKeep r σ))}
                                   {σ₂ = liftBindSubst (substExtScopeKeep r (weakenSubst p σ))}
                                   (liftBindSubst-ext {σ₁ = weakenSubst (subExtScopeKeep r p) (substExtScopeKeep r σ)}
                                                      {σ₂ = substExtScopeKeep r (weakenSubst p σ)}
                                                      (weakenSubst-extKeep r p σ)) m)))

  @0 substStack-weaken-gen
    : {p : α ⊆ β} {σ : β ⇒ γ} {τ : α ⇒ γ}
    → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k)
    → (st : Stack α) → substStack σ (weakenStack p st) ≡ substStack τ st
  substStack-weaken-gen _ []        = refl
  substStack-weaken-gen h (fr ∷ fs) = cong₂ _∷_ (substFrame-weaken-gen h fr) (substStack-weaken-gen h fs)

  @0 weakenStack-subst
    : (p : β ⊆ γ) (σ : α ⇒ β) (st : Stack α)
    → weakenStack p (substStack σ st) ≡ substStack (weakenSubst p σ) st
  weakenStack-subst _ _ []        = refl
  weakenStack-subst p σ (fr ∷ fs) = cong₂ _∷_ (weakenFrame-subst p σ fr) (weakenStack-subst p σ fs)

  @0 substStack-weaken-lift : {@0 w : Name} (τ : γ₁ ⇒ γ₂) (st : Stack γ₁)
                            → substStack (liftBindSubst {x = w} {y = w} τ) (weakenStack (subBindDrop {y = w} subRefl) st)
                              ≡ weakenStack (subBindDrop {y = w} subRefl) (substStack τ st)
  substStack-weaken-lift {w = w} τ st =
    trans (substStack-weaken-gen {p = subBindDrop {y = w} subRefl}
                                 {σ = liftBindSubst {x = w} {y = w} τ}
                                 {τ = weakenSubst (subBindDrop {y = w} subRefl) τ}
                                 (λ v j → trans (cong (lookupSubst (liftBindSubst {x = w} {y = w} τ) v) (coerce-subBindDrop-subRefl {y = w} j))
                                                (lookupSubst-cons-there-c {y = w} (weakenSubst (subBindDrop {y = w} subRefl) τ) (TVar (⟨ w ⟩ inHere)) v j))
                                 st)
          (sym (weakenStack-subst (subBindDrop {y = w} subRefl) τ st))

  @0 substStack-weaken-ext
    : (r : Singleton rγ) (τ : γ₁ ⇒ γ₂) (st : Stack γ₁)
    → substStack (substExtScopeKeep r τ) (weakenStack (subExtScope r subRefl) st)
      ≡ weakenStack (subExtScope r subRefl) (substStack τ st)
  substStack-weaken-ext r τ st =
    trans (substStack-weaken-gen {p = subExtScope r subRefl}
                                 {σ = substExtScopeKeep r τ}
                                 {τ = weakenSubst (subExtScope r subRefl) τ}
                                 (agreeRefl r τ) st)
          (sym (weakenStack-subst (subExtScope r subRefl) τ st))
    where
      @0 agree : ∀ {@0 α β γ rδ} (r₀ : Singleton rδ) (p : α ⊆ β) (σ : β ⇒ γ) (@0 w : Name) (k : w ∈ α)
               → lookupSubst (substExtScopeKeep r₀ σ) w (coerce (subExtScope r₀ p) k)
                 ≡ weakenTerm (subExtScope r₀ subRefl) (lookupSubst σ w (coerce p k))
      agree ([] ⟨ refl ⟩) p σ w k =
        sym (weakenTerm-id (lookupSubst σ w (coerce p k)))
      agree ((Erased u ∷ r') ⟨ refl ⟩) p σ w k =
        trans (agree (r' ⟨ refl ⟩) (subBindDrop {y = u} p) (liftBindSubst {x = u} {y = u} σ) w k)
              (trans (cong (weakenTerm (subExtScope (r' ⟨ refl ⟩) subRefl))
                           (trans (lookupSubst-cons-there-c {y = u} (weakenSubst (subBindDrop {y = u} subRefl) σ) (TVar (⟨ u ⟩ inHere)) w (coerce p k))
                                  (lookupSubst-weaken-c (subBindDrop {y = u} subRefl) σ w (coerce p k))))
                     (trans (weakenTerm-comp (subBindDrop {y = u} subRefl) (subExtScope (r' ⟨ refl ⟩) subRefl) (lookupSubst σ w (coerce p k)))
                            (weakenTerm-cong (λ j → coerce-subTrans-ext (r' ⟨ refl ⟩) j) (lookupSubst σ w (coerce p k)))))
        where
          @0 coerce-subTrans-ext : ∀ {@0 α : Scope Name} {@0 rδ : RScope Name} {@0 u w : Name} (r₀ : Singleton rδ) (j : w ∈ α)
                                 → coerce (subTrans (subBindDrop {y = u} subRefl) (subExtScope r₀ subRefl)) j
                                   ≡ coerce (subExtScope r₀ (subBindDrop {y = u} subRefl)) j
          coerce-subTrans-ext {u = u} {w = w} r₀ j =
            trans (sym (var-inj (weakenTerm-comp (subBindDrop {y = u} subRefl) (subExtScope r₀ subRefl) (TVar (⟨ w ⟩ j)))))
                  (trans (cong (coerce (subExtScope r₀ subRefl)) (coerce-subBindDrop-subRefl {y = u} j))
                         (goExt r₀ subRefl (subBindDrop {y = u} subRefl)
                                (λ k → trans (coerce-subRefl' (inThere k)) (sym (coerce-subBindDrop-subRefl {y = u} k))) j))
            where
              @0 var-inj : ∀ {@0 γ : Scope Name} {@0 v : Name} {k₁ k₂ : v ∈ γ} → TVar (⟨ v ⟩ k₁) ≡ TVar (⟨ v ⟩ k₂) → k₁ ≡ k₂
              var-inj refl = refl
              @0 coerce-subRefl' : ∀ {@0 γ : Scope Name} {@0 v : Name} (k : v ∈ γ) → coerce (subRefl {α = γ}) k ≡ k
              coerce-subRefl' (Zero ⟨ IsZero refl ⟩) = refl
              coerce-subRefl' (Suc n ⟨ IsSuc k ⟩)    = cong inThere (coerce-subRefl' (n ⟨ k ⟩))
              @0 goExt : ∀ {@0 α β : Scope Name} {@0 rδ : RScope Name} {@0 u v : Name} (r₀ : Singleton rδ) (q : (α ▸ u) ⊆ β) (q' : α ⊆ β)
                       → (∀ {@0 w' : Name} (k : w' ∈ α) → coerce q (inThere k) ≡ coerce q' k)
                       → (j : v ∈ α) → coerce (subExtScope r₀ q) (inThere j) ≡ coerce (subExtScope r₀ q') j
              goExt ([] ⟨ refl ⟩) _ _ h j = h j
              goExt ((Erased _ ∷ r') ⟨ refl ⟩) q q' h j =
                goExt (r' ⟨ refl ⟩) (subBindDrop q) (subBindDrop q') (λ k → cong inThere (h k)) j

      @0 agreeRefl : ∀ {@0 α β rδ} (r₀ : Singleton rδ) (σ : α ⇒ β) (@0 w : Name) (k : w ∈ α)
                   → lookupSubst (substExtScopeKeep r₀ σ) w (coerce (subExtScope r₀ subRefl) k)
                     ≡ lookupSubst (weakenSubst (subExtScope r₀ subRefl) σ) w k
      agreeRefl r₀ σ w k =
        trans (agree r₀ subRefl σ w k)
              (trans (cong (λ j → weakenTerm (subExtScope r₀ subRefl) (lookupSubst σ w j)) (coerce-subRefl' k))
                     (sym (lookupSubst-weaken-c (subExtScope r₀ subRefl) σ w k)))
        where
          @0 coerce-subRefl' : ∀ {@0 γ : Scope Name} {@0 w : Name} (k : w ∈ γ) → coerce (subRefl {α = γ}) k ≡ k
          coerce-subRefl' (Zero ⟨ IsZero refl ⟩) = refl
          coerce-subRefl' (Suc n ⟨ IsSuc k ⟩)    = cong inThere (coerce-subRefl' (n ⟨ k ⟩))

  @0 substTerm-closed-weaken : (τ : α ⇒ β) (t : Term mempty)
                             → substTerm τ (weakenTerm subEmpty t) ≡ weakenTerm subEmpty t
  substTerm-closed-weaken τ t =
    trans (substTerm-weaken-gen {p = subEmpty} {σ = τ} {τ = subToSubst (sing []) subEmpty} (λ where _ (_ ⟨ () ⟩)) t)
          (substTerm-subToSubst (sing []) subEmpty t)

  @0 weakenTerm-subBindDrop-eq : ∀ {@0 α β w} (p : α ⊆ β) (t : Term α)
                               → weakenTerm (subBindDrop {y = w} p) t
                                 ≡ weakenTerm (subBindDrop {y = w} subRefl) (weakenTerm p t)
  weakenTerm-subBindDrop-eq {w = w} p t =
    trans (weakenTerm-cong (λ {v} k →
            trans (sym (coerce-subBindDrop-subRefl {y = w} (coerce p k)))
                  (var-inj (weakenTerm-comp p (subBindDrop {y = w} subRefl) (TVar (⟨ v ⟩ k))))) t)
          (sym (weakenTerm-comp p (subBindDrop {y = w} subRefl) t))
    where
      @0 var-inj : ∀ {@0 γ v} {k₁ k₂ : v ∈ γ} → TVar (⟨ v ⟩ k₁) ≡ TVar (⟨ v ⟩ k₂) → k₁ ≡ k₂
      var-inj refl = refl

  @0 envSubst-envToSub
    : ∀ {σ : α ⇒ β} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {τ : γ₁ ⇒ γ₂}
    → EnvSubstRel σ e₁ e₂ τ
    → (t : Term α)
    → substTerm τ (weakenTerm (envToSub e₁) t) ≡ weakenTerm (envToSub e₂) (substTerm σ t)
  envSubst-envToSub {σ = σ} ESRNil t =
    trans (cong (substTerm σ) (weakenTerm-id t)) (sym (weakenTerm-id (substTerm σ t)))
  envSubst-envToSub {σ = σ} (ESRCons {e₁ = e₁} {e₂ = e₂} {τ = τ} esr w _) t =
    trans (cong (substTerm (liftBindSubst {x = w} {y = w} τ)) (weakenTerm-subBindDrop-eq {w = w} (envToSub e₁) t))
          (trans (substTerm-weaken-lift {x = w} τ (weakenTerm (envToSub e₁) t))
                 (trans (cong (weakenTerm (subBindDrop {y = w} subRefl)) (envSubst-envToSub esr t))
                        (sym (weakenTerm-subBindDrop-eq {w = w} (envToSub e₂) (substTerm σ t)))))

  @0 envSubst-lookup-right
    : ∀ {σ : α ⇒ β} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {τ : γ₁ ⇒ γ₂}
    → EnvSubstRel σ e₁ e₂ τ
    → ∀ {@0 w} (k : w ∈ γ₁) (v : Term γ₁)
    → lookupEnvironment e₁ k ≡ Right v
    → Σ[ j ∈ (w ∈ γ₂) ] (lookupSubst τ w k ≡ TVar (⟨ w ⟩ j))
                      × (lookupEnvironment e₂ j ≡ Right (substTerm τ v))
  envSubst-lookup-right ESRNil _ _ ()
  envSubst-lookup-right (ESRCons {τ = τ} _ w u) (Zero ⟨ IsZero refl ⟩) v eq =
    let eqV : weakenTerm (subBindDrop {y = w} subRefl) u ≡ v
        eqV = right-inj eq
    in inHere , (refl , cong Right (trans (sym (substTerm-weaken-lift {x = w} τ u))
                                          (cong (substTerm (liftBindSubst {x = w} {y = w} τ)) eqV)))
    where
      @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
      right-inj refl = refl
  envSubst-lookup-right (ESRCons {e₁ = e₁} {e₂ = e₂} {τ = τ} esr w u) {w = w'} (Suc n ⟨ IsSuc k ⟩) v eq =
    let eq' = trans (sym (inBindCase-there (n ⟨ k ⟩) (λ p → mapRight (weakenTerm (subBindDrop subRefl)) (lookupEnvironment e₁ p)) _)) eq
        (v₀ , (eqL₀ , eqWkV)) = mapRight-right-inv eq'
        (j , (eqSub , eqEnv)) = envSubst-lookup-right esr (n ⟨ k ⟩) v₀ eqL₀
    in inThere j ,
       ( trans (lookupSubst-cons-there-c {y = w} (weakenSubst (subBindDrop {y = w} subRefl) τ) (TVar (⟨ w ⟩ inHere)) w' (n ⟨ k ⟩))
               (trans (lookupSubst-weaken-c (subBindDrop {y = w} subRefl) τ w' (n ⟨ k ⟩))
                      (cong (weakenTerm (subBindDrop {y = w} subRefl)) eqSub))
       , trans (inBindCase-there j (λ p → mapRight (weakenTerm (subBindDrop subRefl)) (lookupEnvironment e₂ p)) _)
               (trans (cong (mapRight (weakenTerm (subBindDrop {y = w} subRefl))) eqEnv)
                      (cong Right (trans (sym (substTerm-weaken-lift {x = w} τ v₀))
                                         (cong (substTerm (liftBindSubst {x = w} {y = w} τ)) eqWkV)))) )
    where
      @0 mapRight-right-inv : ∀ {A B C : Set} {f : B → C} {e : Either A B} {c : C}
                            → mapRight f e ≡ Right c → Σ[ b ∈ B ] (e ≡ Right b × f b ≡ c)
      mapRight-right-inv {e = Right b} refl = b , (refl , refl)

  @0 envSubst-lookup-left
    : ∀ {σ : α ⇒ β} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {τ : γ₁ ⇒ γ₂}
    → EnvSubstRel σ e₁ e₂ τ
    → ∀ {@0 w} (k : w ∈ γ₁) (k₀ : w ∈ α)
    → lookupEnvironment e₁ k ≡ Left k₀
    → lookupSubst τ w k ≡ weakenTerm (envToSub e₂) (lookupSubst σ w k₀)
  envSubst-lookup-left {σ = σ} ESRNil {w = w} k k₀ refl =
    sym (weakenTerm-id (lookupSubst σ w k))
  envSubst-lookup-left (ESRCons _ _ _) (Zero ⟨ IsZero refl ⟩) _ ()
  envSubst-lookup-left {σ = σ} (ESRCons {e₁ = e₁} {e₂ = e₂} {τ = τ} esr w _) {w = w'} (Suc n ⟨ IsSuc k ⟩) k₀ eq =
    let eq' = trans (sym (inBindCase-there (n ⟨ k ⟩) (λ p → mapRight (weakenTerm (subBindDrop subRefl)) (lookupEnvironment e₁ p)) _)) eq
        eqL₀ = mapRight-left-inv eq'
    in trans (lookupSubst-cons-there-c {y = w} (weakenSubst (subBindDrop {y = w} subRefl) τ) (TVar (⟨ w ⟩ inHere)) w' (n ⟨ k ⟩))
             (trans (lookupSubst-weaken-c (subBindDrop {y = w} subRefl) τ w' (n ⟨ k ⟩))
                    (trans (cong (weakenTerm (subBindDrop {y = w} subRefl)) (envSubst-lookup-left esr (n ⟨ k ⟩) k₀ eqL₀))
                           (sym (weakenTerm-subBindDrop-eq {w = w} (envToSub e₂) (lookupSubst σ w' k₀)))))
    where
      @0 mapRight-left-inv : ∀ {A B C : Set} {f : B → C} {e : Either A B} {a : A}
                           → mapRight f e ≡ Left a → e ≡ Left a
      mapRight-left-inv {e = Left _} refl = refl

  @0 lookupEnvironment-envToSub
    : ∀ (e : Environment β γ₂) {@0 w} (j : w ∈ β)
    → lookupEnvironment e (coerce (envToSub e) j) ≡ Left j
  lookupEnvironment-envToSub EnvNil j = cong Left (coerce-subRefl' j)
    where
      @0 coerce-subRefl' : ∀ {@0 γ : Scope Name} {@0 w : Name} (k : w ∈ γ) → coerce (subRefl {α = γ}) k ≡ k
      coerce-subRefl' (Zero ⟨ IsZero refl ⟩) = refl
      coerce-subRefl' (Suc n ⟨ IsSuc k ⟩)    = cong inThere (coerce-subRefl' (n ⟨ k ⟩))
  lookupEnvironment-envToSub (e , y ↦ _) j =
    trans (inBindCase-there (coerce (envToSub e) j) (λ p → mapRight (weakenTerm (subBindDrop subRefl)) (lookupEnvironment e p)) _)
          (cong (mapRight (weakenTerm (subBindDrop subRefl))) (lookupEnvironment-envToSub e j))

  @0 envSubst-extendAux
    : ∀ {σ : α ⇒ β} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {τ : γ₁ ⇒ γ₂}
        (r : Singleton rγ) (vs : TermS γ₁ rγ)
    → EnvSubstRel σ e₁ e₂ τ
    → EnvSubstRel σ (extendEnvironmentAux r vs e₁)
                    (extendEnvironmentAux r (substTermS τ vs) e₂)
                    (substExtScopeKeep r τ)
  envSubst-extendAux ([] ⟨ refl ⟩) TSNil esr = esr
  envSubst-extendAux {τ = τ} ((Erased w ∷ r₀) ⟨ refl ⟩) (TSCons v vs) esr =
    transport (λ ws → EnvSubstRel _ (extendEnvironmentAux (r₀ ⟨ refl ⟩) (weakenTermS (subBindDrop {y = w} subRefl) vs) _)
                                    (extendEnvironmentAux (r₀ ⟨ refl ⟩) ws _)
                                    (substExtScopeKeep (r₀ ⟨ refl ⟩) (liftBindSubst {x = w} {y = w} τ)))
              (substTermS-weaken-lift {w' = w} τ vs)
              (envSubst-extendAux (r₀ ⟨ refl ⟩) (weakenTermS (subBindDrop {y = w} subRefl) vs) (ESRCons esr w v))
    where
      @0 substTermS-weaken-lift : {@0 w' : Name} (τ : γ₁ ⇒ γ₂) (ts : TermS γ₁ rγ)
                                → substTermS (liftBindSubst {x = w'} {y = w'} τ) (weakenTermS (subBindDrop {y = w'} subRefl) ts)
                                  ≡ weakenTermS (subBindDrop {y = w'} subRefl) (substTermS τ ts)
      substTermS-weaken-lift _ TSNil         = refl
      substTermS-weaken-lift {w' = w'} τ (TSCons u us) = cong₂ TSCons (substTerm-weaken-lift {x = w'} τ u) (substTermS-weaken-lift {w' = w'} τ us)

  -- | `lookupBranch` commutes with `substBranches`!
  @0 lookupBranch-subst-just
    : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)}
        (τ : γ₁ ⇒ γ₂) (bs : Branches γ₁ d cs) (c : NameDataCon d)
        (r : Singleton (dataFieldScope c)) (body : Term (γ₁ ◂▸ dataFieldScope c))
    → lookupBranch bs c ≡ Just (r , body)
    → lookupBranch (substBranches τ bs) c ≡ Just (r , substTerm (substExtScopeKeep r τ) body)
  lookupBranch-subst-just _ BsNil _ _ _ ()
  lookupBranch-subst-just τ (BsCons (BBranch (sing c') r' body') rest) c r body eq
    with decNamesInR c' c
  ... | True  ⟨ refl ⟩ with just-inj eq
  ...   | refl = refl
  lookupBranch-subst-just τ (BsCons (BBranch (sing c') _ _) rest) c r body eq
    | False ⟨ _ ⟩ = lookupBranch-subst-just τ rest c r body eq
  lookupBranch-subst-just τ (BsCons (BAbsurd (sing c') _) rest) c r body eq
    with decNamesInR c' c
  ... | True  ⟨ refl ⟩ with eq
  ...   | ()
  lookupBranch-subst-just τ (BsCons (BAbsurd (sing c') _) rest) c r body eq
    | False ⟨ _ ⟩ = lookupBranch-subst-just τ rest c r body eq

  -- | Commutation of `EnvSubstRel` with `envToSubst` (`composeSubst τ (envToSubst rβ e₂) ≈S composeSubst (envToSubst rα e₁) σ`)!
  @0 envSubst-envToSubst
    : ∀ {σ : α ⇒ β} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {τ : γ₁ ⇒ γ₂}
    → EnvSubstRel σ e₁ e₂ τ
    → (rα : Singleton α) (rβ : Singleton β)
    → composeSubst τ (envToSubst rβ e₂) ≈S composeSubst (envToSubst rα e₁) σ
  envSubst-envToSubst {σ = σ} ESRNil rα rβ w k =
    trans (lookup-composeSubst σ (idSubst rβ) w k)
          (trans (substTerm-id rβ (lookupSubst σ w k))
                 (trans (cong (substTerm σ) (sym (lookup-idSubst rα w k)))
                        (sym (lookup-composeSubst (idSubst rα) σ w k))))
  envSubst-envToSubst {σ = σ} (ESRCons {e₁ = e₁} {e₂ = e₂} {τ = τ} esr y v) rα rβ _ (Zero ⟨ IsZero refl ⟩) =
    trans (lookup-composeSubst (liftBindSubst {x = y} {y = y} τ) (envToSubst rβ (e₂ , y ↦ substTerm τ v)) y inHere)
          (trans (substTerm-comp τ (envToSubst rβ e₂) v)
                 (trans (substTerm-ext (envSubst-envToSubst esr rα rβ) v)
                        (trans (sym (substTerm-comp (envToSubst rα e₁) σ v))
                               (sym (lookup-composeSubst (envToSubst rα (e₁ , y ↦ v)) σ y inHere)))))
  envSubst-envToSubst {σ = σ} (ESRCons {e₁ = e₁} {e₂ = e₂} {τ = τ} esr y v) rα rβ w (Suc n ⟨ IsSuc k ⟩) =
    trans (lookup-composeSubst (liftBindSubst {x = y} {y = y} τ) (envToSubst rβ (e₂ , y ↦ substTerm τ v)) w (inThere (n ⟨ k ⟩)))
          (trans (cong (substTerm (envToSubst rβ (e₂ , y ↦ substTerm τ v)))
                       (trans (lookupSubst-cons-there-c {y = y} (weakenSubst (subBindDrop {y = y} subRefl) τ) (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))
                              (lookupSubst-weaken-c (subBindDrop {y = y} subRefl) τ w (n ⟨ k ⟩))))
                 (trans (substTerm-cons-weaken (envToSubst rβ e₂) (substTerm (envToSubst rβ e₂) (substTerm τ v)) (lookupSubst τ w (n ⟨ k ⟩)))
                        (trans (sym (lookup-composeSubst τ (envToSubst rβ e₂) w (n ⟨ k ⟩)))
                               (trans (envSubst-envToSubst esr rα rβ w (n ⟨ k ⟩))
                                      (trans (lookup-composeSubst (envToSubst rα e₁) σ w (n ⟨ k ⟩))
                                             (trans (cong (substTerm σ) (sym (lookupSubst-cons-there-c {y = y} (envToSubst rα e₁) (substTerm (envToSubst rα e₁) v) w (n ⟨ k ⟩))))
                                                    (sym (lookup-composeSubst (envToSubst rα (e₁ , y ↦ v)) σ w (inThere (n ⟨ k ⟩))))))))))

  -- | Final `unState` commutation: `unState rβ (MkState e₂ (substTerm τ v) (substStack τ st)) ≡ substTerm σ (unState rα (MkState e₁ v st))`!
  @0 unState-subst
    : ∀ {σ : α ⇒ β} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {τ : γ₁ ⇒ γ₂}
    → EnvSubstRel σ e₁ e₂ τ
    → (rα : Singleton α) (rβ : Singleton β) (v : Term γ₁) (st : Stack γ₁)
    → unState rβ (MkState e₂ (substTerm τ v) (substStack τ st))
      ≡ substTerm σ (unState rα (MkState e₁ v st))
  unState-subst {σ = σ} {e₁ = e₁} {e₂ = e₂} {τ = τ} esr rα rβ v st =
    trans (cong (substTerm (envToSubst rβ e₂)) (sym (substTerm-unStack τ st v)))
          (trans (substTerm-comp τ (envToSubst rβ e₂) (unStack st v))
                 (trans (substTerm-ext (envSubst-envToSubst esr rα rβ) (unStack st v))
                        (sym (substTerm-comp (envToSubst rα e₁) σ (unStack st v)))))

---------------------------------------------------------------------------------------------------
         {- Part 3: Single-Step & Multi-Step Krivine-Machine Substitution Simulation! -}
---------------------------------------------------------------------------------------------------

-- | Related states under `σ : α ⇒ β`.
data StateSubstRel {α β : Scope Name} (σ : α ⇒ β) : State α → State β → Set where
  MkStateSubst : ∀ {@0 γ₁ γ₂} {e₁ : Environment α γ₁} {e₂ : Environment β γ₂} {τ : γ₁ ⇒ γ₂}
                   {v : Term γ₁} {st : Stack γ₁}
                 → EnvSubstRel σ e₁ e₂ τ
                 → StateSubstRel σ (MkState e₁ v st) (MkState e₂ (substTerm τ v) (substStack τ st))

-- | Single-step simulation outcome: either 0 steps (when `CtxLet` is inlined by `σ`)
--   or 1 exact Krivine step in `Δ`!
data StepSubstOutcome {α β : Scope Name} (σ : α ⇒ β) (Δ : Context β) (rsig : Singleton sig)
                      (s₁' : State α) (s₂ : State β) : Set where
  SSOZero : StateSubstRel σ s₁' s₂ → StepSubstOutcome σ Δ rsig s₁' s₂
  SSOOne  : (s₂' : State β) → step Δ rsig s₂ ≡ Just s₂' → StateSubstRel σ s₁' s₂'
          → StepSubstOutcome σ Δ rsig s₁' s₂

opaque
  unfolding ScopeThings RScope extScope subToSubst substExtScopeKeep _≈S_
            extendEnvironment extendEnvironmentAux

  -- | Theorem 3.1 (UNCONDITIONAL, 0 assumptions, 0 postulates):
  --   Every Krivine `step` in `Γ` is simulated by 0 or 1 `step` in `Δ` under any `Equations σ Γ Δ`!
  @0 step-equations
    : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {rsig : Singleton sig}
        {s₁ s₁' : State α} {s₂ : State β}
    → Equations σ Γ Δ
    → StateSubstRel σ s₁ s₂
    → step Γ rsig s₁ ≡ Just s₁'
    → StepSubstOutcome σ Δ rsig s₁' s₂
  step-equations {σ = σ} {Γ = Γ} {Δ = Δ} {rsig = rsig} cs (MkStateSubst {e₁ = e₁} {e₂ = e₂} {τ = τ} {v = TVar (⟨ w ⟩ k)} {st = st} esr) eqStep
    with lookupEnvironment e₁ k in eqEnv
  ... | Right v' with just-inj eqStep
  ...   | refl =
      let (j , (eqSub , eqEnv₂)) = envSubst-lookup-right esr k v' eqEnv
      in SSOOne (MkState e₂ (substTerm τ v') (substStack τ st))
                (trans (cong (λ t → step Δ rsig (MkState e₂ t (substStack τ st))) eqSub)
                       (cong (stepVarEnv Δ e₂ (substStack τ st)) eqEnv₂))
                (MkStateSubst esr)
  step-equations {σ = σ} {Γ = Γ} {Δ = Δ} {rsig = rsig} cs (MkStateSubst {e₁ = e₁} {e₂ = e₂} {τ = τ} {v = TVar (⟨ w ⟩ k)} {st = st} esr) eqStep
    | Left k₀ with lookupLet Γ k₀ in eqLet
  ... | Nothing with eqStep
  ...   | ()
  step-equations {σ = σ} {Γ = Γ} {Δ = Δ} {rsig = rsig} cs (MkStateSubst {e₁ = e₁} {e₂ = e₂} {τ = τ} {v = TVar (⟨ w ⟩ k)} {st = st} esr) eqStep
    | Left k₀ | Just body with just-inj eqStep
  ...   | refl =
      let eqSub : lookupSubst τ w k ≡ weakenTerm (envToSub e₂) (lookupSubst σ w k₀)
          eqSub = envSubst-lookup-left esr k k₀ eqEnv
          eqBody : substTerm τ (weakenTerm (envToSub e₁) body) ≡ weakenTerm (envToSub e₂) (substTerm σ body)
          eqBody = envSubst-envToSub esr body
      in case Equations.holds cs k₀ body eqLet of λ where
           (Left eqInline) →
             let eqFocus : lookupSubst τ w k ≡ substTerm τ (weakenTerm (envToSub e₁) body)
                 eqFocus = trans eqSub (trans (cong (weakenTerm (envToSub e₂)) eqInline) (sym eqBody))
             in SSOZero (transport (λ t → StateSubstRel σ (MkState e₁ (weakenTerm (envToSub e₁) body) st) (MkState e₂ t (substStack τ st)))
                                   (sym eqFocus)
                                   (MkStateSubst esr))
           (Right (j , (eqVar , eqLetΔ))) →
             let eqFocus : lookupSubst τ w k ≡ TVar (⟨ w ⟩ coerce (envToSub e₂) j)
                 eqFocus = trans eqSub (cong (weakenTerm (envToSub e₂)) eqVar)
             in SSOOne (MkState e₂ (substTerm τ (weakenTerm (envToSub e₁) body)) (substStack τ st))
                       (trans (cong (λ t → step Δ rsig (MkState e₂ t (substStack τ st))) eqFocus)
                              (trans (cong (stepVarEnv Δ e₂ (substStack τ st)) (lookupEnvironment-envToSub e₂ j))
                                     (trans (cong (stepVarLet e₂ (substStack τ st)) eqLetΔ)
                                            (cong (λ t → Just (MkState e₂ t (substStack τ st))) (sym eqBody)))))
                       (MkStateSubst esr)
  step-equations _ (MkStateSubst {v = TApp _ _} esr) refl =
    SSOOne _ refl (MkStateSubst esr)
  step-equations _ (MkStateSubst {v = TProj _ _} esr) refl =
    SSOOne _ refl (MkStateSubst esr)
  step-equations _ (MkStateSubst {v = TCase _ _ _ _ _} esr) refl =
    SSOOne _ refl (MkStateSubst esr)
  step-equations _ (MkStateSubst {e₂ = e₂} {τ = τ} {v = TLam x b} {st = FApp w ∷ st} esr) refl =
    SSOOne (MkState (e₂ , x ↦ substTerm τ w) (substTerm (liftBindSubst {x = x} {y = x} τ) b)
                    (substStack (liftBindSubst {x = x} {y = x} τ) (weakenStack (subBindDrop {y = x} subRefl) st)))
           (cong (λ s → Just (MkState (e₂ , x ↦ substTerm τ w) (substTerm (liftBindSubst {x = x} {y = x} τ) b) s))
                 (sym (substStack-weaken-lift {w = x} τ st)))
           (MkStateSubst (ESRCons esr x w))
  step-equations _ (MkStateSubst {v = TLam _ _} {st = []} _) ()
  step-equations _ (MkStateSubst {v = TLam _ _} {st = FProj _ ∷ _} _) ()
  step-equations _ (MkStateSubst {v = TLam _ _} {st = FCase _ _ _ _ ∷ _} _) ()
  step-equations _ (MkStateSubst {e₂ = e₂} {τ = τ} {v = TLet x u w} {st = st} esr) refl =
    SSOOne (MkState (e₂ , x ↦ substTerm τ u) (substTerm (liftBindSubst {x = x} {y = x} τ) w)
                    (substStack (liftBindSubst {x = x} {y = x} τ) (weakenStack (subBindDrop {y = x} subRefl) st)))
           (cong (λ s → Just (MkState (e₂ , x ↦ substTerm τ u) (substTerm (liftBindSubst {x = x} {y = x} τ) w) s))
                 (sym (substStack-weaken-lift {w = x} τ st)))
           (MkStateSubst (ESRCons esr x u))
  step-equations {rsig = sing sig} _ (MkStateSubst {e₂ = e₂} {τ = τ} {v = TDef f} {st = st} esr) eqStep
    with getBody sig f in eqDef
  ... | Nothing with eqStep
  ...   | ()
  step-equations {rsig = sing sig} _ (MkStateSubst {e₂ = e₂} {τ = τ} {v = TDef f} {st = st} esr) eqStep
    | Just body with just-inj eqStep
  ...   | refl =
      SSOOne (MkState e₂ (substTerm τ (weakenTerm subEmpty body)) (substStack τ st))
             (trans (cong (stepDefBody e₂ (substStack τ st)) eqDef)
                    (cong (λ t → Just (MkState e₂ t (substStack τ st))) (sym (substTerm-closed-weaken τ body))))
             (MkStateSubst esr)
  step-equations _ (MkStateSubst {e₁ = e₁} {e₂ = e₂} {τ = τ} {v = TDataCon {d = d'} c vs} {st = FCase d r bs m ∷ st} esr) eqStep
    with decNamesIn d' d in eqDec
  ... | False ⟨ _ ⟩ with eqStep
  ...   | ()
  step-equations _ (MkStateSubst {e₁ = e₁} {e₂ = e₂} {τ = τ} {v = TDataCon {d = d'} c vs} {st = FCase d r bs m ∷ st} esr) eqStep
    | True ⟨ refl ⟩ with lookupBranch bs c in eqBr
  ... | Nothing with eqStep
  ...   | ()
  step-equations _ (MkStateSubst {e₁ = e₁} {e₂ = e₂} {τ = τ} {v = TDataCon {d = d'} c vs} {st = FCase d r bs m ∷ st} esr) eqStep
    | True ⟨ refl ⟩ | Just (rf , body) with just-inj eqStep
  ...   | refl =
      let eqSing₁ : singTermS vs ≡ rf
          eqSing₁ = singIrrel (singTermS vs) rf
          eqSing₂ : singTermS (substTermS τ vs) ≡ rf
          eqSing₂ = singIrrel (singTermS (substTermS τ vs)) rf
          esrExt : EnvSubstRel _ (extendEnvironment vs e₁) (extendEnvironment (substTermS τ vs) e₂) (substExtScopeKeep rf τ)
          esrExt = transport₂ (λ r₁ r₂ → EnvSubstRel _ (extendEnvironmentAux r₁ vs e₁) (extendEnvironmentAux r₂ (substTermS τ vs) e₂) (substExtScopeKeep rf τ))
                              (sym eqSing₁) (sym eqSing₂) (envSubst-extendAux rf vs esr)
          eqStepΔ : stepCaseDec c e₂ (substTermS τ vs) (substBranches τ bs) (substStack τ st) (decNamesIn d' d)
                    ≡ Just (MkState (extendEnvironment (substTermS τ vs) e₂)
                                    (substTerm (substExtScopeKeep rf τ) body)
                                    (substStack (substExtScopeKeep rf τ) (weakenStack (subExtScope rf subRefl) st)))
          eqStepΔ = trans (cong (stepCaseDec c e₂ (substTermS τ vs) (substBranches τ bs) (substStack τ st)) eqDec)
                          (trans (cong (stepCaseBranch e₂ (substTermS τ vs) (substStack τ st)) (lookupBranch-subst-just τ bs c rf body eqBr))
                                 (cong (λ s → Just (MkState (extendEnvironment (substTermS τ vs) e₂) (substTerm (substExtScopeKeep rf τ) body) s))
                                       (sym (substStack-weaken-ext rf τ st))))
      in SSOOne _ eqStepΔ (MkStateSubst esrExt)
  step-equations _ (MkStateSubst {v = TDataCon _ _} {st = []} _) ()
  step-equations _ (MkStateSubst {v = TDataCon _ _} {st = FApp _ ∷ _} _) ()
  step-equations _ (MkStateSubst {v = TDataCon _ _} {st = FProj _ ∷ _} _) ()
  step-equations _ (MkStateSubst {e₂ = e₂} {τ = τ} {v = TRecCon rn' args} {st = FProj {rn = rn} f ∷ st} esr) eqStep
    with decNamesIn rn' rn in eqDec
  ... | False ⟨ _ ⟩ with eqStep
  ...   | ()
  step-equations _ (MkStateSubst {e₂ = e₂} {τ = τ} {v = TRecCon rn' args} {st = FProj {rn = rn} f ∷ st} esr) eqStep
    | True ⟨ refl ⟩ with just-inj eqStep
  ...   | refl =
      SSOOne (MkState e₂ (substTerm τ (lookupNameRinTermS args f)) (substStack τ st))
             (trans (cong (stepProjDec e₂ (substTermS τ args) f (substStack τ st)) eqDec)
                    (cong (λ t → Just (MkState e₂ t (substStack τ st))) (lookupNameRinTermS-subst τ args f)))
             (MkStateSubst esr)
  step-equations _ (MkStateSubst {v = TRecCon _ _} {st = []} _) ()
  step-equations _ (MkStateSubst {v = TRecCon _ _} {st = FApp _ ∷ _} _) ()
  step-equations _ (MkStateSubst {v = TRecCon _ _} {st = FCase _ _ _ _ ∷ _} _) ()
  step-equations _ (MkStateSubst {v = TAnn _ _} esr) refl =
    SSOOne _ refl (MkStateSubst esr)
  step-equations _ (MkStateSubst {v = TData _ _ _} _) ()
  step-equations _ (MkStateSubst {v = TRec _ _} _) ()
  step-equations _ (MkStateSubst {v = TPi _ _ _ _} _) ()
  step-equations _ (MkStateSubst {v = TSort _} _) ()
  step-equations _ (MkStateSubst {v = TLevel} _) ()
  step-equations _ (MkStateSubst {v = TLZero} _) ()
  step-equations _ (MkStateSubst {v = TLSuc _} _) ()
  step-equations _ (MkStateSubst {v = TLMax _ _} _) ()
  step-equations _ (MkStateSubst {v = TPrimTy _} _) ()
  step-equations _ (MkStateSubst {v = TLit _} _) ()

  -- | Key Final-State Lemma: if a stuck Krivine state `s₁` unstates to a stable WHNF `w`,
  --   then `stack s₁ ≡ []` AND `focus s₁` is ALREADY a stable WHNF!
  @0 stuck-whnf-focus
    : ∀ {Γ : Context α} {rsig : Singleton sig} {e₁ : Environment α γ₁} {v₁ : Term γ₁} {st₁ : Stack γ₁}
    → step Γ rsig (MkState e₁ v₁ st₁) ≡ Nothing
    → IsStableWHNF (unState (singScope Γ) (MkState e₁ v₁ st₁))
    → (st₁ ≡ []) × IsStableWHNF v₁
  stuck-whnf-focus {Γ = Γ} {e₁ = e₁} {v₁ = v₁} {st₁ = fr ∷ fs} _ hWhnf =
    let eqU = substTerm-unStack (envToSubst (singScope Γ) e₁) (fr ∷ fs) v₁
    in case unStack-cons-not-whnf (substFrame (envToSubst (singScope Γ) e₁) fr)
                                  (substStack (envToSubst (singScope Γ) e₁) fs)
                                  (substTerm (envToSubst (singScope Γ) e₁) v₁)
                                  (transport IsStableWHNF eqU hWhnf) of λ ()
  stuck-whnf-focus {Γ = Γ} {e₁ = e₁} {v₁ = TVar (⟨ w ⟩ k)} {st₁ = []} eqStuck hWhnf
    with lookupEnvironment e₁ k in eqEnv
  ... | Right _ with eqStuck
  ...   | ()
  stuck-whnf-focus {Γ = Γ} {e₁ = e₁} {v₁ = TVar (⟨ w ⟩ k)} {st₁ = []} _ hWhnf
    | Left k₀ with transport IsStableWHNF (lookup-envToSubst-left (singScope Γ) e₁ k k₀ eqEnv) hWhnf
  ... | ()
  stuck-whnf-focus {rsig = sing sig} {v₁ = TDef f} {st₁ = []} eqStuck hWhnf
    with getBody sig f
  ... | Just _ with eqStuck
  ...   | ()
  stuck-whnf-focus {rsig = sing sig} {v₁ = TDef _} {st₁ = []} _ () | Nothing
  stuck-whnf-focus {v₁ = TApp _ _}      {st₁ = []} () _
  stuck-whnf-focus {v₁ = TProj _ _}     {st₁ = []} () _
  stuck-whnf-focus {v₁ = TCase _ _ _ _ _} {st₁ = []} () _
  stuck-whnf-focus {v₁ = TAnn _ _}      {st₁ = []} () _
  stuck-whnf-focus {v₁ = TDataCon _ _}  {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TRecCon _ _}   {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TData _ _ _}   {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TRec _ _}      {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TLam _ _}      {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TPi _ _ _ _}   {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TSort _}       {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TLevel}        {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TLZero}        {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TLSuc _}       {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TLMax _ _}     {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TPrimTy _}     {st₁ = []} _ _ = refl , tt
  stuck-whnf-focus {v₁ = TLit _}        {st₁ = []} _ _ = refl , tt

  -- | Theorem 3.2 (UNCONDITIONAL Multi-Step Krivine Simulation for ALL Stable WHNFs!):
  @0 reduceState-equations
    : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {rsig : Singleton sig}
        (fl : Fuel) {s₁ : State α} {s₂ : State β} {w : Term α}
    → Equations σ Γ Δ
    → StateSubstRel σ s₁ s₂
    → reduceState Γ rsig s₁ {{fl}} ≡ Just w
    → IsStableWHNF w
    → ∃[ fl' ∈ Fuel ] reduceState Δ rsig s₂ {{fl'}} ≡ Just (substTerm σ w)
  reduceState-equations None _ _ () _
  reduceState-equations {Γ = Γ} {Δ = Δ} {rsig = rsig} (More {{fl}}) {s₁ = s₁} {s₂ = s₂} {w = w} cs rel eqRed hWhnf
    with step Γ rsig s₁ in eqSt
  ... | Just s₁' with step-equations cs rel eqSt
  ...   | SSOZero rel' = reduceState-equations fl cs rel' eqRed hWhnf
  ...   | SSOOne s₂' eqStΔ rel' with reduceState-equations fl cs rel' eqRed hWhnf
  ...     | fl' ⟨ eqRedΔ ⟩ =
      More {{fl'}} ⟨ trans (cong (λ m → reduceStep Δ rsig s₂ m {{fl'}}) eqStΔ) eqRedΔ ⟩
  reduceState-equations {σ = σ} {Γ = Γ} {Δ = Δ} {rsig = rsig} (More {{_}}) {s₁ = MkState e₁ v₁ st₁} {s₂ = s₂} {w = w} cs rel@(MkStateSubst {e₂ = e₂} {τ = τ} esr) eqRed hWhnf
    | Nothing =
      let eqW : unState (singScope Γ) (MkState e₁ v₁ st₁) ≡ w
          eqW = just-inj eqRed
          (eqStNil , hV₁) = stuck-whnf-focus eqSt (transport IsStableWHNF (sym eqW) hWhnf)
      in go eqStNil hV₁ eqW
      where
        @0 go : st₁ ≡ [] → IsStableWHNF v₁ → unState (singScope Γ) (MkState e₁ v₁ st₁) ≡ w
              → ∃[ fl' ∈ Fuel ] reduceState Δ rsig (MkState e₂ (substTerm τ v₁) (substStack τ st₁)) {{fl'}} ≡ Just (substTerm σ w)
        go refl hV₁ eqW =
          let eqStuckΔ : step Δ rsig (MkState e₂ (substTerm τ v₁) []) ≡ Nothing
              eqStuckΔ = isStableWHNF-stuck Δ rsig (isStableWHNF-subst τ v₁ hV₁)
              eqRes : unState (singScope Δ) (MkState e₂ (substTerm τ v₁) []) ≡ substTerm σ w
              eqRes = trans (unState-subst esr (singScope Γ) (singScope Δ) v₁ []) (cong (substTerm σ) eqW)
          in More {{None}} ⟨ trans (cong (λ m → reduceStep Δ rsig (MkState e₂ (substTerm τ v₁) []) m {{None}}) eqStuckΔ)
                                   (cong Just eqRes) ⟩

  -- Preserve the original typed entry points.
  @0 step-subst
    : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {rsig : Singleton sig}
        {s₁ s₁' : State α} {s₂ : State β}
    → CtxSubst σ Γ Δ
    → StateSubstRel σ s₁ s₂
    → step Γ rsig s₁ ≡ Just s₁'
    → StepSubstOutcome σ Δ rsig s₁' s₂
  step-subst cs = step-equations (equations (from-context cs))

  @0 reduceState-subst-whnf
    : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {rsig : Singleton sig}
        (fl : Fuel) {s₁ : State α} {s₂ : State β} {w : Term α}
    → CtxSubst σ Γ Δ
    → StateSubstRel σ s₁ s₂
    → reduceState Γ rsig s₁ {{fl}} ≡ Just w
    → IsStableWHNF w
    → ∃[ fl' ∈ Fuel ] reduceState Δ rsig s₂ {{fl'}} ≡ Just (substTerm σ w)
  reduceState-subst-whnf fl cs = reduceState-equations fl (equations (from-context cs))

---------------------------------------------------------------------------------------------------
   {- Part 4: MASTER THEOREMS — UNCONDITIONAL `ReducesTo` Substitution for ALL Stable WHNFs! -}
---------------------------------------------------------------------------------------------------

-- | Master Theorem (UNCONDITIONAL, 0 assumptions, 0 postulates!):
--   For ANY repaired `CtxSubst σ Γ Δ` and ANY stable WHNF `w` (`TDataCon`, `TSort`, `TLevel`,
--   `TPi`, `TData`, `TRec`, `TRecCon`, `TLam`, `TLit`, `TPrimTy`):
--     `ReducesTo Γ u w → ReducesTo Δ (substTerm σ u) (substTerm σ w)`!
-- Only let equations are used by the machine. No typing or weakening
-- evidence for substitution images is needed for this simulation.
@0 ReducesTo-law : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u w : Term α}
  → Law σ Γ Δ → ReducesTo Γ u w → IsStableWHNF w
  → ReducesTo Δ (substTerm σ u) (substTerm σ w)
ReducesTo-law h (⟨ rsig ⟩ (fl ⟨ eq ⟩)) wh =
  ⟨ rsig ⟩ (reduceState-equations fl (equations h) (MkStateSubst ESRNil) eq wh)

@0 ReducesTo-subst-whnf
  : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u w : Term α}
  → CtxSubst σ Γ Δ
  → ReducesTo Γ u w
  → IsStableWHNF w
  → ReducesTo Δ (substTerm σ u) (substTerm σ w)
ReducesTo-subst-whnf cs (⟨ rsig ⟩ (fl ⟨ eq ⟩)) hWhnf =
  ⟨ rsig ⟩ (reduceState-subst-whnf fl cs (MkStateSubst ESRNil) eq hWhnf)

-- | Corollary 1 (DISCHARGES `ConvSubstHyp.cs-red-con-subst` UNCONDITIONALLY!):
@0 ReducesTo-subst-TDataCon
  : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
      {@0 d : NameData} {c : NameDataCon d} {u : Term α} {args : TermS α (dataFieldScope c)}
  → CtxSubst σ Γ Δ
  → ReducesTo Γ u (TDataCon {d = d} c args)
  → ReducesTo Δ (substTerm σ u) (TDataCon {d = d} c (substTermS σ args))
ReducesTo-subst-TDataCon cs r = ReducesTo-subst-whnf cs r tt

-- | Corollary 2 (DISCHARGES `ConvSubstHyp.cs-red-sort-subst` UNCONDITIONALLY!):
@0 ReducesTo-subst-TSort
  : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u : Term α} {l : Sort α}
  → CtxSubst σ Γ Δ
  → ReducesTo Γ u (TSort l)
  → ReducesTo Δ (substTerm σ u) (TSort (substSort σ l))
ReducesTo-subst-TSort cs r = ReducesTo-subst-whnf cs r tt

-- | Corollary 3 (DISCHARGES `ConvSubstHyp.cs-red-level-subst` UNCONDITIONALLY!):
@0 ReducesTo-subst-TLevel
  : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u : Term α}
  → CtxSubst σ Γ Δ
  → ReducesTo Γ u TLevel
  → ReducesTo Δ (substTerm σ u) TLevel
ReducesTo-subst-TLevel cs r = ReducesTo-subst-whnf cs r tt

-- | Corollaries 4–6 (BONUS — `TPi`, `TData`, `TRec` reduction substitution!):
@0 ReducesTo-subst-TPi
  : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {q : Qty} {@0 x : Name}
      {u : Term α} {a : Type α} {b : Type (α ▸ x)}
  → CtxSubst σ Γ Δ
  → ReducesTo Γ u (TPi q x a b)
  → ReducesTo Δ (substTerm σ u) (TPi q x (substType σ a) (substType (liftBindSubst {x = x} {y = x} σ) b))
ReducesTo-subst-TPi cs r = ReducesTo-subst-whnf cs r tt

@0 ReducesTo-subst-TData
  : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {@0 d : NameData}
      {u : Term α} {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)}
  → CtxSubst σ Γ Δ
  → ReducesTo Γ u (TData d ps is)
  → ReducesTo Δ (substTerm σ u) (TData d (substTermS σ ps) (substTermS σ is))
ReducesTo-subst-TData cs r = ReducesTo-subst-whnf cs r tt

@0 ReducesTo-subst-TRec
  : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {@0 rn : NameRec}
      {u : Term α} {ps : TermS α (recParScope rn)}
  → CtxSubst σ Γ Δ
  → ReducesTo Γ u (TRec rn ps)
  → ReducesTo Δ (substTerm σ u) (TRec rn (substTermS σ ps))
ReducesTo-subst-TRec cs r = ReducesTo-subst-whnf cs r tt
