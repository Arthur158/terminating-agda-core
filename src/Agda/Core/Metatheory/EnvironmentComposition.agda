{-# OPTIONS --erasure #-}

-- Characterize composability using the variable images of the first
-- substitution. Its let law already suffices and needs no new premise.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.Instances
import Agda.Core.Metatheory.CheckedReduction as CR
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction
open import Agda.Core.Metatheory.TypedSubstitution using (weaken-substitution)
import Agda.Core.Metatheory.PersistentTyping as P
import Agda.Core.Metatheory.BinderTransport as BT
import Agda.Core.Metatheory.RegularSubstitution as R

module Agda.Core.Metatheory.EnvironmentComposition
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β γ : Scope Name

@0 Images : (σ : α ⇒ β) → Context α → Context β → Set
Images {α = α} σ Γ Δ = ∀ {@0 w} (k : w ∈ α) →
  P.Valid Δ (P.has (lookupSubst σ w k) (substType σ (lookupVar Γ (⟨ w ⟩ k))))

@0 compose : ∀ {σ : α ⇒ β} {τ : β ⇒ γ} {Γ : Context α} {Δ : Context β} {Θ : Context γ}
  → CtxSubst σ Γ Δ → Images σ Γ Δ → CtxSubst τ Δ Θ → CtxSubst (composeSubst σ τ) Γ Θ
substWk (compose {σ = σ} {τ} {Γ} cs h ds) {p = p} cw {w} k
  rewrite lookup-composeSubst σ τ w k
        | sym (substType-comp σ τ (lookupVar Γ (⟨ w ⟩ k)))
        | weakenTerm-subst p τ (lookupSubst σ w k)
        | weakenType-subst p τ (substType σ (lookupVar Γ (⟨ w ⟩ k))) =
  P.later (h k) (weaken-substitution ds cw)
substLet (compose {σ = σ} {τ} {Δ = Δ} cs h ds) {p = p} cw {w} k body eq
  rewrite lookup-composeSubst σ τ w k | sym (substTerm-comp σ τ body)
  with substLet cs (ctxWk-refl Δ) k body eq
... | Left e = Left (cong (λ t → weakenTerm p (substTerm τ t))
    (trans (sym (weakenTerm-id _)) (trans e (weakenTerm-id _))))
... | Right (j , e , l) =
  let termEq = trans (sym (weakenTerm-id _)) e
      bodyEq = trans l (cong Just (weakenTerm-id _))
      step = cong (λ t → weakenTerm p (substTerm τ t)) termEq
  in case substLet ds cw j (substTerm σ body) bodyEq of λ where
    (Left q) → Left (trans step q)
    (Right (i , q , r)) → Right (i , trans step q , r)

@0 sufficient : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
  → CtxSubst σ Γ Δ → Images σ Γ Δ → P.Env σ Γ Δ
sufficient cs h = P.env cs (compose cs h)

@0 necessary : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
  → P.Env σ Γ Δ → Images σ Γ Δ
necessary {σ = σ} {Γ} e {w} k = P.valid (ctxSubst-apply (P.base e) k) later
  where
    @0 later : ∀ {@0 γ} {τ : _ ⇒ γ} {Θ : Context γ} → CtxSubst τ _ Θ
      → Θ ⊢ substTerm τ (lookupSubst σ w k) ∶ substType τ (substType σ (lookupVar Γ (⟨ w ⟩ k)))
    later {τ = τ} cs rewrite substType-comp σ τ (lookupVar Γ (⟨ w ⟩ k))
      | sym (lookup-composeSubst σ τ w k) = ctxSubst-apply (P.extend e cs) k

@0 identity : (Γ : Context α) → P.Env (idSubst (singScope Γ)) Γ Γ
identity Γ = sufficient (BT.identity Γ) vars
  where
    @0 vars : Images (idSubst (singScope Γ)) Γ Γ
    vars {w} k rewrite substTerm-id (singScope Γ) (TVar (⟨ w ⟩ k))
      | substType-id (singScope Γ) (lookupVar Γ (⟨ w ⟩ k)) = P.typing TyTVar tt

@0 regular : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
  → CtxSubst σ Γ Δ
  → (∀ {@0 w} (k : w ∈ α) → R.Stable Δ (lookupSubst σ w k) (substType σ (lookupVar Γ (⟨ w ⟩ k))))
  → P.Env σ Γ Δ
regular cs h = sufficient cs (λ k → fst (h k))

-- Sequence the checks for all source variables. Both kinds of binder
-- count as variables. The existing CtxSubst supplies each let equation.
opaque
  unfolding ScopeThings
  private
    @0 collect : (Γ : Context α) (F : ∀ {@0 w} → w ∈ α → Set)
      → (∀ {@0 w} (k : w ∈ α) → TCM (F k)) → TCM (∀ (@0 w) (k : w ∈ α) → F k)
    collect CtxEmpty F f = return (λ where _ (_ ⟨ () ⟩))
    collect (CtxExtend Γ x a) F f = do
      top ← f inHere
      tail ← collect Γ (λ k → F (inThere k)) (λ k → f (inThere k))
      return (λ where
        _ (Zero ⟨ IsZero refl ⟩) → top
        _ (Suc n ⟨ IsSuc k ⟩) → tail _ (n ⟨ k ⟩))
    collect (CtxLet Γ x u a) F f = do
      top ← f inHere
      tail ← collect Γ (λ k → F (inThere k)) (λ k → f (inThere k))
      return (λ where
        _ (Zero ⟨ IsZero refl ⟩) → top
        _ (Suc n ⟨ IsSuc k ⟩) → tail _ (n ⟨ k ⟩))

  @0 certify : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
    → CtxSubst σ Γ Δ → TCM (P.Env σ Γ Δ)
  certify {σ = σ} {Γ} {Δ} cs = do
    h ← collect Γ
      (λ {w} k → P.Valid Δ (P.has (lookupSubst σ w k) (substType σ (lookupVar Γ (⟨ w ⟩ k)))))
      (λ k → CR.certify-typing (ctxSubst-apply cs k))
    return (sufficient cs (λ k → h _ k))
