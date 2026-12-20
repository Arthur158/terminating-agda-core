{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.Metatheory.DependentTransport using (same-type)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-comp; substType-comp)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (substType-SNil-id; subst-instConIndTel; subst-dataConstructorType; substTel-substTop)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon)
import Agda.Core.Metatheory.CheckedReduction as SR

module Agda.Core.Metatheory.FoldUpdate {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  open module @0 G = Globals globals
  @0 ε : Scope Name
  ε = mempty

@0 γ : Scope Name
γ = (ε ▸ "seed") ▸ "head"

@0 seed item : Term γ
seed = TVar (⟨ "seed" ⟩ (inThere inHere))
item = TVar (⟨ "head" ⟩ inHere)

@0 env : ∀ {@0 α} → Term α → Term α → Subst γ α
env n m = (SNil ▹ "seed" ↦ n) ▹ "head" ↦ m

@0 apply : ∀ {@0 α} → Term γ → Term α → Term α → Term α
apply t n m = substTerm (env n m) t

@0 stable : ∀ t {@0 α} (σ : Subst α ε) n m →
  substTerm σ (apply t n m) ≡ apply t (substTerm σ n) (substTerm σ m)
stable t σ n m = substTerm-comp (env n m) σ t

-- Project a candidate into a two-variable scope. The caller still checks
-- exact reconstruction of the whole recursive arm after this projection.
mutual
  @0 read : ∀ {@0 α} → Term α → Term α → Term α → Maybe (Term γ)
  read n m v@(TVar _) with synEqTerm v n
  ... | Just _ = Just seed
  ... | Nothing with synEqTerm v m
  ...   | Just _ = Just item
  ...   | Nothing = Nothing
  read n m (TDataCon {d = d} c us) = TDataCon {d = d} c <$> read-fields n m us
  read _ _ _ = Nothing

  @0 read-fields : ∀ {@0 α r} → Term α → Term α → TermS α r → Maybe (TermS γ r)
  read-fields _ _ TSNil = Just TSNil
  read-fields n m (TSCons v vs) = do
    u ← read n m v
    us ← read-fields n m vs
    Just (TSCons u us)

@0 closed : ∀ (σ : Subst γ ε) A → substType σ (substType SNil A) ≡ A
closed σ A = trans (substType-comp SNil σ A) (substType-SNil-id A)

module Check (A H : Type ε) where
  -- Type every closed instance, without requiring weakening evidence for
  -- either argument. Later fields see the previously substituted fields.
  @0 Valid : Term γ → Type γ → Set
  Valid t a = ∀ {n m} → CtxEmpty ⊢ n ∶ A → CtxEmpty ⊢ m ∶ H →
    CtxEmpty ⊢ apply t n m ∶ substType (env n m) a

  @0 Fields : ∀ {@0 r} → TermS γ r → Telescope γ r → Set
  Fields us tel = ∀ {n m} → CtxEmpty ⊢ n ∶ A → CtxEmpty ⊢ m ∶ H →
    CtxEmpty ⊢ˢ substTermS (env n m) us ∶ substTelescope (env n m) tel

  opaque
    unfolding ScopeThings RScope
    @0 var : (v : Term γ) (a : Type γ) → Maybe (Valid v a)
    var v a with synEqTerm v seed
    ... | Just (Erased refl) = do
      Erased refl ← same-type a (substType SNil A)
      Just (λ {n} {m} p q → transport (λ B → CtxEmpty ⊢ n ∶ B) (sym (closed (env n m) A)) p)
    ... | Nothing = do
      Erased refl ← synEqTerm v item
      Erased refl ← same-type a (substType SNil H)
      Just (λ {n} {m} p q → transport (λ B → CtxEmpty ⊢ m ∶ B) (sym (closed (env n m) H)) q)

    @0 no-pars : ∀ r → Maybe (TermS γ r)
    no-pars [] = Just TSNil
    no-pars _ = Nothing

    mutual
      @0 check : (t : Term γ) (a : Type γ) → Maybe (Valid t a)
      check v@(TVar _) a = var v a
      check (TDataCon {d = d} c us) a = do
        pars ← no-pars (dataParScope d)
        let dt = sigData sig d
            con = sigCons sig d c
        Erased refl ← same-type a (dataConstructorType dt con pars us)
        valid ← fields us (instConIndTel con pars)
        Just (λ {n} {m} p q →
          let σ = env n m
          in transport (λ B → CtxEmpty ⊢ TDataCon c (substTermS σ us) ∶ B)
            (sym (subst-dataConstructorType σ dt con pars us))
            (TyDataCon (transport (λ tel → CtxEmpty ⊢ˢ _ ∶ tel)
              (subst-instConIndTel σ con pars) (valid p q))))
      check _ _ = Nothing

      @0 fields : ∀ {@0 r} (us : TermS γ r) (tel : Telescope γ r) → Maybe (Fields us tel)
      fields TSNil EmptyTel = Just (λ _ _ → TyNil)
      fields (TSCons u us) (ExtendTel _ x a tel) = do
        p ← check u a
        q ← fields us (substTelescope (idSubst (sing γ) ▹ x ↦ u) tel)
        Just (λ {n} {m} h k → TyCons (p h k)
          (transport (λ tel' → CtxEmpty ⊢ˢ _ ∶ tel')
            (substTel-substTop {x = x} (env n m) (sing γ) (singScope CtxEmpty) u tel)
            (q h k)))

  module Evidence (E : Term ε → Set) (@0 typed : ∀ {m} → E m → CtxEmpty ⊢ m ∶ H)
      (@0 selected : Maybe (∀ {m} → E m → SR.Preserved m A)) where
    @0 Keeps : Term γ → Set
    Keeps t = ∀ {n m} → SR.Preserved n A → E m → SR.Preserved (apply t n m) A

    opaque
      unfolding ScopeThings RScope
      @0 compile : (t : Term γ) → Maybe (Keeps t)
      compile v@(TVar _) with synEqTerm v seed
      ... | Just (Erased refl) = Just (λ p _ → p)
      ... | Nothing = do
        Erased refl ← synEqTerm v item
        keep ← selected
        Just (λ {n} {m} _ h → keep {m} h)
      compile t@(TDataCon c us) = do
        valid ← check t (substType SNil A)
        Just (λ {n} {m} p h →
          let u = transport (λ B → CtxEmpty ⊢ apply t n m ∶ B) (closed (env n m) A)
                    (valid (SR.Preserved.original p) (typed h))
          in SR.certified (SR.Preserved.formation p) u _ EvCDataCon u)
      compile _ = Nothing
