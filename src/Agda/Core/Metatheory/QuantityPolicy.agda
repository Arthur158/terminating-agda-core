{-# OPTIONS --erasure #-}

-- A concrete erasure policy independent of conversion. Classify already
-- exposed type syntax, and distinguish unused binders from relevant ones
-- by strengthening the body of a closed lambda. QELam0 still requires
-- a derivation under an erased binder. The classifier alone never
-- authorizes dropping an argument.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Metatheory.ErasureCorrectness
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-comp; substTerm-weaken-gen)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (substAfterWk; lookup-substAfterWk; substTerm-SNil-id; substTerm-empty-id)

module Agda.Core.Metatheory.QuantityPolicy
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

@0 Code : Term α → Set
Code (TData _ _ _) = ⊤
Code (TRec _ _) = ⊤
Code (TPi _ _ _ _) = ⊤
Code (TSort _) = ⊤
Code (TPrimTy _) = ⊤
Code TLevel = ⊤
Code TLZero = ⊤
Code (TLSuc _) = ⊤
Code (TLMax _ _) = ⊤
Code _ = ⊥

private
  @0 code-wk : {p : α ⊆ β} {u : Term α} → Code u → Code (weakenTerm p u)
  @0 code-sub : {σ : α ⇒ β} {u : Term α} → Code u → Code (substTerm σ u)
  @0 code-eval : ∀ {u v} → Code u → EvalC u v → Code v
  code-wk {u = TData _ _ _} _ = tt
  code-wk {u = TRec _ _} _ = tt
  code-wk {u = TPi _ _ _ _} _ = tt
  code-wk {u = TSort _} _ = tt
  code-wk {u = TPrimTy _} _ = tt
  code-wk {u = TLevel} _ = tt
  code-wk {u = TLZero} _ = tt
  code-wk {u = TLSuc _} _ = tt
  code-wk {u = TLMax _ _} _ = tt
  code-wk {u = TVar _} ()
  code-wk {u = TDef _} ()
  code-wk {u = TDataCon _ _} ()
  code-wk {u = TRecCon _ _} ()
  code-wk {u = TLam _ _} ()
  code-wk {u = TApp _ _} ()
  code-wk {u = TProj _ _} ()
  code-wk {u = TCase _ _ _ _ _} ()
  code-wk {u = TLit _} ()
  code-wk {u = TLet _ _ _} ()
  code-wk {u = TAnn _ _} ()
  code-sub {u = TData _ _ _} _ = tt
  code-sub {u = TRec _ _} _ = tt
  code-sub {u = TPi _ _ _ _} _ = tt
  code-sub {u = TSort _} _ = tt
  code-sub {u = TPrimTy _} _ = tt
  code-sub {u = TLevel} _ = tt
  code-sub {u = TLZero} _ = tt
  code-sub {u = TLSuc _} _ = tt
  code-sub {u = TLMax _ _} _ = tt
  code-sub {u = TVar _} ()
  code-sub {u = TDef _} ()
  code-sub {u = TDataCon _ _} ()
  code-sub {u = TRecCon _ _} ()
  code-sub {u = TLam _ _} ()
  code-sub {u = TApp _ _} ()
  code-sub {u = TProj _ _} ()
  code-sub {u = TCase _ _ _ _ _} ()
  code-sub {u = TLit _} ()
  code-sub {u = TLet _ _ _} ()
  code-sub {u = TAnn _ _} ()
  code-eval _ EvCData = tt
  code-eval _ EvCRec = tt
  code-eval _ EvCPi = tt
  code-eval _ EvCSort = tt
  code-eval _ EvCPrimTy = tt
  code-eval _ EvCLevel = tt
  code-eval _ EvCLZero = tt
  code-eval _ EvCLSuc = tt
  code-eval _ EvCLMax = tt
  code-eval () EvCLam
  code-eval () EvCDataCon
  code-eval () EvCRecCon
  code-eval () EvCLit
  code-eval () (EvCDefSome _ _)
  code-eval () (EvCDefNone _)
  code-eval () (EvCLet _)
  code-eval () (EvCAnn _)
  code-eval () (EvCAppBeta _ _)
  code-eval () (EvCProjRec _ _)
  code-eval () (EvCCaseBranch _ _ _)

data Drops : Term mempty → Set where
  drops : ∀ {u} {@0 x} {b : Term (mempty ▸ x)} {t}
        → EvalC u (TLam x b) → strengthenTerm (subBindDrop subRefl) b ≡ Just t → Drops u

@0 uses : ∀ {@0 x} {b : Term (mempty ▸ x)}
        → strengthenTerm (subBindDrop subRefl) b ≡ Nothing → Drops (TLam x b) → ⊥
uses eq (drops EvCLam p) with trans (sym eq) p
... | ()

private
  @0 drops-eval : ∀ {u v} → Drops u → EvalC u v → Drops v
  drops-eval (drops ev p) ev' with EvalC-det ev ev'
  ... | refl = drops EvCLam p

  @0 AllClosed : (Term mempty → Set) → Term α → Set
  AllClosed P u = ∀ (σ : _ ⇒ mempty) → P (substTerm σ u)

  @0 wk : ∀ {P} {p : α ⊆ β} {u} → AllClosed P u → AllClosed P (weakenTerm p u)
  wk {P = P} {p} {u} h σ =
    transport P (sym (substTerm-weaken-gen (lookup-substAfterWk p σ) u)) (h (substAfterWk p σ))

  @0 sub : ∀ {P} {σ : α ⇒ β} {u} → AllClosed P u → AllClosed P (substTerm σ u)
  sub {P = P} {ρ} {u} h σ =
    transport P (sym (substTerm-comp ρ σ u)) (h (composeSubst ρ σ))

@0 closed-drop : ∀ {u} → Drops u → AllClosed Drops u
closed-drop {u} p σ = transport Drops (sym (substTerm-empty-id σ u)) p

@0 policy : ErasableSpec
policy = record
  { IsErasable = Code
  ; IsQ0Fn = AllClosed Drops
  ; IsQOmegaFn = AllClosed (λ t → Drops t → ⊥)
  ; erasable-wk = code-wk
  ; erasable-subst = code-sub
  ; erasable-eval = code-eval
  ; erasable-beta = λ ()
  ; erasable-proj = λ ()
  ; erasable-case = λ ()
  ; erasable-not-lit = λ ()
  ; erasable-not-nullary = λ ()
  ; q0fn-wk = λ {p = p} {u = u} → wk {P = Drops} {p} {u}
  ; q0fn-subst = λ {σ = σ} {u = u} → sub {P = Drops} {σ} {u}
  ; q0fn-eval = λ {u = u} h ev →
      closed-drop (drops-eval (transport Drops (substTerm-SNil-id u) (h SNil)) ev)
  ; qomegafn-wk = λ {p = p} {u = u} → wk {P = λ t → Drops t → ⊥} {p} {u}
  ; qomegafn-subst = λ {σ = σ} {u = u} → sub {P = λ t → Drops t → ⊥} {σ} {u}
  ; q0-qomega-disjoint = λ h k → k SNil (h SNil)
  }
