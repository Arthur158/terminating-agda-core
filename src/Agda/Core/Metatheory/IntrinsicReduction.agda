{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfDef; MkWfFunDef; MkWfAxiomDef)
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvalC-det)
import Agda.Core.Metatheory.IntrinsicChecker as IC
import Agda.Core.Metatheory.CheckedReduction as SR

module Agda.Core.Metatheory.IntrinsicReduction
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

-- Inspect the declaration proof itself. Checking TyDef alone would
-- inspect the declared type but never visit a function's body.
@0 Declaration : ∀ {f : NameIn defScope} → WfDef f → Set
Declaration (MkWfFunDef _ _ _ wf body) = Certified wf × Certified body
Declaration (MkWfAxiomDef _ _ wf) = Certified wf

@0 declaration : ∀ {f : NameIn defScope} → Nat → (wf : WfDef f) → TCM (Declaration wf)
declaration n (MkWfFunDef _ _ _ wf body) = do
  h ← IC.certify n wf
  k ← IC.certify n body
  return (h , k)
declaration n (MkWfAxiomDef _ _ wf) = IC.certify n wf

record Preserved (u : Term mempty) (a : Type mempty) : Set where
  constructor preserved
  field
    trace : SR.Preserved u a
  open SR.Preserved trace public
  field
    @0 source-tree : Certified original
    @0 value-tree : Certified typed-value

  @0 intrinsic-source : CtxEmpty ⊢ⁱ u ∶ a
  intrinsic-source = original , source-tree

  @0 intrinsic-reduction : ∀ {v} → EvalC u v → CtxEmpty ⊢ⁱ v ∶ a
  intrinsic-reduction ev = transport (λ z → CtxEmpty ⊢ⁱ z ∶ a)
    (EvalC-det runs ev) (typed-value , value-tree)

@0 lift-trace : ∀ {u : Term mempty} {a : Type mempty} → Nat → SR.Preserved u a → TCM (Preserved u a)
lift-trace n p = do
  t ← IC.certify n (SR.Preserved.original p)
  v ← IC.certify n (SR.Preserved.typed-value p)
  return (preserved p t v)

@0 depth : Fuel → Nat
depth None = zero
depth (More {{fl}}) = suc (depth fl)

-- Collect evidence for every definition, including declarations not
-- visited by the selected evaluation trace.
opaque
  unfolding ScopeThings
  @0 collect : ∀ {@0 α : Scope Name} (r : Singleton α) (F : NameIn α → Set)
    → ((x : NameIn α) → TCM (F x)) → TCM ((x : NameIn α) → F x)
  collect ([] ⟨ refl ⟩) F check = return (λ where (⟨ _ ⟩ (_ ⟨ () ⟩)) )
  collect ((Erased w ∷ ws) ⟨ refl ⟩) F check = do
    top ← check (⟨ w ⟩ inHere)
    rest ← collect (ws ⟨ refl ⟩) (λ x → F (⟨ proj₁ x ⟩ inThere (proj₂ x)))
      (λ x → check (⟨ proj₁ x ⟩ inThere (proj₂ x)))
    return (λ where
      (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) → top
      (⟨ y ⟩ (Suc n ⟨ IsSuc k ⟩)) → rest (⟨ y ⟩ (n ⟨ k ⟩)))

@0 AllDefinitions : ((f : NameIn defScope) → WfDef f) → Set
AllDefinitions wf = (f : NameIn defScope) → Declaration (wf f)

@0 declarations : (r : Singleton defScope) (n : Nat)
  (wf : (f : NameIn defScope) → WfDef f) → TCM (AllDefinitions wf)
declarations r n wf = collect r (λ f → Declaration (wf f)) (λ f → declaration n (wf f))

@0 validate-def : Singleton defScope → (wf : (f : NameIn defScope) → WfDef f)
  → Fuel → (f : NameIn defScope)
  → TCM (AllDefinitions wf × Preserved (TDef f) (getType sig f))
validate-def r wf fl f = do
  decl ← declarations r (depth fl) wf
  trace ← SR.validate-def wf fl f
  p ← lift-trace (depth fl) trace
  return (decl , p)
