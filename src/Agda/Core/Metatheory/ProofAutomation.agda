{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CoreTypingMetatheory using (DirectTy; DirectTyS; CtxWk; TyTerm-wk)
open import Agda.Core.Metatheory.CoreSubjectReduction using (CtxSubst)
open import Agda.Core.Metatheory.LocalSubstitution using (NeedsTerm)
open import Agda.Core.Metatheory.SubstitutionImages using (Fits; realize; Image; image; align; stable-image)
import Agda.Core.Metatheory.WeakeningImages as W

module Agda.Core.Metatheory.ProofAutomation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where
open import Agda.Core.Metatheory.LocalEvidence public

private open module @0 G = Globals globals
private variable
  @0 α β : Scope Name

@0 given : ∀ {Γ : Context α} {u a} (d : Γ ⊢ u ∶ a) →
  {{@0 h : Build (DirectTy d)}} → Image Γ u a
given d {{supply h}} = image d h

instance
  -- DirectTy uses non-dependent Σ, while NeedsTerm uses ×.
  @0 conjunction : ∀ {A B : Set} → {{@0 l : Build A}} → {{@0 r : Build B}} →
    Build (Σ A (λ _ → B))
  conjunction {{supply l}} {{supply r}} = supply (l , r)

  @0 lookup-image : ∀ {Γ : Context α} {x a} →
    {{@0 h : Build (lookupVar Γ x ≡ a)}} → Build (Image Γ (TVar x) a)
  lookup-image {{supply p}} = supply (align refl p (image TyTVar tt))

  @0 levels : ∀ {Γ : Context α} → Build (Image Γ TLevel (sortType levelSort))
  levels = supply (image TyLevel tt)

  @0 zero-level : ∀ {Γ : Context α} → Build (Image Γ TLZero levelType)
  zero-level = supply (image TyLZero tt)

  @0 direct-stability : ∀ {Γ : Context α} {u a} →
    {{@0 i : Build (Image Γ u a)}} → Build (W.Stable Γ u a)
  direct-stability {{supply i}} = supply (stable-image i)
  {-# OVERLAPPABLE direct-stability #-}

  @0 environment : ∀ {Γ Δ} {σ : α ⇒ β} →
    {{@0 h : Build (Fits Δ Γ σ)}} → Build (CtxSubst σ Γ Δ)
  environment {Γ = Γ} {Δ} {σ} {{supply h}} = supply (realize Δ Γ σ h)

@0 instantiate : (Δ : Context β) (σ : α ⇒ β) {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → {{@0 cs : Build (CtxSubst σ Γ Δ)}} →
  {{@0 h : Build (NeedsTerm σ Δ d)}} → Δ ⊢ substTerm σ u ∶ substType σ a
instantiate Δ σ d {{supply cs}} {{h}} = substitute cs d {{h}}

@0 weaken-typing : ∀ {p : α ⊆ β} {Γ Δ u a} → CtxWk p Γ Δ → (d : Γ ⊢ u ∶ a) →
  {{@0 h : Build (DirectTy d)}} → Δ ⊢ weakenTerm p u ∶ weakenType p a
weaken-typing cw d {{supply h}} = TyTerm-wk cw d h

-- Consume a dependent telescope in declaration order. Each field
-- specializes the types of all subsequent fields.
record Fields (Γ : Context α) {@0 r : RScope Name} (us : TermS α r)
              (tel : Telescope α r) : Set where
  constructor fields
  field
    @0 typing : Γ ⊢ˢ us ∶ tel
    @0 direct : DirectTyS typing

instance
  @0 empty-fields : ∀ {Γ : Context α} → Build (Fields Γ TSNil EmptyTel)
  empty-fields = supply (fields TyNil tt)

  @0 more-fields : ∀ {Γ : Context α} {@0 r : RScope Name} {@0 x : Name}
    {q u a} {us : TermS α r} {tel : Telescope (α ▸ x) r} →
    {{@0 i : Build (Image Γ u a)}} →
    {{@0 rest : Build (Fields Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel))}} →
    Build (Fields Γ (TSCons u us) (ExtendTel q x a tel))
  more-fields {{supply (image t dt)}} {{supply (fields ts ds)}} =
    supply (fields (TyCons t ts) (dt , ds))

@0 construct : (Γ : Context α) {d : NameData} (c : NameDataCon d)
  (pars : TermS α (dataParScope d)) (us : TermS α (dataFieldScope c)) →
  {{@0 fs : Build (Fields Γ us (instConIndTel (sigCons sig d c) pars))}} →
  Image Γ (TDataCon c us) (dataConstructorType (sigData sig d) (sigCons sig d c) pars us)
construct Γ c pars us {{supply (fields ts ds)}} = image (TyDataCon {pars = pars} ts) ds
