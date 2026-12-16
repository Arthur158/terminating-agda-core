{-# OPTIONS --erasure #-}

-- Transport along an actual field list. The two telescopes are
-- instantiated independently with the same preceding runtime fields.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.Assumptions using (ConvTelEq; CTENil; CTECons; castTyTermS)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (DirectTyS)
open import Agda.Core.Metatheory.CoreSubjectReduction using (SubstDirectTyS)
import Agda.Core.Metatheory.DependentTransport as DT
import Agda.Core.Metatheory.SubstitutionCongruence as SCG

module Agda.Core.Metatheory.FieldTransport
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 r : RScope Name
  @0 Γ : Context α
  @0 us : TermS α r
  @0 t t' : Telescope α r

data Aligned (Γ : Context α) : ∀ {@0 r} → TermS α r → Telescope α r → Telescope α r → Set where
  empty : Aligned Γ TSNil EmptyTel EmptyTel
  step : ∀ {@0 x} {q : Qty} {u : Term α} {us : TermS α r}
    {a b : Type α} {l k : Telescope (α ▸ x) r}
    → DT.Bridge Γ a b
    → Aligned Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) l)
                   (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) k)
    → Aligned Γ (TSCons u us) (ExtendTel q x a l) (ExtendTel q x b k)

@0 forget : Aligned Γ us t t' → ConvTelEq Γ us t t'
forget empty = CTENil
forget (step p ps) = CTECons (DT.conversion p) (forget ps)

@0 direct : (p : Aligned Γ us t t') (ts : Γ ⊢ˢ us ∶ t) → DirectTyS ts
  → DirectTyS (castTyTermS (forget p) ts)
direct empty TyNil _ = tt
direct (step p ps) (TyCons t ts) (d , ds) = d , direct ps ts ds

@0 stable : (p : Aligned Γ us t t') (ts : Γ ⊢ˢ us ∶ t) → SubstDirectTyS ts
  → SubstDirectTyS (castTyTermS (forget p) ts)
stable empty TyNil _ = tt
stable (step p ps) (TyCons t ts) (d , ds) = (d , DT.after p) , stable ps ts ds

opaque
  unfolding RScope
  @0 align : (ctx : Context α) (us : TermS α r) (l k : Telescope α r)
    → TCM (Aligned ctx us l k)
  align ctx TSNil EmptyTel EmptyTel = return empty
  align ctx (TSCons u us) (ExtendTel q x a l) (ExtendTel q' _ b k) with decQty q q'
  ... | False ⟨ _ ⟩ = tcError "Constructor field quantities differ"
  ... | True ⟨ refl ⟩ = do
    p ← DT.bridge ctx a b
    let θ = idSubst (singScope ctx) ▹ x ↦ u
    ps ← align ctx us (substTelescope θ l) (substTelescope θ k)
    return (step p ps)

@0 by-parameters : ∀ {d : NameData} (c : NameDataCon d)
  {Γ : Context α} {ps : TermS α (dataParScope d)} {args : TermS α (dataFieldScope c)}
  (qs : TermS α (dataParScope d))
  → Γ ⊢ˢ args ∶ instConIndTel (sigCons sig d c) ps
  → TCM (Γ ⊢ˢ args ∶ instConIndTel (sigCons sig d c) qs)
by-parameters {d = d} c {Γ} {ps} {args} qs ts with SCG.derive-fields (conIndTel (sigCons sig d c))
... | Nothing = tcError "Unsupported constructor field family"
... | Just shape = do
  js ← SCG.compare-args Γ ps qs (instDataParTel (sigData sig d))
  return (castTyTermS (SCG.forget (SCG.constructor-fields {d = d} c shape js args)) ts)

@0 fields : ∀ {d : NameData} {c : NameDataCon d} {args : TermS α (dataFieldScope c)}
  {Γ : Context α} {a} (pars : TermS α (dataParScope d))
  → Γ ⊢ TDataCon {d = d} c args ∶ a
  → TCM (Γ ⊢ˢ args ∶ instConIndTel (sigCons sig d c) pars)
fields pars (TyConv t _) = fields pars t
fields {d = d} {c} {args} {Γ} pars (TyDataCon {pars = original} ts) =
  tryTCM (by-parameters {d = d} c {ps = original} pars ts) (do
    let con = sigCons sig d c
    p ← align Γ args (instConIndTel con original) (instConIndTel con pars)
    return (castTyTermS (forget p) ts))
