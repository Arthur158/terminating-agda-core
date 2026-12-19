{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction using (subst-instDataParTel; subst-instRecParTel; subst-instConIndTel; subst-instRecConArgTel; subst-dataConstructorType; subst-recordConstructorType)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (coerce-subBindDrop)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl)
open import Agda.Core.Metatheory.IntrinsicLets using (Env; Stable; empty)
open import Agda.Core.Metatheory.IntrinsicSpines
open import Agda.Core.Metatheory.IntrinsicInversion using (Spine; data-intro; record-intro)
open import Agda.Core.Metatheory.IntrinsicUniverses using (Kind; sort-formed)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.IntrinsicConstructors
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β γ : Scope Name
  @0 r s : RScope Name

opaque
  unfolding ScopeThings RScope extScope subExtScope
  -- Substituting fields into a weakened index telescope leaves only
  -- the original parameter substitution. The telescope can depend on
  -- those parameters and each index can depend on all preceding ones.
  @0 prefix : (p : α ⊆ β) (σ : β ⇒ γ) (us : TermS γ r) (ds : Singleton r) →
    ∀ (@0 w) (k : w ∈ α) →
    lookupSubst (extSubst σ us) w (coerce (subExtScope ds p) k) ≡ lookupSubst σ w (coerce p k)
  prefix p σ TSNil ([] ⟨ refl ⟩) w k = refl
  prefix p σ (TSCons {x = x} t ts) ((Erased .x ∷ xs) ⟨ refl ⟩) w k =
    trans (prefix (subBindDrop {y = x} p) (σ ▹ x ↦ t) ts (xs ⟨ refl ⟩) w k)
      (trans (cong (lookupSubst (σ ▹ x ↦ t) w) (coerce-subBindDrop {y = x} p k))
        (lookupSubst-cons-there-c {y = x} σ t w (coerce p k)))

  @0 cancel : (p : α ⊆ β) (σ : β ⇒ γ) (τ : α ⇒ γ) →
    (∀ (@0 w) (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k) →
    (tel : Telescope α r) → substTelescope σ (weakenTel p tel) ≡ substTelescope τ tel
  cancel p σ τ h EmptyTel = refl
  cancel p σ τ h (ExtendTel q x a tel) =
    cong₂ (ExtendTel q x) (substType-weaken-gen {p = p} {σ} {τ} h a)
      (cancel (subBindKeep p) (liftBindSubst σ) (liftBindSubst τ)
        (lift-compSub-agree {y = x} {p} {σ} {τ} h) tel)

  @0 drop-fields : (σ : α ⇒ β) (us : TermS β r) (ds : Singleton r) (tel : Telescope α s) →
    substTelescope (extSubst σ us) (weakenTel (subExtScope ds subRefl) tel) ≡ substTelescope σ tel
  drop-fields σ us ds = cancel (subExtScope ds subRefl) (extSubst σ us) σ
    (λ w k → trans (prefix subRefl σ us ds w k) (cong (lookupSubst σ w) (coerce-subRefl k)))

@0 StableKind : Context α → Sort α → Set
StableKind {α} Γ k = ∀ {@0 β} {Δ : Context β} {σ : α ⇒ β} →
  Env σ Γ Δ → Kind Δ (substSort σ k)

-- These obligations live in the declaration contexts, independently
-- of future uses, just like the signature's raw constructor rule.
@0 Indices : ∀ {d : NameData} → NameDataCon d → Set
Indices {d} c =
  let dt = sigData sig d
      con = sigCons sig d c
  in Ready (addContextTel (addContextTel CtxEmpty (dataParTel dt)) (conIndTel con))
       (conIx con) (weakenTel (subExtScope (singTel (conIndTel con)) subRefl) (dataIxTel dt))

@0 indices : ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
  {ps : TermS α (dataParScope d)} {us : TermS α (dataFieldScope c)} →
  Indices c → Spine Γ ps (instDataParTel (sigData sig d)) →
  Spine Γ us (instConIndTel (sigCons sig d c) ps) →
  Spine Γ (instConIx (sigCons sig d c) ps us) (instDataIxTel (sigData sig d) ps)
indices {Γ = Γ} {d} {c} {ps} {us} ready pars args =
  let dt = sigData sig d
      con = sigCons sig d c
      base = instantiate {Γ = CtxEmpty} {Γ} {SNil} {ps} {dataParTel dt} empty pars
      full = instantiate {Γ = addContextTel CtxEmpty (dataParTel dt)} {Γ} {extSubst SNil ps}
        {us} {conIndTel con} base args
  in transport (Spine Γ (instConIx con ps us))
       (drop-fields (extSubst SNil ps) us (singTel (conIndTel con)) (dataIxTel dt))
       (transport-spine {Γ = addContextTel (addContextTel CtxEmpty (dataParTel dt)) (conIndTel con)}
         {Γ} {extSubst (extSubst SNil ps) us} full ready)

@0 DataKind : NameData → Set
DataKind d = StableKind (addContextTel CtxEmpty (dataParTel (sigData sig d))) (dataSort (sigData sig d))

@0 RecordKind : NameRec → Set
RecordKind r = StableKind (addContextTel CtxEmpty (recParTel (sigRecs sig r))) (recSort (sigRecs sig r))

-- Reconstruct the type derivation, including its recursive evidence.
@0 datatype : ∀ {Γ : Context α} {d : NameData}
  {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)} →
  DataKind d → Spine Γ ps (instDataParTel (sigData sig d)) →
  Spine Γ ix (instDataIxTel (sigData sig d) ps) →
  Γ ⊢ⁱ TData d ps ix ∶ sortType (instDataSort (sigData sig d) ps)
datatype {Γ = Γ} {d} {ps} {ix} k pars@(p , n , hp) (i , m , hi) with H.merge n m
... | j , l , r =
  let base = instantiate {Γ = CtxEmpty} {Γ} {SNil} {ps} {dataParTel (sigData sig d)} empty pars
      wf = sort-formed {Γ = Γ} {s = instDataSort (sigData sig d) ps}
        (k {Δ = Γ} {extSubst SNil ps} base)
      t = TyData {d = d} {pars = ps} {ixs = ix} p i
  in t , attach t wf j (H.fields l p hp , H.fields r i hi)

@0 record-type : ∀ {Γ : Context α} {rn : NameRec} {ps : TermS α (recParScope rn)} →
  RecordKind rn → Spine Γ ps (instRecParTel (sigRecs sig rn)) →
  Γ ⊢ⁱ TRec rn ps ∶ sortType (instRecSort (sigRecs sig rn) ps)
record-type {Γ = Γ} {rn} {ps} k pars@(p , n , hp) =
  let base = instantiate {Γ = CtxEmpty} {Γ} {SNil} {ps} {recParTel (sigRecs sig rn)} empty pars
      wf = sort-formed {Γ = Γ} {s = instRecSort (sigRecs sig rn) ps}
        (k {Δ = Γ} {extSubst SNil ps} base)
      t = TyRec {rn = rn} {pars = ps} p
  in t , attach t wf n hp

@0 construct : ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
  {ps : TermS α (dataParScope d)} {us : TermS α (dataFieldScope c)} →
  DataKind d → Indices c → Spine Γ ps (instDataParTel (sigData sig d)) →
  Spine Γ us (instConIndTel (sigCons sig d c) ps) →
  Γ ⊢ⁱ TDataCon c us ∶ dataConstructorType (sigData sig d) (sigCons sig d c) ps us
construct {Γ = Γ} {d} {c} {ps} {us} k ix pars args =
  let is = indices {Γ = Γ} {d} {c} {ps} {us} ix pars args
      (t , n , h) = datatype {Γ = Γ} {d} {ps} {instConIx (sigCons sig d c) ps us} k pars is
  in data-intro {d = d} {c} {us} {Γ} {ps} pars args (n , t , h)

@0 build-record : ∀ {Γ : Context α} {rn : NameRec} {ps : TermS α (recParScope rn)}
  {us : TermS α (recFieldScope rn)} → RecordKind rn →
  Spine Γ ps (instRecParTel (sigRecs sig rn)) →
  Spine Γ us (instRecConArgTel (sigRecs sig rn) ps) →
  Γ ⊢ⁱ TRecCon rn us ∶ recordConstructorType (sigRecs sig rn) ps
build-record {Γ = Γ} {rn} {ps} {us} k pars args =
  let (t , n , h) = record-type {Γ = Γ} {rn} {ps} k pars
  in record-intro {r = rn} {us} {Γ} {ps} pars args (n , t , h)

-- A whole constructor is stable as soon as its parameters and fields
-- are pointwise stable. No result-type formation premise is needed.
@0 stable-data : ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
  {ps : TermS α (dataParScope d)} {us : TermS α (dataFieldScope c)} →
  DataKind d → Indices c → Ready Γ ps (instDataParTel (sigData sig d)) →
  Ready Γ us (instConIndTel (sigCons sig d c) ps) →
  Stable Γ (TDataCon c us) (dataConstructorType (sigData sig d) (sigCons sig d c) ps us)
stable-data {Γ = Γ} {d} {c} {ps} {us} k ix pars args {σ = σ} {Δ} e =
  let dt = sigData sig d
      con = sigCons sig d c
      p = transport (Spine Δ (substTermS σ ps)) (subst-instDataParTel σ dt)
        (transport-spine {Γ = Γ} {Δ} {σ} e pars)
      a = transport (Spine Δ (substTermS σ us)) (subst-instConIndTel σ con ps)
        (transport-spine {Γ = Γ} {Δ} {σ} e args)
  in transport (λ b → Δ ⊢ⁱ TDataCon c (substTermS σ us) ∶ b)
       (sym (subst-dataConstructorType σ dt con ps us))
       (construct {Γ = Δ} {d} {c} {substTermS σ ps} {substTermS σ us} k ix p a)

@0 stable-record : ∀ {Γ : Context α} {rn : NameRec} {ps : TermS α (recParScope rn)}
  {us : TermS α (recFieldScope rn)} → RecordKind rn →
  Ready Γ ps (instRecParTel (sigRecs sig rn)) →
  Ready Γ us (instRecConArgTel (sigRecs sig rn) ps) →
  Stable Γ (TRecCon rn us) (recordConstructorType (sigRecs sig rn) ps)
stable-record {Γ = Γ} {rn} {ps} {us} k pars args {σ = σ} {Δ} e =
  let rt = sigRecs sig rn
      p = transport (Spine Δ (substTermS σ ps)) (subst-instRecParTel σ rt)
        (transport-spine {Γ = Γ} {Δ} {σ} e pars)
      a = transport (Spine Δ (substTermS σ us)) (subst-instRecConArgTel σ rt ps)
        (transport-spine {Γ = Γ} {Δ} {σ} e args)
  in transport (λ b → Δ ⊢ⁱ TRecCon rn (substTermS σ us) ∶ b)
       (sym (subst-recordConstructorType σ rt ps))
       (build-record {Γ = Δ} {rn} {substTermS σ ps} {substTermS σ us} k p a)
