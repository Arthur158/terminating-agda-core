{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; embed)
import Agda.Core.Checkers.ScopeCheck as SC

import Agda.Core.Metatheory.ScopedSignatureExtension as ScopeMap

module Agda.Core.Metatheory.GlobalDeclarations
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  variable
    @0 α : Scope Name


open ScopeMap p ds rs

import Agda.Core.Metatheory.GlobalSubstitution as Sub
open Sub p ds rs

opaque
  unfolding term tel images ScopeThings RScope extScope
  @0 extend : ∀ {@0 β r} (σ : Subst {{src}} β α) (us : TermS {{src}} α r) →
    images (extSubst {{src}} σ us) ≡ extSubst {{dst}} (images σ) (args us)
  extend σ TSNil = refl
  extend σ (TSCons u us) = extend (SCons σ u) us

  @0 tail-type : ∀ {@0 x r} (s : Singleton α) (u : Term {{src}} α)
    (Δ : Telescope {{src}} (α ▸ x) r) →
    tel (substTelescope {{src}} (SCons (idSubst {{src}} s) u) Δ) ≡
      substTelescope {{dst}} (SCons (idSubst {{dst}} s) (term u)) (tel Δ)
  tail-type s u Δ rewrite commute-tel (SCons (idSubst {{src}} s) u) Δ
    | renaming-images s subRefl = refl

  @0 instantiate : ∀ {@0 β r} (σ : Subst {{src}} β α)
    {Δ : Telescope {{src}} β r} {Δ′ : Telescope {{dst}} β r} →
    tel Δ ≡ Δ′ →
    tel (substTelescope {{src}} σ Δ) ≡ substTelescope {{dst}} (images σ) Δ′
  instantiate σ {Δ} refl = commute-tel σ Δ

  @0 fields : ∀ {@0 r t} (us : TermS {{src}} α r)
    {Δ : Telescope {{src}} (mempty ◂▸ r) t} {Δ′ : Telescope {{dst}} (mempty ◂▸ r) t} →
    tel Δ ≡ Δ′ →
    tel (substTelescope {{src}} (extSubst {{src}} SNil us) Δ) ≡
      substTelescope {{dst}} (extSubst {{dst}} SNil (args us)) Δ′
  fields us {Δ} refl rewrite commute-tel (extSubst {{src}} SNil us) Δ | extend SNil us = refl

  @0 result-sort : ∀ {@0 r} (us : TermS {{src}} α r)
    {s : Sort {{src}} (mempty ◂▸ r)} {s′ : Sort {{dst}} (mempty ◂▸ r)} →
    kind s ≡ s′ →
    kind (substSort {{src}} (extSubst {{src}} SNil us) s) ≡
      substSort {{dst}} (extSubst {{dst}} SNil (args us)) s′
  result-sort us {s} refl rewrite commute-kind (extSubst {{src}} SNil us) s | extend SNil us = refl

  @0 indices : ∀ {@0 r t i} (ps : TermS {{src}} α r) (us : TermS {{src}} α t)
    {vs : TermS {{src}} (mempty ◂▸ r ◂▸ t) i} {vs′ : TermS {{dst}} (mempty ◂▸ r ◂▸ t) i} →
    args vs ≡ vs′ →
    args (substTermS {{src}} (extSubst {{src}} (extSubst {{src}} SNil ps) us) vs) ≡
      substTermS {{dst}} (extSubst {{dst}} (extSubst {{dst}} SNil (args ps)) (args us)) vs′
  indices ps us {vs} refl
    rewrite commute-args (extSubst {{src}} (extSubst {{src}} SNil ps) us) vs
          | extend (extSubst {{src}} SNil ps) us | extend SNil ps = refl

module Tables (@0 old : Signature {{src}}) (@0 new : Signature {{dst}}) where
  -- Only fields consulted by the typing rule need to agree.
  @0 Data : NameData → Set
  Data d = let a = sigData {{src}} old d; b = sigData {{dst}} new d in
    (kind (dataSort {{src}} a) ≡ dataSort {{dst}} b) ×
    ((tel (dataParTel {{src}} a) ≡ dataParTel {{dst}} b) ×
     (tel (dataIxTel {{src}} a) ≡ dataIxTel {{dst}} b))

  @0 Con : (d : NameData) → NameDataCon d → Set
  Con d c = let a = sigCons {{src}} old d c; b = sigCons {{dst}} new d c in
    (kind (dataSort {{src}} (sigData {{src}} old d)) ≡ dataSort {{dst}} (sigData {{dst}} new d)) ×
    ((tel (conIndTel {{src}} a) ≡ conIndTel {{dst}} b) ×
     (args (conIx {{src}} a) ≡ conIx {{dst}} b))

  @0 Rec : NameRec → Set
  Rec r = let a = sigRecs {{src}} old r; b = sigRecs {{dst}} new r in
    (kind (recSort {{src}} a) ≡ recSort {{dst}} b) ×
    (tel (recParTel {{src}} a) ≡ recParTel {{dst}} b)

  @0 RecCon : NameRec → Set
  RecCon r = let a = sigRecs {{src}} old r; b = sigRecs {{dst}} new r in
    (kind (recSort {{src}} a) ≡ recSort {{dst}} b) ×
    (tel (recConArgTel {{src}} a) ≡ recConArgTel {{dst}} b)

opaque
  unfolding term tel ScopeThings RScope etaProjTermS lookupNameRinTel

  @0 eta : ∀ {@0 r} (s : Singleton r) (f : NameInR r → Term {{src}} α) →
    args (etaProjTermS {{src}} s f) ≡ etaProjTermS {{dst}} s (λ i → term (f i))
  eta (sing []) f = refl
  eta (sing (Erased x ∷ xs′)) f =
    cong (TSCons {{dst}} (term (f (⟨ x ⟩ inRHere))))
      (eta (sing xs′) (λ where (⟨ y ⟩ i) → f (⟨ y ⟩ inRThere i)))

  @0 field-type : ∀ {@0 r} (s : Singleton α) (us : TermS {{src}} α r)
    (Δ : Telescope {{src}} α r) (i : NameInR r) →
    ty (lookupNameRinTel {{src}} s us Δ i) ≡
      lookupNameRinTel {{dst}} s (args us) (tel Δ) i
  field-type s TSNil EmptyTel (⟨ _ ⟩ (_ ⟨ () ⟩))
  field-type s (TSCons u us) (ExtendTel q x a Δ) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩))
    rewrite top-ty s u (weakenType {{src}} (subBindDrop {y = x} subRefl) a)
          | wk-ty (subBindDrop {y = x} subRefl) a = refl
  field-type s (TSCons u us) (ExtendTel q x a Δ) (⟨ y ⟩ (Suc (Zero) ⟨ IsSucR (IsZeroR refl) ⟩))
    rewrite top-ty s u (lookupNameRinTel {{src}} (singBind s)
      (weakenTermS {{src}} (subBindDrop {y = x} subRefl) us) Δ (⟨ y ⟩ (Zero ⟨ IsZeroR refl ⟩)))
          | field-type (singBind s) (weakenTermS {{src}} (subBindDrop {y = x} subRefl) us) Δ (⟨ y ⟩ (Zero ⟨ IsZeroR refl ⟩))
          | wk-args (subBindDrop {y = x} subRefl) us = refl
  field-type s (TSCons u us) (ExtendTel q x a Δ) (⟨ y ⟩ (Suc (Suc n) ⟨ IsSucR (IsSucR j) ⟩))
    rewrite top-ty s u (lookupNameRinTel {{src}} (singBind s)
      (weakenTermS {{src}} (subBindDrop {y = x} subRefl) us) Δ (⟨ y ⟩ (Suc n ⟨ IsSucR j ⟩)))
          | field-type (singBind s) (weakenTermS {{src}} (subBindDrop {y = x} subRefl) us) Δ (⟨ y ⟩ (Suc n ⟨ IsSucR j ⟩))
          | wk-args (subBindDrop {y = x} subRefl) us = refl
