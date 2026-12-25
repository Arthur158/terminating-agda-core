{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; embed)
import Agda.Core.Checkers.ScopeCheck as SC

import Agda.Core.Metatheory.ScopedSignatureExtension as ScopeMap

module Agda.Core.Metatheory.GlobalTermConversion
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  variable
    @0 α : Scope Name


open ScopeMap p ds rs

import Agda.Core.Rules.Conversion as C
import Agda.Core.Metatheory.GlobalLevelConversion as Levels
import Agda.Core.Metatheory.GlobalDeclarations as Decls
private module D = Decls p ds rs
import Agda.Core.Metatheory.GlobalMachine as Machine

module Lift (@0 old : Signature {{src}}) (@0 new : Signature {{dst}}) where
  module A = C {{src}} {{old}}
  module B = C {{dst}} {{new}}
  module M = Machine.Machine p ds rs old new

  module L = Levels.Lift p ds rs old new

  -- Require only the field telescopes used in constructor comparisons.
  @0 Fields : NameRec → Set
  Fields r = tel (recConArgTel {{src}} (sigRecs {{src}} old r)) ≡
                 recConArgTel {{dst}} (sigRecs {{dst}} new r)

  @0 Supported : ∀ {Γ : Context {{src}} α} {u v a} → A.ConvTerm Γ u v a → Set
  @0 Spine : ∀ {@0 r} {Γ : Context {{src}} α} {us vs : TermS {{src}} α r} {Δ} →
    A.ConvTermS Γ us vs Δ → Set
  -- Retain the old deletion witness at reflexive leaves.
  Supported {u = u} A.CRefl = u ≡ u
  Supported (A.CPropIrrel _) = ⊤
  Supported (A.CTyRed _ c) = Supported c
  Supported (A.CFunEta c) = Supported c
  Supported (A.CRecEta r _ _ cs) =
    (recEta {{dst}} (sigRecs {{dst}} new r) ≡ True) × (Fields r × Spine cs)
  Supported (A.CRedL _ c) = Supported c
  Supported (A.CRedR _ c) = Supported c
  Supported (A.CDataCon {d = d} c cs) =
    (tel (conIndTel {{src}} (sigCons {{src}} old d c)) ≡
         conIndTel {{dst}} (sigCons {{dst}} new d c)) × Spine cs
  Supported (A.CRecCon r cs) = Fields r × Spine cs
  Supported (A.CTypeTerm c) = L.Codes c
  Supported (A.CLevel l r) = L.Supported l × L.Supported r
  Supported (A.CLit _ _ _ _ _) = ⊤
  Supported {u = u} {v = v} (A.CNeu _) = u ≡ v
  Spine A.CSNil = ⊤
  Spine (A.CSCons c cs) = Supported c × Spine cs

  opaque
    unfolding term context tel ScopeThings RScope
    @0 prop : (s : Sort {{src}} α) →
      isPropSort {{src}} s ≡ isPropSort {{dst}} (kind s)
    prop (STyp _) = refl
    prop (SProp _) = refl
    prop (SSSet _) = refl
    prop (SInf _) = refl
    prop (SPropInf _) = refl
    prop (SSSetInf _) = refl

    @0 convert : M.Bodies → ∀ {Γ : Context {{src}} α} {u v a}
      (c : A.ConvTerm Γ u v a) → Supported c →
      B.ConvTerm (context Γ) (term u) (term v) (ty a)
    @0 spine : M.Bodies → ∀ {@0 r} {Γ : Context {{src}} α} {us vs : TermS {{src}} α r} {Δ}
      (cs : A.ConvTermS Γ us vs Δ) → Spine cs →
      B.ConvTermS (context Γ) (args us) (args vs) (tel Δ)
    convert h A.CRefl _ = B.CRefl
    convert h (A.CPropIrrel {s = s} e) _ = B.CPropIrrel (trans (sym (prop s)) e)
    convert h {a = El _ _} (A.CTyRed red c) i = B.CTyRed (M.preserves h red) (convert h c i)
    convert h {u = u} {v} {El _ (TPi _ x _ _)} (A.CFunEta c) i
      with convert h c i
    ... | e rewrite wk (subBindDrop {y = x} subRefl) u | wk (subBindDrop {y = x} subRefl) v =
      B.CFunEta e
    convert h {u = u} {v} (A.CRecEta r s {ps} _ cs) (e , fs , i) with spine h cs i
    ... | z rewrite D.eta s (TProj {{src}} {rn = r} u) | D.eta s (TProj {{src}} {rn = r} v)
                  | D.fields ps fs = B.CRecEta r s e z
    convert h (A.CRedL red c) i = B.CRedL (M.preserves h red) (convert h c i)
    convert h (A.CRedR red c) i = B.CRedR (M.preserves h red) (convert h c i)
    convert h (A.CDataCon {d = d} c {ps} cs) (fs , i) =
      B.CDataCon {d = d} c (subst0 (B.ConvTermS _ _ _) (D.fields ps fs) (spine h cs i))
    convert h (A.CRecCon r {ps} cs) (fs , i) =
      B.CRecCon r (subst0 (B.ConvTermS _ _ _) (D.fields ps fs) (spine h cs i))
    convert h (A.CTypeTerm c) i = B.CTypeTerm (L.codes h c i)
    convert h (A.CLevel l r) (i , j) = B.CLevel (L.inequality h l i) (L.inequality h r j)
    convert h (A.CLit l r t e f) _ = B.CLit l r t e f
    convert h (A.CNeu _) refl = B.CRefl
    spine h A.CSNil _ = B.CSNil
    spine h {Γ = Γ} {us = TSCons u us} (A.CSCons {Δ = Δ} c cs) (i , j) =
      B.CSCons (convert h c i)
        (subst0 (B.ConvTermS _ _ _)
          (trans (D.tail-type (singScope {{src}} Γ) u Δ)
            (cong (λ s → substTelescope {{dst}} (SCons (idSubst {{dst}} s) (term u)) (tel Δ))
              (M.scope Γ))) (spine h cs j))
