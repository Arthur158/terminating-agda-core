{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; embed)
import Agda.Core.Checkers.ScopeCheck as SC

import Agda.Core.Metatheory.ScopedSignatureExtension as ScopeMap

module Agda.Core.Metatheory.GlobalCases
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  variable
    @0 α : Scope Name


open ScopeMap p ds rs

import Agda.Core.Metatheory.GlobalSubstitution as Sub
import Agda.Core.Metatheory.GlobalDeclarations as Decls
import Agda.Core.Metatheory.GlobalMachine as Machine
open Sub p ds rs
module D = Decls p ds rs

opaque
  unfolding term context tel images ScopeThings RScope extScope termSrepeat
  @0 add : ∀ {@0 r} (Γ : Context {{src}} α) (Δ : Telescope {{src}} α r) →
    context (addContextTel {{src}} Γ Δ) ≡ addContextTel {{dst}} (context Γ) (tel Δ)
  add Γ EmptyTel = refl
  add Γ (ExtendTel q x a Δ) = add (CtxExtend Γ x a) Δ

  @0 repeat-args : ∀ {@0 r} (s : Singleton r) →
    args (termSrepeat {{src}} {α = α} s) ≡ termSrepeat {{dst}} {α = α} s
  repeat-args (sing []) = refl
  repeat-args {α} (sing (Erased x ∷ xs′))
    rewrite repeat-args {α ▸ x} (sing xs′) = refl

module Cases (@0 old : Signature {{src}}) (@0 new : Signature {{dst}}) where
  module M = Machine.Machine p ds rs old new
  module L = D.Tables old new
  opaque
    unfolding term context images ScopeThings RScope extScope
    @0 motive : (Γ : Context {{src}} α) (d : NameData) (i : Singleton (dataIxScope d))
      (ps : TermS {{src}} α (dataParScope d)) (@0 x : Name) → L.Data d →
      context (caseMotiveCtx {{src}} Γ d (sigData {{src}} old d) i ps x) ≡
        caseMotiveCtx {{dst}} (context Γ) d (sigData {{dst}} new d) i (args ps) x
    motive {α} Γ d i ps x (s , _ , ix)
      rewrite add Γ (instDataIxTel {{src}} (sigData {{src}} old d) ps)
            | D.fields ps ix
            | wk-kind (subExtScope i subRefl) (instDataSort {{src}} (sigData {{src}} old d) ps)
            | D.result-sort ps s | wk-args (subExtScope i subRefl) ps | repeat-args {α} i = refl

    @0 returned : ∀ {@0 x} (Γ : Context {{src}} α) (d : NameData) (u : Term {{src}} α)
      (is : TermS {{src}} α (dataIxScope d)) (a : Type {{src}} (α ◂▸ dataIxScope d ▸ x)) →
      ty (caseReturnType {{src}} {d = d} Γ u is a) ≡
        caseReturnType {{dst}} {d = d} (context Γ) (term u) (args is) (ty a)
    returned Γ d u is a
      rewrite commute-ty (SCons (extSubst {{src}} (idSubst {{src}} (singScope {{src}} Γ)) is) u) a
            | D.extend (idSubst {{src}} (singScope {{src}} Γ)) is
            | renaming-images (singScope {{src}} Γ) subRefl | M.scope Γ = refl

    @0 reduced : ∀ {@0 r} (Γ : Context {{src}} α) (us : TermS {{src}} α r)
      (u : Term {{src}} (α ◂▸ r)) →
      term (substTerm {{src}} (extSubst {{src}} (idSubst {{src}} (singScope {{src}} Γ)) us) u) ≡
        substTerm {{dst}} (extSubst {{dst}} (idSubst {{dst}} (singScope {{dst}} (context Γ))) (args us)) (term u)
    reduced Γ us u
      rewrite commute (extSubst {{src}} (idSubst {{src}} (singScope {{src}} Γ)) us) u
            | D.extend (idSubst {{src}} (singScope {{src}} Γ)) us
            | renaming-images (singScope {{src}} Γ) subRefl | M.scope Γ = refl

    @0 branch-ctx : (Γ : Context {{src}} α) (d : NameData) (c : NameDataCon d)
      (ps : TermS {{src}} α (dataParScope d)) → L.Con d c →
      context (branchCtx {{src}} Γ (sigCons {{src}} old d c) ps) ≡
        branchCtx {{dst}} (context Γ) (sigCons {{dst}} new d c) (args ps)
    branch-ctx Γ d c ps (_ , fs , _)
      rewrite add Γ (instConIndTel {{src}} (sigCons {{src}} old d c) ps) | D.fields ps fs = refl

    @0 branch-result : ∀ {@0 x} (Γ : Context {{src}} α) (d : NameData) (c : NameDataCon d)
      (r : Singleton (dataFieldScope c)) (ps : TermS {{src}} α (dataParScope d))
      (a : Type {{src}} (α ◂▸ dataIxScope d ▸ x)) → L.Con d c →
      ty (branchReturnType {{src}} Γ {d} c (sigCons {{src}} old d c) r ps a) ≡
        branchReturnType {{dst}} (context Γ) {d} c (sigCons {{dst}} new d c) r (args ps) (ty a)
    branch-result {α} Γ d c r ps a (_ , _ , ix)
      rewrite commute-ty
        (SCons (extSubst {{src}} (weakenSubst {{src}} (subExtScope r subRefl) (idSubst {{src}} (singScope {{src}} Γ)))
          (instConIx {{src}} (sigCons {{src}} old d c) (weakenTermS {{src}} (subExtScope r subRefl) ps)
            (termSrepeat {{src}} {α = α} r))) (TDataCon {{src}} {d = d} c (termSrepeat {{src}} r))) a
        | D.extend (weakenSubst {{src}} (subExtScope r subRefl) (idSubst {{src}} (singScope {{src}} Γ)))
          (instConIx {{src}} (sigCons {{src}} old d c) (weakenTermS {{src}} (subExtScope r subRefl) ps)
            (termSrepeat {{src}} {α = α} r))
        | wk-images (subExtScope r subRefl) (idSubst {{src}} (singScope {{src}} Γ))
        | renaming-images (singScope {{src}} Γ) subRefl | M.scope Γ
        | D.indices (weakenTermS {{src}} (subExtScope r subRefl) ps) (termSrepeat {{src}} {α = α} r) ix
        | repeat-args {α} r | wk-args (subExtScope r subRefl) ps = refl
