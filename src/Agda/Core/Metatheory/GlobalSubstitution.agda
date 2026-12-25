{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; embed)
import Agda.Core.Checkers.ScopeCheck as SC

import Agda.Core.Metatheory.ScopedSignatureExtension as ScopeMap

module Agda.Core.Metatheory.GlobalSubstitution
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  variable
    @0 α : Scope Name


open ScopeMap p ds rs

opaque
  unfolding term Globals.AllNameCon ScopeThings RScope extScope substExtScopeKeep subToSubst
  private variable
    @0 β γ : Scope Name

  @0 images : Subst {{src}} α β → Subst {{dst}} α β
  images SNil = SNil
  images (SCons σ u) = SCons (images σ) (term u)

  @0 wk-images : (w : β ⊆ γ) (σ : Subst {{src}} α β) →
    images (weakenSubst {{src}} w σ) ≡ weakenSubst {{dst}} w (images σ)
  wk-images w SNil = refl
  wk-images w (SCons σ u) rewrite wk-images w σ | wk w u = refl

  @0 lift-images : ∀ {@0 x y} (σ : Subst {{src}} α β) →
    images (liftBindSubst {{src}} {x = x} {y = y} σ) ≡ liftBindSubst {{dst}} (images σ)
  lift-images {y = y} σ rewrite wk-images (subBindDrop {y = y} subRefl) σ = refl

  @0 extend-images : ∀ {@0 r} (t : Singleton r) (σ : Subst {{src}} α β) →
    images (substExtScopeKeep {{src}} t σ) ≡ substExtScopeKeep {{dst}} t (images σ)
  extend-images (sing []) σ = refl
  extend-images (sing (Erased x ∷ r)) σ
    rewrite extend-images (sing r) (liftBindSubst {{src}} {x = x} {y = x} σ)
          | lift-images {x = x} {y = x} σ = refl

  @0 lookup-image : (σ : Subst {{src}} α β) (@0 x : Name) (i : x ∈ α) →
    term (lookupSubst {{src}} σ x i) ≡ lookupSubst {{dst}} (images σ) x i
  lookup-image SNil x (_ ⟨ () ⟩)
  lookup-image (SCons σ u) x (Zero ⟨ IsZero refl ⟩) = refl
  lookup-image (SCons σ u) x (Suc Zero ⟨ IsSuc (IsZero refl) ⟩) =
    lookup-image σ x (Zero ⟨ IsZero refl ⟩)
  lookup-image (SCons σ u) x (Suc (Suc n) ⟨ IsSuc (IsSuc k) ⟩) =
    lookup-image σ x (Suc n ⟨ IsSuc k ⟩)

  @0 commute : (w : Subst {{src}} α β) (u : Term {{src}} α) → term (substTerm {{src}} w u) ≡ substTerm {{dst}} (images w) (term u)
  @0 commute-ty : (w : Subst {{src}} α β) (a : Type {{src}} α) → ty (substType {{src}} w a) ≡ substType {{dst}} (images w) (ty a)
  @0 commute-kind : (w : Subst {{src}} α β) (s : Sort {{src}} α) → kind (substSort {{src}} w s) ≡ substSort {{dst}} (images w) (kind s)
  @0 commute-args : ∀ {@0 r} (w : Subst {{src}} α β) (us : TermS {{src}} α r) →
    args (substTermS {{src}} w us) ≡ substTermS {{dst}} (images w) (args us)
  @0 commute-branch : ∀ {@0 d} {@0 c : NameDataCon d} (w : Subst {{src}} α β) (b : Branch {{src}} α c) →
    branch (substBranch {{src}} w b) ≡ substBranch {{dst}} (images w) (branch b)
  @0 commute-branches : ∀ {@0 d cs} (w : Subst {{src}} α β) (bs : Branches {{src}} α d cs) →
    branches (substBranches {{src}} w bs) ≡ substBranches {{dst}} (images w) (branches bs)

  commute w (TVar (⟨ x ⟩ i)) = lookup-image w x i
  commute w (TDef f) = refl
  commute w (TData d ps is) rewrite commute-args w ps | commute-args w is = refl
  commute w (TRec r ps) rewrite commute-args w ps = refl
  commute w (TDataCon c us) rewrite commute-args w us = refl
  commute w (TRecCon r us) rewrite commute-args w us = refl
  commute w (TLam x u) rewrite commute (liftBindSubst {{src}} {x = x} {y = x} w) u | lift-images {x = x} {y = x} w = refl
  commute w (TApp u v) rewrite commute w u | commute w v = refl
  commute w (TProj u f) rewrite commute w u = refl
  commute w (TCase {x} d r u bs a) rewrite commute w u | commute-branches w bs
    | commute-ty (liftBindSubst {{src}} {x = x} {y = x} (substExtScopeKeep {{src}} r w)) a
    | lift-images {x = x} {y = x} (substExtScopeKeep {{src}} r w) | extend-images r w = refl
  commute w (TPi q x a b) rewrite commute-ty w a | commute-ty (liftBindSubst {{src}} {x = x} {y = x} w) b | lift-images {x = x} {y = x} w = refl
  commute w (TSort s) rewrite commute-kind w s = refl
  commute w TLevel = refl
  commute w TLZero = refl
  commute w (TLSuc l) rewrite commute w l = refl
  commute w (TLMax l k) rewrite commute w l | commute w k = refl
  commute w (TPrimTy t) = refl
  commute w (TLit l) = refl
  commute w (TLet x u v) rewrite commute w u | commute (liftBindSubst {{src}} {x = x} {y = x} w) v | lift-images {x = x} {y = x} w = refl
  commute w (TAnn u a) rewrite commute w u | commute-ty w a = refl
  commute-ty w (El s u) rewrite commute-kind w s | commute w u = refl
  commute-kind w (STyp l) rewrite commute w l = refl
  commute-kind w (SProp l) rewrite commute w l = refl
  commute-kind w (SSSet l) rewrite commute w l = refl
  commute-kind w (SInf n) = refl
  commute-kind w (SPropInf n) = refl
  commute-kind w (SSSetInf n) = refl
  commute-args w TSNil = refl
  commute-args w (TSCons u us) rewrite commute w u | commute-args w us = refl
  commute-branch w (BBranch c r u) rewrite commute (substExtScopeKeep {{src}} r w) u | extend-images r w = refl
  commute-branch w (BAbsurd c r) = refl
  commute-branches w BsNil = refl
  commute-branches w (BsCons b bs) rewrite commute-branch w b | commute-branches w bs = refl

  @0 commute-tel : ∀ {@0 r} (σ : Subst {{src}} α β) (ts : Telescope {{src}} α r) →
    tel (substTelescope {{src}} σ ts) ≡ substTelescope {{dst}} (images σ) (tel ts)
  commute-tel σ EmptyTel = refl
  commute-tel σ (ExtendTel q x a ts)
    rewrite commute-ty σ a | commute-tel (liftBindSubst {{src}} {x = x} {y = x} σ) ts
          | lift-images {x = x} {y = x} σ = refl

  @0 compose-images : (σ : Subst {{src}} α β) (τ : Subst {{src}} β γ) →
    images (composeSubst {{src}} σ τ) ≡ composeSubst {{dst}} (images σ) (images τ)
  compose-images SNil τ = refl
  compose-images (SCons σ u) τ rewrite compose-images σ τ | commute τ u = refl

  @0 renaming-images : (r : Singleton α) (w : α ⊆ β) →
    images (subToSubst {{src}} r w) ≡ subToSubst {{dst}} r w
  renaming-images (sing []) w = refl
  renaming-images (sing (Erased x ∷ xs)) w
    rewrite renaming-images (sing xs) (joinSubLeft (sing (Erased x ∷ [])) w) = refl

  @0 top : ∀ {@0 x} (r : Singleton α) (v : Term {{src}} α) (u : Term {{src}} (α ▸ x)) →
    term (substTop {{src}} {{iSubstTerm {{src}}}} r v u) ≡
      substTop {{dst}} {{iSubstTerm {{dst}}}} r (term v) (term u)
  top r v u rewrite commute (SCons (idSubst {{src}} r) v) u | renaming-images r subRefl = refl

  @0 top-ty : ∀ {@0 x} (r : Singleton α) (v : Term {{src}} α) (a : Type {{src}} (α ▸ x)) →
    ty (substTop {{src}} {{iSubstType {{src}}}} r v a) ≡
      substTop {{dst}} {{iSubstType {{dst}}}} r (term v) (ty a)
  top-ty r v a rewrite commute-ty (SCons (idSubst {{src}} r) v) a | renaming-images r subRefl = refl
