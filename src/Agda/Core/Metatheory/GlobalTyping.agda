{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; embed)
import Agda.Core.Checkers.ScopeCheck as SC

import Agda.Core.Metatheory.ScopedSignatureExtension as ScopeMap

module Agda.Core.Metatheory.GlobalTyping
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  variable
    @0 α : Scope Name


open ScopeMap p ds rs

import Agda.Core.Rules.Typing as T
import Agda.Core.Metatheory.GlobalLevelConversion as Conversion
import Agda.Core.Metatheory.GlobalStrengthening as Strength
import Agda.Core.Metatheory.GlobalSubstitution as Sub

module Lift (@0 old : Signature {{src}}) (@0 new : Signature {{dst}}) where
  module A = T {{src}} {{old}}
  module B = T {{dst}} {{new}}
  module C = Conversion.Lift p ds rs old new
  module S = Sub p ds rs
  module P = Strength p ds rs

  @0 Lookup : (@0 α : Scope Name) → NameIn defScope → Set
  Lookup α f = ty (getType {{src}} {α = α} old f) ≡ getType {{dst}} new (embed p f)

  -- The raw instance supplies source syntax at each reference.
  module Over (@0 Allowed : (@0 α : Scope Name) → NameIn defScope → Set)
    (@0 stable : ∀ {@0 α} f → Allowed α f → Lookup α f) where
    @0 Supported : ∀ {Γ : Context {{src}} α} {u a} → A.TyTerm Γ u a → Set
    Supported A.TyTVar = ⊤
    Supported {α = α} (A.TyDef {f}) = Allowed α f
    Supported (A.TyData _ _) = ⊥
    Supported (A.TyRec _) = ⊥
    Supported (A.TyDataCon _) = ⊥
    Supported (A.TyRecCon _) = ⊥
    Supported (A.TyLam b) = Supported b
    Supported (A.TyApp f v) = Supported f × Supported v
    Supported (A.TyCase _ _ _ _) = ⊥
    Supported (A.TyProj _ _ _) = ⊥
    Supported (A.TyPi i j a b) = Supported i × (Supported j × (Supported a × Supported b))
    Supported (A.TyType i) = Supported i
    Supported (A.TyProp i) = Supported i
    Supported (A.TySSet i) = Supported i
    Supported A.TyInf = ⊤
    Supported A.TyPropInf = ⊤
    Supported A.TySSetInf = ⊤
    Supported A.TyLevel = ⊤
    Supported A.TyLZero = ⊤
    Supported (A.TyLSuc i) = Supported i
    Supported (A.TyLMax i j) = Supported i × Supported j
    Supported (A.TyPrimTy _) = ⊤
    Supported (A.TyLit _) = ⊤
    Supported (A.TyLet a b) = Supported a × Supported b
    Supported (A.TyAnn i a u) = Supported i × (Supported a × Supported u)
    Supported (A.TyConv u c) = Supported u × C.Types c

    opaque
      unfolding term context
      @0 universe : (k : Sort {{src}} α) →
        ty (sortType {{src}} k) ≡ sortType {{dst}} (kind k)
      @0 index : (k : Sort {{src}} α) →
        term (A.annotationLevel k) ≡ B.annotationLevel (kind k)
      universe (STyp _) = refl
      universe (SProp _) = refl
      universe (SSSet _) = refl
      universe (SInf _) = refl
      universe (SPropInf _) = refl
      universe (SSSetInf _) = refl
      index (STyp _) = refl
      index (SProp _) = refl
      index (SSSet _) = refl
      index (SInf _) = refl
      index (SPropInf _) = refl
      index (SSSetInf _) = refl

      @0 move-typing : C.M.Bodies → ∀ {Γ : Context {{src}} α} {u a}
        (d : A.TyTerm Γ u a) → Supported d → B.TyTerm (context Γ) (term u) (ty a)
      move-typing h {Γ = Γ} (A.TyTVar {x}) _ rewrite variable-type Γ x = B.TyTVar
      move-typing {α = α} h (A.TyDef {f}) e rewrite stable {α} f e = B.TyDef
      move-typing h (A.TyData _ _) ()
      move-typing h (A.TyRec _) ()
      move-typing h (A.TyDataCon _) ()
      move-typing h (A.TyRecCon _) ()
      move-typing h {a = El _ (TPi q x (El k a) (El l b))} (A.TyLam d) i
        rewrite P.pi-sort k l = B.TyLam (move-typing h d i)
      move-typing h {Γ = Γ} {u = TApp _ v} (A.TyApp {c = c} f d) (i , j)
        rewrite S.top-ty (singScope {{src}} Γ) v c | C.M.scope Γ =
          B.TyApp (move-typing h f i) (move-typing h d j)
      move-typing h (A.TyCase _ _ _ _) ()
      move-typing h (A.TyProj _ _ _) ()
      move-typing h {u = TPi q x (El k a) (El l b)} (A.TyPi i j r s) (i′ , j′ , r′ , s′)
        rewrite universe (piSort {{src}} k l) | P.pi-sort k l =
          B.TyPi (subst0 (λ v → B.TyTerm _ v _) (index k) (move-typing h i i′))
                 (subst0 (λ v → B.TyTerm _ v _) (index l) (move-typing h j j′))
                 (subst0 (B.TyTerm _ _) (universe k) (move-typing h r r′))
                 (subst0 (B.TyTerm _ _) (universe l) (move-typing h s s′))
      move-typing h (A.TyType i) e = B.TyType (move-typing h i e)
      move-typing h (A.TyProp i) e = B.TyProp (move-typing h i e)
      move-typing h (A.TySSet i) e = B.TySSet (move-typing h i e)
      move-typing h A.TyInf _ = B.TyInf
      move-typing h A.TyPropInf _ = B.TyPropInf
      move-typing h A.TySSetInf _ = B.TySSetInf
      move-typing h A.TyLevel _ = B.TyLevel
      move-typing h A.TyLZero _ = B.TyLZero
      move-typing h (A.TyLSuc i) e = B.TyLSuc (move-typing h i e)
      move-typing h (A.TyLMax i j) (e , f) = B.TyLMax (move-typing h i e) (move-typing h j f)
      move-typing h (A.TyPrimTy t) _ = B.TyPrimTy t
      move-typing h (A.TyLit l) _ = B.TyLit l
      move-typing h {Γ = Γ} {u = TLet x v _} (A.TyLet {b = b} d r) (i , j)
        rewrite S.top-ty (singScope {{src}} Γ) v b | C.M.scope Γ =
          B.TyLet (move-typing h d i) (move-typing h r j)
      move-typing h {a = El k a} (A.TyAnn i r d) (i′ , r′ , d′) =
        B.TyAnn (subst0 (λ v → B.TyTerm _ v _) (index k) (move-typing h i i′))
                (subst0 (B.TyTerm _ _) (universe k) (move-typing h r r′))
                (move-typing h d d′)
      move-typing h (A.TyConv d c) (i , j) = B.TyConv (move-typing h d i) (C.types h c j)

  open Over Lookup (λ _ e → e) public
