{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; embed)
import Agda.Core.Checkers.ScopeCheck as SC

import Agda.Core.Metatheory.ScopedSignatureExtension as ScopeMap

module Agda.Core.Metatheory.GlobalLevelConversion
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  variable
    @0 α : Scope Name


open ScopeMap p ds rs

import Agda.Core.Rules.Conversion as C
import Agda.Core.Metatheory.GlobalSubstitution as SubMap
import Agda.Core.Metatheory.GlobalMachine as Machine

module Lift (@0 old : Signature {{src}}) (@0 new : Signature {{dst}}) where
  module A = C {{src}} {{old}}
  module B = C {{dst}} {{new}}
  module M = Machine.Machine p ds rs old new

  -- Inspect the source derivation only. Identical neutral endpoints
  -- need no new typing information because the offset is zero.
  @0 Supported : ∀ {Γ : Context {{src}} α} {u k v} → A.LevelLeq Γ u k v → Set
  Supported A.LLRefl = ⊤
  Supported A.LLZero = ⊤
  Supported (A.LLSucL l) = Supported l
  Supported (A.LLSucR l) = Supported l
  Supported (A.LLSucBoth l) = Supported l
  Supported (A.LLMaxL l r) = Supported l × Supported r
  Supported (A.LLMaxR1 l) = Supported l
  Supported (A.LLMaxR2 l) = Supported l
  Supported (A.LLRedL _ l) = Supported l
  Supported (A.LLRedR _ l) = Supported l
  Supported {u = u} {v = v} (A.LLNeu _) = u ≡ v

  @0 SortSupported : ∀ {Γ : Context {{src}} α} {s t} → A.ConvSort Γ s t → Set
  SortSupported A.CSortRefl = ⊤
  SortSupported (A.CSortTyp l r) = Supported l × Supported r
  SortSupported (A.CSortProp l r) = Supported l × Supported r
  SortSupported (A.CSortSSet l r) = Supported l × Supported r
  SortSupported (A.CSortInf _ _ _) = ⊤
  SortSupported (A.CSortPropInf _ _ _) = ⊤
  SortSupported (A.CSortSSetInf _ _ _) = ⊤

  opaque
    unfolding term
    @0 inequality : M.Bodies → ∀ {Γ : Context {{src}} α} {u k v}
      (l : A.LevelLeq Γ u k v) → Supported l →
      B.LevelLeq (context Γ) (term u) k (term v)
    inequality h A.LLRefl _ = B.LLRefl
    inequality h A.LLZero _ = B.LLZero
    inequality h (A.LLSucL l) a = B.LLSucL (inequality h l a)
    inequality h (A.LLSucR l) a = B.LLSucR (inequality h l a)
    inequality h (A.LLSucBoth l) a = B.LLSucBoth (inequality h l a)
    inequality h (A.LLMaxL l r) (a , b) = B.LLMaxL (inequality h l a) (inequality h r b)
    inequality h (A.LLMaxR1 l) a = B.LLMaxR1 (inequality h l a)
    inequality h (A.LLMaxR2 l) a = B.LLMaxR2 (inequality h l a)
    inequality h (A.LLRedL red l) a = B.LLRedL (M.preserves h red) (inequality h l a)
    inequality h (A.LLRedR red l) a = B.LLRedR (M.preserves h red) (inequality h l a)
    inequality h (A.LLNeu _) refl = B.LLRefl

    @0 sorts : M.Bodies → ∀ {Γ : Context {{src}} α} {s t}
      (c : A.ConvSort Γ s t) → SortSupported c →
      B.ConvSort (context Γ) (kind s) (kind t)
    sorts h A.CSortRefl _ = B.CSortRefl
    sorts h (A.CSortTyp l r) (a , b) = B.CSortTyp (inequality h l a) (inequality h r b)
    sorts h (A.CSortProp l r) (a , b) = B.CSortProp (inequality h l a) (inequality h r b)
    sorts h (A.CSortSSet l r) (a , b) = B.CSortSSet (inequality h l a) (inequality h r b)
    sorts h (A.CSortInf m n eq) _ = B.CSortInf m n eq
    sorts h (A.CSortPropInf m n eq) _ = B.CSortPropInf m n eq
    sorts h (A.CSortSSetInf m n eq) _ = B.CSortSSetInf m n eq

  private module S = SubMap p ds rs

  @0 rename-codomain : ∀ {@0 x y} (Γ : Context {{src}} α) (b : Type {{src}} (α ▸ y)) →
    ty (renameTopType {{src}} {y = x} (singScope {{src}} Γ) b) ≡
      renameTopType {{dst}} (singScope {{dst}} (context Γ)) (ty b)
  rename-codomain {x = x} {y = y} Γ b
    rewrite S.commute-ty (liftBindSubst {{src}} {x = y} {y = x} (idSubst {{src}} (singScope {{src}} Γ))) b
          | S.lift-images {x = y} {y = x} (idSubst {{src}} (singScope {{src}} Γ))
          | S.renaming-images (singScope {{src}} Γ) subRefl | M.scope Γ = refl

  @0 Types : ∀ {Γ : Context {{src}} α} {a b} → A.ConvType Γ a b → Set
  @0 Codes : ∀ {Γ : Context {{src}} α} {u v} → A.ConvTypeTerm Γ u v → Set
  Types A.CTypeRefl = ⊤
  Types (A.CType s c) = SortSupported s × Codes c
  Codes A.CTRefl = ⊤
  Codes (A.CTRedL _ c) = Codes c
  Codes (A.CTRedR _ c) = Codes c
  Codes (A.CTSort s) = SortSupported s
  Codes A.CTLevel = ⊤
  Codes (A.CTPrimTy _ _ _) = ⊤
  Codes (A.CTPi a b) = Types a × Types b
  Codes {u = u} {v = v} (A.CTData _ _ _) = u ≡ v
  Codes {u = u} {v = v} (A.CTRec _ _) = u ≡ v
  Codes {u = u} {v = v} (A.CTNeu _) = u ≡ v

  opaque
    unfolding term context
    @0 types : M.Bodies → ∀ {Γ : Context {{src}} α} {a b}
      (c : A.ConvType Γ a b) → Types c → B.ConvType (context Γ) (ty a) (ty b)
    @0 codes : M.Bodies → ∀ {Γ : Context {{src}} α} {u v}
      (c : A.ConvTypeTerm Γ u v) → Codes c → B.ConvTypeTerm (context Γ) (term u) (term v)
    types h A.CTypeRefl _ = B.CTypeRefl
    types h (A.CType s c) (a , b) = B.CType (sorts h s a) (codes h c b)
    codes h A.CTRefl _ = B.CTRefl
    codes h (A.CTRedL r c) a = B.CTRedL (M.preserves h r) (codes h c a)
    codes h (A.CTRedR r c) a = B.CTRedR (M.preserves h r) (codes h c a)
    codes h (A.CTSort c) a = B.CTSort (sorts h c a)
    codes h A.CTLevel _ = B.CTLevel
    codes h (A.CTPrimTy t u eq) _ = B.CTPrimTy t u eq
    codes h {Γ = Γ} {u = TPi q x a b} {v = TPi .q y a′ b′} (A.CTPi c d) (i , j) =
      B.CTPi (types h c i)
        (subst0 (B.ConvType (context (CtxExtend Γ x a)) (ty b))
          (rename-codomain {x = x} Γ b′) (types h d j))
    codes h (A.CTData _ _ _) refl = B.CTRefl
    codes h (A.CTRec _ _) refl = B.CTRefl
    codes h (A.CTNeu _) refl = B.CTRefl
