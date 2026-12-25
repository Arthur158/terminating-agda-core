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
