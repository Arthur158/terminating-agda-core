{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
import Agda.Core.Metatheory.MobileFormation as M
import Agda.Core.Metatheory.DerivationMobility as D

open import Agda.Core.Metatheory.TypeSchemes using (pi)
import Agda.Core.Metatheory.MobileContext as E
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.TypeReadback as T
import Agda.Core.Metatheory.SimpleWeakening as W
module Agda.Core.Metatheory.MobileContextAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals

  @0 present : ∀ {P : Set} → Maybe P → Set
  present (Just _) = ⊤
  present Nothing = ⊥

  @0 require-present : ∀ {P : Set} (r : Maybe P) → present r → P
  require-present (Just p) _ = p

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  -- A type computed by beta reduction, with a known typing derivation.
  @0 code : Term mempty
  code = TApp (TLam "i" (TSort levelSort)) TLZero

  @0 domain : Type mempty
  domain = El (sucSort levelSort) code

  @0 code-typing : CtxEmpty ⊢ code ∶ sortType (sucSort levelSort)
  code-typing = TyApp {x = "i"} {c = sortType (sucSort levelSort)} {q = QOmega} {b = levelType}
    (TyLam {a = levelType} {b = sortType (sucSort levelSort)} (TyType TyLZero)) TyLZero

  @0 Γ : Context (mempty ▸ "A")
  Γ = CtxEmpty , "A" ∶ domain

  @0 use : Γ ⊢ TVar (⟨ "A" ⟩ inHere) ∶ sortType levelSort
  use = TyConv TyTVar (CType CSortRefl
    (CTRedL (⟨ sing sig ⟩ (fuel 8 ⟨ refl ⟩)) CTRefl))

  @0 missing : present (D.infer use) → ⊥
  missing ()

  @0 h : W.StableType CtxEmpty domain
  h = W.stable (T.mobile-formation {s = sucSort levelSort} {u = code} tt
    (D.Witness.later (require-present (D.infer code-typing) tt)))

  @0 table : E.Entries Γ
  table = E.extend E.empty h

  @0 recovered : present (D.infer-in table use)
  recovered = tt

  @0 dep : Type mempty
  dep = pi {x = "A"} QOmega domain (El levelSort (TVar (⟨ "A" ⟩ inHere)))

  @0 product-proof : CtxEmpty ⊢ unType dep ∶ sortType (typeSort dep)
  product-proof = TyPi {x = "A"} {q = QOmega} (TyLSuc TyLZero) TyLZero code-typing use

  @0 without-table : present (D.replay E.discover product-proof) → ⊥
  without-table ()

  @0 automatic : present (D.infer product-proof)
  automatic = tt

  -- A same-named let shadows A. The outer entry is still a type,
  -- while the inner entry is a level and cannot stand for a type.
  @0 Δ : Context (mempty ▸ "A" ▸ "A")
  Δ = CtxLet Γ "A" TLZero levelType

  @0 shadow : E.Entries Δ
  shadow = E.define table (λ _ → I.zero-level)

  @0 older : Type (mempty ▸ "A" ▸ "A")
  older = El levelSort (TVar (⟨ "A" ⟩ inThere inHere))

  @0 old-search : present (M.extended Δ older) → ⊥
  old-search ()

  @0 outer-ok : present (M.with-source Δ (E.supplied shadow) older)
  outer-ok = tt

  @0 inner-rejected : present (M.with-source Δ (E.supplied shadow)
    (El levelSort (TVar (⟨ "A" ⟩ inHere)))) → ⊥
  inner-rejected ()

  @0 identity-images : I.Images (idSubst (singScope Δ)) Δ Δ
  identity-images = I.identity Δ (E.current shadow)

  @0 level-code : Term mempty
  level-code = TApp (TLam "i" TLevel) TLZero

  @0 level-typing : CtxEmpty ⊢ level-code ∶ sortType levelSort
  level-typing = TyApp {x = "i"} {c = sortType levelSort} {q = QOmega} {b = levelType}
    (TyLam {a = levelType} {b = sortType levelSort} TyLevel) TyLZero

  @0 levels : Context (mempty ▸ "l")
  levels = CtxEmpty , "l" ∶ El levelSort level-code

  @0 level-table : E.Entries levels
  level-table = E.extend E.empty (W.stable
    (T.mobile-formation {s = levelSort} {u = level-code} tt
      (D.Witness.later (require-present (D.infer level-typing) tt))))

  @0 higher : Type (mempty ▸ "l")
  higher = sortType (STyp (TLSuc (TVar (⟨ "l" ⟩ inHere))))

  @0 without-level : present (M.extended levels higher) → ⊥
  without-level ()

  @0 with-level : present (M.with-source levels (E.supplied level-table) higher)
  with-level = tt
