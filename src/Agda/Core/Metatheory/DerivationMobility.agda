{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Rules.Conversion using (CTypeRefl; ConvType)
import Agda.Core.Metatheory.MobileFormation as M
import Agda.Core.Metatheory.ConversionFormation as C
import Agda.Core.Metatheory.MobileInstantiation as R
import Agda.Core.Metatheory.TypeReadback as T
open import Agda.Core.Metatheory.SimpleFormation using (lev; prim; formed)
open import Agda.Core.Metatheory.IntrinsicUniverses using (Kind; sort-formed)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)
import Agda.Core.Metatheory.SimpleWeakening as W
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.DerivationMobility
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

open import Agda.Core.Metatheory.MobileImages public using (Witness; witness)

private
  @0 written : ∀ {Γ : Context α} {s} → Kind Γ s → Γ ⊢ⁱ TSort s ∶ sortType (sucSort s)
  written {s = s} k =
    let f = sort-formed {s = s} k
    in fst (snd f) , formation {a = sortType s} f

  @0 converted : ∀ {Γ : Context α} {a b u} → Γ ⊢ a ≅ᵀ b →
    Witness Γ u a → Maybe (Witness Γ u b)
  converted {Γ = Γ} {b = b} cv (witness m) with C.plan cv
  ... | Just r = Just (witness (C.move cv r m))
  ... | Nothing = do
    h ← M.recognize Γ b
    Just (witness (W.General.cast cv h m))

-- Reconstruct a typing after weakening from the rule and its premises.
-- A successful reconstruction need not preserve the raw proof tree.
@0 infer : Γ ⊢ u ∶ a → Maybe (Witness Γ u a)
infer {Γ = Γ} {a = a} (TyTVar {x = i}) = do
  h ← M.recognize Γ a
  Just (witness (W.General.variable′ i h))
infer {Γ = Γ} {a = a} (TyDef {f = f}) = do
  h ← M.recognize Γ a
  Just (witness (W.General.global f h))
infer {Γ = Γ} (TyLam {x = x} {a = b} {b = c} {q = q} t) = do
  h ← M.recognize Γ b
  k ← M.kinds Γ (piSort (typeSort b) (typeSort c))
  witness m ← infer t
  Just (witness (W.General.lambda {x = x} {q} h k m))
infer (TyApp {x = x} {c = c} f t) = do
  witness m ← infer f
  witness n ← infer t
  h ← R.result {x = x} n c
  Just (witness (W.General.apply {x = x} {b = c} h m n))
infer (TyLet {x = x} {b = c} t b) = do
  witness m ← infer t
  witness n ← infer b
  h ← R.result {x = x} m c
  Just (witness (W.General.let-in′ {x = x} {b = c} h m n))
infer (TyAnn _ _ t) = do
  witness m ← infer t
  Just (witness (W.General.annotation m))
infer (TyConv t CTypeRefl) = infer t
infer (TyConv t cv) = do
  w ← infer t
  converted cv w
-- Recover the two formation proofs from the actual type premises.
-- The stored levels still have to agree at universe boundaries.
infer {Γ = Γ} {u = TPi q x (El s u) (El k v)} (TyPi _ _ t b) = do
  ok ← T.align (boundary (El s u))
  yes ← T.align (boundary (El k v))
  witness m ← infer t
  witness n ← infer b
  j ← M.kinds Γ (piSort s k)
  let d = W.stable (T.mobile-formation {s = s} {u = u} ok m)
      c = W.stable (T.mobile-formation {s = k} {u = v} yes n)
  Just (witness (W.General.type-code {a = El (piSort s k) (TPi q x (El s u) (El k v))}
    (M.arrow {x = x} {q} d c j)))
infer TyLevel = Just (witness (W.type-code lev))
infer (TyPrimTy pt) = Just (witness (W.type-code (prim {pt = pt})))
infer (TyLit l) = Just (witness (λ _ → TyLit l , attach (TyLit l) (formed prim) 0 tt))
infer TyLZero = Just (witness (λ _ → I.zero-level))
infer (TyLSuc t) = do
  witness m ← infer t
  Just (witness (λ cw → I.successor (m cw)))
infer (TyLMax t u) = do
  witness m ← infer t
  witness n ← infer u
  Just (witness (λ cw → I.maximum-level (m cw) (n cw)))
infer (TyType t) = do
  witness m ← infer t
  Just (witness λ cw → let d , n , p = m cw in written {s = STyp _} (n , d , p))
infer (TyProp t) = do
  witness m ← infer t
  Just (witness λ cw → let d , n , p = m cw in written {s = SProp _} (n , d , p))
infer (TySSet t) = do
  witness m ← infer t
  Just (witness λ cw → let d , n , p = m cw in written {s = SSSet _} (n , d , p))
infer (TyInf {n}) = Just (witness (λ _ → written {s = SInf n} (0 , tt)))
infer (TyPropInf {n}) = Just (witness (λ _ → written {s = SPropInf n} (0 , tt)))
infer (TySSetInf {n}) = Just (witness (λ _ → written {s = SSSetInf n} (0 , tt)))
infer _ = Nothing
