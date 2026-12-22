{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Rules.Conversion using (CTypeRefl; ConvType)
import Agda.Core.Metatheory.MobileFormation as M
import Agda.Core.Metatheory.MobileContext as E
open E using (Source; supplied; discover; initial; under; local)
import Agda.Core.Metatheory.ConversionFormation as C
import Agda.Core.Metatheory.MobileInstantiation as R
import Agda.Core.Metatheory.BodyFamilies as B
import Agda.Core.Metatheory.MobileFamilies as F
import Agda.Core.Metatheory.IntrinsicApplication as A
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

  @0 converted : ∀ {Γ : Context α} {a b u} → Source Γ → Γ ⊢ a ≅ᵀ b →
    Witness Γ u a → Maybe (Witness Γ u b)
  converted {Γ = Γ} {b = b} env cv (witness m) with C.plan cv
  ... | Just r = Just (witness (C.move cv r m))
  ... | Nothing = do
    h ← M.with-source Γ env b
    Just (witness (W.General.cast cv h m))

private
  @0 declaration : ∀ {Γ : Context α} → Source Γ → (i : NameIn α) →
    Maybe (W.StableType Γ (lookupVar Γ i))
  declaration {Γ = Γ} discover i = M.extended Γ (lookupVar Γ i)
  declaration (supplied e) i = Just (e i)

  -- Keep the image-based path for families outside structural replay.
  -- Only force the derivation search if the instantiated type was missed.
  @0 recover : ∀ {@0 x} {Γ : Context α} {Ξ a v} (c : Type (α ▸ x)) →
    Source Γ → A.Site Γ x a v Ξ → W.Mobile Γ v a → Maybe (B.Evidence Ξ c) →
    Maybe (W.StableType Γ (substTop {t = Type} {x = x} (singScope Γ) v c))
  recover {x = x} c env site m fam with R.result-in {x = x} env m c
  ... | Just h = Just h
  ... | Nothing = do
    B.evidence h ← fam
    e ← M.resolve env
    Just (F.result {c = c} e site h m)

-- Reconstruct a typing after weakening from the rule and its premises.
-- A successful reconstruction need not preserve the raw proof tree.
@0 replay : Source Γ → Γ ⊢ u ∶ a → Maybe (Witness Γ u a)
replay {Γ = Γ} {a = a} env (TyTVar {x = i}) = do
  h ← declaration env i
  Just (witness (W.General.variable′ i h))
replay {Γ = Γ} {a = a} env (TyDef {f = f}) = do
  h ← M.with-source Γ env a
  Just (witness (W.General.global f h))
replay {Γ = Γ} env (TyLam {x = x} {a = b} {b = c} {q = q} t) = do
  h ← M.with-source Γ env b
  k ← M.kinds-in Γ env (piSort (typeSort b) (typeSort c))
  witness m ← replay (under env h) t
  Just (witness (W.General.lambda {x = x} {q} h k m))
replay env (TyApp {x = x} {c = c} f t) = do
  witness m ← replay env f
  witness n ← replay env t
  h ← recover {x = x} c env A.argument n (B.codomain f)
  Just (witness (W.General.apply {x = x} {b = c} h m n))
replay env (TyLet {x = x} {b = c} t b) = do
  witness m ← replay env t
  witness n ← replay (local env m) b
  h ← recover {x = x} c env A.binding m (B.body b)
  Just (witness (W.General.let-in′ {x = x} {b = c} h m n))
replay env (TyAnn _ _ t) = do
  witness m ← replay env t
  Just (witness (W.General.annotation m))
replay env (TyConv t CTypeRefl) = replay env t
replay env (TyConv t cv) = do
  w ← replay env t
  converted env cv w
-- Recover the two formation proofs from the actual type premises.
-- The stored levels still have to agree at universe boundaries.
replay {Γ = Γ} {u = TPi q x (El s u) (El k v)} env (TyPi _ _ t b) = do
  ok ← T.align (boundary (El s u))
  yes ← T.align (boundary (El k v))
  witness m ← replay env t
  let d = W.stable (T.mobile-formation {s = s} {u = u} ok m)
  witness n ← replay (under env d) b
  j ← M.kinds-in Γ env (piSort s k)
  let c = W.stable (T.mobile-formation {s = k} {u = v} yes n)
  Just (witness (W.General.type-code {a = El (piSort s k) (TPi q x (El s u) (El k v))}
    (M.arrow {x = x} {q} d c j)))
replay env TyLevel = Just (witness (W.type-code lev))
replay env (TyPrimTy pt) = Just (witness (W.type-code (prim {pt = pt})))
replay env (TyLit l) = Just (witness (λ _ → TyLit l , attach (TyLit l) (formed prim) 0 tt))
replay env TyLZero = Just (witness (λ _ → I.zero-level))
replay env (TyLSuc t) = do
  witness m ← replay env t
  Just (witness (λ cw → I.successor (m cw)))
replay env (TyLMax t u) = do
  witness m ← replay env t
  witness n ← replay env u
  Just (witness (λ cw → I.maximum-level (m cw) (n cw)))
replay env (TyType t) = do
  witness m ← replay env t
  Just (witness λ cw → let d , n , p = m cw in written {s = STyp _} (n , d , p))
replay env (TyProp t) = do
  witness m ← replay env t
  Just (witness λ cw → let d , n , p = m cw in written {s = SProp _} (n , d , p))
replay env (TySSet t) = do
  witness m ← replay env t
  Just (witness λ cw → let d , n , p = m cw in written {s = SSSet _} (n , d , p))
replay env (TyInf {n}) = Just (witness (λ _ → written {s = SInf n} (0 , tt)))
replay env (TyPropInf {n}) = Just (witness (λ _ → written {s = SPropInf n} (0 , tt)))
replay env (TySSetInf {n}) = Just (witness (λ _ → written {s = SSSetInf n} (0 , tt)))
replay env _ = Nothing

@0 infer-in : E.Entries Γ → Γ ⊢ u ∶ a → Maybe (Witness Γ u a)
infer-in e = replay (supplied e)

@0 infer : Γ ⊢ u ∶ a → Maybe (Witness Γ u a)
infer {Γ = Γ} = replay (initial Γ)
