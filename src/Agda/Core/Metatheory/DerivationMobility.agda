{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.SimpleRecognition using (shape)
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

record Witness (Γ : Context α) (u : Term α) (a : Type α) : Set where
  constructor witness
  field
    @0 later : W.Mobile Γ u a

private
  @0 written : ∀ {Γ : Context α} {s} → Kind Γ s → Γ ⊢ⁱ TSort s ∶ sortType (sucSort s)
  written {s = s} k =
    let f = sort-formed {s = s} k
    in fst (snd f) , formation {a = sortType s} f

-- Reconstruct a typing after weakening from the rule and its premises.
-- A successful reconstruction need not preserve the raw proof tree.
@0 infer : Γ ⊢ u ∶ a → Maybe (Witness Γ u a)
infer {a = a} (TyTVar {x = i}) = do
  h ← shape a
  Just (witness (W.variable′ i h))
infer {a = a} (TyDef {f = f}) = do
  h ← shape a
  Just (witness (W.global f h))
infer (TyLam {x = x} {a = b} {b = c} {q = q} t) = do
  h ← shape b
  k ← shape c
  witness m ← infer t
  Just (witness (W.lambda {x = x} {q} h k m))
infer {a = a} (TyApp {x = x} {c = c} f t) = do
  h ← shape a
  witness m ← infer f
  witness n ← infer t
  Just (witness (W.apply {x = x} {b = c} h m n))
infer {a = a} (TyLet {x = x} {b = c} t b) = do
  h ← shape a
  witness m ← infer t
  witness n ← infer b
  Just (witness (W.let-in′ {x = x} {b = c} h m n))
infer {a = a} (TyAnn _ _ t) = do
  h ← shape a
  witness m ← infer t
  Just (witness (W.annotation h m))
infer {a = a} (TyConv t cv) = do
  h ← shape a
  witness m ← infer t
  Just (witness (W.cast cv h m))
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
