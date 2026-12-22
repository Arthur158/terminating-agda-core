{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; formed; cast)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntrinsicUniverses using (Kind; sort-formed)
open import Agda.Core.Metatheory.SimpleWeakening using (Mobile; StableKind; StableType; stable)
open import Agda.Core.Metatheory.CoreTypingMetatheory using
  (CtxWk; ctxWk-refl; ConvSort-wk; ConvType-wk)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (weakenType-id)
open import Agda.Core.Metatheory.ComputedSyntax using (same-term; same-sort)
import Agda.Core.Metatheory.TypeReadback as T
import Agda.Core.Metatheory.MobileFormation as M

module Agda.Core.Metatheory.ConversionFormation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 s k : Sort α
  @0 a b : Type α
  @0 u : Term α

-- Successor respects conversion, including the change from Prop to Set.
@0 rise : Γ ⊢ s ≅ˢ k → Γ ⊢ sucSort s ≅ˢ sucSort k
rise CSortRefl = CSortRefl
rise (CSortTyp p q) = CSortTyp (LLSucL (LLSucBoth p)) (LLSucL (LLSucBoth q))
rise (CSortProp p q) = CSortTyp (LLSucL (LLSucBoth p)) (LLSucL (LLSucBoth q))
rise (CSortSSet p q) = CSortSSet (LLSucL (LLSucBoth p)) (LLSucL (LLSucBoth q))
rise (CSortInf _ _ refl) = CSortRefl
rise (CSortPropInf _ _ refl) = CSortRefl
rise (CSortSSetInf _ _ refl) = CSortRefl

-- The term is unchanged. The new universe must have independently
-- certified levels, and the target must satisfy the readback boundary.
@0 reannotate : Γ ⊢ s ≅ˢ k → Kind Γ k → T.Aligned (boundary (El k u)) →
  Formed Γ (El s u) → Formed Γ (El k u)
reannotate {s = s} {k} {u} cv j ok f =
  T.readback {s = k} {u = u} ok
    (cast (fst (snd f) , formation {a = El s u} f)
      (CType (rise cv) (CTSort cv)) (sort-formed {s = k} j))

record Transfer (Γ : Context α) (a b : Type α) : Set where
  constructor transfer
  field
    @0 after : ∀ {@0 β} {Δ : Context β} {p : α ⊆ β} →
      CtxWk p Γ Δ → Formed Δ (weakenType p a) → Formed Δ (weakenType p b)
open Transfer

@0 here : Transfer Γ a b → Formed Γ a → Formed Γ b
here {Γ = Γ} {a} {b} r f = transport (Formed Γ) (weakenType-id b)
  (after r (ctxWk-refl Γ) (transport (Formed Γ) (sym (weakenType-id a)) f))

@0 move : Γ ⊢ a ≅ᵀ b → Transfer Γ a b → Mobile Γ u a → Mobile Γ u b
move cv r m cw =
  let t = m cw in cast t (ConvType-wk cw cv) (after r cw (formed t))

@0 change : Γ ⊢ s ≅ˢ k → StableKind Γ k → T.Aligned (boundary (El k u)) →
  Transfer Γ (El s u) (El k u)
after (change {k = k} {u} cv j ok) {p = p} cw =
  reannotate {u = weakenTerm p u} (ConvSort-wk cw cv) (StableKind.at-sort j cw)
    (T.rename p k u ok)

private
  @0 identical : Transfer Γ a a
  after identical _ f = f

  @0 compare-sorts : (u : Term α) → ∀ {Γ : Context α} {s k} →
    Γ ⊢ s ≅ˢ k → Maybe (Transfer Γ (El s u) (El k u))
  compare-sorts u CSortRefl = Just identical
  compare-sorts u {Γ} {s} {k} cv with same-sort s k
  ... | Just (Erased refl) = Just identical
  ... | Nothing = do
    j ← M.kinds Γ k
    ok ← T.align (boundary (El k u))
    Just (change {u = u} cv j ok)

-- If reduction changes the expression, require a separate mobile
-- typing of the actual target. No expansion theorem is assumed.
@0 independent : StableType Γ b → Transfer Γ a b
after (independent h) cw _ = StableType.at-type h cw

@0 from-target : ∀ {Γ : Context α} {a s v} →
  T.Aligned (boundary (El s v)) → Mobile Γ v (sortType s) →
  Transfer Γ a (El s v)
from-target {s = s} {v} ok m =
  independent (stable (T.mobile-formation {s = s} {u = v} ok m))

private
  @0 heads : ∀ {Γ : Context α} {s k} (u v : Term α) → Γ ⊢ s ≅ˢ k →
    Maybe (Transfer Γ (El s u) (El k v))
  heads {Γ = Γ} {k = k} u v cv with same-term u v
  ... | Just (Erased refl) = compare-sorts u cv
  ... | Nothing = do
    h ← M.extended Γ (El k v)
    Just (independent h)

@0 plan : Γ ⊢ a ≅ᵀ b → Maybe (Transfer Γ a b)
plan CTypeRefl = Just identical
plan (CType {u = u} cv CTRefl) = compare-sorts u cv
plan (CType {u = u} {v = v} cv _) = heads u v cv
