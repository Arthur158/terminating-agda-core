{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic using (_⊢ⁱ_∶_)
open import Agda.Core.Metatheory.IntrinsicSubstitution
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-SNil-id; substTerm-SNil-id)
open import Agda.Core.Metatheory.ConversionConfluence using (subId-nil)

module Agda.Core.Metatheory.IntrinsicContraction
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 x : Name
  @0 a : Type mempty
  @0 u : Term mempty
  @0 body : Term (mempty ▸ x)
  @0 b : Type (mempty ▸ x)

-- Closed head contraction at the actual application/let result type.
-- These proofs use no fuel, type checker or global conversion hypothesis.
@0 beta-closed : ∀ {body : Term (mempty ▸ x)} {b : Type (mempty ▸ x)}
  → CtxEmpty ⊢ⁱ u ∶ a → Stable (CtxEmpty , x ∶ a) body b
  → CtxEmpty ⊢ⁱ substTerm (SNil ▹ x ↦ u) body ∶ substTop (singScope CtxEmpty) u b
beta-closed {x = x} {u = u} {a = a} {body = v} {b} arg h =
  transport (λ σ → CtxEmpty ⊢ⁱ substTerm (SNil ▹ x ↦ u) v ∶ substType σ b)
    (sym (subId-nil {x = x} u))
    (beta {x = x} {σ = SNil} {Γ = CtxEmpty} {a = a} {body = v} {b} empty
      (transport (λ z → CtxEmpty ⊢ⁱ u ∶ z) (sym (substType-SNil-id a)) arg) h)

@0 zeta-closed : ∀ {body : Term (mempty ▸ x)} {b : Type (mempty ▸ x)}
  → CtxEmpty ⊢ⁱ u ∶ a → Stable (CtxLet CtxEmpty x u a) body b
  → CtxEmpty ⊢ⁱ substTerm (SNil ▹ x ↦ u) body ∶ substTop (singScope CtxEmpty) u b
zeta-closed {x = x} {u = u} {a = a} {body = v} {b} arg h =
  let t = transport (λ z → CtxEmpty ⊢ⁱ z ∶ substType SNil a) (sym (substTerm-SNil-id u))
          (transport (λ z → CtxEmpty ⊢ⁱ u ∶ z) (sym (substType-SNil-id a)) arg)
      p = zeta {x = x} {σ = SNil} {Γ = CtxEmpty} {a = a} {body = v} {b} {v = u} empty t h
  in transport (λ σ → CtxEmpty ⊢ⁱ substTerm (SNil ▹ x ↦ u) v ∶ substType σ b)
       (sym (subId-nil {x = x} u))
       (transport (λ z → CtxEmpty ⊢ⁱ substTerm (SNil ▹ x ↦ z) v ∶ substType (SNil ▹ x ↦ z) b)
         (substTerm-SNil-id u) p)

-- A dependent example. The variable occurs in the result universe.
opaque
  unfolding ScopeThings
  private
    @0 var : Term (mempty ▸ "l")
    var = TVar (⟨ "l" ⟩ inHere)

    @0 universe : Term (mempty ▸ "l")
    universe = TSort (STyp var)

    @0 kind : Type (mempty ▸ "l")
    kind = sortType (STyp (TLSuc var))

  @0 beta-universe : ∀ {u} → CtxEmpty ⊢ⁱ u ∶ levelType →
    CtxEmpty ⊢ⁱ TSort (STyp u) ∶ sortType (STyp (TLSuc u))
  beta-universe {u} t = beta-closed {x = "l"} {u = u} {a = levelType} {body = universe} {kind}
    t (set-stable {Γ = CtxExtend CtxEmpty "l" levelType} {u = var} (var-stable {Γ = CtxExtend CtxEmpty "l" levelType} (⟨ "l" ⟩ inHere)))

  @0 zeta-universe : ∀ {u} → CtxEmpty ⊢ⁱ u ∶ levelType →
    CtxEmpty ⊢ⁱ TSort (STyp u) ∶ sortType (STyp (TLSuc u))
  zeta-universe {u} t = zeta-closed {x = "l"} {u = u} {a = levelType} {body = universe} {kind}
    t (set-stable {Γ = CtxLet CtxEmpty "l" u levelType} {u = var} (var-stable {Γ = CtxLet CtxEmpty "l" u levelType} (⟨ "l" ⟩ inHere)))
