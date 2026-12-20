{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicLets using (Stable; Env; empty; beta)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substType-comp)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-SNil-id)
open import Agda.Core.Metatheory.ConversionConfluence using (subId-nil)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon; EvCAppBeta; EvCDefSome; EvCLam)
import Agda.Core.Metatheory.CheckedReduction as SR

module Agda.Core.Metatheory.ConstructorCalls
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

-- The two lookups tie the proof to the actual definition. The body
-- proof is open in the formal parameter and independent of all callers.
module Unary (f : NameIn defScope) (@0 x : Name) (a : Type mempty)
    (b : Type (mempty ▸ x)) {k : Sort mempty} {@0 q : Qty}
    (decl : getType sig f ≡ El k (TPi q x a b))
    {d : NameData} (c : NameDataCon d)
    (us : TermS (mempty ▸ x) (dataFieldScope c))
    (body : getBody sig f ≡ Just (TLam x (TDataCon c us)))
    (@0 stable : Stable (CtxEmpty , x ∶ a) (TDataCon c us) b) where

  @0 result : ∀ {@0 α} → Term α → Type α
  result t = substType (SNil ▹ x ↦ t) b

  @0 closed : (t : Term mempty) → CtxEmpty ⊢ⁱ t ∶ a →
    SR.Preserved (TApp (TDef f) t) (result t)
  closed t p =
    let arg = transport (λ z → CtxEmpty ⊢ⁱ t ∶ z) (sym (substType-SNil-id a)) p
        val = beta {x = x} {σ = SNil} {Γ = CtxEmpty} {a = a}
          {body = TDataCon c us} {b} {t} empty arg stable
        fun = transport (λ z → CtxEmpty ⊢ TDef f ∶ z) decl TyDef
        src = transport (λ θ → CtxEmpty ⊢ TApp (TDef f) t ∶ substType θ b)
          (subId-nil {x = x} t) (TyApp fun (fst p))
    in SR.certified (validity val) src _
         (EvCAppBeta (EvCDefSome body EvCLam) EvCDataCon) (fst val)

  -- Closing the caller commutes with instantiating the whole codomain,
  -- including every parameter and index, even under nested binders.
  @0 instantiate : ∀ {@0 α} {Γ : Context α} (u : Term α) →
    Stable Γ u (substType SNil a) → (θ : Subst α mempty) → Env θ Γ CtxEmpty →
    SR.Preserved (substTerm θ (TApp (TDef f) u)) (substType θ (result u))
  instantiate u h θ env =
    let t = substTerm θ u
        p = transport (λ z → CtxEmpty ⊢ⁱ t ∶ z)
          (trans (substType-comp SNil θ a) (substType-SNil-id a)) (h env)
    in transport (SR.Preserved (TApp (TDef f) t))
         (sym (substType-comp (SNil ▹ x ↦ u) θ b)) (closed t p)
