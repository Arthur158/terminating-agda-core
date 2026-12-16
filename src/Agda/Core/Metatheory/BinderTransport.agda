{-# OPTIONS --erasure #-}

-- Changing a domain is contravariant. The new variable must be usable
-- at the old type. Outer substitutions retain their original let laws.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (synEqSort)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction
open import Agda.Core.Metatheory.CoreTypingMetatheory using (wkVar; wkLet; ctxWk-extend; ConvType-wk)
open import Agda.Core.Metatheory.ConversionConfluence using (renameTopType-refl)
open import Agda.Core.Metatheory.TypedSubstitution using (weaken-substitution)
import Agda.Core.Metatheory.DependentTransport as DT
import Agda.Core.Metatheory.PersistentTyping as P

module Agda.Core.Metatheory.BinderTransport
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 x : Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 ρ : α ⇒ β
  @0 a : Type α
  @0 b : Type β

@0 identity : (ctx : Context α) → CtxSubst (idSubst (singScope ctx)) ctx ctx
substWk (identity ctx) {Δ' = Θ} cw {w} k
  rewrite substTerm-id (singScope ctx) (TVar (⟨ w ⟩ k))
        | substType-id (singScope ctx) (lookupVar ctx (⟨ w ⟩ k)) =
  transport (λ z → Θ ⊢ _ ∶ z) (wkVar cw k) TyTVar
substLet (identity ctx) {p = p} cw {w} k u eq
  rewrite substTerm-id (singScope ctx) (TVar (⟨ w ⟩ k))
        | substTerm-id (singScope ctx) u =
  Right (coerce p k , refl , trans (wkLet cw k) (cong (fmap (weakenTerm p)) eq))

opaque
  unfolding ScopeThings
  @0 extend : CtxSubst ρ Γ Δ → Δ ⊢ b ≅ᵀ substType ρ a
    → CtxSubst (liftBindSubst ρ) (Γ , x ∶ a) (Δ , x ∶ b)
  extend {ρ = ρ} {Δ = Δ} {b = b} {a = a} {x = x} cs cv =
    let cw = ctxWk-extend {x = x} Δ b
        h = transport (λ z → Δ , x ∶ b ⊢ _ ≅ᵀ z)
              (weakenType-subst (subBindDrop subRefl) ρ a) (ConvType-wk cw cv)
    in ctxSubst-cons-extend (weaken-substitution cs cw) (TyConv TyTVar h) tt

@0 change : ∀ {old new : Type α} {u : Term (α ▸ x)} {c}
  → DT.Bridge Γ new old → P.Valid (Γ , x ∶ old) (P.has u c)
  → Γ , x ∶ new ⊢ u ∶ c
change {x = x} {Γ = Γ} {old} {new} {u} {c} h p =
  let r = singScope Γ
      cv = transport (λ z → Γ ⊢ new ≅ᵀ z) (sym (substType-id r old)) (DT.conversion h)
      cs = extend {x = x} (identity Γ) cv
      eq = cong unType (renameTopType-refl r (El levelSort u))
  in transport (λ t → Γ , x ∶ new ⊢ t ∶ c) eq
       (transport (λ z → Γ , x ∶ new ⊢ _ ∶ z) (renameTopType-refl r c) (P.later p cs))

-- The codomain comparison takes place in the NEW extension. No
-- assumption about symmetry or injectivity of raw conversion is needed.
@0 abstract-body : ∀ {old new : Type α} {u : Term (α ▸ x)} {c d} {@0 q}
  → DT.Bridge Γ new old → P.Valid (Γ , x ∶ old) (P.has u c)
  → DT.Bridge (Γ , x ∶ new) c d
  → Γ ⊢ TLam x u ∶ El (piSort (typeSort new) (typeSort d)) (TPi q x new d)
abstract-body cv p cod = TyLam (DT.retype cod (change cv p))

Certify : Set
Certify = ∀ {@0 α} {Γ : Context α} {u a} → Γ ⊢ u ∶ a → TCM (P.Valid Γ (P.has u a))

-- This path constructs TyLam directly. It never falls back to checking
-- the body, or to converting the entire function.
@0 rebind : ∀ {u old} → Certify → (target : Type α)
  → Γ ⊢ u ∶ old → TCM (Γ ⊢ u ∶ target)
rebind {Γ = Γ} certify (El s (TPi r y new d))
  (TyLam {x = x} {a = old} {b = c} {q = q} t)
  with decQty q r | synEqSort (piSort {x = y} (typeSort new) (typeSort d)) s
... | True ⟨ refl ⟩ | Just (Erased refl) =
  ifDec ((x == y) ⟨ isEquality x y ⟩)
    (λ where {{refl}} → do
      dom ← DT.bridge Γ new old
      cod ← DT.bridge (Γ , x ∶ new) c d
      p ← certify t
      return (abstract-body dom p cod))
    (tcError "Different lambda binder names")
... | _ | _ = tcError "Incompatible lambda quantity or sort"
rebind _ _ _ = tcError "Expected a lambda and a function type"

@0 retarget : ∀ {u old} → Certify → (target : Type α)
  → Γ ⊢ u ∶ old → TCM (Γ ⊢ u ∶ target)
retarget {Γ = Γ} {old = old} certify target t with DT.same-type old target
... | Just (Erased refl) = return t
... | Nothing =
  tryTCM (rebind certify target t)
    (do cv ← DT.bridge Γ old target
        return (DT.retype cv t))
