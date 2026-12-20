{-# OPTIONS --erasure #-}

-- Stability must include the result type. A persistent raw typing can
-- still end in a conversion to an ill-formed expression.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Regular
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CoreSubjectReduction
open import Agda.Core.Metatheory.ConversionSubst using (ctxSubst-from-wk)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-subToSubst; substType-subToSubst-gen; lookup-subToSubst)
import Agda.Core.Metatheory.PersistentTyping as P
import Agda.Core.Metatheory.DependentTransport as DT
import Agda.Core.Metatheory.BinderTransport as BT
import Agda.Core.Metatheory.CheckedReduction as CR

module Agda.Core.Metatheory.RegularSubstitution
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u : Term α
  @0 a b : Type α

@0 Formed : (Γ : Context α) → Type α → Set
Formed Γ a = P.Valid Γ (P.has (unType a) (sortType (typeSort a)))

@0 Stable : (Γ : Context α) → Term α → Type α → Set
Stable Γ u a = P.Valid Γ (P.has u a) × Formed Γ a

@0 now : Stable Γ u a → Γ ⊢ʳ u ∶ a
now (t , h) = P.now t , P.now h

@0 certify : Γ ⊢ʳ u ∶ a → TCM (Stable Γ u a)
certify (t , wf) = do
  p ← CR.certify-typing t
  q ← CR.certify-typing wf
  return (p , q)

@0 formation : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {a : Type α}
  → CtxSubst σ Γ Δ → Formed Γ a → WfType Δ (substType σ a)
formation {σ = σ} {Δ = Δ} {a = El s v} cs wf =
  transport (λ z → Δ ⊢ substTerm σ v ∶ z) (subst-sortType σ s) (P.later wf cs)

@0 substitute : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u a}
  → CtxSubst σ Γ Δ → Stable Γ u a → Δ ⊢ʳ substTerm σ u ∶ substType σ a
substitute {a = a} cs (t , wf) = P.later t cs , formation {a = a} cs wf

@0 weaken-regular : ∀ {p : α ⊆ β} {Γ : Context α} {Δ : Context β} {u a}
  → CtxWk p Γ Δ → Stable Γ u a → Δ ⊢ʳ weakenTerm p u ∶ weakenType p a
weaken-regular {p = p} {Γ} {Δ} {u} {a} cw h =
  let r = singScope Γ
  in transport (λ v → Δ ⊢ʳ v ∶ weakenType p a) (substTerm-subToSubst r p u)
    (transport (λ z → Δ ⊢ʳ substTerm (subToSubst r p) u ∶ z)
      (substType-subToSubst-gen (lookup-subToSubst r p) a)
      (substitute (ctxSubst-from-wk cw) h))

@0 specialize : ∀ {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u a}
  → P.Env σ Γ Δ → Stable Γ u a → Stable Δ (substTerm σ u) (substType σ a)
specialize {σ = σ} {Δ = Δ} {a = El s v} e (t , wf) =
  P.instantiate e t , transport (λ z → P.Valid Δ (P.has (substTerm σ v) z))
    (subst-sortType σ s) (P.instantiate e wf)

@0 cast : Stable Γ u a → DT.Bridge Γ a b → Formed Γ b → Stable Γ u b
cast (t , _) cv wb = DT.reusable cv t , wb

@0 annotation : P.Valid Γ (P.has (annotationLevel (typeSort a)) levelType) → Stable Γ u a → Stable Γ (TAnn u a) a
annotation {a = a@(El s v)} l (t , wf) =
  P.valid (TyAnn (P.now l) (P.now wf) (P.now t))
    (λ {@0 β} {σ} {Δ} cs → TyAnn (transport (λ v → Δ ⊢ v ∶ levelType)
      (Agda.Core.Metatheory.CoreSubjectReduction.subst-annotationLevel σ (typeSort a)) (P.later l cs)) (formation {a = a} cs wf) (P.later t cs)) , wf

@0 change-domain : ∀ {@0 x} {old new : Type α} {Γ : Context α}
  {v : Term (α ▸ x)} {c} → DT.Bridge Γ new old
  → Stable (Γ , x ∶ old) v c → (Γ , x ∶ new) ⊢ʳ v ∶ c
change-domain cv (t , wf) = BT.change cv t , BT.change cv wf
