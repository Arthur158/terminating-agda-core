{-# OPTIONS --erasure #-}

-- Rebuild a closed branch derivation at the actual arguments. Only a
-- witnessed guard may replace a leaf. Conversion changes types only.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.Metatheory.StableConversion using (TermEq; terms; proofs; same-head)
import Agda.Core.Metatheory.GuardedCase as GC
import Agda.Core.Metatheory.GuardChain as Chain
import Agda.Core.Metatheory.BinderTransport as BT
import Agda.Core.Metatheory.DependentTransport as DT

module Agda.Core.Metatheory.BodyReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β : Scope Name
  @0 Γ : Context β
  @0 r : RScope Name

private
  @0 cast : ∀ {u a} (b : Type β) → Γ ⊢ u ∶ a → TCM (Γ ⊢ u ∶ b)
  cast {Γ = Γ} {a = a} b t = do
    cv ← DT.bridge Γ a b
    return (DT.retype cv t)

  @0 endpoint : ∀ {l v b} → TermEq CtxEmpty b l v → CtxEmpty ⊢ v ∶ b
  endpoint (terms _ _ t _) = t
  endpoint (proofs _ _ t _) = t

  @0 select : ∀ {u} (v : Term mempty) (a : Type mempty) → Chain.Reach u
    → TCM (CtxEmpty ⊢ v ∶ a)
  select v a Chain.empty = tcError "No matching branch guard path"
  select v a (Chain.add {v = w} p rest) with same-head v w
  ... | Just (Erased refl) = tryTCM (cast a (endpoint p)) (select v a rest)
  ... | Nothing = select v a rest

-- Only the closed endpoint of a guard path is moved into the current
-- context. The caller must supply a typing derivation after weakening.
Lift : Set
Lift = ∀ {@0 β} {Δ : Context β} {u a} → CtxEmpty ⊢ u ∶ a
  → TCM (Δ ⊢ substTerm SNil u ∶ substType SNil a)

module Replay {@0 δ : Scope Name} (@0 θ : δ ⇒ mempty) (@0 gs : GC.Guards δ) (@0 eqs : GC.Satisfied θ gs)
  (@0 lift-closed : Lift) (@0 certify : BT.Certify) where
  private
    @0 under : ∀ {root} (v : Term β) (a : Type β) → Chain.Reach root → TCM (Γ ⊢ v ∶ a)
    under v a Chain.empty = tcError "No matching weakened endpoint"
    under v a (Chain.add {v = w} p rest) with same-head v (substTerm SNil w)
    ... | Nothing = under v a rest
    ... | Just (Erased refl) = tryTCM
      (do t ← lift-closed (endpoint p)
          cast a t)
      (under v a rest)

    @0 start : (u v : Term β) (a : Type β) (root : Term mempty) → TCM (Γ ⊢ v ∶ a)
    start u v a root with same-head u (substTerm SNil root)
    ... | Nothing = tcError "Guard does not start here"
    ... | Just _ = Chain.closure θ gs eqs root >>= under v a

    @0 roots : (u v : Term β) (a : Type β) → GC.Guards δ → TCM (Γ ⊢ v ∶ a)
    roots u v a GC.done = tcError "No guard path under binder"
    roots u v a (GC.require _ l h rest) =
      tryTCM (start u v a (substTerm θ l))
        (tryTCM (start u v a (substTerm θ h)) (roots u v a rest))

    @0 replace : (u v : Term β) (a : Type β) → TCM (Γ ⊢ v ∶ a)
    replace {Γ = CtxEmpty} u v a = Chain.closure θ gs eqs u >>= select v a
    replace u v a = roots u v a gs

    @0 direct : ∀ {u a} (v : Term β) → Γ ⊢ u ∶ a → TCM (Γ ⊢ v ∶ a)
    direct {u = u} {a = a} v t with same-head u v
    ... | Just (Erased refl) = return t
    ... | Nothing = replace u v a

  opaque
    unfolding RScope
    mutual
      @0 replay : ∀ {u a} (v : Term β) → Γ ⊢ u ∶ a → TCM (Γ ⊢ v ∶ a)
      replay v t = tryTCM (direct v t) (descend v t)

      @0 descend : ∀ {u a} (v : Term β) → Γ ⊢ u ∶ a → TCM (Γ ⊢ v ∶ a)
      descend v (TyConv t cv) = do
        t′ ← replay v t
        return (TyConv t′ cv)
      descend (TLam y v) (TyLam {x = x} t) =
        ifDec ((x == y) ⟨ isEquality x y ⟩)
          (λ where {{refl}} → TyLam <$> replay v t)
          (tcError "Different lambda binders")
      descend {a = a} (TApp f x) (TyApp tf tx) = do
        tf′ ← replay f tf
        tx′ ← replay x tx
        cast a (TyApp tf′ tx′)
      descend {Γ = Γ} (TAnn v b) (TyAnn {a = a} _ _ t) = do
        l ← checkType Γ (annotationLevel (typeSort b)) levelType
        tb ← checkType Γ (unType b) (sortType (typeSort b))
        t′ ← replay v t
        w ← BT.retarget certify b t′
        cast a (TyAnn l tb w)
      descend {a = a} (TDataCon {d = e} k vs) (TyDataCon {d} {c} {pars = ps} ts) with decNamesIn d e
      ... | False ⟨ _ ⟩ = tcError "Different datatypes"
      ... | True ⟨ refl ⟩ with decNamesInR c k
      ...   | False ⟨ _ ⟩ = tcError "Different constructors"
      ...   | True ⟨ refl ⟩ = do
        ts′ ← fields vs (instConIndTel (sigCons sig d c) ps) ts
        cast a (TyDataCon {pars = ps} ts′)
      descend (TRecCon m vs) (TyRecCon {rn} {pars = ps} ts) with decNamesIn rn m
      ... | False ⟨ _ ⟩ = tcError "Different records"
      ... | True ⟨ refl ⟩ = do
        ts′ ← fields vs (instRecConArgTel (sigRecs sig rn) ps) ts
        return (TyRecCon {pars = ps} ts′)
      descend _ _ = tcError "Unsupported branch body change"

      -- Each actual field determines the telescope for the remaining fields.
      @0 fields : ∀ {us : TermS β r} {old} (vs : TermS β r)
        (new : Telescope β r) → Γ ⊢ˢ us ∶ old → TCM (Γ ⊢ˢ vs ∶ new)
      fields TSNil EmptyTel TyNil = return TyNil
      fields {Γ = Γ} (TSCons v vs) (ExtendTel _ x b tel) (TyCons t ts) = do
        t′ ← replay v t
        w ← BT.retarget certify b t′
        ws ← fields vs (substTelescope (idSubst (singScope Γ) ▹ x ↦ v) tel) ts
        return (TyCons w ws)

    @0 rebuild : ∀ {u a} (v : Term mempty) (b : Type mempty)
      → CtxEmpty ⊢ u ∶ a → TCM (CtxEmpty ⊢ v ∶ b)
    rebuild v b t = do
      w ← replay v t
      BT.retarget certify b w
