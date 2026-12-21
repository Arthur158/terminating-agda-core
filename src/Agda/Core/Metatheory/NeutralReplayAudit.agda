{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv; TCEnv; TCM)
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract; ok)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ReductionSubst using (equations)
import Agda.Core.Metatheory.NeutralImages as N
import Agda.Core.Metatheory.EquationConversion as C
import Agda.Core.Metatheory.ReverseDomain as R
import Agda.Core.Metatheory.ReplaySuccess as S
open import Agda.Core.Checkers.Converter using (convertType)

module Agda.Core.Metatheory.NeutralReplayAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

opaque
  unfolding N.lift ScopeThings RScope extScope subExtScope subToSubst
  @0 family : Type mempty
  family = El (SInf 0) (TPi QOmega "l" levelType
    (sortType (STyp (TVar (⟨ "l" ⟩ inHere)))))

  @0 Γ : Context (mempty ▸ "F")
  Γ = CtxExtend CtxEmpty "F" family

  @0 z : ∀ {@0 α} → Term α
  z = TLMax TLZero TLZero

  @0 app : (x : Name) → Term (mempty ▸ x) → Term (mempty ▸ x)
  app x = TApp (TVar (⟨ x ⟩ inHere))

  @0 spine : Γ ⊢ app "F" TLZero ~ app "F" z ∶ sortType levelSort
  spine = CNApp (CNVar refl) ReducesTo-refl-Pi (CLevel LLZero (LLMaxL LLZero LLZero))

  @0 env : TCEnv
  env = MkTCEnv (sing sig) (fuel 0)

  -- Check the index before CTNeu hides it.
  @0 index : Γ ⊢ app "F" z ~ app "F" TLZero ∶ sortType (STyp z)
  index = snd (extract (runTCM (R.Target.rebuild
    (equations (R.unit-law Γ) , N.unit Γ) spine) env) tt)

  @0 productAt : (x : Name) → Term (mempty ▸ x) → Type mempty
  productAt x l = El (SInf 0) (TPi QOmega x family (El (STyp l) (app x l)))

  @0 source : CtxEmpty ⊢ productAt "F" TLZero ≅ᵀ productAt "G" z
  source = CType CSortRefl (CTPi CTypeRefl
    (CType (CSortTyp LLZero (LLMaxL LLZero LLZero)) (CTNeu spine)))

  @0 reversed : CtxEmpty ⊢ productAt "G" z ≅ᵀ productAt "F" TLZero
  reversed = extract (runTCM (R.backward source) env) tt

  -- One structural witness covers every environment, without normalizing
  -- a concrete run of the solver for each fuel choice.
  @0 ready : S.Guaranteed source
  ready = tt , (tt , (((tt , tt) , tt) ,
    (sortType (STyp z) , (⟨ "l" ⟩ (SInf 0 , QOmega , levelType ,
      sortType (STyp (TVar (⟨ "l" ⟩ inHere))) , refl , (tt , (tt , tt)) , refl)))))

  @0 all-budgets : (ρ : TCEnv) →
    Σ[ q ∈ (CtxEmpty ⊢ productAt "G" z ≅ᵀ productAt "F" TLZero) ]
      runTCM (R.backward source) ρ ≡ Right q
  all-budgets ρ = S.backward-ok ρ source ready

  @0 fresh-fails : ok (runTCM (convertType CtxEmpty (productAt "G" z)
    (productAt "F" TLZero)) env) → ⊥
  fresh-fails ()

opaque
  unfolding Γ ScopeThings RScope extScope subExtScope subToSubst
  -- Free-variable preservation alone cannot justify reusing an old Pi.
  @0 attempt : (b : Type mempty) → TCM (Σ[ t ∈ Type (mempty ▸ "G") ]
    (CtxExtend CtxEmpty "G" b) ⊢ app "G" z ~ app "G" TLZero ∶ t)
  attempt b = R.Target.rebuild {Δ = CtxExtend CtxEmpty "G" b}
    (C.rebind family b (equations (R.unit-law CtxEmpty)) ,
     N.lift family b (N.unit CtxEmpty)) spine

  @0 rejected : ok (runTCM (attempt levelType) (MkTCEnv (sing sig) (fuel 8))) → ⊥
  rejected ()

  -- A different function type changes the inferred result.
  @0 endo : Type mempty
  endo = El levelSort (TPi QOmega "l" levelType levelType)

  @0 changed : CtxExtend CtxEmpty "G" endo ⊢ app "G" z ~ app "G" TLZero ∶ levelType
  changed = snd (extract (runTCM (attempt endo) env) tt)

-- Check proof irrelevance against the destination sort. No inhabitance
-- claim is needed for this test of the raw comparison rule.
module PropBoundary (@0 u v t : Term mempty) where
  @0 raw : CtxEmpty ⊢ u ≅ v ∶ El (SProp TLZero) t
  raw = CPropIrrel refl

  module @0 Here = S.At (equations (R.unit-law CtxEmpty)) (N.unit CtxEmpty)

  @0 prop : Here.Accepts raw (El (SPropInf 0) t)
  prop = tt

  @0 non-prop : Here.Accepts raw (El levelSort t) → ⊥
  non-prop ()
