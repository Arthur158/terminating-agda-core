{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
import Agda.Core.Metatheory.FormationObligations as F
import Agda.Core.Metatheory.IntrinsicChecker as I

import Agda.Core.Metatheory.IntrinsicApplication as A
import Agda.Core.Metatheory.ResultFormation as R

module Agda.Core.Metatheory.ResultFormationAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 24)

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  -- λ i → Set i has a result family whose sort mentions the binder.
  @0 i : Term (mempty ▸ "i")
  i = TVar (⟨ "i" ⟩ inHere)

  @0 family : Type (mempty ▸ "i")
  family = sortType (STyp (TLSuc i))

  @0 dependent : CtxEmpty ⊢ TLam "i" (TSort (STyp i)) ∶
    El (piSort levelSort (typeSort family)) (TPi QOmega "i" levelType family)
  dependent = TyLam {a = levelType} {b = family} (TyType TyTVar)
  @0 v : Term mempty
  v = TLet "k" TLZero (TVar (⟨ "k" ⟩ inHere))

  @0 arg-proof : CtxEmpty ⊢ v ∶ levelType
  arg-proof = TyLet {a = levelType} {b = levelType} TyLZero TyTVar

  @0 out : Type mempty
  out = sortType (STyp (TLSuc v))

  @0 app-proof : CtxEmpty ⊢ TApp (TLam "i" (TSort (STyp i))) v ∶ out
  app-proof = TyApp {x = "i"} {c = family} {q = QOmega} {b = levelType} dependent arg-proof

  @0 let-proof : CtxEmpty ⊢ TLet "i" v (TSort (STyp i)) ∶ out
  let-proof = TyLet {a = levelType} {b = family} arg-proof (TyType TyTVar)

  @0 app-ok : Certified app-proof
  app-ok = extract (runTCM (F.validate 0 app-proof) ρ) tt

  @0 let-ok : Certified let-proof
  let-ok = extract (runTCM (F.validate 0 let-proof) ρ) tt

  @0 direct-fails : ok (runTCM (I.formed 0 CtxEmpty out) ρ) → ⊥
  direct-fails ()

  @0 example : Term mempty
  example = TLet "i" v (TSort (STyp i))

  @0 inferred : F.Verified ρ (inferType CtxEmpty example) (λ r → Certified (snd r))
  inferred = extract (F.infer ρ 0 CtxEmpty example) tt

  @0 present : ∀ {P : Set} → Maybe P → Set
  present (Just _) = ⊤
  present Nothing = ⊥

  @0 accepts : Sort (mempty ▸ "i") → Set
  accepts s = present (R.recognize {Γ = CtxEmpty} {x = "i"} {a = levelType} {v = v}
    A.argument (sortType s))

  @0 sorts : accepts (STyp i) × (accepts (SProp (TLMax i i)) × (accepts (SSSet i) ×
    (accepts (SInf 0) × (accepts (SPropInf 1) × accepts (SSSetInf 2)))))
  sorts = tt , tt , tt , tt , tt , tt

  @0 mismatch : present (R.recognize {Γ = CtxEmpty} {x = "i"} {a = levelType} {v = v}
    A.binding (El levelSort (TSort (STyp i)))) → ⊥
  mismatch ()

  -- Substitution under another binder requires a mobile type image.
  @0 ref : Type (mempty ▸ "A")
  ref = El levelSort (TVar (⟨ "A" ⟩ inHere))

  @0 arrow : Type (mempty ▸ "A")
  arrow = El (piSort {x = "x"} levelSort levelSort) (TPi QOmega "x" ref
    (weakenType (subBindDrop subRefl) ref))

  @0 higher : present (R.recognize {Γ = CtxEmpty} {x = "A"}
    {a = sortType levelSort} {v = TLevel} A.binding arrow)
  higher = tt
