{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (variable-at; successor)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.ProductRunValidity
open import Agda.Core.Metatheory.PublicRunValidity using (module Runs)
open import Agda.Core.Metatheory.WorkerFormation using (Supports; to-kind)
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.SimpleValidity as V
import Agda.Core.Metatheory.SimpleFormation as S

module Agda.Core.Metatheory.ProductRunValidityAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 24)

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst
  private
    @0 i : Term (mempty ▸ "i")
    i = TVar (⟨ "i" ⟩ inHere)
    @0 family : Type (mempty ▸ "i")
    family = sortType (STyp (TLSuc i))
    @0 pi : Type mempty
    pi = El (piSort levelSort (typeSort family)) (TPi QOmega "i" levelType family)
    @0 term : Term mempty
    term = TLam "i" (TSort (STyp i))
    @0 open-i : C.Covered (CtxExtend CtxEmpty "i" levelType) i
    open-i = C.var _ level-type
    @0 support : Supports CtxEmpty pi
    support = C.check-at C.lzero level-type , C.check-at
      (C.pi-term QOmega {a = levelType} {b = family}
        (C.check-at C.lzero level-type)
        (C.check-at (C.lsuc (C.lsuc open-i)) level-type)
        C.level-domain
        (C.universe-domain {s = STyp (TLSuc i)}
          (to-kind (STyp (TLSuc i)) (successor (variable-at _ level-type)))
          (C.set-term (C.lsuc open-i)))
        (0 , tt))

  @0 returned : CtxEmpty ⊢ term ∶ pi
  returned = extract (runTCM (checkType CtxEmpty term pi) ρ) tt

  @0 dependent : Runs.Check ρ returned × Certified returned
  dependent = refl , public-lambda support (C.check-at C.level)
    (C.check-at (C.set-term (C.lsuc open-i))) (C.check-at (C.set-term open-i)) ρ returned refl

  private
    @0 arrow : ∀ {@0 α} → Type α
    arrow = El (STyp (TLMax TLZero TLZero)) (TPi QOmega "j" levelType levelType)
    @0 double : Type mempty
    double = El (piSort {x = "i"} levelSort (typeSort arrow)) (TPi QOmega "i" levelType arrow)
    @0 nested : Term mempty
    nested = TLam "i" (TLam "j" (TVar (⟨ "i" ⟩ inThere inHere)))

  @0 nested-result : CtxEmpty ⊢ nested ∶ double
  nested-result = extract (runTCM (checkType CtxEmpty nested double) ρ) tt

  @0 nested-casts : Certified nested-result
  nested-casts = public-lambda (V.supports-simple (S.arr S.lev (S.arr S.lev S.lev)))
    (C.check-at C.level) (snd (V.supports-simple (S.arr S.lev S.lev)))
    (abstraction (C.check-at C.level) (C.check-at C.level)
      (C.check-at (C.var _ level-type))) ρ nested-result refl
