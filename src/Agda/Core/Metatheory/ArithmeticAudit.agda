{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter using (convertType; synEqType)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (empty)
open import Agda.Core.Metatheory.ArithmeticChecker
open import Agda.Core.Metatheory.NumericUniverses using (invert-universe)
import Agda.Core.Metatheory.NumericLevels as N

module Agda.Core.Metatheory.ArithmeticAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 one : Term mempty
  one = TLSuc TLZero

  @0 lhs : Term mempty
  lhs = TLMax (TLSuc (TLMax TLZero TLZero)) TLZero

  @0 expression : Expr lhs
  expression = mx (s (mx z z)) z

  @0 expected : Type mempty
  expected = sortType (STyp (TLSuc one))

@0 distinct : synEqType (sortType (STyp (TLSuc lhs))) expected ≡ Nothing
distinct = refl

@0 accepted : (rs : Singleton sig) → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl →
  Σ[ d ∈ (CtxEmpty ⊢ TSort (STyp lhs) ∶ expected) ]
    (runTCM (checkType CtxEmpty (TSort (STyp lhs)) expected) (MkTCEnv rs fl) ≡ Right d) × Certified d)
accepted rs = check-set rs empty expression (s z) refl

@0 inferred : (rs : Singleton sig) → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl →
  Σ[ d ∈ (CtxEmpty ⊢ lhs ∶ levelType) ]
    (runTCM (inferType CtxEmpty lhs) (MkTCEnv rs fl) ≡ Right (levelType , d)) × Certified d)
inferred rs = infer-level rs empty expression

@0 wrong-height : ∀ env → TCMOk env
  (checkType CtxEmpty (TSort (STyp lhs)) (sortType (STyp one))) → ⊥
wrong-height env (d , h) = case set-sound CtxEmpty expression z env h of λ ()

@0 no-cycle : CtxEmpty ⊢ TLSuc lhs +[ Zero ]≤ˡ lhs → ⊥
no-cycle = N.no-cycle (numeric CtxEmpty expression)

@0 disjoint : ∀ {@0 α} {Γ : Context α} {u v} → Γ ⊢ STyp u ≅ˢ SProp v → ⊥
disjoint ()

@0 different-families : ∀ env → TCMOk env
  (convertType CtxEmpty (sortType (STyp lhs)) (sortType (SProp one))) → ⊥
different-families env (cv , _) = disjoint (invert-universe cv)

import Agda.Core.Metatheory.SymbolicLevels as S

opaque
  unfolding ScopeThings RScope
  private
    @0 ctx : Context (mempty ▸ "ℓ")
    ctx = CtxExtend CtxEmpty "ℓ" levelType
    @0 ℓ : Term (mempty ▸ "ℓ")
    ℓ = TVar (⟨ "ℓ" ⟩ inHere)

    @0 free : S.Symbolic ctx ℓ
    free = S.atom (CNVar refl)

  -- Setting ℓ to zero hides this mismatch. The valuation ℓ = 1 exposes it.
  @0 open-mismatch : ∀ env → TCMOk env
    (checkType ctx (TSort (STyp (TLMax ℓ TLZero))) (sortType (STyp (TLSuc TLZero)))) → ⊥
  open-mismatch env ok = case S.set-sound (S.join free S.base) S.base env ok (λ _ → 1) of λ ()

  @0 open-self : ∀ env → TCMOk env
    (checkType ctx (TSort (STyp (TLSuc ℓ))) (sortType (STyp (TLSuc ℓ)))) → ⊥
  open-self = S.reject-self (S.rise free)

-- Raw LevelLeq does not require either endpoint to have type Level.
-- A closed untyped fixed point separates that relation from predicativity
-- results for checked levels.
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.CoreMetatheory using (EvalRespecting; LevelLeq-no-suc-self)

@0 delta : Term mempty
delta = TLam "x" (TLSuc (TApp (TVar (⟨ "x" ⟩ inHere)) (TVar (⟨ "x" ⟩ inHere))))

@0 loop : Term mempty
loop = TApp delta delta

opaque
  unfolding ScopeThings RScope
  @0 unfold-loop : ReducesTo CtxEmpty loop (TLSuc loop)
  unfold-loop = ⟨ sing sig ⟩ (More {{More {{More {{None}}}}}} ⟨ refl ⟩)

@0 raw-cycle : CtxEmpty ⊢ TLSuc loop +[ Zero ]≤ˡ loop
raw-cycle = LLRedR unfold-loop LLRefl

@0 raw-sort : CtxEmpty ⊢ STyp (TLSuc loop) ≅ˢ STyp loop
raw-sort = CSortTyp raw-cycle (LLSucR LLRefl)

@0 incompatible : ∀ ρ → EvalRespecting ρ raw-cycle → ⊥
incompatible ρ = LevelLeq-no-suc-self ρ raw-cycle

@0 outside-symbolic : S.Symbolic CtxEmpty loop → ⊥
outside-symbolic l = S.no-cycle l raw-cycle

@0 outside-numeric : N.Numeric CtxEmpty loop → ⊥
outside-numeric l = N.no-cycle l raw-cycle

open import Agda.Core.Metatheory.CheckerTransfer using (check-worker)

@0 reject-loop : ∀ env → TCMOk env (checkType CtxEmpty loop levelType) → ⊥
reject-loop env (d , h) = reject (tcFuel env) (check-worker env h)
  where
    reject : ∀ fl → runTCM (checkTypeF {{fl = fl}} CtxEmpty loop levelType) env ≡ Right d → ⊥
    reject None ()
    reject (More {{None}}) ()
    reject (More {{More}}) ()

@0 reject-raw-self : ∀ env → TCMOk env
  (checkType CtxEmpty (TSort (STyp loop)) (sortType (STyp loop))) → ⊥
reject-raw-self env (d , h) = reject (tcFuel env) (check-worker env h)
  where
    reject : ∀ fl → runTCM (checkTypeF {{fl = fl}} CtxEmpty (TSort (STyp loop))
      (sortType (STyp loop))) env ≡ Right d → ⊥
    reject None ()
    reject (More {{None}}) ()
    reject (More {{More {{None}}}}) ()
    reject (More {{More {{More}}}}) ()
