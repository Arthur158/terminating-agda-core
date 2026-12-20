{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.TCM.Instances
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.Checkers.TypeCheck using (inferType; checkType)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.StablePrincipality
open import Agda.Core.Metatheory.StableConversion using (TypeEq; same; common)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Level; CastStable)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCAnn; EvCLevel)
open import Agda.Core.Metatheory.CheckerCompleteness using (synthesis)
import Agda.Core.Metatheory.TypedCompletenessAudit as T

module Agda.Core.Metatheory.StablePrincipalityAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

-- Strip two conversions, including a change to an annotated type.
@0 formed : WfType CtxEmpty levelType
formed = formation T.ref T.tree

@0 anchored : Anchored T.ref
anchored = tt , refl , common ReducesTo-refl-Level (evalC-reduces (EvCAnn EvCLevel)) tt

@0 compatible : CastStable CtxEmpty levelType T.alias
compatible = agree-stable TyLZero T.ref (tt , refl , same) anchored
  (1 , (TyLevel , tt) , tt) T.tree

-- Exercise both checker entry points, with distinct budgets.
@0 public-agreement : TypeEq CtxEmpty levelType T.alias
public-agreement =
  let i = MkTCEnv (sing sig) (fuel 12)
      j = MkTCEnv (sing sig) (fuel 18)
      d = snd (extract (runTCM (inferType CtxEmpty TLZero) i) tt)
      e = extract (runTCM (checkType CtxEmpty TLZero T.alias) j) tt
  in infer-check-agree {Γ = CtxEmpty} {u = TLZero} {i = i} {j} {d} {e}
    refl refl (tt , refl , same)
    (tt , refl , common ReducesTo-refl-Level (evalC-reduces (EvCAnn EvCLevel)) tt)

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  @0 cod : ∀ {@0 α} → Type (α ▸ "l")
  cod = sortType (STyp (TVar (⟨ "l" ⟩ inHere)))

  @0 ctx : Context (mempty ▸ "f")
  ctx = CtxExtend CtxEmpty "f" (El (SInf 0) (TPi QOmega "l" levelType cod))

  @0 f : Term (mempty ▸ "f")
  f = TVar (⟨ "f" ⟩ inHere)

  @0 first second : ctx ⊢ TApp f (TLSuc TLZero) ∶ sortType (STyp (TLSuc TLZero))
  first = TyApp {x = "l"} {c = cod} {q = QOmega} {b = levelType} TyTVar (TyLSuc TyLZero)
  second = TyApp {x = "l"} {c = cod} {q = QOmega} {b = levelType}
    (TyConv TyTVar CTypeRefl) (TyLSuc TyLZero)

  @0 dependent : synthesis first ≡ synthesis second
  dependent = unique first second (tt , same) (tt , same)

  @0 bound : ctx ⊢ TLet "y" (TApp f (TLSuc TLZero)) TLZero ∶ levelType
  bound = TyLet second TyLZero

  @0 let-example : Covered bound
  let-example = ((tt , same) , refl) , tt , refl

  @0 excluded : Covered (TyLam {Γ = CtxEmpty} {x = "l"} {a = levelType} {q = QOmega} TyLZero) → ⊥
  excluded ()
