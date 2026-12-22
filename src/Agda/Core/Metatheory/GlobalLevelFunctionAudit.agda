{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Converter using (convertTermCheck)
open import Agda.Core.Metatheory.CoreSubjectReduction using (inBindCase-there; CtxSubst; ctxSubst-cons-extend; ctxSubst-empty)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (weakenTerm-id; weakenType-id; weakenType-subst)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ctxWk-refl; weaken-getType)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations; from-context)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
import Agda.Core.Metatheory.ResumedConversionAudit as R
import Agda.Core.Metatheory.ComputingApplication as A
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOkGen; EventuallyOk)
open import Agda.Core.Metatheory.TypedLevelEvaluation using (local-kind)
open import Agda.Core.Metatheory.TypedOpenLevels using (Levels; slot; module In)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (substTerm-id; substTerm-ext; substTerm-comp; lookup-composeSubst; lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.CoreSubjectReduction using (composeSubst-liftBind-cons)
open import Agda.Core.Metatheory.SubstitutionCongruence using (consume-agree)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl; coerce-subBindKeep-id)
import Agda.Core.Metatheory.GlobalLevels as G
import Agda.Core.Metatheory.ProductionCorrectness as PC
import Agda.Core.Metatheory.OpenLevels as O

import Agda.Core.Metatheory.GlobalLevelFunctions as F
import Agda.Core.Metatheory.LevelSearchRecovery as B
import Agda.Core.Metatheory.ComputedLevelType as C

module Agda.Core.Metatheory.GlobalLevelFunctionAudit where

private
  lev = REl (RSTyp RLZero) RLevel
  l = RLMax RLZero RLZero
  endo = REl (RSTyp l) (RPi QOmega lev lev)
  twiceTy = REl (RSTyp (RLMax l l)) (RPi QOmega endo endo)
  raw = MkRawSignature
    (MkRawDefEntry "inc" QOmega endo (RFunctionDef (RLam (RLSuc (RVar 0)))) ∷
     MkRawDefEntry "twice" QOmega twiceTy
       (RFunctionDef (RLam (RLam (RApp (RVar 1) (RApp (RVar 1) (RVar 0)))))) ∷
     MkRawDefEntry "opaqueFn" QOmega endo RAxiomDef ∷ []) [] []
  open SC.Scoped raw
  instance
    @0 ig : Globals
    ig = buildGlobals raw

  @0 present : ∀ {P : Set} → Maybe P → Set
  present (Just _) = ⊤
  present Nothing = ⊥

  @0 require-present : ∀ {P : Set} (d : Maybe P) → present d → P
  require-present (Just p) _ = p

  @0 Outcome : ∀ {P Q : Set} → Maybe (Either P Q) → Set
  Outcome {P} (Just (Left _)) = P
  Outcome {_} {Q} (Just (Right _)) = Q
  Outcome Nothing = ⊤

  @0 witness : ∀ {P Q : Set} (d : Maybe (Either P Q)) → Outcome d
  witness (Just (Left p)) = p
  witness (Just (Right q)) = q
  witness Nothing = tt

opaque
  unfolding ScopeThings RScope ScopeCheckThings extScope subExtScope subToSubst
    inBindCase-there ctxSubst-cons-extend ctxSubst-empty weakenTerm-id weakenType-id ctxWk-refl weaken-getType weakenType-subst
    R.fn R.f R.ctx local-kind consume-agree slot In.extend O.decide coerce-subRefl coerce-subBindKeep-id
    substTerm-id substTerm-ext substTerm-comp lookup-composeSubst lookupSubst-cons-there-c
    composeSubst-liftBind-cons G.lookup-calls PC.WithRawSig.wfFullSig-defs PC.WithRawSig.lookupWfDefTab

  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 24)) tt)

  @0 ctx : Context (mempty ▸ "i" ▸ "j")
  ctx = CtxExtend (CtxExtend CtxEmpty "i" levelType) "j" levelType

  @0 levels : Levels ctx
  levels = refl , refl , tt

  @0 i inc twice unknown result : Term (mempty ▸ "i" ▸ "j")
  i = TVar (⟨ "i" ⟩ inThere inHere)
  inc = TDef (⟨ "inc" ⟩ inHere)
  twice = TDef (⟨ "twice" ⟩ inThere inHere)
  unknown = TDef (⟨ "opaqueFn" ⟩ inThere (inThere inHere))
  result = TApp (TApp twice inc) i

  @0 ti : ctx ⊢ i ∶ levelType
  ti = TyTVar
  @0 step : ctx ⊢ inc ∶ R.fn
  step = TyDef
  @0 iter : ctx ⊢ twice ∶ El (STyp (TLMax (TLMax TLZero TLZero) (TLMax TLZero TLZero)))
    (TPi QOmega "x" R.fn R.fn)
  iter = TyDef
  @0 partial : ctx ⊢ TApp twice inc ∶ R.fn
  partial = TyApp iter step
  @0 run : ctx ⊢ result ∶ levelType
  run = TyApp partial ti

  @0 positive : EventuallyOkGen (sing sig)
    (λ fl → convertTermCheck {{fl = fl}} ctx result (TLSuc (TLSuc i)) levelType)
  positive = witness (fst <$> F.Check.At.classify raw ctx checked levels (sing sig) run (TyLSuc (TyLSuc ti)))

  @0 negative : ctx ⊢ result ≅ TLSuc i ∶ levelType → ⊥
  negative = witness (fst <$> F.Check.At.classify raw ctx checked levels (sing sig) run (TyLSuc ti))

  @0 opaque-typing : ctx ⊢ unknown ∶ R.fn
  opaque-typing = TyDef
  @0 opaque-call : ctx ⊢ TApp unknown i ∶ levelType
  opaque-call = TyApp opaque-typing ti
  @0 unsupported : F.Check.At.spine raw ctx checked levels opaque-call ≡ Nothing
  unsupported = refl

  @0 threshold : B.Found (B.classify (sing sig) ctx result (TLSuc (TLSuc i)) levelType)
  threshold = snd (require-present (F.Check.At.classify raw ctx checked levels (sing sig) run (TyLSuc (TyLSuc ti))) tt)

  -- Replace a neutral function by the partial application twice inc.
  @0 source : R.ctx ⊢ TApp R.f (TLMax TLZero TLZero) ~ TApp R.f TLZero ∶ levelType
  source = CNApp (CNVar refl) ReducesTo-refl-Pi (CLevel (LLMaxL LLZero LLZero) LLZero)

  @0 cs : CtxSubst (SNil ▹ "f" ↦ TApp twice inc) R.ctx ctx
  cs = ctxSubst-cons-extend {a = R.fn} ctxSubst-empty partial (tt , tt)

  @0 recovered : EventuallyOk (sing sig)
    (λ _ → A.recover {σ = SNil ▹ "f" ↦ TApp twice inc} {Δ = ctx} (equations (from-context cs)) source)
  recovered = witness (fst <$> F.Check.At.recover raw ctx checked levels
    (equations (from-context cs)) (sing sig) source C.exact
    (TyApp partial (TyLMax TyLZero TyLZero)) (TyApp partial TyLZero))
