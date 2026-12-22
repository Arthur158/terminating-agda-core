{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Converter using (convertTermCheck)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (CtxSubst; ctxSubst-cons-extend; ctxSubst-empty; ReducesTo-refl-Pi; composeSubst-liftBind-cons)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (weakenTerm-id; weakenType-id; substTerm-id; substTerm-ext; substTerm-comp;
   lookup-composeSubst; lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ctxWk-refl)
open import Agda.Core.Metatheory.ReductionSubst using (equations; from-context)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOkGen; EventuallyOk)
open import Agda.Core.Metatheory.TypedLevelEvaluation using (local-kind)
open import Agda.Core.Metatheory.TypedOpenLevels using (module In)
open import Agda.Core.Metatheory.SubstitutionCongruence using (consume-agree)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl; coerce-subBindKeep-id)
import Agda.Core.Metatheory.ResumedConversionAudit as R
import Agda.Core.Metatheory.ComputingApplication as A
import Agda.Core.Metatheory.TypedGlobalLevels as GL
import Agda.Core.Metatheory.OpenLevels as O
import Agda.Core.Metatheory.LevelTreeSearch as S

import Agda.Core.Metatheory.LevelSearchRecovery as B

import Agda.Core.Metatheory.MixedLevelBudget as M
import Agda.Core.Metatheory.LevelTree as T
import Agda.Core.Metatheory.ComputedLevelType as C
import Agda.Core.Metatheory.ProductionCorrectness as PC
open import Agda.Core.Metatheory.NeutralReduction using (neutral)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-LSuc)

module Agda.Core.Metatheory.MixedLevelAudit where

private
  lev = REl (RSTyp RLZero) RLevel
  raw = MkRawSignature (MkRawDefEntry "inc" QOmega (REl (RSTyp (RLMax RLZero RLZero)) (RPi QOmega lev lev))
    (RFunctionDef (RLam (RLSuc (RVar 0)))) ∷ []) [] []
  open SC.Scoped raw
  instance
    @0 ig : Globals
    ig = buildGlobals raw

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
    ctxSubst-cons-extend ctxSubst-empty weakenTerm-id weakenType-id ctxWk-refl
    local-kind consume-agree In.extend O.decide coerce-subRefl coerce-subBindKeep-id
    substTerm-id substTerm-ext substTerm-comp lookup-composeSubst lookupSubst-cons-there-c
    composeSubst-liftBind-cons R.fn R.f R.ctx PC.WithRawSig.wfFullSig-defs PC.WithRawSig.lookupWfDefTab

  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 12)) tt)

  -- i : Level, g : Level → Level, z = suc i : Level
  @0 ctx : Context (mempty ▸ "i" ▸ "g" ▸ "z")
  ctx = CtxLet (CtxExtend (CtxExtend CtxEmpty "i" levelType) "g" R.fn)
    "z" (TLSuc (TVar (⟨ "i" ⟩ inThere inHere))) levelType

  @0 i g z : Term (mempty ▸ "i" ▸ "g" ▸ "z")
  i = TVar (⟨ "i" ⟩ inThere (inThere inHere))
  g = TVar (⟨ "g" ⟩ inThere inHere)
  z = TVar (⟨ "z" ⟩ inHere)

  @0 ti : ctx ⊢ i ∶ levelType
  ti = TyTVar
  @0 tz : ctx ⊢ z ∶ levelType
  tz = TyTVar
  @0 tg : ctx ⊢ TApp g i ∶ levelType
  tg = TyApp {x = "x"} {c = levelType} {q = QOmega} {b = levelType} TyTVar ti

  @0 alias : EventuallyOkGen (sing sig)
    (λ fl → convertTermCheck {{fl = fl}} ctx z (TLSuc i) levelType)
  alias = witness (GL.Check.classify-mixed raw (sing sig) (fuel 12) checked tz (TyLSuc ti))

  @0 apart : ctx ⊢ z ≅ i ∶ levelType → ⊥
  apart = witness (GL.Check.classify-mixed raw (sing sig) (fuel 12) checked tz ti)

  @0 unsupported : GL.Check.classify-mixed raw (sing sig) (fuel 12) checked tg ti ≡ Nothing
  unsupported = refl
  @0 shallow : S.search ctx (fuel 12) (fuel 1) z ≡ Nothing
  shallow = refl
  @0 not-level : S.search ctx (fuel 12) (fuel 12) g ≡ Nothing
  not-level = refl

  @0 fn : Term (mempty ▸ "i" ▸ "g" ▸ "z")
  fn = TLam "x" (TLMax (TVar (⟨ "x" ⟩ inHere)) (TVar (⟨ "z" ⟩ inThere inHere)))
  @0 typed : ctx ⊢ fn ∶ R.fn
  typed = TyLam {a = levelType} {b = levelType} (TyLMax TyTVar TyTVar)
  @0 cs : CtxSubst (SNil ▹ "f" ↦ fn) R.ctx ctx
  cs = ctxSubst-cons-extend {a = R.fn} ctxSubst-empty typed (tt , tt)

  @0 source : R.ctx ⊢ TApp R.f (TLMax TLZero TLZero) ~ TApp R.f TLZero ∶ levelType
  source = CNApp (CNVar refl) ReducesTo-refl-Pi (CLevel (LLMaxL LLZero LLZero) LLZero)
  @0 original : ∀ {t} → R.ctx ⊢ t ∶ levelType → R.ctx ⊢ TApp R.f t ∶ levelType
  original = TyApp {x = "x"} {c = levelType} {q = QOmega} {b = levelType} TyTVar

  @0 recovered : EventuallyOk (sing sig)
    (λ _ → A.recover {σ = SNil ▹ "f" ↦ fn} {Δ = ctx} (equations (from-context cs)) source)
  recovered = witness (GL.Check.recover-mixed raw cs (sing sig) source (fuel 12) checked
    (original (TyLMax TyLZero TyLZero)) (original TyLZero))

  -- The bounded search observes production reduction directly. Here
  -- the substituted global function has positive arity.
  @0 inc : Term (mempty ▸ "i" ▸ "g" ▸ "z")
  inc = TDef (⟨ "inc" ⟩ inHere)
  @0 typed-inc : ctx ⊢ inc ∶ R.fn
  typed-inc = TyDef
  @0 applied : ctx ⊢ TApp inc i ∶ levelType
  applied = TyApp typed-inc ti
  @0 global-alias : EventuallyOkGen (sing sig)
    (λ fl → convertTermCheck {{fl = fl}} ctx (TApp inc i) z levelType)
  global-alias = witness (B.classify (sing sig) ctx (TApp inc i) z levelType (fuel 12))
  @0 global-apart : ctx ⊢ TApp inc i ≅ i ∶ levelType → ⊥
  global-apart = witness (B.classify (sing sig) ctx (TApp inc i) i levelType (fuel 12))
  @0 exhausted : B.classify (sing sig) ctx (TApp inc i) z levelType (fuel 1) ≡ Nothing
  exhausted = refl

  @0 global-cs : CtxSubst (SNil ▹ "f" ↦ inc) R.ctx ctx
  global-cs = ctxSubst-cons-extend {a = R.fn} ctxSubst-empty typed-inc tt
  @0 global-recovered : EventuallyOk (sing sig)
    (λ _ → A.recover {σ = SNil ▹ "f" ↦ inc} {Δ = ctx} (equations (from-context global-cs)) source)
  global-recovered = witness (B.At.recover {σ = SNil ▹ "f" ↦ inc} {Δ = ctx}
    (equations (from-context global-cs)) (sing sig) source (fuel 12))

  -- No local budget is specified. The alias demands a tree for its body.
  -- The intervening free function has no interpretation.
  module @0 Budget = M.At raw ctx checked

  @0 i-known : Budget.Demand ti
  i-known = Budget.free (⟨ "i" ⟩ inThere (inThere inHere)) C.exact refl

  @0 z-known : Budget.Demand tz
  z-known = Budget.alias (⟨ "z" ⟩ inHere) {u = TLSuc i} C.exact refl
    (T.rise ReducesTo-refl-LSuc (T.atom (neutral (CNVar refl)) refl)) C.exact

  @0 inferred : B.Found (Budget.compare-levels (sing sig) applied tz)
  inferred = Budget.compare-levels-ok (sing sig) applied tz (tt , i-known) z-known

  @0 captured : ctx ⊢ TApp fn i ∶ levelType
  captured = TyApp typed ti

  @0 under-binder : B.Found (Budget.compare-levels (sing sig) captured tz)
  under-binder = Budget.compare-levels-ok (sing sig) captured tz ((tt , z-known) , i-known) z-known

  @0 demanded-function : Budget.Demand tg → ⊥
  demanded-function h = fst h

  @0 automatic-alias : EventuallyOkGen (sing sig)
    (λ fl → convertTermCheck {{fl = fl}} ctx (TApp inc i) z levelType)
  automatic-alias = witness (fst <$> Budget.certify (sing sig) applied tz)

  @0 automatic-apart : ctx ⊢ z ≅ i ∶ levelType → ⊥
  automatic-apart = witness (fst <$> Budget.certify (sing sig) tz ti)

  @0 reject-used : Budget.infer tg ≡ Nothing
  reject-used = refl

  -- The second alias depends on the first and shares its free leaf.
  @0 more : Context (mempty ▸ "i" ▸ "g" ▸ "z" ▸ "w")
  more = CtxLet ctx "w" (TLMax z i) levelType

  @0 w older-z : Term (mempty ▸ "i" ▸ "g" ▸ "z" ▸ "w")
  w = TVar (⟨ "w" ⟩ inHere)
  older-z = TVar (⟨ "z" ⟩ inThere inHere)

  @0 tw : more ⊢ w ∶ levelType
  tw = TyTVar
  @0 toz : more ⊢ older-z ∶ levelType
  toz = TyTVar

  @0 nested : EventuallyOkGen (sing sig)
    (λ fl → convertTermCheck {{fl = fl}} more w older-z levelType)
  nested = witness (fst <$> M.At.certify raw more checked (sing sig) tw toz)
