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
open import Agda.Core.Metatheory.TypedLevelEvaluation using (local-kind; shape)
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
     MkRawDefEntry "opaqueFn" QOmega endo RAxiomDef ∷
     MkRawDefEntry "four" QOmega endo
       (RFunctionDef (RLam (RApp (RDef 4) (RApp (RDef 4) (RVar 0))))) ∷
     MkRawDefEntry "double" QOmega endo
       (RFunctionDef (RLam (RApp (RApp (RDef 1) (RDef 0)) (RVar 0)))) ∷
     MkRawDefEntry "blocked" QOmega endo
       (RFunctionDef (RLam (RApp (RDef 2) (RVar 0)))) ∷ []) [] []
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

  -- four refers forward to double twice. Each branch calls twice on
  -- the earlier inc. The shared dependency must be available to both.
  @0 fourName : NameIn (Globals.defScope ig)
  fourName = ⟨ "four" ⟩ inThere (inThere (inThere inHere))

  @0 four blocked : Term (mempty ▸ "i" ▸ "j")
  four = TDef fourName
  blocked = TDef (⟨ "blocked" ⟩ inThere (inThere (inThere (inThere (inThere inHere)))))

  @0 tf : ctx ⊢ four ∶ R.fn
  tf = TyDef
  @0 tb : ctx ⊢ blocked ∶ R.fn
  tb = TyDef
  @0 chain : ctx ⊢ TApp four i ∶ levelType
  chain = TyApp tf ti
  @0 through-axiom : ctx ⊢ TApp blocked i ∶ levelType
  through-axiom = TyApp tb ti

  @0 shared : EventuallyOkGen (sing sig)
    (λ fl → convertTermCheck {{fl = fl}} ctx (TApp four i) (TLSuc (TLSuc (TLSuc (TLSuc i)))) levelType)
  shared = witness (fst <$> F.Check.At.classify raw ctx checked levels (sing sig)
    chain (TyLSuc (TyLSuc (TyLSuc (TyLSuc ti)))))

  @0 distinct : ctx ⊢ TApp four i ≅ result ∶ levelType → ⊥
  distinct = witness (fst <$> F.Check.At.classify raw ctx checked levels (sing sig) chain run)

  @0 hidden-axiom : F.Check.At.spine raw ctx checked levels through-axiom ≡ Nothing
  hidden-axiom = refl

  -- Simulate entering four with inc already on the path.
  @0 back-edge : F.Check.At.descend raw ctx checked levels (rawDefs raw)
    (λ i → i == 0) fourName (shape (R.fn {α = mempty})) ≡ Nothing
  back-edge = refl

  @0 four-subst : CtxSubst (SNil ▹ "f" ↦ four) R.ctx ctx
  four-subst = ctxSubst-cons-extend {a = R.fn} ctxSubst-empty tf tt

  @0 original : ∀ {t} → R.ctx ⊢ t ∶ levelType → R.ctx ⊢ TApp R.f t ∶ levelType
  original = TyApp {x = "x"} {c = levelType} {q = QOmega} {b = levelType} TyTVar

  @0 from-source : EventuallyOk (sing sig)
    (λ _ → A.recover {σ = SNil ▹ "f" ↦ four} {Δ = ctx} (equations (from-context four-subst)) source)
  from-source = witness (fst <$> F.Check.At.recover-source raw ctx checked levels
    four-subst (sing sig) source C.exact
    (original (TyLMax TyLZero TyLZero)) (original TyLZero))
