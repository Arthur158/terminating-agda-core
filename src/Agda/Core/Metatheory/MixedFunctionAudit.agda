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
import Agda.Core.Metatheory.LevelTreeSearch as S
import Agda.Core.Metatheory.ComputedLevelType as C

module Agda.Core.Metatheory.MixedFunctionAudit where

private
  lev = REl (RSTyp RLZero) RLevel
  l = RLMax RLZero RLZero
  endo = REl (RSTyp l) (RPi QOmega lev lev)
  raw = MkRawSignature
    (MkRawDefEntry "inc" QOmega endo (RFunctionDef (RLam (RLSuc (RVar 0)))) ∷
     MkRawDefEntry "double" QOmega endo
       (RFunctionDef (RLam (RApp (RDef 0) (RApp (RDef 0) (RVar 0))))) ∷ []) [] []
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
  checked = snd (extract (checkRawSignature (fuel 12)) tt)

  @0 doubleName : NameIn (Globals.defScope ig)
  doubleName = ⟨ "double" ⟩ inThere inHere

  @0 source : R.ctx ⊢ TApp R.f (TLMax TLZero TLZero) ~ TApp R.f TLZero ∶ levelType
  source = CNApp (CNVar refl) ReducesTo-refl-Pi (CLevel (LLMaxL LLZero LLZero) LLZero)

  @0 original : ∀ {t} → R.ctx ⊢ t ∶ levelType → R.ctx ⊢ TApp R.f t ∶ levelType
  original = TyApp {x = "x"} {c = levelType} {q = QOmega} {b = levelType} TyTVar

  -- The budget is for i, z and their declarations. It need not pay for
  -- the chain of calls to double and inc.
  @0 mixed : Context (mempty ▸ "i" ▸ "g" ▸ "z")
  mixed = CtxLet (CtxExtend (CtxExtend CtxEmpty "i" levelType) "g" R.fn)
    "z" (TLSuc (TVar (⟨ "i" ⟩ inThere inHere))) levelType

  @0 x g z f : Term (mempty ▸ "i" ▸ "g" ▸ "z")
  x = TVar (⟨ "i" ⟩ inThere (inThere inHere))
  g = TVar (⟨ "g" ⟩ inThere inHere)
  z = TVar (⟨ "z" ⟩ inHere)
  f = TDef doubleName

  @0 tx : mixed ⊢ x ∶ levelType
  tx = TyTVar
  @0 tz : mixed ⊢ z ∶ levelType
  tz = TyTVar
  @0 tg : mixed ⊢ g ∶ R.fn
  tg = TyTVar
  @0 global-double : mixed ⊢ f ∶ R.fn
  global-double = TyDef
  @0 fx : mixed ⊢ TApp f x ∶ levelType
  fx = TyApp global-double tx
  @0 fz : mixed ⊢ TApp f z ∶ levelType
  fz = TyApp global-double tz

  @0 direct-short : S.search mixed (fuel 6) (fuel 12) (TApp f z) ≡ Nothing
  direct-short = refl

  @0 via-alias : EventuallyOkGen (sing sig)
    (λ fl → convertTermCheck {{fl = fl}} mixed (TApp f z) (TLSuc (TApp f x)) levelType)
  via-alias = witness (fst <$> F.Check.Mixed.classify raw mixed checked (fuel 6) (sing sig) fz (TyLSuc fx))

  @0 found-alias : B.Found (B.classify (sing sig) mixed (TApp f z) (TLSuc (TApp f x)) levelType)
  found-alias = snd (require-present
    (F.Check.Mixed.classify raw mixed checked (fuel 6) (sing sig) fz (TyLSuc fx)) tt)

  @0 alias-apart : mixed ⊢ TApp f z ≅ TApp f x ∶ levelType → ⊥
  alias-apart = witness (fst <$> F.Check.Mixed.classify raw mixed checked (fuel 6) (sing sig) fz fx)

  @0 too-small : F.Check.Mixed.spine raw mixed checked (fuel 1) fz ≡ Nothing
  too-small = refl
  @0 used-function : F.Check.Mixed.spine raw mixed checked (fuel 6) tg ≡ Nothing
  used-function = refl

  -- A substitution image captures the alias under a lambda and uses a
  -- global chain there. The bound argument is supplied by the source.
  @0 image : Term (mempty ▸ "i" ▸ "g" ▸ "z")
  image = TLam "x" (TLMax (TVar (⟨ "x" ⟩ inHere))
    (TApp (TDef doubleName) (TVar (⟨ "z" ⟩ inThere inHere))))

  @0 under : CtxExtend mixed "x" levelType ⊢ TDef doubleName ∶ R.fn
  under = TyDef

  @0 typed-image : mixed ⊢ image ∶ R.fn
  typed-image = TyLam {a = levelType} {b = levelType}
    (TyLMax TyTVar (TyApp under TyTVar))

  @0 mixture : CtxSubst (SNil ▹ "f" ↦ image) R.ctx mixed
  mixture = ctxSubst-cons-extend {a = R.fn} ctxSubst-empty typed-image (tt , tt , tt)

  @0 via-source : EventuallyOk (sing sig)
    (λ _ → A.recover {σ = SNil ▹ "f" ↦ image} {Δ = mixed} (equations (from-context mixture)) source)
  via-source = witness (fst <$> F.Check.Mixed.recover-source raw mixed checked (fuel 6)
    mixture (sing sig) source C.exact (original (TyLMax TyLZero TyLZero)) (original TyLZero))
