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
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk; EventuallyOkGen)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (CtxSubst; ctxSubst-cons-extend; ctxSubst-empty; ReducesTo-refl-Pi;
   ReducesTo-refl-Level; composeSubst-liftBind-cons)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (substTerm-id; substTerm-ext; substTerm-comp; lookup-composeSubst; lookupSubst-cons-there-c;
   weakenTerm-id; weakenType-id)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ctxWk-refl)
open import Agda.Core.Metatheory.SubstitutionCongruence using (consume-agree)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl; coerce-subBindKeep-id)
open import Agda.Core.Metatheory.ReductionSubst using (equations; from-context)
open import Agda.Core.Metatheory.TypedLevelEvaluation using (local-kind)
open import Agda.Core.Metatheory.TypedOpenLevels using (module In; slot)
open import Agda.Core.Metatheory.ContextualConversion using (zeta)
open import Agda.Core.Metatheory.LambdaTransport using (finish)
import Agda.Core.Metatheory.ComputedLevelType as C
import Agda.Core.Metatheory.ComputingApplication as A
import Agda.Core.Metatheory.OpenLevels as O
import Agda.Core.Metatheory.TypedGlobalLevels as GL

module Agda.Core.Metatheory.ComputedLevelTypeAudit where

private
  raw = MkRawSignature [] [] []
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
    local-kind consume-agree slot In.extend O.decide coerce-subRefl coerce-subBindKeep-id
    substTerm-id substTerm-ext substTerm-comp lookup-composeSubst lookupSubst-cons-there-c
    composeSubst-liftBind-cons

  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 12)) tt)

  @0 hidden : ∀ {@0 α} → Term α → Type α
  hidden t = El levelSort (TLet "unused" t TLevel)

  @0 cast : ∀ {@0 α} {Γ : Context α} {t u} → Γ ⊢ u ∶ levelType → Γ ⊢ u ∶ hidden t
  cast {Γ = Γ} {t} d = TyConv d (CType CSortRefl
    (CTRedR (finish (zeta {x = "unused"} Γ t TLevel) ReducesTo-refl-Level) CTRefl))

  @0 z : CtxEmpty ⊢ TLZero ∶ hidden TLZero
  z = cast TyLZero
  @0 one : CtxEmpty ⊢ TLSuc TLZero ∶ hidden TLZero
  one = cast (TyLSuc TyLZero)
  @0 mx : CtxEmpty ⊢ TLMax TLZero TLZero ∶ hidden TLZero
  mx = cast (TyLMax TyLZero TyLZero)

  @0 positive : EventuallyOkGen (sing sig) (λ i →
    convertTermCheck {{fl = i}} CtxEmpty (TLMax TLZero TLZero) TLZero (hidden TLZero))
  positive = witness (GL.Check.classify-computed raw (sing sig) (fuel 4) checked tt mx z)

  @0 negative : CtxEmpty ⊢ TLSuc TLZero ≅ TLZero ∶ hidden TLZero → ⊥
  negative = witness (GL.Check.classify-computed raw (sing sig) (fuel 4) checked tt one z)

  @0 exhausted : C.inspect (sing sig) None CtxEmpty (hidden TLZero) ≡ Nothing
  exhausted = refl
  @0 other-head : C.inspect (sing sig) (fuel 4) CtxEmpty (El levelSort (TSort levelSort)) ≡ Nothing
  other-head = refl
  @0 irrelevant : C.inspect (sing sig) (fuel 4) CtxEmpty (El (SProp TLZero) TLevel) ≡ Nothing
  irrelevant = refl

  -- The left and right codomains mention different arguments. Neither
  -- endpoint is retyped at Level before recovery.
  @0 cod : ∀ {@0 α} → Type (α ▸ "x")
  cod = hidden (TVar (⟨ "x" ⟩ inHere))
  @0 arrow : ∀ {@0 α} → Type α
  arrow = El (STyp (TLMax TLZero TLZero)) (TPi QOmega "x" levelType cod)
  @0 ctx : Context (mempty ▸ "f")
  ctx = CtxExtend CtxEmpty "f" arrow
  @0 f : Term (mempty ▸ "f")
  f = TVar (⟨ "f" ⟩ inHere)
  @0 source : ctx ⊢ TApp f (TLMax TLZero TLZero) ~ TApp f TLZero ∶ hidden (TLMax TLZero TLZero)
  source = CNApp (CNVar refl) ReducesTo-refl-Pi (CLevel (LLMaxL LLZero LLZero) LLZero)

  @0 original : ∀ {t} → ctx ⊢ t ∶ levelType → ctx ⊢ TApp f t ∶ hidden t
  original = TyApp {x = "x"} {c = cod} {q = QOmega} {b = levelType} TyTVar

  @0 ident : Term mempty
  ident = TLam "x" (TVar (⟨ "x" ⟩ inHere))

  @0 cs : CtxSubst (SNil ▹ "f" ↦ ident) ctx CtxEmpty
  cs = ctxSubst-cons-extend {a = arrow} ctxSubst-empty
    (TyLam {a = levelType} {b = cod} (cast TyTVar)) tt

  @0 recovered : EventuallyOk (sing sig)
    (λ _ → A.recover {σ = SNil ▹ "f" ↦ ident} {Δ = CtxEmpty} (equations (from-context cs)) source)
  recovered = witness (GL.Check.recover-computed raw cs (sing sig) source (fuel 4) checked tt
    (original (TyLMax TyLZero TyLZero)) (original TyLZero))
