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
open import Agda.Core.Metatheory.TypedOpenLevels using (slot; module In)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  (substTerm-id; substTerm-ext; substTerm-comp; lookup-composeSubst; lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.CoreSubjectReduction using (composeSubst-liftBind-cons)
open import Agda.Core.Metatheory.SubstitutionCongruence using (consume-agree)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl; coerce-subBindKeep-id)
import Agda.Core.Metatheory.GlobalLevels as G
import Agda.Core.Metatheory.TypedGlobalLevels as GL
import Agda.Core.Metatheory.ProductionCorrectness as PC
import Agda.Core.Metatheory.OpenLevels as O

module Agda.Core.Metatheory.TypedGlobalLevelsAudit where

private
  lev = REl (RSTyp RLZero) RLevel
  inc = RAnn (RLam (RLSuc (RVar 0))) (REl (RSTyp RLZero) (RPi QOmega lev lev))
  raw = MkRawSignature
    (MkRawDefEntry "two" QOmega lev (RFunctionDef (RApp inc (RDef 1))) ∷
     MkRawDefEntry "one" QOmega lev (RFunctionDef (RLSuc (RDef 3))) ∷
     MkRawDefEntry "unknown" QOmega lev RAxiomDef ∷
     MkRawDefEntry "zero" QOmega lev (RFunctionDef RLZero) ∷
     MkRawDefEntry "wrapped" QOmega lev (RFunctionDef (RLSuc (RDef 2))) ∷ []) [] []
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
    inBindCase-there ctxSubst-cons-extend ctxSubst-empty weakenTerm-id weakenType-id ctxWk-refl weaken-getType weakenType-subst
    R.fn R.f R.ctx R.ident R.image-typed local-kind consume-agree slot In.extend O.decide coerce-subRefl coerce-subBindKeep-id
    substTerm-id substTerm-ext substTerm-comp lookup-composeSubst lookupSubst-cons-there-c
    composeSubst-liftBind-cons G.lookup-calls PC.WithRawSig.wfFullSig-defs PC.WithRawSig.lookupWfDefTab

  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 24)) tt)

  @0 two one unknown : ∀ {@0 α} → Term α
  two = TDef (⟨ "two" ⟩ (Zero ⟨ IsZero refl ⟩))
  one = TDef (⟨ "one" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩))
  unknown = TDef (⟨ "unknown" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩))

  @0 typed-two : ∀ {@0 α} {Γ : Context α} → Γ ⊢ two ∶ levelType
  typed-two = TyDef
  @0 typed-one : CtxEmpty ⊢ one ∶ levelType
  typed-one = TyDef
  @0 typed-unknown : CtxEmpty ⊢ unknown ∶ levelType
  typed-unknown = TyDef

  @0 unsupported : GL.Check.classify raw (sing sig) checked tt typed-unknown typed-one ≡ Nothing
  unsupported = refl

  -- A supported outer constructor must not hide an opaque dependency.
  @0 wrapped : Term mempty
  wrapped = TDef (⟨ "wrapped" ⟩ (Suc (Suc (Suc (Suc Zero))) ⟨
    IsSuc (IsSuc (IsSuc (IsSuc (IsZero refl)))) ⟩))
  @0 typed-wrapped : CtxEmpty ⊢ wrapped ∶ levelType
  typed-wrapped = TyDef
  @0 indirect : GL.Check.classify raw (sing sig) checked tt typed-one typed-wrapped ≡ Nothing
  indirect = refl

  @0 unequal : CtxEmpty ⊢ two ≅ one ∶ levelType → ⊥
  unequal = witness (GL.Check.classify raw (sing sig) checked tt typed-two typed-one)

  @0 ctx : Context (mempty ▸ "i")
  ctx = CtxExtend CtxEmpty "i" levelType
  @0 i : Term (mempty ▸ "i")
  i = TVar (⟨ "i" ⟩ inHere)

  @0 lhs : ctx ⊢ TLMax two i ∶ levelType
  lhs = TyLMax typed-two TyTVar
  @0 rhs : ctx ⊢ TLMax i (TLSuc (TLSuc TLZero)) ∶ levelType
  rhs = TyLMax TyTVar (TyLSuc (TyLSuc TyLZero))

  @0 equal : EventuallyOkGen (sing sig)
    (λ fl → convertTermCheck {{fl = fl}} ctx (TLMax two i) (TLMax i (TLSuc (TLSuc TLZero))) levelType)
  equal = witness (GL.Check.classify raw (sing sig) checked (refl , tt) lhs rhs)

  -- Substitution turns a neutral function into a lambda capturing both
  -- the free level i and the previously checked constant two.
  @0 source : R.ctx ⊢ TApp R.f (TLMax TLZero TLZero) ~ TApp R.f TLZero ∶ levelType
  source = CNApp (CNVar refl) ReducesTo-refl-Pi (CLevel (LLMaxL LLZero LLZero) LLZero)

  @0 fn : Term (mempty ▸ "i")
  fn = TLam "x" (TLMax (TVar (⟨ "x" ⟩ inHere)) (TLMax two (TVar (⟨ "i" ⟩ inThere inHere))))

  @0 typed-fn : ctx ⊢ fn ∶ R.fn
  typed-fn = TyLam {a = levelType} {b = levelType} (TyLMax TyTVar (TyLMax typed-two TyTVar))

  @0 law : Equations (SNil ▹ "f" ↦ fn) R.ctx ctx
  law = equations λ where
    (Zero ⟨ IsZero refl ⟩) _ ()
    (Suc _ ⟨ IsSuc () ⟩)

  @0 recovered : EventuallyOk (sing sig) (λ _ → A.recover law source)
  recovered = witness (GL.Check.Recovery.recover raw law (sing sig) source refl checked
    (refl , tt) (TyApp typed-fn (TyLMax TyLZero TyLZero)) (TyApp typed-fn TyLZero))

  @0 original : ∀ {t} → R.ctx ⊢ t ∶ levelType → R.ctx ⊢ TApp R.f t ∶ levelType
  original = TyApp {x = "x"} {c = levelType} {q = QOmega} {b = levelType} TyTVar

  -- This route never constructs a typing of either substituted application.
  @0 from-source : EventuallyOk (sing sig) (λ _ → A.recover law source)
  from-source = witness (GL.Check.Recovery.from-source raw law (sing sig) source checked
    (refl , tt) (GL.Check.bind-image GL.Check.empty typed-fn)
    (original (TyLMax TyLZero TyLZero)) (original TyLZero))

  @0 opaque-fn : ctx ⊢ TLam "x" unknown ∶ R.fn
  opaque-fn = TyLam {a = levelType} {b = levelType} TyDef

  @0 opaque-law : Equations (SNil ▹ "f" ↦ TLam "x" unknown) R.ctx ctx
  opaque-law = equations λ where
    (Zero ⟨ IsZero refl ⟩) _ ()
    (Suc _ ⟨ IsSuc () ⟩)

  @0 unsupported-image : Maybe (Either (EventuallyOk (sing sig) (λ _ → A.recover opaque-law source))
    (ctx ⊢ TApp (TLam "x" unknown) (TLMax TLZero TLZero) ≅ TApp (TLam "x" unknown) TLZero ∶ levelType → ⊥))
  unsupported-image = GL.Check.Recovery.from-source raw opaque-law (sing sig) source checked
    (refl , tt) (GL.Check.bind-image GL.Check.empty opaque-fn)
    (original (TyLMax TyLZero TyLZero)) (original TyLZero)
  @0 inconclusive : unsupported-image ≡ Nothing
  inconclusive = refl

  @0 typed-substitution : CtxSubst (SNil ▹ "f" ↦ fn) R.ctx ctx
  typed-substitution = ctxSubst-cons-extend {a = R.fn} ctxSubst-empty typed-fn (tt , tt , tt)

  @0 typed-recovery : EventuallyOk (sing sig)
    (λ _ → A.recover {σ = SNil ▹ "f" ↦ fn} {Δ = ctx} (equations (from-context typed-substitution)) source)
  typed-recovery = witness (GL.Check.recover-typed raw typed-substitution (sing sig) source checked
    (refl , tt) (original (TyLMax TyLZero TyLZero)) (original TyLZero))

  -- The older slot is opaque. Requiring a total environment would
  -- reject both comparisons even though only one refers to that slot.
  @0 larger : Context (mempty ▸ "z" ▸ "f")
  larger = CtxExtend (CtxExtend CtxEmpty "z" levelType) "f" R.fn
  @0 func bound outer : Term (mempty ▸ "z" ▸ "f")
  func = TVar (⟨ "f" ⟩ inHere)
  bound = TLet "y" TLZero (TVar (⟨ "y" ⟩ inHere))
  outer = TLet "y" TLZero (TVar (⟨ "z" ⟩ inThere (inThere inHere)))

  @0 images₂ : (mempty ▸ "z" ▸ "f") ⇒ mempty
  images₂ = (SNil ▹ "z" ↦ unknown) ▹ "f" ↦ R.ident
  @0 cs : CtxSubst images₂ larger CtxEmpty
  cs = ctxSubst-cons-extend {a = R.fn}
    (ctxSubst-cons-extend {a = levelType} ctxSubst-empty typed-unknown tt) R.image-typed tt

  @0 all-required : GL.Check.At.from-typing raw CtxEmpty checked tt cs ≡ Nothing
  all-required = refl

  @0 compare-self : ∀ t → larger ⊢ TApp func t ~ TApp func t ∶ levelType
  compare-self t = CNApp (CNVar refl) ReducesTo-refl-Pi CRefl

  @0 call : ∀ {t} → larger ⊢ t ∶ levelType → larger ⊢ TApp func t ∶ levelType
  call = TyApp {x = "x"} {c = levelType} {q = QOmega} {b = levelType} TyTVar
  @0 local-arg : larger ⊢ TApp func bound ∶ levelType
  local-arg = call (TyLet TyLZero TyTVar)
  @0 outer-arg : larger ⊢ TApp func outer ∶ levelType
  outer-arg = call (TyLet TyLZero TyTVar)

  @0 compare-bound : larger ⊢ TApp func bound ~ TApp func TLZero ∶ levelType
  compare-bound = CNApp (CNVar refl) ReducesTo-refl-Pi
    (CRedL (⟨ sing sig ⟩ (fuel 6 ⟨ refl ⟩)) CRefl)

  @0 skips-opaque : EventuallyOk (sing sig)
    (λ _ → A.recover {σ = images₂} {Δ = CtxEmpty} (equations (from-context cs)) compare-bound)
  skips-opaque = witness (GL.Check.recover-typed raw cs (sing sig) compare-bound
    checked tt local-arg (call TyLZero))

  @0 needs-opaque : GL.Check.recover-typed raw cs (sing sig) (compare-self outer)
    checked tt outer-arg outer-arg ≡ Nothing
  needs-opaque = refl
