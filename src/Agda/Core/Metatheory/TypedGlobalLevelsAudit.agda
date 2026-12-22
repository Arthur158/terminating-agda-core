{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Converter using (convertTermCheck)
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOkGen)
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
    local-kind consume-agree slot In.extend O.decide coerce-subRefl coerce-subBindKeep-id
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
