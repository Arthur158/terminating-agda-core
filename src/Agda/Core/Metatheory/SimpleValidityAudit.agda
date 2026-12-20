{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CheckerAgreementAudit using (from-just)
open import Agda.Core.Metatheory.SimpleRecognition
import Agda.Core.Metatheory.SimpleValidity as V
import Agda.Core.Metatheory.CheckPath as P
import Agda.Core.Metatheory.TraceValidityAudit as T
import Agda.Core.Metatheory.RecursiveValidity as R

module Agda.Core.Metatheory.SimpleValidityAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 32)

  @0 passes : ∀ {A : Set} → Maybe (Either TCError A) → Set
  passes (Just (Right _)) = ⊤
  passes _ = ⊥

  @0 obtain : ∀ {A : Set} (r : Maybe (Either TCError A)) → passes r → A
  obtain (Just (Right h)) _ = h

  @0 fails : ∀ {A : Set} → Maybe (Either TCError A) → Set
  fails (Just (Left _)) = ⊤
  fails _ = ⊥

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst T.mixed T.arrow

  -- A previous audit used separate certificate search. Here all
  -- recursive evidence comes from the successful check itself.
  @0 mixed : P.Accepted ρ CtxEmpty T.mixed T.arrow
  mixed = obtain (check ρ CtxEmpty T.mixed T.arrow) tt

  @0 below : P.Below (P.path ρ (fst (snd mixed)))
  below = V.discharge ρ (from-just (context CtxEmpty) tt) (from-just (term T.mixed) tt)
    (from-just (shape T.arrow) tt) (fst (snd mixed))

  @0 cannot-infer : fails (infer ρ CtxEmpty T.mixed)
  cannot-infer = tt

  @0 endo : ∀ {@0 α} → Type α
  endo = El (STyp (TLMax TLZero TLZero)) (TPi QOmega "l" levelType levelType)

  @0 twice-type : Type mempty
  twice-type = El (STyp (TLMax (TLMax TLZero TLZero) (TLMax TLZero TLZero)))
    (TPi QOmega "fn" endo endo)

  @0 twice : Term mempty
  twice = TAnn (TLam "f" (TLam "x"
    (TApp (TVar (⟨ "f" ⟩ (inThere inHere)))
      (TApp (TVar (⟨ "f" ⟩ (inThere inHere))) (TVar (⟨ "x" ⟩ inHere)))))) twice-type

  @0 program : Term mempty
  program = TLet "twice" twice (TApp
    (TApp (TVar (⟨ "twice" ⟩ inHere)) (TLam "y" (TLSuc (TVar (⟨ "y" ⟩ inHere))))) TLZero)

  @0 output : Inferred ρ CtxEmpty program
  output = obtain (infer ρ CtxEmpty program) tt

  @0 result-level : fst (fst output) ≡ levelType
  result-level = refl

  @0 accepted : P.Accepted ρ CtxEmpty program levelType
  accepted = obtain (check ρ CtxEmpty program levelType) tt

  @0 every-step : R.Every R.Local (fst accepted)
  every-step = R.necessary (fst accepted) (snd (snd accepted))

  @0 open-call : Inferred ρ (CtxExtend CtxEmpty "f" endo) (TApp (TVar (⟨ "f" ⟩ inHere)) TLZero)
  open-call = obtain (infer ρ (CtxExtend CtxEmpty "f" endo) (TApp (TVar (⟨ "f" ⟩ inHere)) TLZero)) tt

  @0 universe-ok : Inferred ρ CtxEmpty (unType twice-type)
  universe-ok = obtain (infer ρ CtxEmpty (unType twice-type)) tt

  @0 ill-typed : fails (check ρ CtxEmpty (TApp TLZero TLZero) levelType)
  ill-typed = tt

  @0 exhausted : fails (infer (MkTCEnv (sing sig) None) CtxEmpty program)
  exhausted = tt

  @0 dependent-outside : shape {α = mempty} (El (SInf 0) (TPi QOmega "l" levelType
    (sortType (STyp (TVar (⟨ "l" ⟩ inHere)))))) ≡ Nothing
  dependent-outside = refl

  @0 literal-ok : P.Accepted ρ CtxEmpty (TLit (LString [])) (El levelSort (TPrimTy PTString))
  literal-ok = obtain (check ρ CtxEmpty (TLit (LString [])) (El levelSort (TPrimTy PTString))) tt

  @0 open-level : Term (mempty ▸ "i")
  open-level = TLMax (TVar (⟨ "i" ⟩ inHere)) (TLSuc TLZero)

  @0 open-level-ok : Inferred ρ (CtxExtend CtxEmpty "i" levelType) open-level
  open-level-ok = obtain (infer ρ (CtxExtend CtxEmpty "i" levelType) open-level) tt

  -- A noncanonical annotation is outside the recognizer. The checker
  -- can still handle it through level conversion.
  @0 alternate : Type mempty
  alternate = El (STyp (TLMax TLZero TLZero)) TLevel

  @0 outside : check ρ CtxEmpty TLZero alternate ≡ Nothing
  outside = refl

  @0 raw-ok : ok (runTCM (checkType CtxEmpty TLZero alternate) ρ)
  raw-ok = tt
