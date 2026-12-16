{-# OPTIONS --erasure #-}

-- Negative tests for the raw conversion interfaces. No well-formed signature
-- or global declarations are used. The inputs to CPropIrrel are deliberately
-- untyped: ConvTerm does not require proofs that they inhabit its index.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.Assumptions
open import Agda.Core.Metatheory.AuditSupport using (FieldType)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (HKPrimTy; ConvHeadSafe; CtxSubst; ctxSubst-cons-extend; ctxSubst-empty; ReducesTo-refl-Pi;
         ReducesTo-refl-PrimTy; CoreSRHyp; convType-subst)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDefSome; EvCAppBeta; EvCLam; EvCPrimTy)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)

import Agda.Core.Metatheory.PersistentTyping as P
open import Agda.Core.Metatheory.StableConversion using (cast; as-term; Join; common)
module Agda.Core.Metatheory.ObligationAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  arg : ∀ {@0 α} → Type α
  arg = El (SProp TLZero) TLevel

  fTy : Type mempty
  fTy = El (piSort {x = "x"} (SProp TLZero) (SProp TLZero)) (TPi QOmega "x" arg arg)

  ctx : Context (mempty ▸ "f")
  ctx = CtxExtend CtxEmpty "f" fTy
  idSub : (mempty ▸ "f") ⇒ mempty
  idSub = SNil ▹ "f" ↦ idPrimTerm "x"
  app : PrimType → Term (mempty ▸ "f")
  app p = TApp (TVar (⟨ "f" ⟩ inHere)) (TPrimTy p)

  opaque
    unfolding ScopeThings
    @0 valid : CtxSubst idSub ctx CtxEmpty
    valid = ctxSubst-cons-extend {a = fTy} ctxSubst-empty (TyLam {q = QOmega} TyTVar) tt

    @0 neutral : ctx ⊢ app PTString ~ app PTChar ∶ arg
    neutral = CNApp {x = "x"} {b = arg} {c = arg} {q = QOmega}
                (CNVar refl) ReducesTo-refl-Pi (CPropIrrel refl)

  -- After substituting the identity, the two sides are beta redexes
  -- returning distinct primitive types. Neither is a neutral spine.
  data Side (p : PrimType) : Term mempty → Set where
    redex : Side p (TApp (idPrimTerm "x") (TPrimTy p))
    primSide : Side p (TPrimTy p)

  opaque
    unfolding ScopeThings
    @0 stepSide : ∀ {p u v} → Side p u → ReducesTo CtxEmpty u v → Side p v
    stepSide redex r with ReducesTo-det r (evalC-reduces (EvCAppBeta EvCLam EvCPrimTy))
    ... | refl = primSide
    stepSide primSide r with ReducesTo-det r ReducesTo-refl-PrimTy
    ... | refl = primSide

  @0 stuck : ∀ {p u v a} → Side p u → CtxEmpty ⊢ u ~ v ∶ a → ⊥
  stuck redex (CNApp () _ _)
  stuck primSide ()

  @0 unequal : ∀ {u} → Side PTString u → Side PTChar u → ⊥
  unequal redex ()
  unequal primSide ()

  @0 apart : ∀ {u v} → Side PTString u → Side PTChar v → CtxEmpty ⊢ u ≅ᵀᵐ v → ⊥
  apart l r CTRefl = unequal l r
  apart l r (CTRedL s ct) = apart (stepSide l s) r ct
  apart l r (CTRedR s ct) = apart l (stepSide r s) ct
  apart l r (CTNeu n) = stuck l n
  apart primSide primSide (CTPrimTy _ _ ())

  @0 apartTerm : ∀ {u v} → Side PTString u → Side PTChar v → CtxEmpty ⊢ u ≅ v ∶ primStrTy → ⊥
  apartTerm l r CRefl = unequal l r
  apartTerm l r (CRedL s ct) = apartTerm (stepSide l s) r ct
  apartTerm l r (CRedR s ct) = apartTerm l (stepSide r s) ct
  apartTerm l r (CTyRed s ct) with ReducesTo-det s ReducesTo-refl-PrimTy
  ... | refl = apartTerm l r ct
  apartTerm l r (CNeu n) = stuck l n
  apartTerm l r (CPropIrrel ())
  apartTerm () _ (CLit _ _ _ _ _)

@0 identity-results-apart : Join CtxEmpty (TApp (idPrimTerm "x") (TPrimTy PTString))
  (TApp (idPrimTerm "x") (TPrimTy PTChar)) → ⊥
identity-results-apart (common p q _) = apart redex redex (CTRedL p (CTRedR q CTRefl))

opaque
  unfolding ScopeThings
  @0 raw-type-substitution-refuted :
    (ctx ⊢ El levelSort (app PTString) ≅ᵀ El levelSort (app PTChar)
     → CtxEmpty ⊢ substType idSub (El levelSort (app PTString)) ≅ᵀ substType idSub (El levelSort (app PTChar))) → ⊥
  raw-type-substitution-refuted sub with sub (CType CSortRefl (CTNeu neutral))
  ... | CType _ ct = apart redex redex ct

  @0 type-substitution-refuted : FieldType cs-convType-subst → ⊥
  type-substitution-refuted h = raw-type-substitution-refuted (h valid)

  @0 raw-term-substitution-refuted :
    (ctx ⊢ app PTString ≅ app PTChar ∶ El levelSort (TPrimTy PTString)
     → CtxEmpty ⊢ substTerm idSub (app PTString) ≅ substTerm idSub (app PTChar) ∶ primStrTy) → ⊥
  raw-term-substitution-refuted sub = apartTerm redex redex (sub (CNeu neutral))

  @0 term-substitution-refuted : FieldType cs-convTerm-subst → ⊥
  term-substitution-refuted h = raw-term-substitution-refuted (h valid)

  @0 legacy-SR-refuted : CoreSRHyp → ⊥
  legacy-SR-refuted h = raw-type-substitution-refuted (convType-subst h valid)

@0 coreMetaHyp-refuted : CoreMetaHyp → ⊥
coreMetaHyp-refuted h = type-substitution-refuted (cs-convType-subst (convSubst h))

-- The former closed attack compared applications of a reducible
-- global as if the head were stuck. No such spine can be built.
@0 defined-not-neutral : ∀ {Γ : Context mempty} {f body v a}
  → getBody sig f ≡ Just body → Γ ⊢ TDef f ~ v ∶ a → ⊥
defined-not-neutral eq (CNDef stuck) with trans (sym eq) stuck
... | ()

-- Both raw judgments exist above, but neither can cross the new boundary.
opaque
  unfolding ScopeThings
  @0 reject-open-types : P.Valid ctx
    (P.types (El levelSort (app PTString)) (El levelSort (app PTChar))) → ⊥
  reject-open-types p = raw-type-substitution-refuted (λ _ → cast (P.later p valid))

  @0 reject-open-terms : P.Valid ctx
    (P.equal (El levelSort (TPrimTy PTString)) (app PTString) (app PTChar)) → ⊥
  reject-open-terms p = raw-term-substitution-refuted (λ _ → as-term (P.later p valid))
