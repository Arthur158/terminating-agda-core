{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType; WfContext; WfCtxEmpty; WfCtxExtend; WfCtxLet)
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.Checkers.Converter using (synEqTerm; synEqSort)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Valid; forget)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage

-- | Part X: Bridges between declarative well-formedness (`WfContext`, `WfType`),
-- recursive certification (`Valid`, `Certified`), and the independent
-- bidirectional specification (`GenCtx`, `GenForm`, `GenCheck`, `GenLevel`).
--
-- Also isolates the parallel foundational dependency (`WfContext → Valid` /
-- `TyTerm → Certified`) in an explicit `ValidityFoundation` record interface.
module Agda.Core.Metatheory.CheckerValidityBridge
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

-- =========================================================================
-- 1. Compositional Valid and GenCtx bridges
-- =========================================================================

@0 valid-to-wfContext : Valid Γ → WfContext Γ
valid-to-wfContext = forget

@0 valid-extend-from-certified : ∀ {x : Name} →
  Valid Γ → (w : WfType Γ a) → Certified w → Valid (CtxExtend Γ x a)
valid-extend-from-certified = Valid.extend

@0 valid-let-from-certified : ∀ {x : Name} →
  Valid Γ → (w : WfType Γ a) → Certified w →
  (d : Γ ⊢ u ∶ a) → Certified d → Valid (CtxLet Γ x u a)
valid-let-from-certified g w cw d cd = Valid.let-valid g w cw (d , cd)

-- Independent bidirectional context well-formedness (zero Certified/checker calls).
data GenCtx : ∀ {@0 α} → Context α → Set where
  gctx-empty  : GenCtx CtxEmpty
  gctx-extend : ∀ {Γ : Context α} {x : Name} {a : Type α} →
    GenCtx Γ → GenForm Γ a → GenLevel Γ (typeSort a) →
    GenCtx (CtxExtend Γ x a)
  gctx-let    : ∀ {Γ : Context α} {x : Name} {u : Term α} {a : Type α} →
    GenCtx Γ → GenForm Γ a → GenLevel Γ (typeSort a) → GenCheck Γ u a →
    GenCtx (CtxLet Γ x u a)

@0 genCtx-to-wfContext : GenCtx Γ → WfContext Γ
genCtx-to-wfContext gctx-empty                      = WfCtxEmpty
genCtx-to-wfContext (gctx-extend {a = a} g fa _)    = WfCtxExtend (genCtx-to-wfContext g) (genForm-sound {a = a} fa)
genCtx-to-wfContext (gctx-let {a = a} g fa _ chu)   = WfCtxLet (genCtx-to-wfContext g) (genForm-sound {a = a} fa) (genCheck-sound chu)

-- =========================================================================
-- 2. Automatic GenForm for standard sorts and levelType
-- =========================================================================

@0 genForm-level : GenForm Γ levelType
genForm-level = GenCheck.via tt GenSynth.level (Fragment.same refl)

@0 genForm-sort-zero : GenForm Γ (sortType (STyp TLZero))
genForm-sort-zero = GenCheck.via tt (GenSynth.universe genCheck-lzero) (Fragment.same refl)

@0 genForm-sort-prop-zero : GenForm Γ (sortType (SProp TLZero))
genForm-sort-prop-zero = GenCheck.via tt (GenSynth.prop genCheck-lzero) (Fragment.same refl)

@0 genForm-sort-sset-zero : GenForm Γ (sortType (SSSet TLZero))
genForm-sort-sset-zero = GenCheck.via tt (GenSynth.sset genCheck-lzero) (Fragment.same refl)

@0 genForm-sort-typ : GenCheck Γ u levelType →
  synEqTerm u u ≡ Just (Erased refl) →
  GenForm Γ (sortType (STyp u))
genForm-sort-typ hu eq =
  GenCheck.via tt (GenSynth.universe hu) (Fragment.same (go eq))
  where
    @0 go : ∀ {u : Term α} → synEqTerm u u ≡ Just (Erased refl) →
      Agda.Core.Checkers.Converter.synEqType (sortType (STyp (TLSuc u))) (sortType (STyp (TLSuc u)))
        ≡ Just (Erased refl)
    go {u = u} e rewrite e | e = refl

@0 genForm-sort-prop : GenCheck Γ u levelType →
  synEqTerm u u ≡ Just (Erased refl) →
  GenForm Γ (sortType (SProp u))
genForm-sort-prop hu eq =
  GenCheck.via tt (GenSynth.prop hu) (Fragment.same (go eq))
  where
    @0 go : ∀ {u : Term α} → synEqTerm u u ≡ Just (Erased refl) →
      Agda.Core.Checkers.Converter.synEqType (sortType (STyp (TLSuc u))) (sortType (STyp (TLSuc u)))
        ≡ Just (Erased refl)
    go {u = u} e rewrite e | e = refl

@0 genForm-sort-sset : GenCheck Γ u levelType →
  synEqTerm u u ≡ Just (Erased refl) →
  GenForm Γ (sortType (SSSet u))
genForm-sort-sset hu eq =
  GenCheck.via tt (GenSynth.sset hu) (Fragment.same (go eq))
  where
    @0 go : ∀ {u : Term α} → synEqTerm u u ≡ Just (Erased refl) →
      Agda.Core.Checkers.Converter.synEqType (sortType (SSSet (TLSuc u))) (sortType (SSSet (TLSuc u)))
        ≡ Just (Erased refl)
    go {u = u} e rewrite e | e = refl

-- =========================================================================
-- 3. Explicit foundational validity interface (isolates TyTerm → Certified)
-- =========================================================================

-- Isolates the open foundational theorem being developed separately:
-- every typing derivation in a valid context admits a recursive `Certified`
-- witness. Once proved, `wfContext-to-valid` lifts EVERY declarative
-- `WfContext Γ` to `Valid Γ`.
record ValidityFoundation : Set₁ where
  field
    @0 certify-ty : ∀ {@0 α} {Γ : Context α} {u : Term α} {a : Type α} →
      Valid Γ → (d : Γ ⊢ u ∶ a) → Certified d

@0 wfContext-to-valid : ValidityFoundation → WfContext Γ → Valid Γ
wfContext-to-valid _  WfCtxEmpty = Valid.empty
wfContext-to-valid vf (WfCtxExtend wΓ wa) =
  let vΓ = wfContext-to-valid vf wΓ
  in Valid.extend vΓ wa (ValidityFoundation.certify-ty vf vΓ wa)
wfContext-to-valid vf (WfCtxLet wΓ wa du) =
  let vΓ = wfContext-to-valid vf wΓ
  in Valid.let-valid vΓ wa (ValidityFoundation.certify-ty vf vΓ wa)
       (du , ValidityFoundation.certify-ty vf vΓ du)
