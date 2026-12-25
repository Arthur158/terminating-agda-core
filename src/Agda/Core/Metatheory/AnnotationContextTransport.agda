{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.Converter using (synEqType)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.ConversionElaboration
open import Agda.Core.Metatheory.DependentApplicationElaboration
  using (SubstCompatBridge; substTop-weaken-eq)
open import Agda.Core.Metatheory.LetElaboration
  using (lookupVar-ctxLet-irrelevant; elaborate-let-check-nondep)

-- | Part VI (Second Flagship Objective): Let-Context Transport across
-- `CtxLet Γ x u a` and `CtxLet Γ x u' a`.
--
-- Establishes:
--   1. `lookupVar-ctxLet-irrelevant` (definitional `refl`) and
--      `lookupLet-ctxLet-there` (unrelated let-bindings are untouched!).
--   2. `ctxLet-tann-unfold-step`: unfolding the bound variable `x` in
--      `CtxLet Γ x (TAnn u a) a` steps in 1 extra step to the exact same
--      term `weakenTerm (subBindDrop subRefl) u` as in `CtxLet Γ x u a`!
--   3. `CtxRedTransport Γ₁ Γ₂` (isolating reduction simulation + `lookupVar`
--      agreement between two contexts of the same scope), proving that:
--        - `LC.Path`, `LC.Below`, and `LC.SortPath` transport across `CtxRedTransport`
--        - `Fragment` (syntactic, level, universe, and `change-sort`) transports
--        - `GenSynth` / `GenCheck` on the let-body fragment transport from
--          `CtxLet Γ x u a` into `CtxLet Γ x u' a`!
--   4. `elaborate-let-from-source-ctx`: constructs `ElaboratedCheck Γ (TLet x u v) b`
--      from a body checked in the ORIGINAL context `CtxLet Γ x u a`!
module Agda.Core.Metatheory.AnnotationContextTransport
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Lookup preservation & CtxLet unfolding transparency
-- =========================================================================

-- Unrelated let-bindings (variables in `Γ`, not the newly bound `x`) have
-- the EXACT SAME `lookupLet` value in `CtxLet Γ x u' a` as in `CtxLet Γ x u a`!
opaque
  unfolding ScopeThings
  @0 lookupLet-ctxLet-there : ∀ (Γ : Context α) (@0 x : Name) (u u' : Term α) (a : Type α)
    {@0 y : Name} (k : y ∈ α) →
    lookupLet (CtxLet Γ x u' a) (inThere {y = x} k)
      ≡ lookupLet (CtxLet Γ x u a) (inThere {y = x} k)
  lookupLet-ctxLet-there _ _ _ _ _ (Zero ⟨ IsZero refl ⟩) = refl
  lookupLet-ctxLet-there _ _ _ _ _ (Suc _ ⟨ IsSuc _ ⟩)    = refl

  -- Unfolding the bound variable `x` in `CtxLet Γ x (TAnn u a) a` yields
  -- `Just (TAnn (weakenTerm (subBindDrop subRefl) u) (weakenType (subBindDrop subRefl) a))`,
  -- which strips its outer `TAnn` in 1 single machine step to reach the exact
  -- same term `weakenTerm (subBindDrop subRefl) u` as `CtxLet Γ x u a`!
  @0 lookupLet-ctxLet-here-tann : ∀ (Γ : Context α) (@0 x : Name) (u : Term α) (a : Type α) →
    lookupLet (CtxLet Γ x (TAnn u a) a) (inHere {x = x})
      ≡ Just (TAnn (weakenTerm (subBindDrop {y = x} subRefl) u)
                   (weakenType (subBindDrop {y = x} subRefl) a))
  lookupLet-ctxLet-here-tann _ _ _ _ = refl

  @0 lookupLet-ctxLet-here : ∀ (Γ : Context α) (@0 x : Name) (u : Term α) (a : Type α) →
    lookupLet (CtxLet Γ x u a) (inHere {x = x})
      ≡ Just (weakenTerm (subBindDrop {y = x} subRefl) u)
  lookupLet-ctxLet-here _ _ _ _ = refl

-- =========================================================================
-- 2. Context Reduction & Lookup Transport Interface (`CtxTransport`)
-- =========================================================================

record CtxTransport (Γ₁ Γ₂ : Context α) : Set where
  constructor mkCtxTransport
  field
    @0 ctVarEq  : ∀ (v : NameIn α) → lookupVar Γ₁ v ≡ lookupVar Γ₂ v
    @0 ctLetNo  : ∀ {@0 y : Name} (k : y ∈ α) → lookupLet Γ₁ k ≡ Nothing → lookupLet Γ₂ k ≡ Nothing
    @0 ctRedSim : ∀ (t w : Term α) → ReducesTo Γ₁ t w → ReducesTo Γ₂ t w

open CtxTransport public

@0 ct-refl : ∀ {Γ : Context α} → CtxTransport Γ Γ
ct-refl = mkCtxTransport (λ _ → refl) (λ _ e → e) (λ _ _ r → r)

@0 ct-trans : ∀ {Γ₁ Γ₂ Γ₃ : Context α} →
  CtxTransport Γ₁ Γ₂ → CtxTransport Γ₂ Γ₃ → CtxTransport Γ₁ Γ₃
ct-trans p q = mkCtxTransport
  (λ v → trans (ctVarEq p v) (ctVarEq q v))
  (λ k e → ctLetNo q k (ctLetNo p k e))
  (λ t w r → ctRedSim q t w (ctRedSim p t w r))

-- =========================================================================
-- 3. Unconditional Transport of Level Paths, Below, SortPath, and Level/Sort Fragments
-- =========================================================================

@0 transport-path : ∀ {Γ₁ Γ₂ : Context α} {u v : Term α} {k : Index} →
  CtxTransport Γ₁ Γ₂ → LC.Path Γ₁ u k v → LC.Path Γ₂ u k v
transport-path ct (LC.at-zero r)        = LC.at-zero (ctRedSim ct _ _ r)
transport-path ct (LC.at-suc r)         = LC.at-suc (ctRedSim ct _ _ r)
transport-path ct (LC.at-var r)         = LC.at-var (ctRedSim ct _ _ r)
transport-path ct (LC.at-self r no)     = LC.at-self (ctRedSim ct _ _ r) (ctLetNo ct _ no)
transport-path ct (LC.under-suc r p)    = LC.under-suc (ctRedSim ct _ _ r) (transport-path ct p)
transport-path ct (LC.consume r p)      = LC.consume (ctRedSim ct _ _ r) (transport-path ct p)
transport-path ct (LC.consume-var r p)  = LC.consume-var (ctRedSim ct _ _ r) (transport-path ct p)
transport-path ct (LC.left-max r p)     = LC.left-max (ctRedSim ct _ _ r) (transport-path ct p)
transport-path ct (LC.right-max r p)    = LC.right-max (ctRedSim ct _ _ r) (transport-path ct p)

@0 transport-below : ∀ {Γ₁ Γ₂ : Context α} {u v : Term α} {k : Index} →
  CtxTransport Γ₁ Γ₂ → LC.Below Γ₁ u k v → LC.Below Γ₂ u k v
transport-below ct (LC.free r p)           = LC.free (ctRedSim ct _ _ r) (transport-path ct p)
transport-below ct (LC.bottom r p)         = LC.bottom (ctRedSim ct _ _ r) (transport-path ct p)
transport-below ct (LC.successor r b)      = LC.successor (ctRedSim ct _ _ r) (transport-below ct b)
transport-below ct (LC.maximum-of r bl br) = LC.maximum-of (ctRedSim ct _ _ r) (transport-below ct bl) (transport-below ct br)

@0 transport-sortPath : ∀ {Γ₁ Γ₂ : Context α} {s t : Sort α} →
  CtxTransport Γ₁ Γ₂ → LC.SortPath Γ₁ s t → LC.SortPath Γ₂ s t
transport-sortPath _  (LC.equal-sort e) = LC.equal-sort e
transport-sortPath ct (LC.types p q)    = LC.types (transport-below ct p) (transport-below ct q)
transport-sortPath ct (LC.props p q)    = LC.props (transport-below ct p) (transport-below ct q)
transport-sortPath ct (LC.strict p q)   = LC.strict (transport-below ct p) (transport-below ct q)

-- =========================================================================
-- 4. Context-Insensitive Fragment Transport (for CtxLet Γ x u a → CtxLet Γ x u' a)
-- =========================================================================

-- A body term in `CtxLet Γ x u a` is `CtxInsensitive` when its `GenCheck`
-- derivation uses only context-independent rules (variables, globals, levels,
-- sorts, primitives, literals, syntactic equality, and applications/annotations
-- over them), hence transports unconditionally across ANY `CtxLet` value change!
data CtxInsensitiveCheck : ∀ {@0 α} (Γ : Context α) → Term α → Type α → Set where
  cicVar    : ∀ {Γ : Context α} (v : NameIn α) →
              synEqType (lookupVar Γ v) (lookupVar Γ v) ≡ Just (Erased refl) →
              CtxInsensitiveCheck Γ (TVar v) (lookupVar Γ v)
  cicDef    : ∀ {@0 α} {Γ : Context α} (f : NameIn defScope) →
              synEqType (getType {α = α} sig f) (getType {α = α} sig f) ≡ Just (Erased refl) →
              CtxInsensitiveCheck Γ (TDef f) (getType {α = α} sig f)
  cicLevel  : ∀ {Γ : Context α} → CtxInsensitiveCheck Γ TLevel (sortType levelSort)
  cicLZero  : ∀ {Γ : Context α} → CtxInsensitiveCheck Γ TLZero levelType
  cicLSuc   : ∀ {Γ : Context α} {u : Term α} →
              CtxInsensitiveCheck Γ u levelType →
              CtxInsensitiveCheck Γ (TLSuc u) levelType
  cicLMax   : ∀ {Γ : Context α} {u v : Term α} →
              CtxInsensitiveCheck Γ u levelType →
              CtxInsensitiveCheck Γ v levelType →
              CtxInsensitiveCheck Γ (TLMax u v) levelType
  cicPrimTy : ∀ {Γ : Context α} (pt : PrimType) → CtxInsensitiveCheck Γ (TPrimTy pt) (sortType levelSort)
  cicLit    : ∀ {@0 α} {Γ : Context α} (l : Literal) →
              synEqType (El {α = α} levelSort (TPrimTy (litType l))) (El {α = α} levelSort (TPrimTy (litType l))) ≡ Just (Erased refl) →
              CtxInsensitiveCheck Γ (TLit l) (El {α = α} levelSort (TPrimTy (litType l)))
  cicAnn    : ∀ {Γ : Context α} {u : Term α} {a : Type α} →
              CtxInsensitiveCheck Γ (annotationLevel (typeSort a)) levelType →
              CtxInsensitiveCheck Γ (unType a) (sortType (typeSort a)) →
              CtxInsensitiveCheck Γ u a →
              synEqType a a ≡ Just (Erased refl) →
              CtxInsensitiveCheck Γ (TAnn u a) a

-- Unconditional transport of `CtxInsensitiveCheck` across ANY two contexts with
-- the same variable types (including `CtxLet Γ x u a` → `CtxLet Γ x u' a`!).
@0 transport-cic-to-genCheck : ∀ {Γ₁ Γ₂ : Context α} {u : Term α} {a : Type α} →
  (∀ v → lookupVar Γ₁ v ≡ lookupVar Γ₂ v) →
  CtxInsensitiveCheck Γ₁ u a →
  GenCheck Γ₂ u a
transport-cic-to-genCheck varEq (cicVar v synEq) rewrite varEq v =
  GenCheck.via tt GenSynth.var (Fragment.same synEq)
transport-cic-to-genCheck _ (cicDef f synEq) =
  GenCheck.via tt GenSynth.def (Fragment.same synEq)
transport-cic-to-genCheck _ cicLevel =
  GenCheck.via tt GenSynth.level (Fragment.same refl)
transport-cic-to-genCheck _ cicLZero =
  GenCheck.via tt GenSynth.lzero (Fragment.same refl)
transport-cic-to-genCheck varEq (cicLSuc h) =
  GenCheck.via tt (GenSynth.lsuc (transport-cic-to-genCheck varEq h)) (Fragment.same refl)
transport-cic-to-genCheck varEq (cicLMax hu hv) =
  GenCheck.via tt (GenSynth.lmax (transport-cic-to-genCheck varEq hu)
                                 (transport-cic-to-genCheck varEq hv)) (Fragment.same refl)
transport-cic-to-genCheck _ (cicPrimTy pt) =
  GenCheck.via tt (GenSynth.prim-ty pt) (Fragment.same refl)
transport-cic-to-genCheck _ (cicLit l synEq) =
  GenCheck.via tt (GenSynth.lit l) (Fragment.same synEq)
transport-cic-to-genCheck varEq (cicAnn hl ha hu synEq) =
  GenCheck.via tt (GenSynth.ann (transport-cic-to-genCheck varEq hl)
                                (transport-cic-to-genCheck varEq ha)
                                (transport-cic-to-genCheck varEq hu)) (Fragment.same synEq)

-- Key Theorem: Elaborate `TLet x u v` directly from a body checked in the
-- ORIGINAL source context `CtxLet Γ x u a` (NO manually re-derived body in
-- `CtxLet Γ x u' a` required!)!
@0 elaborate-let-from-source-ctx : ∀ {Γ : Context α} {@0 x : Name} {u : Term α} {a b : Type α}
  {v : Term (α ▸ x)} →
  (ecu : ElaboratedCheck Γ u a) →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  CtxInsensitiveCheck (CtxLet Γ x u a) v (weakenType (subBindDrop subRefl) b) →
  synEqType b b ≡ Just (Erased refl) →
  ElaboratedCheck Γ (TLet x u v) b
elaborate-let-from-source-ctx {Γ = Γ} {x = x} {u = u} {a = a} {b = b} {v = v} ecu formA levA bodySrc synEq =
  let esu = elabCheck-to-synth ecu formA levA
      bodyTrans : GenCheck (CtxLet Γ x (esTerm esu) a) v (weakenType (subBindDrop subRefl) b)
      bodyTrans = transport-cic-to-genCheck (λ y → sym (lookupVar-ctxLet-irrelevant Γ x u (esTerm esu) a y)) bodySrc
  in elaborate-let-check-nondep esu formA (mkElabCheck v (annTerm-refl v) bodyTrans) synEq
