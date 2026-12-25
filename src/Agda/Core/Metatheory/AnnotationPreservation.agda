{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.Metatheory.AnnotationCompleteness using (tann-step-transparent; tann-reduces-to; tann-conv-whnf)
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure

-- | Part III: Structural annotation preservation — operational reduction
-- transparency beneath head eliminators (`TApp`, `TProj`, `TCase`),
-- declarative typing preservation under well-formed `TAnn` insertion,
-- and well-typed annotation correspondence (`TypedAnnotated`).
--
-- Carefully distinguishes:
--   A. Structural correspondence (`AnnotatedTerm u u'`).
--   B. Stripped syntactic identity (`stripTerm u' ≡ stripTerm u`).
--   C. Well-typed annotation correspondence (`TypedAnnotated Γ u u' a`).
--   D. Head-position reduction simulation (`tann-app/proj/case-reduces-to`).
--   E. Definitional conversion (`tann-whnf-conv`, `tann-app-whnf-conv`).
module Agda.Core.Metatheory.AnnotationPreservation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v w : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Operational reduction transparency beneath head eliminators
-- =========================================================================

-- In the abstract machine (`Reduce.agda`), `TApp u v` pushes `v` onto the
-- stack and focuses `u`. If `u` is wrapped in `TAnn u a`, the next step
-- strips `TAnn` and arrives at the EXACT same machine state as `TApp u v`!
@0 tann-app-reduces-to : ∀ (Γ : Context α) (u v : Term α) (a : Type α) (w : Term α) →
  ReducesTo Γ (TApp u v) w → ReducesTo Γ (TApp (TAnn u a) v) w
tann-app-reduces-to Γ u v a w (⟨ sing .sig ⟩ (None ⟨ () ⟩))
tann-app-reduces-to Γ u v a w (⟨ sing .sig ⟩ (More {{fl}} ⟨ eq ⟩)) =
  ⟨ sing sig ⟩ (More {{More {{fl}}}} ⟨ eq ⟩)

-- Same for record projection: `TProj (TAnn u a) f` pushes `SProj f`, strips
-- `TAnn`, and reaches the exact same machine state as `TProj u f`.
@0 tann-proj-reduces-to : ∀ (Γ : Context α) {rn : NameRec} (u : Term α) (a : Type α)
  (f : NameProj rn) (w : Term α) →
  ReducesTo Γ (TProj u f) w → ReducesTo Γ (TProj (TAnn u a) f) w
tann-proj-reduces-to Γ u a f w (⟨ sing .sig ⟩ (None ⟨ () ⟩))
tann-proj-reduces-to Γ u a f w (⟨ sing .sig ⟩ (More {{fl}} ⟨ eq ⟩)) =
  ⟨ sing sig ⟩ (More {{More {{fl}}}} ⟨ eq ⟩)

-- Same for case scrutinee: `TCase d r (TAnn u a) bs m` pushes `SCase`, strips
-- `TAnn`, and reaches the exact same machine state as `TCase d r u bs m`.
@0 tann-case-reduces-to : ∀ (Γ : Context α) {d : NameData} (r : Singleton (dataIxScope d))
  (u : Term α) (a : Type α) (bs : Branches α d (AllNameCon d))
  (m : Type (α ◂▸ dataIxScope d ▸ x)) (w : Term α) →
  ReducesTo Γ (TCase {x = x} d r u bs m) w →
  ReducesTo Γ (TCase {x = x} d r (TAnn u a) bs m) w
tann-case-reduces-to Γ r u a bs m w (⟨ sing .sig ⟩ (None ⟨ () ⟩))
tann-case-reduces-to Γ r u a bs m w (⟨ sing .sig ⟩ (More {{fl}} ⟨ eq ⟩)) =
  ⟨ sing sig ⟩ (More {{More {{fl}}}} ⟨ eq ⟩)

-- Consequently, head-annotated applications, projections, and case expressions
-- are definitionally convertible to their unannotated counterparts whenever
-- the unannotated expression has a WHNF!
@0 tann-app-whnf-conv : ∀ (Γ : Context α) (u v : Term α) (a : Type α) (w : Term α) →
  ReducesTo Γ (TApp u v) w → Γ ⊢ TApp (TAnn u a) v ≅ᵀᵐ TApp u v
tann-app-whnf-conv Γ u v a w red =
  CTRedL (tann-app-reduces-to Γ u v a w red) (CTRedR red CTRefl)

@0 tann-proj-whnf-conv : ∀ (Γ : Context α) {rn : NameRec} (u : Term α) (a : Type α)
  (f : NameProj rn) (w : Term α) →
  ReducesTo Γ (TProj u f) w → Γ ⊢ TProj (TAnn u a) f ≅ᵀᵐ TProj u f
tann-proj-whnf-conv Γ u a f w red =
  CTRedL (tann-proj-reduces-to Γ u a f w red) (CTRedR red CTRefl)

@0 tann-case-whnf-conv : ∀ (Γ : Context α) {d : NameData} (r : Singleton (dataIxScope d))
  (u : Term α) (a : Type α) (bs : Branches α d (AllNameCon d))
  (m : Type (α ◂▸ dataIxScope d ▸ x)) (w : Term α) →
  ReducesTo Γ (TCase {x = x} d r u bs m) w →
  Γ ⊢ TCase {x = x} d r (TAnn u a) bs m ≅ᵀᵐ TCase {x = x} d r u bs m
tann-case-whnf-conv Γ r u a bs m w red =
  CTRedL (tann-case-reduces-to Γ r u a bs m w red) (CTRedR red CTRefl)

-- =========================================================================
-- 2. Well-typed annotation correspondence (distinguishing B vs C!)
-- =========================================================================

-- Combines structural annotation fidelity (`AnnotatedTerm u u'`) with
-- declarative well-typedness of BOTH source and target at type `a`.
record TypedAnnotated (Γ : Context α) (u u' : Term α) (a : Type α) : Set where
  constructor mkTypedAnn
  field
    @0 taStruct : AnnotatedTerm u u'
    @0 taSource : Γ ⊢ u ∶ a
    @0 taTarget : Γ ⊢ u' ∶ a

open TypedAnnotated public

-- Every TypedAnnotated witness automatically implies stripped syntactic equality.
@0 typedAnn-strip : ∀ {Γ : Context α} {u u' : Term α} {a : Type α} →
  TypedAnnotated Γ u u' a → stripTerm u' ≡ stripTerm u
typedAnn-strip ta = annotatedTerm-strip (taStruct ta)

-- Reflexivity for any declaratively well-typed term.
@0 typedAnn-refl : ∀ {Γ : Context α} {u : Term α} {a : Type α} →
  Γ ⊢ u ∶ a → TypedAnnotated Γ u u a
typedAnn-refl {u = u} d = mkTypedAnn (annTerm-refl u) d d

-- Transitivity for TypedAnnotated at a fixed type.
@0 typedAnn-trans : ∀ {Γ : Context α} {u₁ u₂ u₃ : Term α} {a : Type α} →
  TypedAnnotated Γ u₁ u₂ a → TypedAnnotated Γ u₂ u₃ a → TypedAnnotated Γ u₁ u₃ a
typedAnn-trans p q = mkTypedAnn (annTerm-trans (taStruct p) (taStruct q)) (taSource p) (taTarget q)

-- Wrapping in a well-formed TAnn preserves declarative typing and TypedAnnotated!
@0 typedAnn-wrap : ∀ {Γ : Context α} {u u' : Term α} {a : Type α} →
  (Γ ⊢ annotationLevel (typeSort a) ∶ levelType) →
  WfType Γ a →
  TypedAnnotated Γ u u' a →
  TypedAnnotated Γ u (TAnn u' a) a
typedAnn-wrap {a = a} dl wa ta =
  mkTypedAnn (atWrap a (taStruct ta)) (taSource ta) (TyAnn dl wa (taTarget ta))

-- Typing conversion preserves TypedAnnotated (changing target type without changing terms).
@0 typedAnn-conv : ∀ {Γ : Context α} {u u' : Term α} {a b : Type α} →
  TypedAnnotated Γ u u' a → Γ ⊢ a ≅ᵀ b → TypedAnnotated Γ u u' b
typedAnn-conv ta cv =
  mkTypedAnn (taStruct ta) (TyConv (taSource ta) cv) (TyConv (taTarget ta) cv)

-- Wrapping beneath lambda preserves TypedAnnotated.
@0 typedAnn-lam : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {a : Type α} {b : Type (α ▸ x)}
  {u u' : Term (α ▸ x)} →
  TypedAnnotated (Γ , x ∶ a) u u' b →
  TypedAnnotated Γ (TLam x u) (TLam x u') (El (piSort (typeSort a) (typeSort b)) (TPi q x a b))
typedAnn-lam ta =
  mkTypedAnn (atLam (taStruct ta)) (TyLam (taSource ta)) (TyLam (taTarget ta))

-- Wrapping the function head of an application preserves declarative typing
-- at the EXACT SAME result type `substTop (singScope Γ) v c`!
@0 typedAnn-app-head : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α}
  {b : Type α} {c : Type (α ▸ x)} {u u' v : Term α} →
  TypedAnnotated Γ u u' (El k (TPi q x b c)) →
  Γ ⊢ v ∶ b →
  TypedAnnotated Γ (TApp u v) (TApp u' v) (substTop (singScope Γ) v c)
typedAnn-app-head {v = v} taU dv =
  mkTypedAnn (atApp (taStruct taU) (annTerm-refl v))
             (TyApp (taSource taU) dv)
             (TyApp (taTarget taU) dv)

-- Wrapping a level argument preserves TypedAnnotated for TLSuc and TLMax.
@0 typedAnn-lsuc : ∀ {Γ : Context α} {u u' : Term α} →
  TypedAnnotated Γ u u' levelType →
  TypedAnnotated Γ (TLSuc u) (TLSuc u') levelType
typedAnn-lsuc ta = mkTypedAnn (atLSuc (taStruct ta)) (TyLSuc (taSource ta)) (TyLSuc (taTarget ta))

@0 typedAnn-lmax : ∀ {Γ : Context α} {u u' v v' : Term α} →
  TypedAnnotated Γ u u' levelType →
  TypedAnnotated Γ v v' levelType →
  TypedAnnotated Γ (TLMax u v) (TLMax u' v') levelType
typedAnn-lmax tu tv =
  mkTypedAnn (atLMax (taStruct tu) (taStruct tv))
             (TyLMax (taSource tu) (taSource tv))
             (TyLMax (taTarget tu) (taTarget tv))
