{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination using (funArity; unAppsAcc)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.DefinitionDependencies as DD
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.RawElaborationCorrespondence
open import Agda.Core.Metatheory.BinderAwareAnnotationPlan

-- | Part VI: Termination Preservation Under Annotations & Call-Head Counterexample.
--
-- Establishes BOTH:
--   1. POSITIVE THEOREMS:
--      * `callsRespectOrder-preserved-by-annotation`: any `AnnotatedTerm u u'`
--        whose inserted `TAnn` types satisfy `TypeCallsRespectOrder ord caller`
--        UNCONDITIONALLY preserves `CallsRespectOrder ord caller`!
--      * `TerminationTransparentPlan u p`: structural predicate on `TermPlan u`
--        forbidding outer `tpWrap` on top-level `TLam` and requiring inserted
--        annotation types to respect `ord`. Proves preservation of BOTH
--        `funArity` AND `CallsRespectOrder`!
--   2. MINIMAL MECHANIZED COUNTEREXAMPLES (showing why unrestricted
--      preservation is FALSE for arity and syntactic spine heads.
--      Equality of the computed call graphs is a separate question.):
--      * `outer-tann-breaks-funArity`: outer `TAnn` on `TLam` changes `funArity`
--        from `Suc _` to `Zero`.
--      * `tann-on-call-head-breaks-unApps`: wrapping a `TDef g` call head in
--        `TAnn` (`TApp (TAnn (TDef g) a) v`) preserves `funArity` (`Zero ≡ Zero`),
--        yet STRICTLY changes `unAppsAcc` head decomposition (`TAnn _ _ ≠ TDef g`)!
module Agda.Core.Metatheory.TerminationPreservationUnderAnnotations
  (rs  : RawSignature)
  (sig : Signature {{SC.buildGlobals rs}}) where

private
  instance
    @0 iGlob : Globals
    iGlob = SC.buildGlobals rs
    iSig : Signature
    iSig = sig

open DD rs sig
open ArityCompatibility {{iGlob}} {{iSig}}
private variable
  @0 α : Scope Name

-- =========================================================================
-- 1. Acyclic Call-Order Preservation Under `AnnotatedTerm`
-- =========================================================================

-- Every `TAnn` type newly inserted by `p : AnnotatedTerm u u'` respects `ord`!
data InsertedAnnsRespectOrder (ord : DefOrder) (caller : Nat) :
    ∀ {@0 α : Scope Name} {u u' : Term α} → AnnotatedTerm u u' → Set where
  iaroWrap    : ∀ {u u' : Term α} {a : Type α} {p : AnnotatedTerm u u'} →
                TypeCallsRespectOrder ord caller a →
                InsertedAnnsRespectOrder ord caller p →
                InsertedAnnsRespectOrder ord caller (atWrap a p)
  iaroVar     : ∀ (v : NameIn α) → InsertedAnnsRespectOrder ord caller (atVar v)
  iaroDef     : ∀ (f : NameIn (Globals.defScope iGlob)) →
                InsertedAnnsRespectOrder ord caller (atDef {α = α} f)
  iaroLevel   : InsertedAnnsRespectOrder ord caller (atLevel {α = α})
  iaroLZero   : InsertedAnnsRespectOrder ord caller (atLZero {α = α})
  iaroPrimTy  : ∀ (pt : PrimType) → InsertedAnnsRespectOrder ord caller (atPrimTy {α = α} pt)
  iaroLit     : ∀ (l : Literal) → InsertedAnnsRespectOrder ord caller (atLit {α = α} l)
  iaroLam     : ∀ {@0 x : Name} {u u' : Term (α ▸ x)} {p : AnnotatedTerm u u'} →
                InsertedAnnsRespectOrder ord caller p →
                InsertedAnnsRespectOrder ord caller (atLam p)
  iaroApp     : ∀ {u u' v v' : Term α} {p : AnnotatedTerm u u'} {q : AnnotatedTerm v v'} →
                InsertedAnnsRespectOrder ord caller p →
                InsertedAnnsRespectOrder ord caller q →
                InsertedAnnsRespectOrder ord caller (atApp p q)
  iaroLet     : ∀ {@0 x : Name} {u u' : Term α} {v v' : Term (α ▸ x)}
                  {p : AnnotatedTerm u u'} {q : AnnotatedTerm v v'} →
                InsertedAnnsRespectOrder ord caller p →
                InsertedAnnsRespectOrder ord caller q →
                InsertedAnnsRespectOrder ord caller (atLet p q)
  iaroProj    : ∀ {rn : Globals.NameRec iGlob} (f : Globals.NameProj iGlob rn)
                  {u u' : Term α} {p : AnnotatedTerm u u'} →
                InsertedAnnsRespectOrder ord caller p →
                InsertedAnnsRespectOrder ord caller (atProj f p)
  iaroLSuc    : ∀ {u u' : Term α} {p : AnnotatedTerm u u'} →
                InsertedAnnsRespectOrder ord caller p →
                InsertedAnnsRespectOrder ord caller (atLSuc p)
  iaroLMax    : ∀ {u u' v v' : Term α} {p : AnnotatedTerm u u'} {q : AnnotatedTerm v v'} →
                InsertedAnnsRespectOrder ord caller p →
                InsertedAnnsRespectOrder ord caller q →
                InsertedAnnsRespectOrder ord caller (atLMax p q)

@0 callsRespectOrder-preserved-by-annotation :
  ∀ {ord caller} {u u' : Term α} →
  CallsRespectOrder ord caller u →
  (p : AnnotatedTerm u u') →
  InsertedAnnsRespectOrder ord caller p →
  CallsRespectOrder ord caller u'
callsRespectOrder-preserved-by-annotation cro (atWrap _ p) (iaroWrap ta ip) =
  croAnn (callsRespectOrder-preserved-by-annotation cro p ip) ta
callsRespectOrder-preserved-by-annotation cro (atVar _)    (iaroVar _)    = cro
callsRespectOrder-preserved-by-annotation cro (atDef _)    (iaroDef _)    = cro
callsRespectOrder-preserved-by-annotation cro atLevel      iaroLevel      = cro
callsRespectOrder-preserved-by-annotation cro atLZero      iaroLZero      = cro
callsRespectOrder-preserved-by-annotation cro (atPrimTy _) (iaroPrimTy _) = cro
callsRespectOrder-preserved-by-annotation cro (atLit _)    (iaroLit _)    = cro
callsRespectOrder-preserved-by-annotation (croLam cb) (atLam p) (iaroLam ip) =
  croLam (callsRespectOrder-preserved-by-annotation cb p ip)
callsRespectOrder-preserved-by-annotation (croApp cu cv) (atApp p q) (iaroApp ip iq) =
  croApp (callsRespectOrder-preserved-by-annotation cu p ip)
         (callsRespectOrder-preserved-by-annotation cv q iq)
callsRespectOrder-preserved-by-annotation (croLet cu cv) (atLet p q) (iaroLet ip iq) =
  croLet (callsRespectOrder-preserved-by-annotation cu p ip)
         (callsRespectOrder-preserved-by-annotation cv q iq)
callsRespectOrder-preserved-by-annotation (croProj cu) (atProj _ p) (iaroProj _ ip) =
  croProj (callsRespectOrder-preserved-by-annotation cu p ip)
callsRespectOrder-preserved-by-annotation (croLSuc cu) (atLSuc p) (iaroLSuc ip) =
  croLSuc (callsRespectOrder-preserved-by-annotation cu p ip)
callsRespectOrder-preserved-by-annotation (croLMax cu cv) (atLMax p q) (iaroLMax ip iq) =
  croLMax (callsRespectOrder-preserved-by-annotation cu p ip)
          (callsRespectOrder-preserved-by-annotation cv q iq)

-- =========================================================================
-- 2. `TerminationTransparentPlan` for Executable `TermPlan`
-- =========================================================================

-- Interior plan respects `ord`: every `tpWrap a _` satisfies `TypeCallsRespectOrder`.
data PlanRespectsOrder (ord : DefOrder) (caller : Nat) :
    ∀ {@0 α : Scope Name} {@0 u : Term α} → TermPlan u → Set where
  proKeep : ∀ {@0 u : Term α} → PlanRespectsOrder ord caller (tpKeep {u = u})
  proWrap : ∀ {@0 u : Term α} {a : Type α} {p : TermPlan u} →
            TypeCallsRespectOrder ord caller a →
            PlanRespectsOrder ord caller p →
            PlanRespectsOrder ord caller (tpWrap a p)
  proApp  : ∀ {@0 u v : Term α} {p : TermPlan u} {q : TermPlan v} →
            PlanRespectsOrder ord caller p → PlanRespectsOrder ord caller q →
            PlanRespectsOrder ord caller (tpApp p q)
  proLam  : ∀ {@0 x : Name} {@0 u : Term (α ▸ x)} {p : TermPlan u} →
            PlanRespectsOrder ord caller p →
            PlanRespectsOrder ord caller (tpLam p)
  proLet  : ∀ {@0 x : Name} {@0 u : Term α} {@0 v : Term (α ▸ x)}
              {p : TermPlan u} {q : TermPlan v} →
            PlanRespectsOrder ord caller p → PlanRespectsOrder ord caller q →
            PlanRespectsOrder ord caller (tpLet p q)
  proProj : ∀ {@0 rn : Globals.NameRec iGlob} {@0 u : Term α} {@0 f : Globals.NameProj iGlob rn}
              {p : TermPlan u} →
            PlanRespectsOrder ord caller p →
            PlanRespectsOrder ord caller (tpProj {rn = rn} {f = f} p)
  proLSuc : ∀ {@0 u : Term α} {p : TermPlan u} →
            PlanRespectsOrder ord caller p →
            PlanRespectsOrder ord caller (tpLSuc p)
  proLMax : ∀ {@0 u v : Term α} {p : TermPlan u} {q : TermPlan v} →
            PlanRespectsOrder ord caller p → PlanRespectsOrder ord caller q →
            PlanRespectsOrder ord caller (tpLMax p q)

@0 termPlan-preserves-callsRespectOrder :
  ∀ {ord caller} (u : Term α) (p : TermPlan u) →
  CallsRespectOrder ord caller u →
  PlanRespectsOrder ord caller p →
  CallsRespectOrder ord caller (applyTermPlan u p)
termPlan-preserves-callsRespectOrder _ tpKeep cro proKeep = cro
termPlan-preserves-callsRespectOrder u (tpWrap _ p) cro (proWrap ta rp) =
  croAnn (termPlan-preserves-callsRespectOrder u p cro rp) ta
termPlan-preserves-callsRespectOrder (TApp u v) (tpApp p q) (croApp cu cv) (proApp rp rq) =
  croApp (termPlan-preserves-callsRespectOrder u p cu rp)
         (termPlan-preserves-callsRespectOrder v q cv rq)
termPlan-preserves-callsRespectOrder (TLam _ u) (tpLam p) (croLam cu) (proLam rp) =
  croLam (termPlan-preserves-callsRespectOrder u p cu rp)
termPlan-preserves-callsRespectOrder (TLet _ u v) (tpLet p q) (croLet cu cv) (proLet rp rq) =
  croLet (termPlan-preserves-callsRespectOrder u p cu rp)
         (termPlan-preserves-callsRespectOrder v q cv rq)
termPlan-preserves-callsRespectOrder (TProj u _) (tpProj p) (croProj cu) (proProj rp) =
  croProj (termPlan-preserves-callsRespectOrder u p cu rp)
termPlan-preserves-callsRespectOrder (TLSuc u) (tpLSuc p) (croLSuc cu) (proLSuc rp) =
  croLSuc (termPlan-preserves-callsRespectOrder u p cu rp)
termPlan-preserves-callsRespectOrder (TLMax u v) (tpLMax p q) (croLMax cu cv) (proLMax rp rq) =
  croLMax (termPlan-preserves-callsRespectOrder u p cu rp)
          (termPlan-preserves-callsRespectOrder v q cv rq)

-- Termination-transparent plan: preserves top-level lambdas (no outer `tpWrap`
-- on `TLam`) AND every inserted annotation type respects `ord`!
data TerminationTransparentPlan (ord : DefOrder) (caller : Nat) :
    ∀ {@0 α : Scope Name} (u : Term α) → TermPlan u → Set where
  ttpLam  : ∀ {@0 x : Name} (u : Term (α ▸ x)) {p : TermPlan u} →
            TerminationTransparentPlan ord caller u p →
            TerminationTransparentPlan ord caller (TLam x u) (tpLam p)
  ttpBody : ∀ (u : Term α) (p : TermPlan u) →
            funArity u ≡ Zero →
            funArity (applyTermPlan u p) ≡ Zero →
            PlanRespectsOrder ord caller p →
            TerminationTransparentPlan ord caller u p

@0 terminationTransparent-preserves-funArity :
  ∀ {ord caller} {u : Term α} {p : TermPlan u} →
  TerminationTransparentPlan ord caller u p →
  funArity (applyTermPlan u p) ≡ funArity u
terminationTransparent-preserves-funArity (ttpLam _ t) =
  cong Suc (terminationTransparent-preserves-funArity t)
terminationTransparent-preserves-funArity (ttpBody _ _ eq1 eq2 _) =
  trans eq2 (sym eq1)

@0 terminationTransparent-preserves-callsRespectOrder :
  ∀ {ord caller} {u : Term α} {p : TermPlan u} →
  CallsRespectOrder ord caller u →
  TerminationTransparentPlan ord caller u p →
  CallsRespectOrder ord caller (applyTermPlan u p)
terminationTransparent-preserves-callsRespectOrder (croLam cu) (ttpLam _ t) =
  croLam (terminationTransparent-preserves-callsRespectOrder cu t)
terminationTransparent-preserves-callsRespectOrder cro (ttpBody u p _ _ rp) =
  termPlan-preserves-callsRespectOrder u p cro rp

-- =========================================================================
-- 3. Minimal Mechanized Counterexamples (Part VI)
-- =========================================================================

-- Counterexample 1: Outer `TAnn` on `TLam` breaks `funArity` (`Zero ≠ Suc _`).
@0 outer-tann-breaks-funArity : ∀ {@0 x : Name} (u : Term (α ▸ x)) (a : Type α) →
  funArity (TAnn (TLam x u) a) ≡ funArity (TLam x u) → ⊥
outer-tann-breaks-funArity = outer-tann-changes-funArity

-- Counterexample 2: Preserving `funArity` does NOT imply preserving call-head
-- extraction (`unAppsAcc`)! Wrapping a `TDef g` call head in `TAnn` preserves
-- `funArity` (`Zero ≡ Zero`), yet STRICTLY changes the spine head returned by
-- `unAppsAcc` from `TDef g` to `TAnn (TDef g) a`!
@0 tann-on-call-head-preserves-funArity :
  ∀ (g : NameIn (Globals.defScope iGlob)) (a : Type α) (v : Term α) →
  funArity (TApp (TAnn (TDef g) a) v) ≡ funArity (TApp (TDef g) v)
tann-on-call-head-preserves-funArity _ _ _ = refl

@0 tann-on-call-head-breaks-unApps :
  ∀ (g : NameIn (Globals.defScope iGlob)) (a : Type α) (v : Term α) →
  fst (unAppsAcc (TApp (TAnn (TDef g) a) v) []) ≡ fst (unAppsAcc (TApp (TDef g) v) []) → ⊥
tann-on-call-head-breaks-unApps _ _ _ ()
