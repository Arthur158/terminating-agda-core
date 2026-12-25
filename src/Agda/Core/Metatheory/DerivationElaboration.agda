{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.Converter using (synEqType; synEqSort)
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.TCM.TCM
open import Agda.Core.Metatheory.CheckerCompleteness
  using (BidirComplete; Sites; Subsites; EventuallyOk; _≤F_)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.CheckerSpecificationBoundary using (redWhnf)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.ConversionElaboration

-- | Parts IV & V: General Derivation-Directed Elaboration.
--
-- Constructs `ElaboratedCheck Γ u a` (and `ElaboratedSynth Γ u a`) directly
-- by structural recursion over declarative typing derivations `d : Γ ⊢ u ∶ a`,
-- WITHOUT assuming `BidirComplete d`, `GenCheck`, `GenSynth`, `Checks`, or
-- `Infers` of the elaborated term.
--
-- Covers all 17 ordinary typing constructors (`TyTVar`, `TyDef`, `TyLevel`,
-- `TyLZero`, `TyLSuc`, `TyLMax`, `TyPrimTy`, `TyLit`, `TyType`, `TyProp`,
-- `TySSet`, `TyInf`, `TyPropInf`, `TySSetInf`, `TyPi`, `TyAnn`, `TyConv`)
-- PLUS `TyLam` and `TyApp` (including unannotated beta-redexes!), and proves
-- backward compatibility with C07's `BidirComplete` fragment (with zero
-- inserted annotations).
module Agda.Core.Metatheory.DerivationElaboration
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Independent Derivation-Directed Elaboration Conditions
-- =========================================================================

-- Notice: `ElabCond d` NEVER assumes `GenCheck Γ u' a`, `GenSynth Γ u' b`,
-- `Checks`, `Infers`, or `BidirComplete d`. It asks ONLY for the genuinely
-- necessary local formation / syntactic-equality / conversion-step witnesses!
data ElabCond : ∀ {@0 α} {Γ : Context α} {u : Term α} {a : Type α} → (Γ ⊢ u ∶ a) → Set where
  -- 9 atomic synthesis rules (only syntactic self-equality of the synthesized type
  -- is needed when checking; for levelType / sortType levelSort this is `refl`!)
  ecVar     : ∀ {Γ : Context α} {v : NameIn α} →
              Fragment Γ (lookupVar Γ v) (lookupVar Γ v) →
              ElabCond (TyTVar {Γ = Γ} {x = v})
  ecDef     : ∀ {Γ : Context α} {f : NameIn defScope} →
              Fragment Γ (getType sig f) (getType sig f) →
              ElabCond (TyDef {Γ = Γ} {f = f})
  ecLevel   : ∀ {Γ : Context α} → ElabCond (TyLevel {Γ = Γ})
  ecLZero   : ∀ {Γ : Context α} → ElabCond (TyLZero {Γ = Γ})
  ecPrimTy  : ∀ {Γ : Context α} {pt : PrimType} → ElabCond (TyPrimTy {Γ = Γ} pt)
  ecLit     : ∀ {Γ : Context α} {l : Literal} →
              Fragment Γ (El levelSort (TPrimTy (litType l))) (El levelSort (TPrimTy (litType l))) →
              ElabCond (TyLit {Γ = Γ} l)
  ecInf     : ∀ {Γ : Context α} {n : Nat} →
              Fragment Γ (sortType (SInf (1 + n))) (sortType (SInf (1 + n))) →
              ElabCond (TyInf {Γ = Γ} {n = n})
  ecPropInf : ∀ {Γ : Context α} {n : Nat} →
              Fragment Γ (sortType (SInf (1 + n))) (sortType (SInf (1 + n))) →
              ElabCond (TyPropInf {Γ = Γ} {n = n})
  ecSSetInf : ∀ {Γ : Context α} {n : Nat} →
              Fragment Γ (sortType (SSSetInf (1 + n))) (sortType (SSSetInf (1 + n))) →
              ElabCond (TySSetInf {Γ = Γ} {n = n})

  -- Level and universe constructors (recursive on subderivations!)
  ecLSuc    : ∀ {Γ : Context α} {u : Term α} {du : Γ ⊢ u ∶ levelType} →
              ElabCond du → ElabCond (TyLSuc du)
  ecLMax    : ∀ {Γ : Context α} {u v : Term α} {du : Γ ⊢ u ∶ levelType} {dv : Γ ⊢ v ∶ levelType} →
              ElabCond du → ElabCond dv → ElabCond (TyLMax du dv)
  ecType    : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
              ElabCond dl →
              (∀ {l' : Term α} → AnnotatedTerm l l' →
                Fragment Γ (sortType (STyp (TLSuc l'))) (sortType (STyp (TLSuc l)))) →
              ElabCond (TyType dl)
  ecProp    : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
              ElabCond dl →
              (∀ {l' : Term α} → AnnotatedTerm l l' →
                Fragment Γ (sortType (STyp (TLSuc l'))) (sortType (STyp (TLSuc l)))) →
              ElabCond (TyProp dl)
  ecSSet    : ∀ {Γ : Context α} {l : Term α} {dl : Γ ⊢ l ∶ levelType} →
              ElabCond dl →
              (∀ {l' : Term α} → AnnotatedTerm l l' →
                Fragment Γ (sortType (SSSet (TLSuc l'))) (sortType (SSSet (TLSuc l)))) →
              ElabCond (TySSet dl)

  -- Pi and Ann constructors
  ecPi      : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α} {u : Term α}
              {l : Sort (α ▸ x)} {v : Term (α ▸ x)}
              {dl : Γ ⊢ annotationLevel k ∶ levelType}
              {dk : Γ , x ∶ El k u ⊢ annotationLevel l ∶ levelType}
              {du : Γ ⊢ u ∶ sortType k}
              {dv : Γ , x ∶ El k u ⊢ v ∶ sortType l} →
              GenLevel Γ k → GenLevel (Γ , x ∶ El k u) l →
              GenForm Γ (El k u) → GenForm (Γ , x ∶ El k u) (El l v) →
              Fragment Γ (sortType (piSort k l)) (sortType (piSort k l)) →
              ElabCond (TyPi {q = q} dl dk du dv)
  ecTAnn    : ∀ {Γ : Context α} {u : Term α} {a : Type α}
              {dl : Γ ⊢ annotationLevel (typeSort a) ∶ levelType}
              {da : Γ ⊢ unType a ∶ sortType (typeSort a)}
              {du : Γ ⊢ u ∶ a} →
              GenLevel Γ (typeSort a) → GenForm Γ a → ElabCond du →
              Fragment Γ a a →
              ElabCond (TyAnn dl da du)

  -- Conversion step: local formation + local Fragment (NO global chain transitivity!)
  ecConv    : ∀ {Γ : Context α} {u : Term α} {a b : Type α}
              {du : Γ ⊢ u ∶ a} {cv : Γ ⊢ a ≅ᵀ b} →
              ElabCond du →
              GenForm Γ a → GenLevel Γ (typeSort a) →
              Fragment Γ a b →
              ElabCond (TyConv du cv)

  -- Lambda abstraction (EXCLUDED by old BidirComplete!):
  ecLam     : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {a : Type α} {b : Type (α ▸ x)}
              {u : Term (α ▸ x)} {db : Γ , x ∶ a ⊢ u ∶ b} →
              GenForm Γ a →
              GenForm (Γ , x ∶ a) (renameTopType {x = x} {y = x} (singScope Γ) b) →
              (renameTopType {x = x} {y = x} (singScope Γ) b ≡ b) →
              LC.SortPath Γ (piSort (typeSort a) (typeSort (renameTopType {x = x} {y = x} (singScope Γ) b)))
                            (piSort (typeSort a) (typeSort b)) →
              ElabCond db →
              ElabCond (TyLam {q = q} db)

  -- Application (EXCLUDED by old BidirComplete! Handles unannotated beta-redexes!):
  -- Automatically promotes `du` via `TAnn` if `u` is not directly synthesizable,
  -- and bridges the dependent result type `substTop r v' c` back to `substTop r v c`!
  ecApp     : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α}
              {b : Type α} {c : Type (α ▸ x)} {u v : Term α}
              {du : Γ ⊢ u ∶ El k (TPi q x b c)} {dv : Γ ⊢ v ∶ b} →
              ElabCond du →
              GenForm Γ (El k (TPi q x b c)) →
              GenLevel Γ k →
              ElabCond dv →
              (∀ {v' : Term α} → AnnotatedTerm v v' →
                Fragment Γ (substTop {t = Type} (singScope Γ) v' c)
                           (substTop {t = Type} (singScope Γ) v c)) →
              ElabCond (TyApp du dv)

-- =========================================================================
-- 2. Main Derivation-Directed Elaboration Theorem (19 TyTerm rules!)
-- =========================================================================

@0 redWhnfPi : ∀ (Γ : Context α) (q : Qty) (@0 x : Name) (a : Type α) (b : Type (α ▸ x)) →
  ReducesTo Γ (TPi q x a b) (TPi q x a b)
redWhnfPi Γ q x a b =
  ⟨ sing sig ⟩ (More {{None}} ⟨ cong Just (substTerm-id (singScope Γ) (TPi q x a b)) ⟩)

@0 elaborate-check : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → ElabCond d → ElaboratedCheck Γ u a

elaborate-check TyTVar (ecVar frag) =
  mkElabCheck (TVar _) (atVar _) (GenCheck.via tt GenSynth.var frag)
elaborate-check TyDef (ecDef frag) =
  mkElabCheck (TDef _) (atDef _) (GenCheck.via tt GenSynth.def frag)
elaborate-check TyLevel ecLevel =
  mkElabCheck TLevel atLevel (GenCheck.via tt GenSynth.level (Fragment.same refl))
elaborate-check TyLZero ecLZero =
  mkElabCheck TLZero atLZero (GenCheck.via tt GenSynth.lzero (Fragment.same refl))
elaborate-check (TyPrimTy pt) ecPrimTy =
  mkElabCheck (TPrimTy pt) (atPrimTy pt) (GenCheck.via tt (GenSynth.prim-ty pt) (Fragment.same refl))
elaborate-check (TyLit l) (ecLit frag) =
  mkElabCheck (TLit l) (atLit l) (GenCheck.via tt (GenSynth.lit l) frag)
elaborate-check TyInf (ecInf frag) =
  mkElabCheck (TSort (SInf _)) (atSort (asInf _)) (GenCheck.via tt GenSynth.inf frag)
elaborate-check TyPropInf (ecPropInf frag) =
  mkElabCheck (TSort (SPropInf _)) (atSort (asPropInf _)) (GenCheck.via tt GenSynth.prop-inf frag)
elaborate-check TySSetInf (ecSSetInf frag) =
  mkElabCheck (TSort (SSSetInf _)) (atSort (asSSetInf _)) (GenCheck.via tt GenSynth.sset-inf frag)

elaborate-check (TyLSuc du) (ecLSuc cu) =
  let eu = elaborate-check du cu
  in mkElabCheck (TLSuc (ecTerm eu)) (atLSuc (ecAnn eu))
       (GenCheck.via tt (GenSynth.lsuc (ecCheck eu)) (Fragment.same refl))

elaborate-check (TyLMax du dv) (ecLMax cu cv) =
  let eu = elaborate-check du cu
      ev = elaborate-check dv cv
  in mkElabCheck (TLMax (ecTerm eu) (ecTerm ev)) (atLMax (ecAnn eu) (ecAnn ev))
       (GenCheck.via tt (GenSynth.lmax (ecCheck eu) (ecCheck ev)) (Fragment.same refl))

elaborate-check (TyType dl) (ecType cl fragFn) =
  let el = elaborate-check dl cl
  in mkElabCheck (TSort (STyp (ecTerm el))) (atSort (asTyp (ecAnn el)))
       (GenCheck.via tt (GenSynth.universe (ecCheck el)) (fragFn (ecAnn el)))

elaborate-check (TyProp dl) (ecProp cl fragFn) =
  let el = elaborate-check dl cl
  in mkElabCheck (TSort (SProp (ecTerm el))) (atSort (asProp (ecAnn el)))
       (GenCheck.via tt (GenSynth.prop (ecCheck el)) (fragFn (ecAnn el)))

elaborate-check (TySSet dl) (ecSSet cl fragFn) =
  let el = elaborate-check dl cl
  in mkElabCheck (TSort (SSSet (ecTerm el))) (atSort (asSSet (ecAnn el)))
       (GenCheck.via tt (GenSynth.sset (ecCheck el)) (fragFn (ecAnn el)))

elaborate-check {u = TPi q x (El k u₀) (El l v₀)} (TyPi _ _ _ _) (ecPi gl gk fu fv frag) =
  mkElabCheck (TPi q x (El k u₀) (El l v₀))
    (annTerm-refl (TPi q x (El k u₀) (El l v₀)))
    (GenCheck.via tt (GenSynth.pi gl gk fu fv) frag)

elaborate-check {a = a} (TyAnn _ _ du) (ecTAnn gl fa cu frag) =
  let eu = elaborate-check du cu
  in mkElabCheck (TAnn (ecTerm eu) a) (atAnn (ecAnn eu) (annType-refl a))
       (GenCheck.via tt (GenSynth.ann gl fa (ecCheck eu)) frag)

elaborate-check (TyConv du _) (ecConv cu formA levA frag) =
  elaborate-conversion-step (elaborate-check du cu) formA levA frag

elaborate-check {Γ = Γ} (TyLam {q = q} db) (ecLam formA formB renEq sp cb) =
  let eb = elaborate-check db cb
      chkB = subst0 (λ ty → GenCheck (Γ , _ ∶ _) (ecTerm eb) ty) (sym renEq) (ecCheck eb)
  in mkElabCheck (TLam _ (ecTerm eb)) (atLam (ecAnn eb))
       (GenCheck.lam (redWhnfPi Γ q _ _ _) formA formB chkB sp)

elaborate-check {Γ = Γ} (TyApp {q = q} du dv) (ecApp cu formPi levPi cv fragFn) =
  let eu  = elaborate-check du cu
      esu = elabCheck-to-synth eu formPi levPi
      ev  = elaborate-check dv cv
      synApp = GenSynth.app (esSynth esu)
                 (redWhnfPi Γ q _ _ _)
                 formPi
                 (ecCheck ev)
  in mkElabCheck (TApp (esTerm esu) (ecTerm ev))
       (atApp (esAnn esu) (ecAnn ev))
       (GenCheck.via tt synApp (fragFn (ecAnn ev)))

-- =========================================================================
-- 3. General Synthesis Elaboration & Public Checker Acceptance
-- =========================================================================

@0 elaborate-synth : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → ElabCond d →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  ElaboratedSynth Γ u a
elaborate-synth d cond formA levA =
  elabCheck-to-synth (elaborate-check d cond) formA levA

@0 elaborate-check-public : ∀ (rs : Singleton sig) {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → ElabCond d →
  GenForm Γ a → GenLevel Γ (typeSort a) →
  Σ[ u' ∈ Term α ]
    (AnnotatedTerm u u' ×
     (GenCheck Γ u' a ×
      EventuallyOk rs (λ _ → checkType Γ u' a)))
elaborate-check-public rs d cond formA levA =
  let ec = elaborate-check d cond
  in ecTerm ec , ecAnn ec , ecCheck ec , elabCheck-public rs ec formA levA

-- =========================================================================
-- 4. Backward Compatibility with C07's BidirComplete (ZERO inserted annotations!)
-- =========================================================================

@0 bidirComplete-to-elaboratedCheck : ∀ {Γ : Context α} {u : Term α} {a : Type α}
  (d : Γ ⊢ u ∶ a) → BidirComplete d → Sites Fragment d →
  ElaboratedCheck Γ u a
bidirComplete-to-elaboratedCheck {u = u} d b sites =
  mkElabCheck u (annTerm-refl u) (bidir-to-genCheck d b sites)
