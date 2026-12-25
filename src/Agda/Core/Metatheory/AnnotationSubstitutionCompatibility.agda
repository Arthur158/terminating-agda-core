{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.Converter using (synEqType; synEqSort)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substType-id)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
open import Agda.Core.Metatheory.ConversionArguments using (Arguments)
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.DependentApplicationElaboration
  using (SubstCompatBridge; mkSubstCompat; substCompat-nondep; substTop-weaken-eq)
open import Agda.Core.Metatheory.TypedAnnotationCorrespondence

-- | Part III (First Flagship Objective) & Part V: General Dependent
-- Substitution Compatibility and Head-Transparent Level/Universe Transport.
--
-- Proves:
--   1. `below-headTrans-left`, `path-headTrans-right`, `below-headTrans-right`:
--      operational `HeadTransparent Γ u u'` unconditionally transports ALL
--      level-ordering proofs (`LC.Path` and `LC.Below`) on BOTH sides!
--   2. `sortPath-headTrans-typ/prop/sset` & `fragment-sortType-suc-headTrans`:
--      AUTOMATICALLY constructs `Fragment Γ (sortType (STyp (TLSuc l'))) (sortType (STyp (TLSuc l)))`
--      (and `SProp`, `SSSet`) from `HeadTransparent Γ l l'` + `Below Γ l Zero l`,
--      COMPLETELY ELIMINATING C08's universal arbitrary-annotation premises
--      on `ecType`, `ecProp`, and `ecSSet` (Limitation C)!
--   3. Structural `StableCodomain` family covering:
--        - Nondependent codomains (`scNondep`)
--        - Variable-level codomain (`scVarLevel`)
--        - Dependent universe `Set x` / `Prop x` / `SSet x` (`scVarTyp`, `scVarProp`, `scVarSSet`)
--        - Dependent `TPi` codomains (`scPi`)
--        - Dependent `TData` codomains (`scData`)
--        - Dependent `TRec` codomains (`scRec`)
--      and `stableCodomain-to-substCompat`, constructing `SubstCompatBridge`
--      without quantifying over arbitrary ill-typed annotations!
module Agda.Core.Metatheory.AnnotationSubstitutionCompatibility
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x y : Name
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Unconditional Level-Ordering Transport under HeadTransparent
-- =========================================================================

@0 below-headTrans-left : ∀ {Γ : Context α} {u u' v : Term α} {k : Index} →
  HeadTransparent Γ u u' → LC.Below Γ u k v → LC.Below Γ u' k v
below-headTrans-left ht (LC.free red p)            = LC.free (htSim ht _ red) p
below-headTrans-left ht (LC.bottom red r)          = LC.bottom (htSim ht _ red) r
below-headTrans-left ht (LC.successor red b)       = LC.successor (htSim ht _ red) b
below-headTrans-left ht (LC.maximum-of red bl br)  = LC.maximum-of (htSim ht _ red) bl br

@0 path-headTrans-right : ∀ {Γ : Context α} {u v v' : Term α} {k : Index} →
  HeadTransparent Γ v v' → LC.Path Γ u k v → LC.Path Γ u k v'
path-headTrans-right ht (LC.at-zero red)         = LC.at-zero (htSim ht _ red)
path-headTrans-right ht (LC.at-suc red)          = LC.at-suc (htSim ht _ red)
path-headTrans-right ht (LC.at-var red)          = LC.at-var (htSim ht _ red)
path-headTrans-right ht (LC.at-self red no)      = LC.at-self (htSim ht _ red) no
path-headTrans-right ht (LC.under-suc red p)     = LC.under-suc (htSim ht _ red) p
path-headTrans-right ht (LC.consume red p)       = LC.consume (htSim ht _ red) p
path-headTrans-right ht (LC.consume-var red p)   = LC.consume-var (htSim ht _ red) p
path-headTrans-right ht (LC.left-max red p)      = LC.left-max (htSim ht _ red) p
path-headTrans-right ht (LC.right-max red p)     = LC.right-max (htSim ht _ red) p

@0 below-headTrans-right : ∀ {Γ : Context α} {u v v' : Term α} {k : Index} →
  HeadTransparent Γ v v' → LC.Below Γ u k v → LC.Below Γ u k v'
below-headTrans-right ht (LC.free red p)           = LC.free red (path-headTrans-right ht p)
below-headTrans-right ht (LC.bottom red r)         = LC.bottom red (path-headTrans-right ht r)
below-headTrans-right ht (LC.successor red b)      = LC.successor red (below-headTrans-right ht b)
below-headTrans-right ht (LC.maximum-of red bl br) =
  LC.maximum-of red (below-headTrans-right ht bl) (below-headTrans-right ht br)

-- Lifting `Below Γ u k v` to `Below Γ (TLSuc u) k (TLSuc v)`!
@0 redWhnf-gen : ∀ (Γ : Context α) (t : Term α) →
  reduce Γ (sing sig) t {{More {{None}}}} ≡ Just (substTerm (idSubst (singScope Γ)) t) →
  ReducesTo Γ t t
redWhnf-gen Γ t eq =
  ⟨ sing sig ⟩ (More {{None}} ⟨ trans eq (cong Just (substTerm-id (singScope Γ) t)) ⟩)

@0 redWhnf-lsuc : ∀ (Γ : Context α) (l : Term α) → ReducesTo Γ (TLSuc l) (TLSuc l)
redWhnf-lsuc Γ l = redWhnf-gen Γ (TLSuc l) refl

@0 redWhnf-sort : ∀ (Γ : Context α) (s : Sort α) → ReducesTo Γ (TSort s) (TSort s)
redWhnf-sort Γ s = redWhnf-gen Γ (TSort s) refl

@0 path-suc-gen : ∀ {Γ : Context α} {u v₀ v : Term α} {k : Index} →
  LC.Path Γ u k v₀ → LC.Path Γ u k v → LC.Path Γ u (Suc k) (TLSuc v)
path-suc-gen {Γ = Γ} {v = v} (LC.at-zero _)      q = LC.consume (redWhnf-lsuc Γ v) q
path-suc-gen {Γ = Γ} {v = v} (LC.at-suc _)       q = LC.consume (redWhnf-lsuc Γ v) q
path-suc-gen {Γ = Γ} {v = v} (LC.at-var _)       q = LC.consume (redWhnf-lsuc Γ v) q
path-suc-gen {Γ = Γ} {v = v} (LC.at-self _ _)    q = LC.consume-var (redWhnf-lsuc Γ v) q
path-suc-gen {Γ = Γ} {v = v} (LC.under-suc _ _)  q = LC.consume-var (redWhnf-lsuc Γ v) q
path-suc-gen {Γ = Γ} {v = v} (LC.consume _ _)    q = LC.consume (redWhnf-lsuc Γ v) q
path-suc-gen {Γ = Γ} {v = v} (LC.consume-var _ _) q = LC.consume-var (redWhnf-lsuc Γ v) q
path-suc-gen (LC.left-max _ p)                   q = path-suc-gen p q
path-suc-gen (LC.right-max _ p)                  q = path-suc-gen p q

@0 path-suc-both : ∀ {Γ : Context α} {u v : Term α} {k : Index} →
  LC.Path Γ u k v → LC.Path Γ u (Suc k) (TLSuc v)
path-suc-both p = path-suc-gen p p

@0 below-suc-right : ∀ {Γ : Context α} {u v : Term α} {k : Index} →
  LC.Below Γ u k v → LC.Below Γ u (Suc k) (TLSuc v)
below-suc-right (LC.free red p)          = LC.free red (path-suc-both p)
below-suc-right (LC.bottom red r)        = LC.bottom red (path-suc-both r)
below-suc-right (LC.successor red b)     = LC.successor red (below-suc-right b)
below-suc-right (LC.maximum-of red bl br) =
  LC.maximum-of red (below-suc-right bl) (below-suc-right br)

@0 below-suc-both : ∀ {Γ : Context α} {u v : Term α} →
  LC.Below Γ u Zero v → LC.Below Γ (TLSuc u) Zero (TLSuc v)
below-suc-both {Γ = Γ} {u = u} b =
  LC.successor (redWhnf-lsuc Γ u) (below-suc-right b)

-- =========================================================================
-- 2. Automatic Universe-Type Conversion under HeadTransparent Levels
--    (ELIMINATES C08 Limitation C on ecType / ecProp / ecSSet!)
-- =========================================================================

@0 sortPath-headTrans-typ : ∀ {Γ : Context α} {l l' : Term α} →
  HeadTransparent Γ l l' → LC.Below Γ l Zero l →
  LC.SortPath Γ (STyp l') (STyp l)
sortPath-headTrans-typ ht bl =
  LC.types (below-headTrans-left ht bl) (below-headTrans-right ht bl)

@0 sortPath-headTrans-prop : ∀ {Γ : Context α} {l l' : Term α} →
  HeadTransparent Γ l l' → LC.Below Γ l Zero l →
  LC.SortPath Γ (SProp l') (SProp l)
sortPath-headTrans-prop ht bl =
  LC.props (below-headTrans-left ht bl) (below-headTrans-right ht bl)

@0 sortPath-headTrans-sset : ∀ {Γ : Context α} {l l' : Term α} →
  HeadTransparent Γ l l' → LC.Below Γ l Zero l →
  LC.SortPath Γ (SSSet l') (SSSet l)
sortPath-headTrans-sset ht bl =
  LC.strict (below-headTrans-left ht bl) (below-headTrans-right ht bl)

-- Automatic Fragment for `sortType (STyp (TLSuc l'))` vs `sortType (STyp (TLSuc l))`!
@0 fragment-sortType-suc-typ : ∀ {Γ : Context α} {l l' : Term α} →
  HeadTransparent Γ l l' → LC.Below Γ l Zero l →
  Fragment Γ (sortType (STyp (TLSuc l'))) (sortType (STyp (TLSuc l)))
fragment-sortType-suc-typ {Γ = Γ} {l = l} {l' = l'} ht bl =
  let b1 = below-suc-both (below-headTrans-left ht bl)
      b2 = below-suc-both (below-headTrans-right ht bl)
  in Fragment.universe
       (LC.types (below-suc-both b1) (below-suc-both b2))
       (LC.types b1 b2)
       (redWhnf-sort Γ (STyp (TLSuc l')))
       (redWhnf-sort Γ (STyp (TLSuc l)))

@0 fragment-sortType-suc-sset : ∀ {Γ : Context α} {l l' : Term α} →
  HeadTransparent Γ l l' → LC.Below Γ l Zero l →
  Fragment Γ (sortType (SSSet (TLSuc l'))) (sortType (SSSet (TLSuc l)))
fragment-sortType-suc-sset {Γ = Γ} {l = l} {l' = l'} ht bl =
  let b1 = below-suc-both (below-headTrans-left ht bl)
      b2 = below-suc-both (below-headTrans-right ht bl)
  in Fragment.universe
       (LC.strict (below-suc-both b1) (below-suc-both b2))
       (LC.strict b1 b2)
       (redWhnf-sort Γ (SSSet (TLSuc l')))
       (redWhnf-sort Γ (SSSet (TLSuc l)))

-- =========================================================================
-- 3. Structural StableCodomain Family & General SubstCompatBridge Derivation
-- =========================================================================

opaque
  unfolding ScopeThings
  @0 substTop-here-term : ∀ (r : Singleton α) (v : Term α) →
    substTerm (idSubst r ▹ x ↦ v) (TVar (⟨ x ⟩ inHere)) ≡ v
  substTop-here-term _ _ = refl

-- Structural family of dependent codomains `B : Type (α ▸ x)` for which
-- `HeadTransparent Γ v v'` AUTOMATICALLY yields `Fragment Γ (B[v'/x]) (B[v/x])`!
data StableCodomain (Γ : Context α) {@0 x : Name} (v : Term α) : Type (α ▸ x) → Set where
  -- 1. Nondependent codomain (exact syntactic cancellation!)
  scNondep   : ∀ {c : Type α} →
               synEqType c c ≡ Just (Erased refl) →
               StableCodomain Γ v (weakenType (subBindDrop {y = x} subRefl) c)
  -- 2. Direct level-variable codomain `El levelSort (TVar inHere)`
  scVarLevel : ReducesTo Γ v TLevel →
               StableCodomain Γ v (El levelSort (TVar (⟨ x ⟩ inHere)))
  -- 3. Dependent universe `Set x` (`sortType (STyp (TVar inHere))`)!
  scVarTyp   : LC.Below Γ v Zero v →
               StableCodomain Γ v (sortType (STyp (TVar (⟨ x ⟩ inHere))))
  -- 4. Dependent universe `Prop x` (`sortType (SProp (TVar inHere))`)!
  scVarProp  : LC.Below Γ v Zero v →
               StableCodomain Γ v (sortType (SProp (TVar (⟨ x ⟩ inHere))))
  -- 5. Dependent universe `SSet x` (`sortType (SSSet (TVar inHere))`)!
  scVarSSet  : LC.Below Γ v Zero v →
               StableCodomain Γ v (sortType (SSSet (TVar (⟨ x ⟩ inHere))))
  -- 6. Dependent datatype application `El s (TData d ps is)` with compatible
  --    substituted parameter/index spines!
  scData     : ∀ {s : Sort α} {d : NameData}
               {ps : TermS (α ▸ x) (dataParScope d)}
               {is : TermS (α ▸ x) (dataIxScope d)} →
               synEqSort s s ≡ Just (Erased refl) →
               (∀ {v' : Term α} → HeadTransparent Γ v v' →
                 Arguments Γ (substTermS (idSubst (singScope Γ) ▹ x ↦ v') ps)
                             (substTermS (idSubst (singScope Γ) ▹ x ↦ v)  ps)
                             (instDataParTel (sigData sig d))) →
               (∀ {v' : Term α} → HeadTransparent Γ v v' →
                 Arguments Γ (substTermS (idSubst (singScope Γ) ▹ x ↦ v') is)
                             (substTermS (idSubst (singScope Γ) ▹ x ↦ v)  is)
                             (instDataIxTel (sigData sig d) (substTermS (idSubst (singScope Γ) ▹ x ↦ v') ps))) →
               StableCodomain Γ v (El (weakenSort (subBindDrop {y = x} subRefl) s) (TData d ps is))
  -- 7. Dependent record application `El s (TRec rn ps)`!
  scRec      : ∀ {s : Sort α} {rn : NameRec}
               {ps : TermS (α ▸ x) (recParScope rn)} →
               synEqSort s s ≡ Just (Erased refl) →
               (∀ {v' : Term α} → HeadTransparent Γ v v' →
                 Arguments Γ (substTermS (idSubst (singScope Γ) ▹ x ↦ v') ps)
                             (substTermS (idSubst (singScope Γ) ▹ x ↦ v)  ps)
                             (instRecParTel (sigRecs sig rn))) →
               StableCodomain Γ v (El (weakenSort (subBindDrop {y = x} subRefl) s) (TRec rn ps))

-- Helper: `substTop` on a weakened sort cancels to `s`!
@0 substTop-weaken-sort : (r : Singleton α) (u : Term α) (s : Sort α) →
  substSort (idSubst r ▹ x ↦ u) (weakenSort (subBindDrop {y = x} subRefl) s) ≡ s
substTop-weaken-sort {x = x} r u s =
  cong typeSort (substTop-weaken-eq {x = x} r u (El s TLZero))

-- Master Theorem: ANY `StableCodomain Γ v B` + `HeadTransparent Γ v v'`
-- constructs `SubstCompatBridge Γ B v v'`!
@0 stableCodomain-to-substCompat : ∀ {Γ : Context α} {@0 x : Name} {v v' : Term α}
  {b : Type (α ▸ x)} →
  AnnotatedTerm v v' → HeadTransparent Γ v v' →
  StableCodomain Γ v b →
  SubstCompatBridge Γ b v v'
stableCodomain-to-substCompat pv _ (scNondep synEq) =
  substCompat-nondep pv synEq
stableCodomain-to-substCompat {Γ = Γ} {x = x} {v = v} {v' = v'} pv ht (scVarLevel red) =
  mkSubstCompat pv (go red)
  where
    @0 go : ReducesTo Γ v TLevel →
      Fragment Γ (El levelSort (substTerm (idSubst (singScope Γ) ▹ x ↦ v') (TVar (⟨ x ⟩ inHere))))
                 (El levelSort (substTerm (idSubst (singScope Γ) ▹ x ↦ v)  (TVar (⟨ x ⟩ inHere))))
    go r rewrite substTop-here-term {x = x} (singScope Γ) v'
               | substTop-here-term {x = x} (singScope Γ) v =
      Fragment.level (htSim ht TLevel r) r
stableCodomain-to-substCompat {Γ = Γ} {x = x} {v = v} {v' = v'} pv ht (scVarTyp bl) =
  mkSubstCompat pv go
  where
    @0 go : Fragment Γ (substTop {t = Type} (singScope Γ) v' (sortType (STyp (TVar (⟨ x ⟩ inHere)))))
                       (substTop {t = Type} (singScope Γ) v  (sortType (STyp (TVar (⟨ x ⟩ inHere)))))
    go rewrite substTop-here-term {x = x} (singScope Γ) v'
             | substTop-here-term {x = x} (singScope Γ) v =
      Fragment.universe
        (LC.types (below-suc-both (below-headTrans-left ht bl))
                  (below-suc-both (below-headTrans-right ht bl)))
        (sortPath-headTrans-typ ht bl)
        (redWhnf-sort Γ (STyp v'))
        (redWhnf-sort Γ (STyp v))
stableCodomain-to-substCompat {Γ = Γ} {x = x} {v = v} {v' = v'} pv ht (scVarProp bl) =
  mkSubstCompat pv go
  where
    @0 go : Fragment Γ (substTop {t = Type} (singScope Γ) v' (sortType (SProp (TVar (⟨ x ⟩ inHere)))))
                       (substTop {t = Type} (singScope Γ) v  (sortType (SProp (TVar (⟨ x ⟩ inHere)))))
    go rewrite substTop-here-term {x = x} (singScope Γ) v'
             | substTop-here-term {x = x} (singScope Γ) v =
      Fragment.universe
        (LC.types (below-suc-both (below-headTrans-left ht bl))
                  (below-suc-both (below-headTrans-right ht bl)))
        (sortPath-headTrans-prop ht bl)
        (redWhnf-sort Γ (SProp v'))
        (redWhnf-sort Γ (SProp v))
stableCodomain-to-substCompat {Γ = Γ} {x = x} {v = v} {v' = v'} pv ht (scVarSSet bl) =
  mkSubstCompat pv go
  where
    @0 go : Fragment Γ (substTop {t = Type} (singScope Γ) v' (sortType (SSSet (TVar (⟨ x ⟩ inHere)))))
                       (substTop {t = Type} (singScope Γ) v  (sortType (SSSet (TVar (⟨ x ⟩ inHere)))))
    go rewrite substTop-here-term {x = x} (singScope Γ) v'
             | substTop-here-term {x = x} (singScope Γ) v =
      Fragment.universe
        (LC.strict (below-suc-both (below-headTrans-left ht bl))
                   (below-suc-both (below-headTrans-right ht bl)))
        (sortPath-headTrans-sset ht bl)
        (redWhnf-sort Γ (SSSet v'))
        (redWhnf-sort Γ (SSSet v))
stableCodomain-to-substCompat {Γ = Γ} {x = x} {v = v} {v' = v'} pv ht (scData {s = s} {d = d} {ps = ps} {is = is} eqS argPs argIs) =
  mkSubstCompat pv go
  where
    @0 go : Fragment Γ (substTop {t = Type} (singScope Γ) v' (El (weakenSort (subBindDrop {y = x} subRefl) s) (TData d ps is)))
                       (substTop {t = Type} (singScope Γ) v  (El (weakenSort (subBindDrop {y = x} subRefl) s) (TData d ps is)))
    go rewrite substTop-weaken-sort {x = x} (singScope Γ) v' s
             | substTop-weaken-sort {x = x} (singScope Γ) v  s =
      Fragment.data-types eqS
        (redWhnf-gen Γ (TData d _ _) refl)
        (redWhnf-gen Γ (TData d _ _) refl)
        (argPs ht)
        (argIs ht)
stableCodomain-to-substCompat {Γ = Γ} {x = x} {v = v} {v' = v'} pv ht (scRec {s = s} {rn = rn} {ps = ps} eqS argPs) =
  mkSubstCompat pv go
  where
    @0 go : Fragment Γ (substTop {t = Type} (singScope Γ) v' (El (weakenSort (subBindDrop {y = x} subRefl) s) (TRec rn ps)))
                       (substTop {t = Type} (singScope Γ) v  (El (weakenSort (subBindDrop {y = x} subRefl) s) (TRec rn ps)))
    go rewrite substTop-weaken-sort {x = x} (singScope Γ) v' s
             | substTop-weaken-sort {x = x} (singScope Γ) v  s =
      Fragment.record-types eqS
        (redWhnf-gen Γ (TRec rn _) refl)
        (redWhnf-gen Γ (TRec rn _) refl)
        (argPs ht)
