{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (lookupSubst-weaken-c; lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.AnnotationCompleteness using (Annotates; ann-refl; ann-wrap; ann-app; ann-lam; ann-let; ann-proj; ann-lsuc; ann-lmax)

-- | Part I: Compositional structural annotation relation covering the full
-- Agda Core object-language syntax (`Term`, `TermS`, `Type`, `Sort`, `Branch`,
-- `Branches`, `Context`).
--
-- Establishes:
--   1. Mutual structural relation permitting ONLY `TAnn` insertion at arbitrary
--      term positions (never altering binders, variables, constructors, globals,
--      argument order, or quantities).
--   2. Reflexivity and full transitivity over all syntax categories.
--   3. Embedding of C07's `Annotates` relation.
--   4. Compatibility with weakening (`weakenTerm`, `weakenType`, `weakenSort`, ...).
--   5. Compatibility with arbitrary simultaneous substitution (`subst`, `substTop`).
module Agda.Core.Metatheory.StructuralAnnotations
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α β : Scope Name
  @0 rγ : RScope Name
  @0 d : NameData
  @0 c : NameDataCon d
  @0 cs : RScope (NameDataCon d)

-- =========================================================================
-- 1. Full mutual structural annotation relation
-- =========================================================================

data AnnotatedTerm     {@0 α : Scope Name} : Term α → Term α → Set
data AnnotatedTermS    {@0 α : Scope Name} : ∀ {@0 rβ : RScope Name} → TermS α rβ → TermS α rβ → Set
data AnnotatedType     {@0 α : Scope Name} : Type α → Type α → Set
data AnnotatedSort     {@0 α : Scope Name} : Sort α → Sort α → Set
data AnnotatedBranch   {@0 α : Scope Name} {@0 d : NameData} {@0 c : NameDataCon d} : Branch α c → Branch α c → Set
data AnnotatedBranches {@0 α : Scope Name} {@0 d : NameData} : ∀ {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Branches α d cs → Set

data AnnotatedTerm {α} where
  -- Insert a new TAnn wrapper around an already-annotated term.
  atWrap    : ∀ {u u' : Term α} (a : Type α) → AnnotatedTerm u u' → AnnotatedTerm u (TAnn u' a)
  -- Structural congruences for all 20 Term constructors:
  atVar     : ∀ (v : NameIn α) → AnnotatedTerm (TVar v) (TVar v)
  atDef     : ∀ (f : NameIn defScope) → AnnotatedTerm (TDef f) (TDef f)
  atData    : ∀ (d : NameData) {ps ps' is is'} →
              AnnotatedTermS ps ps' → AnnotatedTermS is is' →
              AnnotatedTerm (TData d ps is) (TData d ps' is')
  atRec     : ∀ (rn : NameRec) {ps ps'} →
              AnnotatedTermS ps ps' →
              AnnotatedTerm (TRec rn ps) (TRec rn ps')
  atDataCon : ∀ {d : NameData} (c : NameDataCon d) {us us'} →
              AnnotatedTermS us us' →
              AnnotatedTerm (TDataCon c us) (TDataCon c us')
  atRecCon  : ∀ (r : NameRec) {us us'} →
              AnnotatedTermS us us' →
              AnnotatedTerm (TRecCon r us) (TRecCon r us')
  atLam     : ∀ {@0 x : Name} {u u' : Term (α ▸ x)} →
              AnnotatedTerm u u' →
              AnnotatedTerm (TLam x u) (TLam x u')
  atApp     : ∀ {u u' v v' : Term α} →
              AnnotatedTerm u u' → AnnotatedTerm v v' →
              AnnotatedTerm (TApp u v) (TApp u' v')
  atProj    : ∀ {rn : NameRec} {u u' : Term α} (f : NameProj rn) →
              AnnotatedTerm u u' →
              AnnotatedTerm (TProj u f) (TProj u' f)
  atCase    : ∀ {@0 x : Name} (d : NameData) (r : Singleton (dataIxScope d))
              {u u' : Term α} {bs bs' : Branches α d (AllNameCon d)}
              {m m' : Type (α ◂▸ dataIxScope d ▸ x)} →
              AnnotatedTerm u u' → AnnotatedBranches bs bs' → AnnotatedType m m' →
              AnnotatedTerm (TCase {x = x} d r u bs m) (TCase {x = x} d r u' bs' m')
  atPi      : ∀ (q : Qty) {@0 x : Name} {a a' : Type α} {b b' : Type (α ▸ x)} →
              AnnotatedType a a' → AnnotatedType b b' →
              AnnotatedTerm (TPi q x a b) (TPi q x a' b')
  atSort    : ∀ {s s' : Sort α} →
              AnnotatedSort s s' →
              AnnotatedTerm (TSort s) (TSort s')
  atLevel   : AnnotatedTerm TLevel TLevel
  atLZero   : AnnotatedTerm TLZero TLZero
  atLSuc    : ∀ {u u' : Term α} →
              AnnotatedTerm u u' →
              AnnotatedTerm (TLSuc u) (TLSuc u')
  atLMax    : ∀ {u u' v v' : Term α} →
              AnnotatedTerm u u' → AnnotatedTerm v v' →
              AnnotatedTerm (TLMax u v) (TLMax u' v')
  atPrimTy  : ∀ (pt : PrimType) → AnnotatedTerm (TPrimTy pt) (TPrimTy pt)
  atLit     : ∀ (l : Literal) → AnnotatedTerm (TLit l) (TLit l)
  atLet     : ∀ {@0 x : Name} {u u' : Term α} {v v' : Term (α ▸ x)} →
              AnnotatedTerm u u' → AnnotatedTerm v v' →
              AnnotatedTerm (TLet x u v) (TLet x u' v')
  atAnn     : ∀ {u u' : Term α} {a a' : Type α} →
              AnnotatedTerm u u' → AnnotatedType a a' →
              AnnotatedTerm (TAnn u a) (TAnn u' a')

data AnnotatedTermS {α} where
  atsNil  : AnnotatedTermS TSNil TSNil
  atsCons : ∀ {@0 rβ : RScope Name} {@0 x : Name} {u u' : Term α} {us us' : TermS α rβ} →
            AnnotatedTerm u u' → AnnotatedTermS us us' →
            AnnotatedTermS (TSCons {x = x} u us) (TSCons {x = x} u' us')

data AnnotatedType {α} where
  atyEl : ∀ {s s' : Sort α} {u u' : Term α} →
          AnnotatedSort s s' → AnnotatedTerm u u' →
          AnnotatedType (El s u) (El s' u')

data AnnotatedSort {α} where
  asTyp     : ∀ {l l' : Term α} → AnnotatedTerm l l' → AnnotatedSort (STyp l) (STyp l')
  asProp    : ∀ {l l' : Term α} → AnnotatedTerm l l' → AnnotatedSort (SProp l) (SProp l')
  asSSet    : ∀ {l l' : Term α} → AnnotatedTerm l l' → AnnotatedSort (SSSet l) (SSSet l')
  asInf     : ∀ (n : Nat) → AnnotatedSort (SInf n) (SInf n)
  asPropInf : ∀ (n : Nat) → AnnotatedSort (SPropInf n) (SPropInf n)
  asSSetInf : ∀ (n : Nat) → AnnotatedSort (SSSetInf n) (SSSetInf n)

data AnnotatedBranch {α} {d} {c} where
  abBranch : (rc : Singleton c) (rf : Singleton (dataFieldScope c))
             {rhs rhs' : Term (α ◂▸ dataFieldScope c)} →
             AnnotatedTerm rhs rhs' →
             AnnotatedBranch (BBranch rc rf rhs) (BBranch rc rf rhs')
  abAbsurd : (rc : Singleton c) (rf : Singleton (dataFieldScope c)) →
             AnnotatedBranch (BAbsurd rc rf) (BAbsurd rc rf)

data AnnotatedBranches {α} {d} where
  absNil  : AnnotatedBranches BsNil BsNil
  absCons : ∀ {@0 c : NameDataCon d} {@0 cs : RScope (NameDataCon d)}
            {b b' : Branch α c} {bs bs' : Branches α d cs} →
            AnnotatedBranch b b' → AnnotatedBranches bs bs' →
            AnnotatedBranches (BsCons b bs) (BsCons b' bs')

-- Context-level structural annotation correspondence.
data AnnotatedContext : ∀ {@0 α} → Context α → Context α → Set where
  actxEmpty  : AnnotatedContext CtxEmpty CtxEmpty
  actxExtend : ∀ {Γ Γ' : Context α} {@0 x : Name} {a a' : Type α} →
               AnnotatedContext Γ Γ' → AnnotatedType a a' →
               AnnotatedContext (CtxExtend Γ x a) (CtxExtend Γ' x a')
  actxLet    : ∀ {Γ Γ' : Context α} {@0 x : Name} {u u' : Term α} {a a' : Type α} →
               AnnotatedContext Γ Γ' → AnnotatedTerm u u' → AnnotatedType a a' →
               AnnotatedContext (CtxLet Γ x u a) (CtxLet Γ' x u' a')

-- =========================================================================
-- 2. Reflexivity
-- =========================================================================

annTerm-refl     : (u : Term α) → AnnotatedTerm u u
annTermS-refl    : (us : TermS α rγ) → AnnotatedTermS us us
annType-refl     : (a : Type α) → AnnotatedType a a
annSort-refl     : (s : Sort α) → AnnotatedSort s s
annBranch-refl   : (b : Branch α c) → AnnotatedBranch b b
annBranches-refl : (bs : Branches α d cs) → AnnotatedBranches bs bs

annTerm-refl (TVar v)         = atVar v
annTerm-refl (TDef f)         = atDef f
annTerm-refl (TData d ps is)  = atData d (annTermS-refl ps) (annTermS-refl is)
annTerm-refl (TRec rn ps)     = atRec rn (annTermS-refl ps)
annTerm-refl (TDataCon c us)  = atDataCon c (annTermS-refl us)
annTerm-refl (TRecCon r us)   = atRecCon r (annTermS-refl us)
annTerm-refl (TLam _ u)       = atLam (annTerm-refl u)
annTerm-refl (TApp u v)       = atApp (annTerm-refl u) (annTerm-refl v)
annTerm-refl (TProj u f)      = atProj f (annTerm-refl u)
annTerm-refl (TCase d r u bs m) = atCase d r (annTerm-refl u) (annBranches-refl bs) (annType-refl m)
annTerm-refl (TPi q _ a b)    = atPi q (annType-refl a) (annType-refl b)
annTerm-refl (TSort s)        = atSort (annSort-refl s)
annTerm-refl TLevel           = atLevel
annTerm-refl TLZero           = atLZero
annTerm-refl (TLSuc u)        = atLSuc (annTerm-refl u)
annTerm-refl (TLMax u v)      = atLMax (annTerm-refl u) (annTerm-refl v)
annTerm-refl (TPrimTy pt)     = atPrimTy pt
annTerm-refl (TLit l)         = atLit l
annTerm-refl (TLet _ u v)     = atLet (annTerm-refl u) (annTerm-refl v)
annTerm-refl (TAnn u a)       = atAnn (annTerm-refl u) (annType-refl a)

annTermS-refl TSNil         = atsNil
annTermS-refl (TSCons u us) = atsCons (annTerm-refl u) (annTermS-refl us)

annType-refl (El s u) = atyEl (annSort-refl s) (annTerm-refl u)

annSort-refl (STyp l)     = asTyp (annTerm-refl l)
annSort-refl (SProp l)    = asProp (annTerm-refl l)
annSort-refl (SSSet l)    = asSSet (annTerm-refl l)
annSort-refl (SInf n)     = asInf n
annSort-refl (SPropInf n) = asPropInf n
annSort-refl (SSSetInf n) = asSSetInf n

annBranch-refl (BBranch rc rf rhs) = abBranch rc rf (annTerm-refl rhs)
annBranch-refl (BAbsurd rc rf)     = abAbsurd rc rf

annBranches-refl BsNil         = absNil
annBranches-refl (BsCons b bs) = absCons (annBranch-refl b) (annBranches-refl bs)

annCtx-refl : (Γ : Context α) → AnnotatedContext Γ Γ
annCtx-refl CtxEmpty          = actxEmpty
annCtx-refl (CtxExtend Γ _ a) = actxExtend (annCtx-refl Γ) (annType-refl a)
annCtx-refl (CtxLet Γ _ u a)  = actxLet (annCtx-refl Γ) (annTerm-refl u) (annType-refl a)

-- =========================================================================
-- 3. Transitivity
-- =========================================================================

annTerm-trans     : ∀ {u v w : Term α} → AnnotatedTerm u v → AnnotatedTerm v w → AnnotatedTerm u w
annTermS-trans    : ∀ {us vs ws : TermS α rγ} → AnnotatedTermS us vs → AnnotatedTermS vs ws → AnnotatedTermS us ws
annType-trans     : ∀ {a b c : Type α} → AnnotatedType a b → AnnotatedType b c → AnnotatedType a c
annSort-trans     : ∀ {s₁ s₂ s₃ : Sort α} → AnnotatedSort s₁ s₂ → AnnotatedSort s₂ s₃ → AnnotatedSort s₁ s₃
annBranch-trans   : ∀ {b₁ b₂ b₃ : Branch α c} → AnnotatedBranch b₁ b₂ → AnnotatedBranch b₂ b₃ → AnnotatedBranch b₁ b₃
annBranches-trans : ∀ {bs₁ bs₂ bs₃ : Branches α d cs} → AnnotatedBranches bs₁ bs₂ → AnnotatedBranches bs₂ bs₃ → AnnotatedBranches bs₁ bs₃

-- Wrap on right always commutes outward; wrap on left followed by atAnn absorbs into wrap!
annTerm-trans p (atWrap a q)                 = atWrap a (annTerm-trans p q)
annTerm-trans (atWrap _ p) (atAnn q _)       = atWrap _ (annTerm-trans p q)
annTerm-trans (atVar v) (atVar .v)           = atVar v
annTerm-trans (atDef f) (atDef .f)           = atDef f
annTerm-trans (atData d p₁ p₂) (atData .d q₁ q₂) = atData d (annTermS-trans p₁ q₁) (annTermS-trans p₂ q₂)
annTerm-trans (atRec rn p) (atRec .rn q)     = atRec rn (annTermS-trans p q)
annTerm-trans (atDataCon c p) (atDataCon .c q) = atDataCon c (annTermS-trans p q)
annTerm-trans (atRecCon r p) (atRecCon .r q) = atRecCon r (annTermS-trans p q)
annTerm-trans (atLam p) (atLam q)            = atLam (annTerm-trans p q)
annTerm-trans (atApp p₁ p₂) (atApp q₁ q₂)    = atApp (annTerm-trans p₁ q₁) (annTerm-trans p₂ q₂)
annTerm-trans (atProj f p) (atProj .f q)     = atProj f (annTerm-trans p q)
annTerm-trans (atCase d r pu pbs pm) (atCase .d .r qu qbs qm) =
  atCase d r (annTerm-trans pu qu) (annBranches-trans pbs qbs) (annType-trans pm qm)
annTerm-trans (atPi q pa pb) (atPi .q qa qb) = atPi q (annType-trans pa qa) (annType-trans pb qb)
annTerm-trans (atSort p) (atSort q)          = atSort (annSort-trans p q)
annTerm-trans atLevel atLevel                = atLevel
annTerm-trans atLZero atLZero                = atLZero
annTerm-trans (atLSuc p) (atLSuc q)          = atLSuc (annTerm-trans p q)
annTerm-trans (atLMax p₁ p₂) (atLMax q₁ q₂)  = atLMax (annTerm-trans p₁ q₁) (annTerm-trans p₂ q₂)
annTerm-trans (atPrimTy pt) (atPrimTy .pt)   = atPrimTy pt
annTerm-trans (atLit l) (atLit .l)           = atLit l
annTerm-trans (atLet p₁ p₂) (atLet q₁ q₂)    = atLet (annTerm-trans p₁ q₁) (annTerm-trans p₂ q₂)
annTerm-trans (atAnn p pa) (atAnn q qa)      = atAnn (annTerm-trans p q) (annType-trans pa qa)

annTermS-trans atsNil atsNil                 = atsNil
annTermS-trans (atsCons p ps) (atsCons q qs) = atsCons (annTerm-trans p q) (annTermS-trans ps qs)

annType-trans (atyEl ps pu) (atyEl qs qu) = atyEl (annSort-trans ps qs) (annTerm-trans pu qu)

annSort-trans (asTyp p) (asTyp q)         = asTyp (annTerm-trans p q)
annSort-trans (asProp p) (asProp q)       = asProp (annTerm-trans p q)
annSort-trans (asSSet p) (asSSet q)       = asSSet (annTerm-trans p q)
annSort-trans (asInf n) (asInf .n)        = asInf n
annSort-trans (asPropInf n) (asPropInf .n) = asPropInf n
annSort-trans (asSSetInf n) (asSSetInf .n) = asSSetInf n

annBranch-trans (abBranch rc rf p) (abBranch .rc .rf q) = abBranch rc rf (annTerm-trans p q)
annBranch-trans (abAbsurd rc rf) (abAbsurd .rc .rf)     = abAbsurd rc rf

annBranches-trans absNil absNil                 = absNil
annBranches-trans (absCons p ps) (absCons q qs) = absCons (annBranch-trans p q) (annBranches-trans ps qs)

annCtx-trans : ∀ {Γ₁ Γ₂ Γ₃ : Context α} →
  AnnotatedContext Γ₁ Γ₂ → AnnotatedContext Γ₂ Γ₃ → AnnotatedContext Γ₁ Γ₃
annCtx-trans actxEmpty actxEmpty = actxEmpty
annCtx-trans (actxExtend p pa) (actxExtend q qa) =
  actxExtend (annCtx-trans p q) (annType-trans pa qa)
annCtx-trans (actxLet p pu pa) (actxLet q qu qa) =
  actxLet (annCtx-trans p q) (annTerm-trans pu qu) (annType-trans pa qa)

-- =========================================================================
-- 4. Embedding of C07's Annotates relation
-- =========================================================================

annotates-to-annotatedTerm : ∀ {u u' : Term α} → Annotates u u' → AnnotatedTerm u u'
annotates-to-annotatedTerm (ann-refl {u = u}) = annTerm-refl u
annotates-to-annotatedTerm (ann-wrap a p)     = atWrap a (annotates-to-annotatedTerm p)
annotates-to-annotatedTerm (ann-app p q)      = atApp (annotates-to-annotatedTerm p) (annotates-to-annotatedTerm q)
annotates-to-annotatedTerm (ann-lam p)        = atLam (annotates-to-annotatedTerm p)
annotates-to-annotatedTerm (ann-let p q)      = atLet (annotates-to-annotatedTerm p) (annotates-to-annotatedTerm q)
annotates-to-annotatedTerm (ann-proj p)       = atProj _ (annotates-to-annotatedTerm p)
annotates-to-annotatedTerm (ann-lsuc p)       = atLSuc (annotates-to-annotatedTerm p)
annotates-to-annotatedTerm (ann-lmax p q)     = atLMax (annotates-to-annotatedTerm p) (annotates-to-annotatedTerm q)

-- =========================================================================
-- 5. Compatibility with weakening
-- =========================================================================

weaken-annotatedTerm     : (s : α ⊆ β) {u u' : Term α} → AnnotatedTerm u u' → AnnotatedTerm (weakenTerm s u) (weakenTerm s u')
weaken-annotatedTermS    : (s : α ⊆ β) {us us' : TermS α rγ} → AnnotatedTermS us us' → AnnotatedTermS (weakenTermS s us) (weakenTermS s us')
weaken-annotatedType     : (s : α ⊆ β) {a a' : Type α} → AnnotatedType a a' → AnnotatedType (weakenType s a) (weakenType s a')
weaken-annotatedSort     : (s : α ⊆ β) {st st' : Sort α} → AnnotatedSort st st' → AnnotatedSort (weakenSort s st) (weakenSort s st')
weaken-annotatedBranch   : (s : α ⊆ β) {b b' : Branch α c} → AnnotatedBranch b b' → AnnotatedBranch (weakenBranch s b) (weakenBranch s b')
weaken-annotatedBranches : (s : α ⊆ β) {bs bs' : Branches α d cs} → AnnotatedBranches bs bs' → AnnotatedBranches (weakenBranches s bs) (weakenBranches s bs')

weaken-annotatedTerm s (atWrap a p)         = atWrap (weakenType s a) (weaken-annotatedTerm s p)
weaken-annotatedTerm s (atVar (⟨ x ⟩ k))    = atVar (⟨ x ⟩ coerce s k)
weaken-annotatedTerm s (atDef f)            = atDef f
weaken-annotatedTerm s (atData d ps is)     = atData d (weaken-annotatedTermS s ps) (weaken-annotatedTermS s is)
weaken-annotatedTerm s (atRec rn ps)        = atRec rn (weaken-annotatedTermS s ps)
weaken-annotatedTerm s (atDataCon c us)     = atDataCon c (weaken-annotatedTermS s us)
weaken-annotatedTerm s (atRecCon r us)      = atRecCon r (weaken-annotatedTermS s us)
weaken-annotatedTerm s (atLam p)            = atLam (weaken-annotatedTerm (subBindKeep s) p)
weaken-annotatedTerm s (atApp p q)          = atApp (weaken-annotatedTerm s p) (weaken-annotatedTerm s q)
weaken-annotatedTerm s (atProj f p)         = atProj f (weaken-annotatedTerm s p)
weaken-annotatedTerm s (atCase d r pu pbs pm) =
  atCase d r (weaken-annotatedTerm s pu) (weaken-annotatedBranches s pbs)
             (weaken-annotatedType (subBindKeep (subExtScopeKeep r s)) pm)
weaken-annotatedTerm s (atPi q pa pb)       = atPi q (weaken-annotatedType s pa) (weaken-annotatedType (subBindKeep s) pb)
weaken-annotatedTerm s (atSort p)           = atSort (weaken-annotatedSort s p)
weaken-annotatedTerm _ atLevel              = atLevel
weaken-annotatedTerm _ atLZero              = atLZero
weaken-annotatedTerm s (atLSuc p)           = atLSuc (weaken-annotatedTerm s p)
weaken-annotatedTerm s (atLMax p q)         = atLMax (weaken-annotatedTerm s p) (weaken-annotatedTerm s q)
weaken-annotatedTerm _ (atPrimTy pt)        = atPrimTy pt
weaken-annotatedTerm _ (atLit l)            = atLit l
weaken-annotatedTerm s (atLet p q)          = atLet (weaken-annotatedTerm s p) (weaken-annotatedTerm (subBindKeep s) q)
weaken-annotatedTerm s (atAnn p pa)         = atAnn (weaken-annotatedTerm s p) (weaken-annotatedType s pa)

weaken-annotatedTermS _ atsNil         = atsNil
weaken-annotatedTermS s (atsCons p ps) = atsCons (weaken-annotatedTerm s p) (weaken-annotatedTermS s ps)

weaken-annotatedType s (atyEl ps pu) = atyEl (weaken-annotatedSort s ps) (weaken-annotatedTerm s pu)

weaken-annotatedSort s (asTyp p)     = asTyp (weaken-annotatedTerm s p)
weaken-annotatedSort s (asProp p)    = asProp (weaken-annotatedTerm s p)
weaken-annotatedSort s (asSSet p)    = asSSet (weaken-annotatedTerm s p)
weaken-annotatedSort _ (asInf n)     = asInf n
weaken-annotatedSort _ (asPropInf n) = asPropInf n
weaken-annotatedSort _ (asSSetInf n) = asSSetInf n

weaken-annotatedBranch s (abBranch rc rf p) = abBranch rc rf (weaken-annotatedTerm (subExtScopeKeep rf s) p)
weaken-annotatedBranch _ (abAbsurd rc rf)   = abAbsurd rc rf

weaken-annotatedBranches _ absNil         = absNil
weaken-annotatedBranches s (absCons p ps) = absCons (weaken-annotatedBranch s p) (weaken-annotatedBranches s ps)

-- =========================================================================
-- 6. Compatibility with simultaneous substitution & substTop
-- =========================================================================

-- Pointwise annotated substitutions: σ₁(x) is annotated into σ₂(x) for every x ∈ α.
record AnnotatedSubst (σ₁ σ₂ : α ⇒ β) : Set where
  constructor mkAnnSubst
  field
    @0 annAt : ∀ (@0 x : Name) (k : x ∈ α) →
      AnnotatedTerm (lookupSubst σ₁ x k) (lookupSubst σ₂ x k)
open AnnotatedSubst public

@0 annSubst-refl : (σ : α ⇒ β) → AnnotatedSubst σ σ
annSubst-refl σ = mkAnnSubst (λ x k → annTerm-refl (lookupSubst σ x k))

@0 annSubst-weaken : ∀ {γ : Scope Name} {σ₁ σ₂ : α ⇒ β} (p : β ⊆ γ) →
  AnnotatedSubst σ₁ σ₂ → AnnotatedSubst (weakenSubst p σ₁) (weakenSubst p σ₂)
annSubst-weaken {σ₁ = σ₁} {σ₂ = σ₂} p h = mkAnnSubst go
  where
    @0 go : ∀ (@0 x : Name) (k : x ∈ _) →
      AnnotatedTerm (lookupSubst (weakenSubst p σ₁) x k) (lookupSubst (weakenSubst p σ₂) x k)
    go x k rewrite lookupSubst-weaken-c p σ₁ x k | lookupSubst-weaken-c p σ₂ x k =
      weaken-annotatedTerm p (annAt h x k)

opaque
  unfolding ScopeThings
  @0 annSubst-lift : ∀ {σ₁ σ₂ : α ⇒ β} {@0 x y : Name} →
    AnnotatedSubst σ₁ σ₂ →
    AnnotatedSubst (liftBindSubst {x = x} {y = y} σ₁) (liftBindSubst {x = x} {y = y} σ₂)
  annSubst-lift {α = α} {σ₁ = σ₁} {σ₂ = σ₂} {x = x} {y = y} h = mkAnnSubst go
    where
      @0 go : ∀ (@0 z : Name) (k : z ∈ (α ▸ x)) →
        AnnotatedTerm (lookupSubst (liftBindSubst {x = x} {y = y} σ₁) z k)
                      (lookupSubst (liftBindSubst {x = x} {y = y} σ₂) z k)
      go _ (Zero ⟨ IsZero refl ⟩)            = atVar (⟨ y ⟩ inHere)
      go z (Suc Zero ⟨ IsSuc (IsZero refl) ⟩) = annAt (annSubst-weaken (subBindDrop subRefl) h) z (Zero ⟨ IsZero refl ⟩)
      go z (Suc (Suc n) ⟨ IsSuc (IsSuc q) ⟩)  = annAt (annSubst-weaken (subBindDrop subRefl) h) z (Suc n ⟨ IsSuc q ⟩)

opaque
  unfolding extScope substExtScopeKeep
  @0 annSubst-ext : ∀ {σ₁ σ₂ : α ⇒ β} (r : Singleton rγ) →
    AnnotatedSubst σ₁ σ₂ →
    AnnotatedSubst (substExtScopeKeep r σ₁) (substExtScopeKeep r σ₂)
  annSubst-ext (sing []) h = h
  annSubst-ext (sing (_ ∷ r')) h = annSubst-ext (sing r') (annSubst-lift h)

@0 subst-annotatedTerm     : ∀ {σ₁ σ₂ : α ⇒ β} {u u' : Term α} → AnnotatedSubst σ₁ σ₂ → AnnotatedTerm u u' → AnnotatedTerm (substTerm σ₁ u) (substTerm σ₂ u')
@0 subst-annotatedTermS    : ∀ {σ₁ σ₂ : α ⇒ β} {us us' : TermS α rγ} → AnnotatedSubst σ₁ σ₂ → AnnotatedTermS us us' → AnnotatedTermS (substTermS σ₁ us) (substTermS σ₂ us')
@0 subst-annotatedType     : ∀ {σ₁ σ₂ : α ⇒ β} {a a' : Type α} → AnnotatedSubst σ₁ σ₂ → AnnotatedType a a' → AnnotatedType (substType σ₁ a) (substType σ₂ a')
@0 subst-annotatedSort     : ∀ {σ₁ σ₂ : α ⇒ β} {s s' : Sort α} → AnnotatedSubst σ₁ σ₂ → AnnotatedSort s s' → AnnotatedSort (substSort σ₁ s) (substSort σ₂ s')
@0 subst-annotatedBranch   : ∀ {σ₁ σ₂ : α ⇒ β} {b b' : Branch α c} → AnnotatedSubst σ₁ σ₂ → AnnotatedBranch b b' → AnnotatedBranch (substBranch σ₁ b) (substBranch σ₂ b')
@0 subst-annotatedBranches : ∀ {σ₁ σ₂ : α ⇒ β} {bs bs' : Branches α d cs} → AnnotatedSubst σ₁ σ₂ → AnnotatedBranches bs bs' → AnnotatedBranches (substBranches σ₁ bs) (substBranches σ₂ bs')

subst-annotatedTerm h (atWrap a p)         = atWrap (substType _ a) (subst-annotatedTerm h p)
subst-annotatedTerm h (atVar (⟨ x ⟩ k))    = annAt h x k
subst-annotatedTerm _ (atDef f)            = atDef f
subst-annotatedTerm h (atData d ps is)     = atData d (subst-annotatedTermS h ps) (subst-annotatedTermS h is)
subst-annotatedTerm h (atRec rn ps)        = atRec rn (subst-annotatedTermS h ps)
subst-annotatedTerm h (atDataCon c us)     = atDataCon c (subst-annotatedTermS h us)
subst-annotatedTerm h (atRecCon r us)      = atRecCon r (subst-annotatedTermS h us)
subst-annotatedTerm h (atLam p)            = atLam (subst-annotatedTerm (annSubst-lift h) p)
subst-annotatedTerm h (atApp p q)          = atApp (subst-annotatedTerm h p) (subst-annotatedTerm h q)
subst-annotatedTerm h (atProj f p)         = atProj f (subst-annotatedTerm h p)
subst-annotatedTerm h (atCase d r pu pbs pm) =
  atCase d r (subst-annotatedTerm h pu) (subst-annotatedBranches h pbs)
             (subst-annotatedType (annSubst-lift (annSubst-ext r h)) pm)
subst-annotatedTerm h (atPi q pa pb)       = atPi q (subst-annotatedType h pa) (subst-annotatedType (annSubst-lift h) pb)
subst-annotatedTerm h (atSort p)           = atSort (subst-annotatedSort h p)
subst-annotatedTerm _ atLevel              = atLevel
subst-annotatedTerm _ atLZero              = atLZero
subst-annotatedTerm h (atLSuc p)           = atLSuc (subst-annotatedTerm h p)
subst-annotatedTerm h (atLMax p q)         = atLMax (subst-annotatedTerm h p) (subst-annotatedTerm h q)
subst-annotatedTerm _ (atPrimTy pt)        = atPrimTy pt
subst-annotatedTerm _ (atLit l)            = atLit l
subst-annotatedTerm h (atLet p q)          = atLet (subst-annotatedTerm h p) (subst-annotatedTerm (annSubst-lift h) q)
subst-annotatedTerm h (atAnn p pa)         = atAnn (subst-annotatedTerm h p) (subst-annotatedType h pa)

subst-annotatedTermS _ atsNil         = atsNil
subst-annotatedTermS h (atsCons p ps) = atsCons (subst-annotatedTerm h p) (subst-annotatedTermS h ps)

subst-annotatedType h (atyEl ps pu) = atyEl (subst-annotatedSort h ps) (subst-annotatedTerm h pu)

subst-annotatedSort h (asTyp p)     = asTyp (subst-annotatedTerm h p)
subst-annotatedSort h (asProp p)    = asProp (subst-annotatedTerm h p)
subst-annotatedSort h (asSSet p)    = asSSet (subst-annotatedTerm h p)
subst-annotatedSort _ (asInf n)     = asInf n
subst-annotatedSort _ (asPropInf n) = asPropInf n
subst-annotatedSort _ (asSSetInf n) = asSSetInf n

subst-annotatedBranch h (abBranch rc rf p) = abBranch rc rf (subst-annotatedTerm (annSubst-ext rf h) p)
subst-annotatedBranch _ (abAbsurd rc rf)   = abAbsurd rc rf

subst-annotatedBranches _ absNil         = absNil
subst-annotatedBranches h (absCons p ps) = absCons (subst-annotatedBranch h p) (subst-annotatedBranches h ps)

-- Key corollary for dependent application & let substitution:
-- substituting an annotated argument u' into a type B yields an AnnotatedType
-- of (substTop r u B)!
opaque
  unfolding ScopeThings
  @0 annSubst-top : (r : Singleton α) {u u' : Term α} →
    AnnotatedTerm u u' →
    AnnotatedSubst (idSubst r ▹ x ↦ u) (idSubst r ▹ x ↦ u')
  annSubst-top r {u = u} {u' = u'} pu = mkAnnSubst go
    where
      @0 go : ∀ (@0 y : Name) (k : y ∈ (_ ▸ x)) →
        AnnotatedTerm (lookupSubst (idSubst r ▹ x ↦ u) y k)
                      (lookupSubst (idSubst r ▹ x ↦ u') y k)
      go _ (Zero ⟨ IsZero refl ⟩)            = pu
      go y (Suc Zero ⟨ IsSuc (IsZero refl) ⟩) = annTerm-refl (lookupSubst (idSubst r) y (Zero ⟨ IsZero refl ⟩))
      go y (Suc (Suc n) ⟨ IsSuc (IsSuc q) ⟩)  = annTerm-refl (lookupSubst (idSubst r) y (Suc n ⟨ IsSuc q ⟩))

@0 substTop-annotatedType : (r : Singleton α) {u u' : Term α} {b : Type (α ▸ x)} →
  AnnotatedTerm u u' →
  AnnotatedType (substTop {t = Type} r u b) (substTop {t = Type} r u' b)
substTop-annotatedType r {b = b} pu =
  subst-annotatedType (annSubst-top r pu) (annType-refl b)
