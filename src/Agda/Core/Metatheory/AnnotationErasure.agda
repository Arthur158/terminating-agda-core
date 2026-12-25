{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.StructuralAnnotations

-- | Part II: Total annotation stripping, source fidelity, selective removal
-- of newly inserted annotations, and compatibility with weakening & substTop.
--
-- Distinct from compiler runtime erasure (`Checkers/Erasure.agda`):
-- `stripTerm` removes ONLY `TAnn` type annotations while preserving all
-- binders, types, sorts, quantities, constructors, and program structure.
module Agda.Core.Metatheory.AnnotationErasure
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

private
  @0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂} →
    a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
  cong₃ _ refl refl refl = refl
private variable
  @0 x : Name
  @0 α β : Scope Name
  @0 rγ : RScope Name
  @0 d : NameData
  @0 c : NameDataCon d
  @0 cs : RScope (NameDataCon d)

-- =========================================================================
-- 1. Total recursive annotation stripping across all syntax categories
-- =========================================================================

stripTerm     : Term α → Term α
stripTermS    : TermS α rγ → TermS α rγ
stripType     : Type α → Type α
stripSort     : Sort α → Sort α
stripBranch   : ∀ {@0 d : NameData} {@0 c : NameDataCon d} → Branch α {d = d} c → Branch α {d = d} c
stripBranches : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Branches α d cs

stripTerm (TVar v)            = TVar v
stripTerm (TDef f)            = TDef f
stripTerm (TData d ps is)     = TData d (stripTermS ps) (stripTermS is)
stripTerm (TRec rn ps)        = TRec rn (stripTermS ps)
stripTerm (TDataCon c us)     = TDataCon c (stripTermS us)
stripTerm (TRecCon r us)      = TRecCon r (stripTermS us)
stripTerm (TLam x u)          = TLam x (stripTerm u)
stripTerm (TApp u v)          = TApp (stripTerm u) (stripTerm v)
stripTerm (TProj u f)         = TProj (stripTerm u) f
stripTerm (TCase d r u bs m)  = TCase d r (stripTerm u) (stripBranches bs) (stripType m)
stripTerm (TPi q x a b)       = TPi q x (stripType a) (stripType b)
stripTerm (TSort s)           = TSort (stripSort s)
stripTerm TLevel              = TLevel
stripTerm TLZero              = TLZero
stripTerm (TLSuc u)           = TLSuc (stripTerm u)
stripTerm (TLMax u v)         = TLMax (stripTerm u) (stripTerm v)
stripTerm (TPrimTy pt)        = TPrimTy pt
stripTerm (TLit l)            = TLit l
stripTerm (TLet x u v)        = TLet x (stripTerm u) (stripTerm v)
stripTerm (TAnn u _)          = stripTerm u

stripTermS TSNil         = TSNil
stripTermS (TSCons u us) = TSCons (stripTerm u) (stripTermS us)

stripType (El s u) = El (stripSort s) (stripTerm u)

stripSort (STyp l)     = STyp (stripTerm l)
stripSort (SProp l)    = SProp (stripTerm l)
stripSort (SSSet l)    = SSSet (stripTerm l)
stripSort (SInf n)     = SInf n
stripSort (SPropInf n) = SPropInf n
stripSort (SSSetInf n) = SSSetInf n

stripBranch (BBranch rc rf rhs) = BBranch rc rf (stripTerm rhs)
stripBranch (BAbsurd rc rf)     = BAbsurd rc rf

stripBranches BsNil         = BsNil
stripBranches (BsCons b bs) = BsCons (stripBranch b) (stripBranches bs)

stripContext : Context α → Context α
stripContext CtxEmpty          = CtxEmpty
stripContext (CtxExtend Γ x a) = CtxExtend (stripContext Γ) x (stripType a)
stripContext (CtxLet Γ x u a)  = CtxLet (stripContext Γ) x (stripTerm u) (stripType a)

-- =========================================================================
-- 2. Idempotence of annotation stripping
-- =========================================================================

@0 stripTerm-idem     : (u : Term α) → stripTerm (stripTerm u) ≡ stripTerm u
@0 stripTermS-idem    : (us : TermS α rγ) → stripTermS (stripTermS us) ≡ stripTermS us
@0 stripType-idem     : (a : Type α) → stripType (stripType a) ≡ stripType a
@0 stripSort-idem     : (s : Sort α) → stripSort (stripSort s) ≡ stripSort s
@0 stripBranch-idem   : ∀ {@0 d : NameData} {@0 c : NameDataCon d} (b : Branch α {d = d} c) → stripBranch (stripBranch b) ≡ stripBranch b
@0 stripBranches-idem : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} (bs : Branches α d cs) → stripBranches (stripBranches bs) ≡ stripBranches bs

stripTerm-idem (TVar _)           = refl
stripTerm-idem (TDef _)           = refl
stripTerm-idem (TData d ps is)    = cong₂ (TData d) (stripTermS-idem ps) (stripTermS-idem is)
stripTerm-idem (TRec rn ps)       = cong (TRec rn) (stripTermS-idem ps)
stripTerm-idem (TDataCon c us)    = cong (TDataCon c) (stripTermS-idem us)
stripTerm-idem (TRecCon r us)     = cong (TRecCon r) (stripTermS-idem us)
stripTerm-idem (TLam x u)         = cong (TLam x) (stripTerm-idem u)
stripTerm-idem (TApp u v)         = cong₂ TApp (stripTerm-idem u) (stripTerm-idem v)
stripTerm-idem (TProj u f)        = cong (λ t → TProj t f) (stripTerm-idem u)
stripTerm-idem (TCase d r u bs m) = cong₃ (TCase d r) (stripTerm-idem u) (stripBranches-idem bs) (stripType-idem m)
stripTerm-idem (TPi q x a b)      = cong₂ (TPi q x) (stripType-idem a) (stripType-idem b)
stripTerm-idem (TSort s)          = cong TSort (stripSort-idem s)
stripTerm-idem TLevel             = refl
stripTerm-idem TLZero             = refl
stripTerm-idem (TLSuc u)          = cong TLSuc (stripTerm-idem u)
stripTerm-idem (TLMax u v)        = cong₂ TLMax (stripTerm-idem u) (stripTerm-idem v)
stripTerm-idem (TPrimTy _)        = refl
stripTerm-idem (TLit _)           = refl
stripTerm-idem (TLet x u v)       = cong₂ (TLet x) (stripTerm-idem u) (stripTerm-idem v)
stripTerm-idem (TAnn u _)         = stripTerm-idem u

stripTermS-idem TSNil         = refl
stripTermS-idem (TSCons u us) = cong₂ TSCons (stripTerm-idem u) (stripTermS-idem us)

stripType-idem (El s u) = cong₂ El (stripSort-idem s) (stripTerm-idem u)

stripSort-idem (STyp l)     = cong STyp (stripTerm-idem l)
stripSort-idem (SProp l)    = cong SProp (stripTerm-idem l)
stripSort-idem (SSSet l)    = cong SSSet (stripTerm-idem l)
stripSort-idem (SInf _)     = refl
stripSort-idem (SPropInf _) = refl
stripSort-idem (SSSetInf _) = refl

stripBranch-idem (BBranch rc rf rhs) = cong (BBranch rc rf) (stripTerm-idem rhs)
stripBranch-idem (BAbsurd _ _)       = refl

stripBranches-idem BsNil         = refl
stripBranches-idem (BsCons b bs) = cong₂ BsCons (stripBranch-idem b) (stripBranches-idem bs)

-- =========================================================================
-- 3. Source Fidelity Theorem: AnnotatedTerm u u' → stripTerm u' ≡ stripTerm u
-- =========================================================================

@0 annotatedTerm-strip     : ∀ {u u' : Term α} → AnnotatedTerm u u' → stripTerm u' ≡ stripTerm u
@0 annotatedTermS-strip    : ∀ {us us' : TermS α rγ} → AnnotatedTermS us us' → stripTermS us' ≡ stripTermS us
@0 annotatedType-strip     : ∀ {a a' : Type α} → AnnotatedType a a' → stripType a' ≡ stripType a
@0 annotatedSort-strip     : ∀ {s s' : Sort α} → AnnotatedSort s s' → stripSort s' ≡ stripSort s
@0 annotatedBranch-strip   : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {b b' : Branch α {d = d} c} → AnnotatedBranch b b' → stripBranch b' ≡ stripBranch b
@0 annotatedBranches-strip : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {bs bs' : Branches α d cs} → AnnotatedBranches bs bs' → stripBranches bs' ≡ stripBranches bs

annotatedTerm-strip (atWrap _ p)        = annotatedTerm-strip p
annotatedTerm-strip (atVar _)           = refl
annotatedTerm-strip (atDef _)           = refl
annotatedTerm-strip (atData d ps is)    = cong₂ (TData d) (annotatedTermS-strip ps) (annotatedTermS-strip is)
annotatedTerm-strip (atRec rn ps)       = cong (TRec rn) (annotatedTermS-strip ps)
annotatedTerm-strip (atDataCon c us)    = cong (TDataCon c) (annotatedTermS-strip us)
annotatedTerm-strip (atRecCon r us)     = cong (TRecCon r) (annotatedTermS-strip us)
annotatedTerm-strip (atLam p)           = cong (TLam _) (annotatedTerm-strip p)
annotatedTerm-strip (atApp p q)         = cong₂ TApp (annotatedTerm-strip p) (annotatedTerm-strip q)
annotatedTerm-strip (atProj f p)        = cong (λ t → TProj t f) (annotatedTerm-strip p)
annotatedTerm-strip (atCase d r pu pbs pm) =
  cong₃ (TCase d r) (annotatedTerm-strip pu) (annotatedBranches-strip pbs) (annotatedType-strip pm)
annotatedTerm-strip (atPi q pa pb)      = cong₂ (TPi q _) (annotatedType-strip pa) (annotatedType-strip pb)
annotatedTerm-strip (atSort p)          = cong TSort (annotatedSort-strip p)
annotatedTerm-strip atLevel             = refl
annotatedTerm-strip atLZero             = refl
annotatedTerm-strip (atLSuc p)          = cong TLSuc (annotatedTerm-strip p)
annotatedTerm-strip (atLMax p q)        = cong₂ TLMax (annotatedTerm-strip p) (annotatedTerm-strip q)
annotatedTerm-strip (atPrimTy _)        = refl
annotatedTerm-strip (atLit _)           = refl
annotatedTerm-strip (atLet p q)         = cong₂ (TLet _) (annotatedTerm-strip p) (annotatedTerm-strip q)
annotatedTerm-strip (atAnn p _)         = annotatedTerm-strip p

annotatedTermS-strip atsNil         = refl
annotatedTermS-strip (atsCons p ps) = cong₂ TSCons (annotatedTerm-strip p) (annotatedTermS-strip ps)

annotatedType-strip (atyEl ps pu) = cong₂ El (annotatedSort-strip ps) (annotatedTerm-strip pu)

annotatedSort-strip (asTyp p)     = cong STyp (annotatedTerm-strip p)
annotatedSort-strip (asProp p)    = cong SProp (annotatedTerm-strip p)
annotatedSort-strip (asSSet p)    = cong SSSet (annotatedTerm-strip p)
annotatedSort-strip (asInf _)     = refl
annotatedSort-strip (asPropInf _) = refl
annotatedSort-strip (asSSetInf _) = refl

annotatedBranch-strip (abBranch rc rf p) = cong (BBranch rc rf) (annotatedTerm-strip p)
annotatedBranch-strip (abAbsurd _ _)     = refl

annotatedBranches-strip absNil         = refl
annotatedBranches-strip (absCons p ps) = cong₂ BsCons (annotatedBranch-strip p) (annotatedBranches-strip ps)

@0 annotatedContext-strip : ∀ {Γ Γ' : Context α} →
  AnnotatedContext Γ Γ' → stripContext Γ' ≡ stripContext Γ
annotatedContext-strip actxEmpty            = refl
annotatedContext-strip (actxExtend p pa)    = cong₂ (λ G a → CtxExtend G _ a) (annotatedContext-strip p) (annotatedType-strip pa)
annotatedContext-strip (actxLet p pu pa)    = cong₃ (λ G u a → CtxLet G _ u a) (annotatedContext-strip p) (annotatedTerm-strip pu) (annotatedType-strip pa)

-- Direct corollary for dependent application & let substitution:
-- stripping annotations after substituting an elaborated argument recovers
-- the exact stripped original dependent type!
@0 annotation-substTop-strip : (r : Singleton α) {u u' : Term α} {b : Type (α ▸ x)} →
  AnnotatedTerm u u' →
  stripType (substTop {t = Type} r u' b) ≡ stripType (substTop {t = Type} r u b)
annotation-substTop-strip r {b = b} pu =
  annotatedType-strip (substTop-annotatedType r {b = b} pu)

-- =========================================================================
-- 4. Selective removal of ONLY newly inserted annotations (preserves source TAnn)
-- =========================================================================

removeInsertedTerm     : ∀ {u u' : Term α} → AnnotatedTerm u u' → Term α
removeInsertedTermS    : ∀ {us us' : TermS α rγ} → AnnotatedTermS us us' → TermS α rγ
removeInsertedType     : ∀ {a a' : Type α} → AnnotatedType a a' → Type α
removeInsertedSort     : ∀ {s s' : Sort α} → AnnotatedSort s s' → Sort α
removeInsertedBranch   : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {b b' : Branch α {d = d} c} → AnnotatedBranch b b' → Branch α {d = d} c
removeInsertedBranches : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {bs bs' : Branches α d cs} → AnnotatedBranches bs bs' → Branches α d cs

removeInsertedTerm (atWrap _ p)        = removeInsertedTerm p
removeInsertedTerm (atVar v)           = TVar v
removeInsertedTerm (atDef f)           = TDef f
removeInsertedTerm (atData d ps is)    = TData d (removeInsertedTermS ps) (removeInsertedTermS is)
removeInsertedTerm (atRec rn ps)       = TRec rn (removeInsertedTermS ps)
removeInsertedTerm (atDataCon c us)    = TDataCon c (removeInsertedTermS us)
removeInsertedTerm (atRecCon r us)     = TRecCon r (removeInsertedTermS us)
removeInsertedTerm (atLam p)           = TLam _ (removeInsertedTerm p)
removeInsertedTerm (atApp p q)         = TApp (removeInsertedTerm p) (removeInsertedTerm q)
removeInsertedTerm (atProj f p)        = TProj (removeInsertedTerm p) f
removeInsertedTerm (atCase d r pu pbs pm) =
  TCase d r (removeInsertedTerm pu) (removeInsertedBranches pbs) (removeInsertedType pm)
removeInsertedTerm (atPi q pa pb)      = TPi q _ (removeInsertedType pa) (removeInsertedType pb)
removeInsertedTerm (atSort p)          = TSort (removeInsertedSort p)
removeInsertedTerm atLevel             = TLevel
removeInsertedTerm atLZero             = TLZero
removeInsertedTerm (atLSuc p)          = TLSuc (removeInsertedTerm p)
removeInsertedTerm (atLMax p q)        = TLMax (removeInsertedTerm p) (removeInsertedTerm q)
removeInsertedTerm (atPrimTy pt)       = TPrimTy pt
removeInsertedTerm (atLit l)           = TLit l
removeInsertedTerm (atLet p q)         = TLet _ (removeInsertedTerm p) (removeInsertedTerm q)
removeInsertedTerm (atAnn p pa)        = TAnn (removeInsertedTerm p) (removeInsertedType pa)

removeInsertedTermS atsNil         = TSNil
removeInsertedTermS (atsCons p ps) = TSCons (removeInsertedTerm p) (removeInsertedTermS ps)

removeInsertedType (atyEl ps pu) = El (removeInsertedSort ps) (removeInsertedTerm pu)

removeInsertedSort (asTyp p)     = STyp (removeInsertedTerm p)
removeInsertedSort (asProp p)    = SProp (removeInsertedTerm p)
removeInsertedSort (asSSet p)    = SSSet (removeInsertedTerm p)
removeInsertedSort (asInf n)     = SInf n
removeInsertedSort (asPropInf n) = SPropInf n
removeInsertedSort (asSSetInf n) = SSSetInf n

removeInsertedBranch (abBranch rc rf p) = BBranch rc rf (removeInsertedTerm p)
removeInsertedBranch (abAbsurd rc rf)   = BAbsurd rc rf

removeInsertedBranches absNil         = BsNil
removeInsertedBranches (absCons p ps) = BsCons (removeInsertedBranch p) (removeInsertedBranches ps)

@0 removeInsertedTerm-correct     : ∀ {u u' : Term α} (p : AnnotatedTerm u u') → removeInsertedTerm p ≡ u
@0 removeInsertedTermS-correct    : ∀ {us us' : TermS α rγ} (p : AnnotatedTermS us us') → removeInsertedTermS p ≡ us
@0 removeInsertedType-correct     : ∀ {a a' : Type α} (p : AnnotatedType a a') → removeInsertedType p ≡ a
@0 removeInsertedSort-correct     : ∀ {s s' : Sort α} (p : AnnotatedSort s s') → removeInsertedSort p ≡ s
@0 removeInsertedBranch-correct   : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {b b' : Branch α {d = d} c} (p : AnnotatedBranch b b') → removeInsertedBranch p ≡ b
@0 removeInsertedBranches-correct : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {bs bs' : Branches α d cs} (p : AnnotatedBranches bs bs') → removeInsertedBranches p ≡ bs

removeInsertedTerm-correct (atWrap _ p)        = removeInsertedTerm-correct p
removeInsertedTerm-correct (atVar _)           = refl
removeInsertedTerm-correct (atDef _)           = refl
removeInsertedTerm-correct (atData d ps is)    = cong₂ (TData d) (removeInsertedTermS-correct ps) (removeInsertedTermS-correct is)
removeInsertedTerm-correct (atRec rn ps)       = cong (TRec rn) (removeInsertedTermS-correct ps)
removeInsertedTerm-correct (atDataCon c us)    = cong (TDataCon c) (removeInsertedTermS-correct us)
removeInsertedTerm-correct (atRecCon r us)     = cong (TRecCon r) (removeInsertedTermS-correct us)
removeInsertedTerm-correct (atLam p)           = cong (TLam _) (removeInsertedTerm-correct p)
removeInsertedTerm-correct (atApp p q)         = cong₂ TApp (removeInsertedTerm-correct p) (removeInsertedTerm-correct q)
removeInsertedTerm-correct (atProj f p)        = cong (λ t → TProj t f) (removeInsertedTerm-correct p)
removeInsertedTerm-correct (atCase d r pu pbs pm) =
  cong₃ (TCase d r) (removeInsertedTerm-correct pu) (removeInsertedBranches-correct pbs) (removeInsertedType-correct pm)
removeInsertedTerm-correct (atPi q pa pb)      = cong₂ (TPi q _) (removeInsertedType-correct pa) (removeInsertedType-correct pb)
removeInsertedTerm-correct (atSort p)          = cong TSort (removeInsertedSort-correct p)
removeInsertedTerm-correct atLevel             = refl
removeInsertedTerm-correct atLZero             = refl
removeInsertedTerm-correct (atLSuc p)          = cong TLSuc (removeInsertedTerm-correct p)
removeInsertedTerm-correct (atLMax p q)        = cong₂ TLMax (removeInsertedTerm-correct p) (removeInsertedTerm-correct q)
removeInsertedTerm-correct (atPrimTy _)        = refl
removeInsertedTerm-correct (atLit _)           = refl
removeInsertedTerm-correct (atLet p q)         = cong₂ (TLet _) (removeInsertedTerm-correct p) (removeInsertedTerm-correct q)
removeInsertedTerm-correct (atAnn p pa)        = cong₂ TAnn (removeInsertedTerm-correct p) (removeInsertedType-correct pa)

removeInsertedTermS-correct atsNil         = refl
removeInsertedTermS-correct (atsCons p ps) = cong₂ TSCons (removeInsertedTerm-correct p) (removeInsertedTermS-correct ps)

removeInsertedType-correct (atyEl ps pu) = cong₂ El (removeInsertedSort-correct ps) (removeInsertedTerm-correct pu)

removeInsertedSort-correct (asTyp p)     = cong STyp (removeInsertedTerm-correct p)
removeInsertedSort-correct (asProp p)    = cong SProp (removeInsertedTerm-correct p)
removeInsertedSort-correct (asSSet p)    = cong SSSet (removeInsertedTerm-correct p)
removeInsertedSort-correct (asInf _)     = refl
removeInsertedSort-correct (asPropInf _) = refl
removeInsertedSort-correct (asSSetInf _) = refl

removeInsertedBranch-correct (abBranch rc rf p) = cong (BBranch rc rf) (removeInsertedTerm-correct p)
removeInsertedBranch-correct (abAbsurd _ _)     = refl

removeInsertedBranches-correct absNil         = refl
removeInsertedBranches-correct (absCons p ps) = cong₂ BsCons (removeInsertedBranch-correct p) (removeInsertedBranches-correct ps)

-- =========================================================================
-- 5. Compatibility of annotation stripping with weakening
-- =========================================================================

@0 stripTerm-weaken     : (s : α ⊆ β) (u : Term α) → stripTerm (weakenTerm s u) ≡ weakenTerm s (stripTerm u)
@0 stripTermS-weaken    : (s : α ⊆ β) (us : TermS α rγ) → stripTermS (weakenTermS s us) ≡ weakenTermS s (stripTermS us)
@0 stripType-weaken     : (s : α ⊆ β) (a : Type α) → stripType (weakenType s a) ≡ weakenType s (stripType a)
@0 stripSort-weaken     : (s : α ⊆ β) (st : Sort α) → stripSort (weakenSort s st) ≡ weakenSort s (stripSort st)
@0 stripBranch-weaken   : ∀ {@0 d : NameData} {@0 c : NameDataCon d} (s : α ⊆ β) (b : Branch α {d = d} c) → stripBranch (weakenBranch s b) ≡ weakenBranch s (stripBranch b)
@0 stripBranches-weaken : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} (s : α ⊆ β) (bs : Branches α d cs) → stripBranches (weakenBranches s bs) ≡ weakenBranches s (stripBranches bs)

stripTerm-weaken _ (TVar _)           = refl
stripTerm-weaken _ (TDef _)           = refl
stripTerm-weaken s (TData d ps is)    = cong₂ (TData d) (stripTermS-weaken s ps) (stripTermS-weaken s is)
stripTerm-weaken s (TRec rn ps)       = cong (TRec rn) (stripTermS-weaken s ps)
stripTerm-weaken s (TDataCon c us)    = cong (TDataCon c) (stripTermS-weaken s us)
stripTerm-weaken s (TRecCon r us)     = cong (TRecCon r) (stripTermS-weaken s us)
stripTerm-weaken s (TLam x u)         = cong (TLam x) (stripTerm-weaken (subBindKeep s) u)
stripTerm-weaken s (TApp u v)         = cong₂ TApp (stripTerm-weaken s u) (stripTerm-weaken s v)
stripTerm-weaken s (TProj u f)        = cong (λ t → TProj t f) (stripTerm-weaken s u)
stripTerm-weaken s (TCase d r u bs m) =
  cong₃ (TCase d r) (stripTerm-weaken s u) (stripBranches-weaken s bs)
                    (stripType-weaken (subBindKeep (subExtScopeKeep r s)) m)
stripTerm-weaken s (TPi q x a b)      = cong₂ (TPi q x) (stripType-weaken s a) (stripType-weaken (subBindKeep s) b)
stripTerm-weaken s (TSort st)         = cong TSort (stripSort-weaken s st)
stripTerm-weaken _ TLevel             = refl
stripTerm-weaken _ TLZero             = refl
stripTerm-weaken s (TLSuc u)          = cong TLSuc (stripTerm-weaken s u)
stripTerm-weaken s (TLMax u v)        = cong₂ TLMax (stripTerm-weaken s u) (stripTerm-weaken s v)
stripTerm-weaken _ (TPrimTy _)        = refl
stripTerm-weaken _ (TLit _)           = refl
stripTerm-weaken s (TLet x u v)       = cong₂ (TLet x) (stripTerm-weaken s u) (stripTerm-weaken (subBindKeep s) v)
stripTerm-weaken s (TAnn u _)         = stripTerm-weaken s u

stripTermS-weaken _ TSNil         = refl
stripTermS-weaken s (TSCons u us) = cong₂ TSCons (stripTerm-weaken s u) (stripTermS-weaken s us)

stripType-weaken s (El st u) = cong₂ El (stripSort-weaken s st) (stripTerm-weaken s u)

stripSort-weaken s (STyp l)     = cong STyp (stripTerm-weaken s l)
stripSort-weaken s (SProp l)    = cong SProp (stripTerm-weaken s l)
stripSort-weaken s (SSSet l)    = cong SSSet (stripTerm-weaken s l)
stripSort-weaken _ (SInf _)     = refl
stripSort-weaken _ (SPropInf _) = refl
stripSort-weaken _ (SSSetInf _) = refl

stripBranch-weaken s (BBranch rc rf rhs) = cong (BBranch rc rf) (stripTerm-weaken (subExtScopeKeep rf s) rhs)
stripBranch-weaken _ (BAbsurd _ _)       = refl

stripBranches-weaken _ BsNil         = refl
stripBranches-weaken s (BsCons b bs) = cong₂ BsCons (stripBranch-weaken s b) (stripBranches-weaken s bs)
