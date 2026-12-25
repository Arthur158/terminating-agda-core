{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (synEqType)
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.DependentCompleteness as D
import Agda.Core.Metatheory.EliminationCompleteness as E
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.GeneralCheckingCompleteness

-- | Part V: Annotation completeness, operational transparency of TAnn,
-- and recovery of synthesis/checking for non-inferable introduction heads.
--
-- Proves:
--   1. Annotates relation (reflexive, transitive, congruent) and eraseTopAnn
--      idempotence.
--   2. Operational transparency of TAnn:
--        step Γ rs (MkState e (TAnn u a) s) ≡ Just (MkState e u s)
--        ReducesTo Γ u v → ReducesTo Γ (TAnn u a) v
--   3. General check-to-synth promotion:
--        Any GenCheck Γ u a (with formed type a and level) promotes to
--        t' = TAnn u a with Annotates u t', GenSynth Γ t' a, and eventual
--        public inferType success.
--   4. General head-annotation recovery for:
--        - TApp u v (recovers beta-redexes TApp (TLam ...) v)
--        - TLet x u v (both infer and check modes, with explicit documentation
--          of the dependent-type substitution boundary substTop (TAnn u a) b)
--        - TProj u f (recovers TProj (TRecCon r args) f)
module Agda.Core.Metatheory.AnnotationCompleteness
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v w : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Annotation relation and top-level annotation erasure
-- =========================================================================

-- `Annotates u u'` means `u'` is obtained from `u` by inserting zero or more
-- `TAnn` type annotations at term positions.
data Annotates : ∀ {@0 α} → Term α → Term α → Set where
  ann-refl : ∀ {u : Term α} → Annotates u u
  ann-wrap : ∀ {u u' : Term α} (a : Type α) → Annotates u u' → Annotates u (TAnn u' a)
  ann-app  : ∀ {u u' v v' : Term α} →
    Annotates u u' → Annotates v v' → Annotates (TApp u v) (TApp u' v')
  ann-lam  : ∀ {x : Name} {u u' : Term (α ▸ x)} →
    Annotates u u' → Annotates (TLam x u) (TLam x u')
  ann-let  : ∀ {x : Name} {u u' : Term α} {v v' : Term (α ▸ x)} →
    Annotates u u' → Annotates v v' → Annotates (TLet x u v) (TLet x u' v')
  ann-proj : ∀ {r : NameRec} {u u' : Term α} {f : NameProj r} →
    Annotates u u' → Annotates (TProj u f) (TProj u' f)
  ann-lsuc : ∀ {u u' : Term α} →
    Annotates u u' → Annotates (TLSuc u) (TLSuc u')
  ann-lmax : ∀ {u u' v v' : Term α} →
    Annotates u u' → Annotates v v' → Annotates (TLMax u v) (TLMax u' v')

@0 annotates-trans : ∀ {t₁ t₂ t₃ : Term α} →
  Annotates t₁ t₂ → Annotates t₂ t₃ → Annotates t₁ t₃
annotates-trans p ann-refl = p
annotates-trans p (ann-wrap a q) = ann-wrap a (annotates-trans p q)
annotates-trans ann-refl q = q
annotates-trans (ann-app p₁ p₂) (ann-app q₁ q₂) =
  ann-app (annotates-trans p₁ q₁) (annotates-trans p₂ q₂)
annotates-trans (ann-lam p) (ann-lam q) = ann-lam (annotates-trans p q)
annotates-trans (ann-let p₁ p₂) (ann-let q₁ q₂) =
  ann-let (annotates-trans p₁ q₁) (annotates-trans p₂ q₂)
annotates-trans (ann-proj p) (ann-proj q) = ann-proj (annotates-trans p q)
annotates-trans (ann-lsuc p) (ann-lsuc q) = ann-lsuc (annotates-trans p q)
annotates-trans (ann-lmax p₁ p₂) (ann-lmax q₁ q₂) =
  ann-lmax (annotates-trans p₁ q₁) (annotates-trans p₂ q₂)

-- Strip outermost TAnn wrappers.
eraseTopAnn : Term α → Term α
eraseTopAnn (TAnn u _) = eraseTopAnn u
eraseTopAnn t          = t

@0 eraseTopAnn-idempotent : (t : Term α) → eraseTopAnn (eraseTopAnn t) ≡ eraseTopAnn t
eraseTopAnn-idempotent (TAnn u _)     = eraseTopAnn-idempotent u
eraseTopAnn-idempotent (TVar _)       = refl
eraseTopAnn-idempotent (TDef _)       = refl
eraseTopAnn-idempotent (TData _ _ _)  = refl
eraseTopAnn-idempotent (TRec _ _)     = refl
eraseTopAnn-idempotent (TDataCon _ _) = refl
eraseTopAnn-idempotent (TRecCon _ _)  = refl
eraseTopAnn-idempotent (TLam _ _)     = refl
eraseTopAnn-idempotent (TApp _ _)     = refl
eraseTopAnn-idempotent (TCase _ _ _ _ _) = refl
eraseTopAnn-idempotent (TProj _ _)    = refl
eraseTopAnn-idempotent (TPi _ _ _ _)  = refl
eraseTopAnn-idempotent (TSort _)      = refl
eraseTopAnn-idempotent TLevel         = refl
eraseTopAnn-idempotent TLZero         = refl
eraseTopAnn-idempotent (TLSuc _)      = refl
eraseTopAnn-idempotent (TLMax _ _)    = refl
eraseTopAnn-idempotent (TPrimTy _)    = refl
eraseTopAnn-idempotent (TLit _)       = refl
eraseTopAnn-idempotent (TLet _ _ _)   = refl

-- =========================================================================
-- 2. Operational transparency of TAnn in the production reducer
-- =========================================================================

-- Single-step reduction strips TAnn immediately (Reduce.agda).
@0 tann-step-transparent : ∀ {@0 β : Scope Name} (Γ : Context α) (rs : Singleton sig)
  (e : Environment α β) (u : Term β) (a : Type β) (s : Stack β) →
  step Γ rs (MkState e (TAnn u a) s) ≡ Just (MkState e u s)
tann-step-transparent _ _ _ _ _ _ = refl

-- Consequently, if u reduces to v in n fuel, then (TAnn u a) reduces to v
-- in (More {{n}}) fuel!
@0 tann-reduces-to : ∀ (Γ : Context α) (u : Term α) (a : Type α) (v : Term α) →
  ReducesTo Γ u v → ReducesTo Γ (TAnn u a) v
tann-reduces-to Γ u a v (⟨ sing .sig ⟩ (fl ⟨ eq ⟩)) =
  ⟨ sing sig ⟩ (More {{fl}} ⟨ eq ⟩)

-- And in the declarative conversion relation, TAnn u a ≅ u whenever u has a WHNF v.
@0 tann-conv-whnf : ∀ (Γ : Context α) (u : Term α) (a : Type α) (v : Term α) →
  ReducesTo Γ u v → Γ ⊢ TAnn u a ≅ᵀᵐ u
tann-conv-whnf Γ u a v red = CTRedL (tann-reduces-to Γ u a v red) (CTRedR red CTRefl)

-- =========================================================================
-- 3. General Check-to-Synth promotion via TAnn
-- =========================================================================

@0 ann-promotes-check-to-synth : (rs : Singleton sig) →
  GenCheck Γ u a →
  GenForm Γ a →
  GenCheck Γ (annotationLevel (typeSort a)) levelType →
  Σ[ t' ∈ Term α ]
    (Annotates u t' ×
     (GenSynth Γ t' a ×
      (D.Infers rs Γ t' a ×
       (Σ[ n ∈ Fuel ] (∀ i → n ≤F i →
         Σ[ d ∈ (Γ ⊢ t' ∶ a) ]
           runTCM (inferType Γ t') (MkTCEnv rs i) ≡ Right (a , d))))))
ann-promotes-check-to-synth {u = u} {a = a} rs chk form lev =
  let t'  = TAnn u a
      syn = GenSynth.ann lev form chk
  in t' ,
     ann-wrap a ann-refl ,
     syn ,
     Solve.syn rs syn ,
     Solve.inference rs syn form lev

-- =========================================================================
-- 4. Head-annotation recovery for TApp, TLet, and TProj
-- =========================================================================

-- Any checkable function term `u` (e.g. TLam) applied to `v` becomes
-- synthesizable and checkable by annotating the head: `TApp (TAnn u (El s t)) v`.
@0 annotate-app-head : (rs : Singleton sig) →
  ∀ {Γ : Context α} {u v s t q x a b} →
  GenCheck Γ u (El s t) →
  GenForm Γ (El s t) →
  GenCheck Γ (annotationLevel s) levelType →
  ReducesTo Γ t (TPi q x a b) →
  GenCheck Γ (TPi q x a b) (sortType s) →
  GenCheck Γ v a →
  Σ[ t' ∈ Term α ]
    (Annotates (TApp u v) t' ×
     (GenSynth Γ t' (substTop (singScope Γ) v b) ×
      D.Infers rs Γ t' (substTop (singScope Γ) v b)))
annotate-app-head rs {u = u} {v = v} {s = s} {t = t} chkU formU levU redPi formPi chkV =
  let headAnn = TAnn u (El s t)
      t'      = TApp headAnn v
      synHead = GenSynth.ann levU formU chkU
      synApp  = GenSynth.app synHead redPi formPi chkV
  in t' ,
     ann-app (ann-wrap (El s t) ann-refl) ann-refl ,
     synApp ,
     Solve.syn rs synApp

-- Any checkable let-bound expression `u` (e.g. TLam, TDataCon, TRecCon)
-- becomes synthesizable when wrapped in `TAnn u a`.
-- Note the dependent-type boundary: the resulting let-expression has
-- `CtxLet Γ x (TAnn u a) a` and synthesized type `substTop (TAnn u a) b`.
-- By `tann-step-transparent`, `TAnn u a` reduces identically to `u`.
@0 annotate-let-bound-infer : (rs : Singleton sig) →
  ∀ {Γ : Context α} {x : Name} {u : Term α} {a : Type α} {v : Term (α ▸ x)} {b : Type (α ▸ x)} →
  GenCheck Γ u a →
  GenForm Γ a →
  GenCheck Γ (annotationLevel (typeSort a)) levelType →
  GenSynth (CtxLet Γ x (TAnn u a) a) v b →
  GenForm (CtxLet Γ x (TAnn u a) a) b →
  Σ[ t' ∈ Term α ]
    (Annotates (TLet x u v) t' ×
     (GenSynth Γ t' (substTop (singScope Γ) (TAnn u a) b) ×
      D.Infers rs Γ t' (substTop (singScope Γ) (TAnn u a) b)))
annotate-let-bound-infer rs {x = x} {u = u} {a = a} {v = v} chkU formA levA synV formB =
  let u'     = TAnn u a
      t'     = TLet x u' v
      synU'  = GenSynth.ann levA formA chkU
      synLet = GenSynth.let-infer synU' formA synV formB
  in t' ,
     ann-let (ann-wrap a ann-refl) ann-refl ,
     synLet ,
     Solve.syn rs synLet

-- Same for checking mode on TLet (when the target type `b` is non-dependent
-- on `x`, `weakenType (subBindDrop subRefl) b` is checked in `CtxLet Γ x (TAnn u a) a`).
@0 annotate-let-bound-check : (rs : Singleton sig) →
  ∀ {Γ : Context α} {x : Name} {u : Term α} {a b : Type α} {v : Term (α ▸ x)} →
  GenCheck Γ u a →
  GenForm Γ a →
  GenCheck Γ (annotationLevel (typeSort a)) levelType →
  GenCheck (CtxLet Γ x (TAnn u a) a) v (weakenType (subBindDrop subRefl) b) →
  Fragment Γ (substTop (singScope Γ) (TAnn u a) (weakenType (subBindDrop {y = x} subRefl) b)) b →
  Σ[ t' ∈ Term α ]
    (Annotates (TLet x u v) t' ×
     (GenCheck Γ t' b ×
      D.Checks rs Γ t' b))
annotate-let-bound-check rs {x = x} {u = u} {a = a} {v = v} chkU formA levA chkV frag =
  let u'     = TAnn u a
      t'     = TLet x u' v
      synU'  = GenSynth.ann levA formA chkU
      chkLet = GenCheck.let-at synU' formA chkV frag
  in t' ,
     ann-let (ann-wrap a ann-refl) ann-refl ,
     chkLet ,
     Solve.chk rs chkLet

-- Any checkable record value `u` (e.g. `TRecCon r args`) projected by `f`
-- becomes synthesizable by annotating `u`: `TProj (TAnn u (El s t)) f`.
@0 annotate-proj-head : (rs : Singleton sig) →
  ∀ {Γ : Context α} {r : NameRec} {u : Term α} {s t ps} {f : NameProj r} →
  GenCheck Γ u (El s t) →
  GenForm Γ (El s t) →
  GenCheck Γ (annotationLevel s) levelType →
  ReducesTo Γ t (TRec r ps) →
  GenCheck Γ (TRec r ps) (sortType s) →
  propProjOk s (typeSort (E.field-type Γ (TAnn u (El s t)) ps f)) ≡ True →
  Σ[ t' ∈ Term α ]
    (Annotates (TProj u f) t' ×
     (GenSynth Γ t' (E.field-type Γ (TAnn u (El s t)) ps f) ×
      D.Infers rs Γ t' (E.field-type Γ (TAnn u (El s t)) ps f)))
annotate-proj-head rs {u = u} {s = s} {t = t} {f = f} chkU formU levU redRec formRec pok =
  let u'      = TAnn u (El s t)
      t'      = TProj u' f
      synU'   = GenSynth.ann levU formU chkU
      synProj = GenSynth.project synU' redRec formRec pok
  in t' ,
     ann-proj (ann-wrap (El s t) ann-refl) ,
     synProj ,
     Solve.syn rs synProj
