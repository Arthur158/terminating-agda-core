{-# OPTIONS --erasure #-}

-- Completeness (and key permanent-rejection results) for well-formed sorts,
-- sort subtyping, types, contexts, telescopes, bounded telescopes, and
-- top-level definitions (C01 Sections 4 & 5).
--
-- Covers the actual production functions in `Agda.Core.Checkers.WellFormed`:
--   - `checkWfSort`
--   - `checkSortLeq`
--   - `checkWfType` (both `DependentCompleteness` & `Certified` outputs)
--   - `checkWfContext` (empty, extend, dependent extend, let-bound)
--   - `checkWfTelescope`
--   - `checkWfTelescopeBounded` (ordinary & record-bounded + Prop-record rejection)
--   - `checkWfDef` (axioms & function bodies, including `Certified` outputs)
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.WellFormed
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.TypedCheckerCompleteness as TCC
open import Agda.Core.Metatheory.DependentCompleteness as DC
open import Agda.Core.Metatheory.LevelComparison using (Below; below-ok)
open import Agda.Core.Metatheory.SignatureEventual as SE

module Agda.Core.Metatheory.ContextCompleteness
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals
open SE.InSig {{globals}} {{sig}}

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Term & Type checking coverage (reusing `DependentCompleteness` & `TypedCheckerCompleteness`)

-- Structural term-checking coverage via `DependentCompleteness`
-- (covers all 25 typing rules including lambdas, applications, lets,
-- constructors, projections, and case expressions without circularity).
@0 CoveredCheck : Singleton sig → Context α → Term α → Type α → Set
CoveredCheck rs Γ u a =
  DC.Checks rs Γ u a
  × (DC.Forms rs Γ a
  × DC.Checks rs Γ (annotationLevel (typeSort a)) levelType)

@0 checkType-complete-covered :
  ∀ {rs} {Γ : Context α} {u : Term α} {a : Type α} →
  CoveredCheck rs Γ u a →
  EvTCM rs (checkType Γ u a)
checkType-complete-covered (chk , form , lev) = DC.check chk form lev

-- Structural well-formed type coverage.
@0 CoveredWfType : Singleton sig → Context α → Type α → Set
CoveredWfType rs Γ a = CoveredCheck rs Γ (unType a) (sortType (typeSort a))

@0 checkWfType-complete :
  ∀ {rs} {Γ : Context α} {a : Type α} →
  CoveredWfType rs Γ a →
  EvTCM rs (checkWfType Γ a)
checkWfType-complete cov = checkType-complete-covered cov

-- Certified variant: returns `WfType Γ a` together with its recursive `Certified`
-- certificate directly from `TypedCheckerCompleteness.Solve.check`!
@0 checkWfType-complete-certified :
  ∀ {rs} (R : Relation) (solve : TCC.Solver rs R)
  {Γ : Context α} {a : Type α} →
  TCC.Valid Γ →
  (d : WfType Γ a) → BidirComplete d → Certified d → Sites R d →
  (w : WfType Γ (sortType (typeSort a))) → BidirComplete w → Certified w → Sites R w →
  TCC.LevelReady R Γ (typeSort (sortType (typeSort a))) →
  Σ[ fl₀ ∈ Fuel ]
    (∀ fl → fl₀ ≤F fl →
      Σ[ e ∈ WfType Γ a ]
        (runTCM (checkWfType Γ a) (MkTCEnv rs fl) ≡ Right e × Certified e))
checkWfType-complete-certified {rs = rs} R solve g d bd cd rd w bw cw rw lev =
  TCC.Solve.check {rsig = rs} R solve g d bd cd rd w bw cw rw lev

------------------------------------------------------------------------
-- 2. Well-formed sort completeness (`checkWfSort`)

@0 CoveredSort : Singleton sig → Context α → Sort α → Set
CoveredSort rs Γ (STyp l)     = CoveredCheck rs Γ l levelType
CoveredSort rs Γ (SProp l)    = CoveredCheck rs Γ l levelType
CoveredSort rs Γ (SSSet l)    = CoveredCheck rs Γ l levelType
CoveredSort _  _ (SInf _)     = ⊤
CoveredSort _  _ (SPropInf _) = ⊤
CoveredSort _  _ (SSSetInf _) = ⊤

@0 checkWfSort-complete :
  ∀ {rs} {Γ : Context α} {s : Sort α} →
  CoveredSort rs Γ s →
  EvTCM rs (checkWfSort Γ s)
checkWfSort-complete {rs = rs} {Γ = Γ} {s = STyp l}     cov = evTCM-map {rs = rs} WfSortTyp  {m = checkType Γ l levelType} (checkType-complete-covered cov)
checkWfSort-complete {rs = rs} {Γ = Γ} {s = SProp l}    cov = evTCM-map {rs = rs} WfSortProp {m = checkType Γ l levelType} (checkType-complete-covered cov)
checkWfSort-complete {rs = rs} {Γ = Γ} {s = SSSet l}    cov = evTCM-map {rs = rs} WfSortSSet {m = checkType Γ l levelType} (checkType-complete-covered cov)
checkWfSort-complete {rs = rs} {s = SInf _}     _   = evTCM-return {rs = rs} WfSortInf
checkWfSort-complete {rs = rs} {s = SPropInf _} _   = evTCM-return {rs = rs} WfSortPropInf
checkWfSort-complete {rs = rs} {s = SSSetInf _} _   = evTCM-return {rs = rs} WfSortSSetInf

------------------------------------------------------------------------
-- 3. Sort subtyping completeness (`checkSortLeq`) & permanent rejections

@0 CoveredSortLeq : Context α → Sort α → Sort α → Set
CoveredSortLeq Γ (STyp u)     (STyp v)     = Below Γ u Zero v
CoveredSortLeq Γ (SProp u)    (STyp v)     = Below Γ u Zero v
CoveredSortLeq Γ (STyp u)     (SProp v)    = Below Γ u Zero v
CoveredSortLeq Γ (SProp u)    (SProp v)    = Below Γ u Zero v
CoveredSortLeq Γ (STyp u)     (SSSet v)    = Below Γ u Zero v
CoveredSortLeq Γ (SProp u)    (SSSet v)    = Below Γ u Zero v
CoveredSortLeq Γ (SSSet u)    (SSSet v)    = Below Γ u Zero v
CoveredSortLeq _ (STyp _)     (SInf _)     = ⊤
CoveredSortLeq _ (SProp _)    (SInf _)     = ⊤
CoveredSortLeq _ (STyp _)     (SPropInf _) = ⊤
CoveredSortLeq _ (SProp _)    (SPropInf _) = ⊤
CoveredSortLeq _ (STyp _)     (SSSetInf _) = ⊤
CoveredSortLeq _ (SProp _)    (SSSetInf _) = ⊤
CoveredSortLeq _ (SSSet _)    (SSSetInf _) = ⊤
CoveredSortLeq _ (SInf m)     (SInf n)     = (m <= n) ≡ True
CoveredSortLeq _ (SPropInf m) (SInf n)     = (m <= n) ≡ True
CoveredSortLeq _ (SInf m)     (SPropInf n) = (m <= n) ≡ True
CoveredSortLeq _ (SPropInf m) (SPropInf n) = (m <= n) ≡ True
CoveredSortLeq _ (SInf m)     (SSSetInf n) = (m <= n) ≡ True
CoveredSortLeq _ (SPropInf m) (SSSetInf n) = (m <= n) ≡ True
CoveredSortLeq _ (SSSetInf m) (SSSetInf n) = (m <= n) ≡ True
CoveredSortLeq _ (SSSet _)    (STyp _)     = ⊥
CoveredSortLeq _ (SSSet _)    (SProp _)    = ⊥
CoveredSortLeq _ (SSSet _)    (SInf _)     = ⊥
CoveredSortLeq _ (SSSet _)    (SPropInf _) = ⊥
CoveredSortLeq _ (SSSetInf _) (STyp _)     = ⊥
CoveredSortLeq _ (SSSetInf _) (SProp _)    = ⊥
CoveredSortLeq _ (SSSetInf _) (SSSet _)    = ⊥
CoveredSortLeq _ (SSSetInf _) (SInf _)     = ⊥
CoveredSortLeq _ (SSSetInf _) (SPropInf _) = ⊥
CoveredSortLeq _ (SInf _)     (STyp _)     = ⊥
CoveredSortLeq _ (SInf _)     (SProp _)    = ⊥
CoveredSortLeq _ (SInf _)     (SSSet _)    = ⊥
CoveredSortLeq _ (SPropInf _) (STyp _)     = ⊥
CoveredSortLeq _ (SPropInf _) (SProp _)    = ⊥
CoveredSortLeq _ (SPropInf _) (SSSet _)    = ⊥

@0 checkLevelLeq-complete :
  ∀ {rs} {Γ : Context α} {u v : Term α} →
  Below Γ u Zero v →
  EvTCM rs (checkLevelLeq Γ u v)
checkLevelLeq-complete {rs = rs} {Γ = Γ} b =
  let (fl₀ , ok) = below-ok rs Γ b
  in fl₀ , λ fl le → ok fl fl le le

@0 checkSortLeq-complete :
  ∀ {rs} {Γ : Context α} {k l : Sort α} →
  CoveredSortLeq Γ k l →
  EvTCM rs (checkSortLeq Γ k l)
checkSortLeq-complete {rs = rs} {Γ = Γ} {k = STyp u}     {STyp v}     b = evTCM-map {rs = rs} SLeqTyp      {m = checkLevelLeq Γ u v} (checkLevelLeq-complete b)
checkSortLeq-complete {rs = rs} {Γ = Γ} {k = SProp u}    {STyp v}     b = evTCM-map {rs = rs} SLeqPropTyp  {m = checkLevelLeq Γ u v} (checkLevelLeq-complete b)
checkSortLeq-complete {rs = rs} {Γ = Γ} {k = STyp u}     {SProp v}    b = evTCM-map {rs = rs} SLeqTypProp  {m = checkLevelLeq Γ u v} (checkLevelLeq-complete b)
checkSortLeq-complete {rs = rs} {Γ = Γ} {k = SProp u}    {SProp v}    b = evTCM-map {rs = rs} SLeqProp     {m = checkLevelLeq Γ u v} (checkLevelLeq-complete b)
checkSortLeq-complete {rs = rs} {Γ = Γ} {k = STyp u}     {SSSet v}    b = evTCM-map {rs = rs} SLeqTypSSet  {m = checkLevelLeq Γ u v} (checkLevelLeq-complete b)
checkSortLeq-complete {rs = rs} {Γ = Γ} {k = SProp u}    {SSSet v}    b = evTCM-map {rs = rs} SLeqPropSSet {m = checkLevelLeq Γ u v} (checkLevelLeq-complete b)
checkSortLeq-complete {rs = rs} {Γ = Γ} {k = SSSet u}    {SSSet v}    b = evTCM-map {rs = rs} SLeqSSet     {m = checkLevelLeq Γ u v} (checkLevelLeq-complete b)
checkSortLeq-complete {rs = rs} {k = STyp _}     {SInf _}     _ = evTCM-return {rs = rs} SLeqTypInf
checkSortLeq-complete {rs = rs} {k = SProp _}    {SInf _}     _ = evTCM-return {rs = rs} SLeqPropInf1
checkSortLeq-complete {rs = rs} {k = STyp _}     {SPropInf _} _ = evTCM-return {rs = rs} SLeqTypPInf
checkSortLeq-complete {rs = rs} {k = SProp _}    {SPropInf _} _ = evTCM-return {rs = rs} SLeqPropPInf
checkSortLeq-complete {rs = rs} {k = STyp _}     {SSSetInf _} _ = evTCM-return {rs = rs} SLeqTypSInf
checkSortLeq-complete {rs = rs} {k = SProp _}    {SSSetInf _} _ = evTCM-return {rs = rs} SLeqPropSInf
checkSortLeq-complete {rs = rs} {k = SSSet _}    {SSSetInf _} _ = evTCM-return {rs = rs} SLeqSSetSInf
checkSortLeq-complete {rs = rs} {k = SInf m}     {SInf n}     p =
  evTCM-ifDec-true (isEquality (m <= n) True) p (evTCM-return {rs = rs} (SLeqInf m n p))
checkSortLeq-complete {rs = rs} {k = SPropInf m} {SInf n}     p =
  evTCM-ifDec-true (isEquality (m <= n) True) p (evTCM-return {rs = rs} (SLeqPInfInf m n p))
checkSortLeq-complete {rs = rs} {k = SInf m}     {SPropInf n} p =
  evTCM-ifDec-true (isEquality (m <= n) True) p (evTCM-return {rs = rs} (SLeqInfPInf m n p))
checkSortLeq-complete {rs = rs} {k = SPropInf m} {SPropInf n} p =
  evTCM-ifDec-true (isEquality (m <= n) True) p (evTCM-return {rs = rs} (SLeqPInf m n p))
checkSortLeq-complete {rs = rs} {k = SInf m}     {SSSetInf n} p =
  evTCM-ifDec-true (isEquality (m <= n) True) p (evTCM-return {rs = rs} (SLeqInfSInf m n p))
checkSortLeq-complete {rs = rs} {k = SPropInf m} {SSSetInf n} p =
  evTCM-ifDec-true (isEquality (m <= n) True) p (evTCM-return {rs = rs} (SLeqPInfSInf m n p))
checkSortLeq-complete {rs = rs} {k = SSSetInf m} {SSSetInf n} p =
  evTCM-ifDec-true (isEquality (m <= n) True) p (evTCM-return {rs = rs} (SLeqSSetInf m n p))

-- Permanent rejection lemmas for disallowed sort bounds (hold at EVERY fuel budget).
@0 checkSortLeq-rejects-sset-in-typ :
  ∀ (Γ : Context α) u v env →
  runTCM (checkSortLeq Γ (SSSet u) (STyp v)) env
    ≡ Left "strict (SSet) field cannot fit inside a fibrant (Set/Prop) datatype/record"
checkSortLeq-rejects-sset-in-typ _ _ _ _ = refl

@0 checkSortLeq-rejects-inf-in-typ :
  ∀ (Γ : Context α) m v env →
  runTCM (checkSortLeq Γ (SInf m) (STyp v)) env
    ≡ Left "Setω field cannot fit inside a finite-level datatype/record"
checkSortLeq-rejects-inf-in-typ _ _ _ _ = refl

@0 checkSortLeq-rejects-inf-gt :
  ∀ (Γ : Context α) m n env →
  (m <= n) ≡ False →
  runTCM (checkSortLeq Γ (SInf m) (SInf n)) env
    ≡ Left "Setω universe level too large for datatype/record sort"
checkSortLeq-rejects-inf-gt _ m n env p = tcm-ifDec-false (isEquality (m <= n) True) p env

------------------------------------------------------------------------
-- 4. Context completeness (`checkWfContext`)

data CoveredContext (rs : Singleton sig) : {@0 α : Scope Name} → Context α → Set where
  covCtxEmpty  : CoveredContext rs CtxEmpty
  covCtxExtend : ∀ {Γ : Context α} {x a} →
                 CoveredContext rs Γ →
                 CoveredWfType rs Γ a →
                 CoveredContext rs (CtxExtend Γ x a)
  covCtxLet    : ∀ {Γ : Context α} {x u a} →
                 CoveredContext rs Γ →
                 CoveredWfType rs Γ a →
                 CoveredCheck rs Γ u a →
                 CoveredContext rs (CtxLet Γ x u a)

@0 checkWfContext-complete :
  ∀ {rs} {Γ : Context α} →
  CoveredContext rs Γ →
  EvTCM rs (checkWfContext Γ)
checkWfContext-complete {rs = rs} covCtxEmpty = evTCM-return {rs = rs} WfCtxEmpty
checkWfContext-complete {rs = rs} (covCtxExtend {Γ = Γ} {a = a} cΓ ca) =
  evTCM-ap {rs = rs} {mf = WfCtxExtend <$> checkWfContext Γ} {ma = checkWfType Γ a}
    (evTCM-map {rs = rs} WfCtxExtend {m = checkWfContext Γ} (checkWfContext-complete cΓ))
    (checkWfType-complete {a = a} ca)
checkWfContext-complete {rs = rs} (covCtxLet {Γ = Γ} {u = u} {a = a} cΓ ca cu) =
  evTCM-ap {rs = rs} {mf = WfCtxLet <$> checkWfContext Γ <*> checkWfType Γ a} {ma = checkType Γ u a}
    (evTCM-ap {rs = rs} {mf = WfCtxLet <$> checkWfContext Γ} {ma = checkWfType Γ a}
       (evTCM-map {rs = rs} WfCtxLet {m = checkWfContext Γ} (checkWfContext-complete cΓ))
       (checkWfType-complete {a = a} ca))
    (checkType-complete-covered cu)

------------------------------------------------------------------------
-- 5. Telescope & Bounded Telescope completeness (`checkWfTelescope`, `checkWfTelescopeBounded`)

data CoveredTelescope (rs : Singleton sig) :
    {@0 α : Scope Name} {@0 rβ : RScope Name} → Context α → Telescope α rβ → Set where
  covTelEmpty  : ∀ {Γ : Context α} → CoveredTelescope rs Γ EmptyTel
  covTelExtend : ∀ {Γ : Context α} {q x a} {rest : Telescope (α ▸ x) rβ} →
                 CoveredWfType rs Γ a →
                 CoveredTelescope rs (Γ , x ∶ a) rest →
                 CoveredTelescope rs Γ (ExtendTel q x a rest)

@0 checkWfTelescope-complete :
  ∀ {rs} {Γ : Context α} {tel : Telescope α rβ} →
  CoveredTelescope rs Γ tel →
  EvTCM rs (checkWfTelescope Γ tel)
checkWfTelescope-complete {rs = rs} covTelEmpty = evTCM-return {rs = rs} WfTelEmpty
checkWfTelescope-complete {rs = rs} (covTelExtend {Γ = Γ} {x = x} {a = a} {rest = rest} ca crest) =
  evTCM-ap {rs = rs} {mf = WfTelExtend <$> checkWfType Γ a} {ma = checkWfTelescope (Γ , x ∶ a) rest}
    (evTCM-map {rs = rs} WfTelExtend {m = checkWfType Γ a} (checkWfType-complete {a = a} ca))
    (checkWfTelescope-complete crest)

data CoveredTelescopeBounded (rs : Singleton sig) :
    {@0 α : Scope Name} {@0 rβ : RScope Name} →
    Context α → Sort α → Bool → Telescope α rβ → Set where
  covTelBEmpty  : ∀ {Γ : Context α} {k isRec} →
                  CoveredTelescopeBounded rs Γ k isRec EmptyTel
  covTelBExtend : ∀ {Γ : Context α} {k isRec q x a} {rest : Telescope (α ▸ x) rβ} →
                  (not isRec || propProjOk k (typeSort a)) ≡ True →
                  CoveredWfType rs Γ a →
                  CoveredSortLeq Γ (typeSort a) k →
                  CoveredTelescopeBounded rs (Γ , x ∶ a) (weakenSort (subBindDrop subRefl) k) isRec rest →
                  CoveredTelescopeBounded rs Γ k isRec (ExtendTel q x a rest)

@0 checkWfTelescopeBounded-complete :
  ∀ {rs} {Γ : Context α} {k : Sort α} {isRec : Bool} {tel : Telescope α rβ} →
  CoveredTelescopeBounded rs Γ k isRec tel →
  EvTCM rs (checkWfTelescopeBounded Γ k isRec tel)
checkWfTelescopeBounded-complete {rs = rs} covTelBEmpty = evTCM-return {rs = rs} WfTelBEmpty
checkWfTelescopeBounded-complete {rs = rs} {Γ = Γ} {k = k} {isRec = isRec}
    (covTelBExtend {q = q} {x = x} {a = a} {rest = rest} pok ca sleq crest) =
  evTCM-ifDec-true (isEquality (not isRec || propProjOk k (typeSort a)) True) pok
    (let (fl₁ , ok₁) = checkWfType-complete {a = a} ca
         (fl₂ , ok₂) = checkSortLeq-complete sleq
         (fl₃ , ok₃) = checkWfTelescopeBounded-complete crest
         fl₀ = maxFuel fl₁ (maxFuel fl₂ fl₃)
     in fl₀ , λ fl le →
          let (wfA , eqA)   = ok₁ fl (fLe-trans (fLe-maxL fl₁ (maxFuel fl₂ fl₃)) le)
              (sl  , eqS)   = ok₂ fl (fLe-trans (fLe-trans (fLe-maxL fl₂ fl₃) (fLe-maxR fl₁ (maxFuel fl₂ fl₃))) le)
              (wfR , eqR)   = ok₃ fl (fLe-trans (fLe-trans (fLe-maxR fl₂ fl₃) (fLe-maxR fl₁ (maxFuel fl₂ fl₃))) le)
          in WfTelBExtend wfA sl pok wfR
           , either-right eqA (either-right eqS (either-right eqR refl)))

-- Permanent rejection of a relevant (`Set`) field inside a `Prop` record!
@0 checkWfTelescopeBounded-rejects-set-in-prop-rec :
  ∀ (Γ : Context α) (l l' : Term α) q x (u : Term α) (rest : Telescope (α ▸ x) rβ) env →
  runTCM (checkWfTelescopeBounded Γ (SProp l) True (ExtendTel q x (El (STyp l') u) rest)) env
    ≡ Left "relevant (Set) field cannot live inside a Prop record"
checkWfTelescopeBounded-rejects-set-in-prop-rec _ _ _ _ _ _ _ _ = refl

------------------------------------------------------------------------
-- 6. Definition completeness (`checkWfDef`) — general + certified outputs

@0 CoveredDefBody : Singleton sig → Type mempty → SigDefinition → Set
CoveredDefBody _  _  AxiomDef           = ⊤
CoveredDefBody rs ty (FunctionDef body) = CoveredCheck rs CtxEmpty body ty

record CoveredDef (rs : Singleton sig) (f : NameIn defScope) : Set where
  constructor coveredDef
  field
    covDefType : CoveredWfType rs CtxEmpty (getType sig f)
    covDefBody : CoveredDefBody rs (getType sig f) (getDefinition sig f)

open CoveredDef public

@0 checkWfDef-complete :
  ∀ {rs} (f : NameIn defScope) →
  CoveredDef rs f →
  EvTCM rs (checkWfDef f)
checkWfDef-complete {rs = sig' ⟨ eqS ⟩} f (coveredDef cTy cBody)
  with getDefinition sig' f | cong (λ s → getDefinition s f) eqS
... | AxiomDef | defe =
      let (fl₀ , okTy) = checkWfType-complete {rs = sig' ⟨ eqS ⟩} {a = getType sig f} cTy
      in fl₀ , λ fl le → goAx sig' eqS defe fl (okTy fl le)
      where
        @0 goAx : ∀ s' (es : sig ≡ s') (de : getDefinition sig f ≡ AxiomDef) fl →
          TCMOk (MkTCEnv (s' ⟨ es ⟩) fl) (checkWfType CtxEmpty (getType sig f)) →
          Σ[ w ∈ WfDef f ]
            (either Left (λ v → Right (wfAxiomDef' f (getType s' f) (cong (λ s → getType s f) es) (trans de refl) v))
                    (runTCM (checkWfType CtxEmpty (getType s' f)) (MkTCEnv (s' ⟨ es ⟩) fl)) ≡ Right w)
        goAx _ refl de _ (wfTy , eqTy) =
          wfAxiomDef' f (getType sig f) refl (trans de refl) wfTy , either-right eqTy refl
... | FunctionDef body | defe =
      let cB : CoveredCheck (sig' ⟨ eqS ⟩) CtxEmpty body (getType sig f)
          cB = subst0 (λ d → CoveredDefBody (sig' ⟨ eqS ⟩) (getType sig f) d) defe cBody
          (fl₁ , okTy)   = checkWfType-complete {rs = sig' ⟨ eqS ⟩} {a = getType sig f} cTy
          (fl₂ , okBody) = checkType-complete-covered cB
          fl₀ = maxFuel fl₁ fl₂
      in fl₀ , λ fl le →
           goFun sig' eqS body defe fl
             (okTy   fl (fLe-trans (fLe-maxL fl₁ fl₂) le))
             (okBody fl (fLe-trans (fLe-maxR fl₁ fl₂) le))
      where
        @0 goFun : ∀ s' (es : sig ≡ s') body' (de : getDefinition sig f ≡ FunctionDef body') fl →
          TCMOk (MkTCEnv (s' ⟨ es ⟩) fl) (checkWfType CtxEmpty (getType sig f)) →
          TCMOk (MkTCEnv (s' ⟨ es ⟩) fl) (checkType CtxEmpty body' (getType sig f)) →
          Σ[ w ∈ WfDef f ]
            (either Left (λ v → either Left (λ tb → Right (wfFunDef' f (getType s' f) (cong (λ s → getType s f) es) body' (trans de refl) v tb))
                                       (runTCM (checkType CtxEmpty body' (getType s' f)) (MkTCEnv (s' ⟨ es ⟩) fl)))
                    (runTCM (checkWfType CtxEmpty (getType s' f)) (MkTCEnv (s' ⟨ es ⟩) fl)) ≡ Right w)
        goFun _ refl _ de _ (wfTy , eqTy) (tyB , eqB) =
          wfFunDef' f (getType sig f) refl _ (trans de refl) wfTy tyB
          , either-right eqTy (either-right eqB refl)

-- Certified definition completeness: when a function definition's type and body
-- are covered by `TypedCheckerCompleteness.Solve`, the actual `WfDef f` output
-- of `checkWfDef f` carries `Certified` typing certificates for BOTH type & body!
@0 WfDefCertified : {f : NameIn defScope} → WfDef f → Set
WfDefCertified (MkWfFunDef _ _ _ wfTy tyBody) = Certified wfTy × Certified tyBody
WfDefCertified (MkWfAxiomDef _ _ wfTy)        = Certified wfTy

@0 CertDefBody : ∀ (rs : Singleton sig) (R : Relation) (ty : Type mempty) → SigDefinition → Set
CertDefBody _ _ _ AxiomDef = ⊤
CertDefBody _ R ty (FunctionDef body) =
  Σ[ dB ∈ (CtxEmpty ⊢ body ∶ ty) ]
    (BidirComplete dB × (Certified dB × (Sites R dB × TCC.LevelReady R CtxEmpty (typeSort ty))))

@0 checkWfDef-complete-certified :
  ∀ {rs} (R : Relation) (solve : TCC.Solver rs R) (f : NameIn defScope) →
  (let ty = getType sig f) →
  (dTy : WfType CtxEmpty ty) → BidirComplete dTy → Certified dTy → Sites R dTy →
  (wTy : WfType CtxEmpty (sortType (typeSort ty))) → BidirComplete wTy → Certified wTy → Sites R wTy →
  TCC.LevelReady R CtxEmpty (typeSort (sortType (typeSort ty))) →
  CertDefBody rs R ty (getDefinition sig f) →
  Σ[ fl₀ ∈ Fuel ]
    (∀ fl → fl₀ ≤F fl →
      Σ[ w ∈ WfDef f ]
        (runTCM (checkWfDef f) (MkTCEnv rs fl) ≡ Right w × WfDefCertified w))
checkWfDef-complete-certified {rs = sig' ⟨ eqS ⟩} R solve f dTy bdTy cdTy rdTy wTy bwTy cwTy rwTy levTy bodyCov
  with getDefinition sig' f | cong (λ s → getDefinition s f) eqS
... | AxiomDef | defe =
      let (fl₀ , okTy) = checkWfType-complete-certified {rs = sig' ⟨ eqS ⟩} R solve {a = getType sig f} TCC.empty dTy bdTy cdTy rdTy wTy bwTy cwTy rwTy levTy
      in fl₀ , λ fl le →
           let (wfTy , eqTy , certTy) = okTy fl le
           in goAx sig' eqS defe fl wfTy eqTy certTy
      where
        @0 goAx : ∀ s' (es : sig ≡ s') (de : getDefinition sig f ≡ AxiomDef) fl
          (wfTy : WfType CtxEmpty (getType sig f)) →
          runTCM (checkWfType CtxEmpty (getType sig f)) (MkTCEnv (s' ⟨ es ⟩) fl) ≡ Right wfTy →
          Certified wfTy →
          Σ[ w ∈ WfDef f ]
            (either Left (λ v → Right (wfAxiomDef' f (getType s' f) (cong (λ s → getType s f) es) (trans de refl) v))
                    (runTCM (checkWfType CtxEmpty (getType s' f)) (MkTCEnv (s' ⟨ es ⟩) fl)) ≡ Right w
             × WfDefCertified w)
        goAx _ refl de _ wfTy eqTy certTy =
          wfAxiomDef' f (getType sig f) refl (trans de refl) wfTy , (either-right eqTy refl , certTy)
... | FunctionDef body | defe =
      let (dB , bdB , cdB , rdB , levB) = subst0 (λ d → CertDefBody (sig' ⟨ eqS ⟩) R (getType sig f) d) defe bodyCov
          (fl₁ , okTy) = checkWfType-complete-certified {rs = sig' ⟨ eqS ⟩} R solve {a = getType sig f} TCC.empty dTy bdTy cdTy rdTy wTy bwTy cwTy rwTy levTy
          (fl₂ , okB)  = TCC.Solve.check {rsig = sig' ⟨ eqS ⟩} R solve TCC.empty dB bdB cdB rdB dTy bdTy cdTy rdTy levB
          fl₀ = maxFuel fl₁ fl₂
      in fl₀ , λ fl le →
           let (wfTy , eqTy , certTy) = okTy fl (fLe-trans (fLe-maxL fl₁ fl₂) le)
               (tyB  , eqB  , certB)  = okB  fl (fLe-trans (fLe-maxR fl₁ fl₂) le)
           in goFun sig' eqS body defe fl wfTy tyB eqTy eqB certTy certB
      where
        @0 goFun : ∀ s' (es : sig ≡ s') body' (de : getDefinition sig f ≡ FunctionDef body') fl
          (wfTy : WfType CtxEmpty (getType sig f)) (tyB : CtxEmpty ⊢ body' ∶ getType sig f) →
          runTCM (checkWfType CtxEmpty (getType sig f)) (MkTCEnv (s' ⟨ es ⟩) fl) ≡ Right wfTy →
          runTCM (checkType CtxEmpty body' (getType sig f)) (MkTCEnv (s' ⟨ es ⟩) fl) ≡ Right tyB →
          Certified wfTy → Certified tyB →
          Σ[ w ∈ WfDef f ]
            (either Left (λ v → either Left (λ tb → Right (wfFunDef' f (getType s' f) (cong (λ s → getType s f) es) body' (trans de refl) v tb))
                                       (runTCM (checkType CtxEmpty body' (getType s' f)) (MkTCEnv (s' ⟨ es ⟩) fl)))
                    (runTCM (checkWfType CtxEmpty (getType s' f)) (MkTCEnv (s' ⟨ es ⟩) fl)) ≡ Right w
             × WfDefCertified w)
        goFun _ refl _ de _ wfTy tyB eqTy eqB certTy certB =
          wfFunDef' f (getType sig f) refl _ (trans de refl) wfTy tyB
          , (either-right eqTy (either-right eqB refl) , (certTy , certB))
