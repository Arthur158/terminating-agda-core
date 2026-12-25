{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing using (annotationLevel)
open import Agda.Core.Checkers.Converter using (synEqType; synEqSort)
open import Agda.Core.Metatheory.CheckerAgreement using (Ordinary)
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.AutomaticComparisonCoverage
open import Agda.Core.Metatheory.AnnotationCompleteness using (tann-reduces-to)
open import Agda.Core.Metatheory.AnnotationSubstitutionCompatibility using (redWhnf-gen)

-- | Part VI (P2): Source-Directed Definition Typing Transport Across Signatures.
--
-- Investigates when bidirectional typing, formation, and conversion evidence
-- established in an ORIGINAL source signature `sig₀` transports to an
-- ELABORATED target signature `sig₁` over the same `Globals`.
--
-- Key observation:
--   Changing a definition body by inserting `TAnn` preserves `getType sig f`
--   for EVERY definition `f` (`SameDefTypes sig₀ sig₁`), while potentially
--   changing global body unfolding (`TDef f` reduction).
--
-- Therefore, ANY checking/synthesis/formation/comparison derivation that
-- relies only on:
--   1. Syntactic WHNF values (never unfolding a modified `TDef` body),
--   2. `TAnn` stripping (which holds identically in every signature), and
--   3. Global definition TYPE lookups (`getType sig f`, preserved by `SameDefTypes`),
-- transports UNCONDITIONALLY from `sig₀` to `sig₁`!
--
-- Proves:
--   * `transport-uf-reduces`   : `UFReduces Γ t w → ReducesTo {{sig₁}} Γ t w`
--   * `transport-uf-below`     : `UFBelow Γ l k r → LC.Below {{sig₁}} Γ l k r`
--   * `transport-uf-sortPath`  : `UFSortPath Γ s₁ s₂ → LC.SortPath {{sig₁}} Γ s₁ s₂`
--   * `transport-uf-fragment`  : `UFFragment Γ a b → Fragment {{sig₁}} Γ a b`
--   * `transport-uf-synth`     : `SameDefTypes sig₀ sig₁ → UFSynth sig₀ Γ u a → GenSynth {{sig₁}} Γ u a`
--   * `transport-uf-check`     : `SameDefTypes sig₀ sig₁ → UFCheck sig₀ Γ u a → GenCheck {{sig₁}} Γ u a`
--
-- Crucially, `UFCheck sig₀` is parameterized ONLY by the source signature `sig₀`
-- (and never mentions `sig₁` or `GenCheck {{sig₁}}`)!
module Agda.Core.Metatheory.SourceDefinitionTypingTransport
  {{@0 globals : Globals}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

-- =========================================================================
-- 1. Observable Signature Compatibility: Preserved Declaration Types
-- =========================================================================

@0 SameDefTypes : (sig₀ sig₁ : Signature) → Set
SameDefTypes sig₀ sig₁ = ∀ (f : NameIn defScope) → fst (sigDefs sig₀ f) ≡ fst (sigDefs sig₁ f)

@0 sameDefTypes-getType : ∀ {sig₀ sig₁ : Signature} →
  SameDefTypes sig₀ sig₁ →
  ∀ {@0 α : Scope Name} (f : NameIn defScope) →
  getType {α = α} sig₀ f ≡ getType {α = α} sig₁ f
sameDefTypes-getType same f = cong (substType ⌈⌉) (same f)

-- =========================================================================
-- 2. Global-Unfold-Free Reduction, Level/Sort Comparison, and Conversion
-- =========================================================================

-- Syntactic WHNF terms (reduce to themselves in 1 step independently of `Signature`!).
data SyntacticWhnf : Term α → Set where
  swhPi     : ∀ {q x a b}     → SyntacticWhnf {α = α} (TPi q x a b)
  swhSort   : ∀ {s}           → SyntacticWhnf {α = α} (TSort s)
  swhLevel  :                   SyntacticWhnf {α = α} TLevel
  swhLZero  :                   SyntacticWhnf {α = α} TLZero
  swhLSuc   : ∀ {l}           → SyntacticWhnf {α = α} (TLSuc l)
  swhLMax   : ∀ {l₁ l₂}       → SyntacticWhnf {α = α} (TLMax l₁ l₂)
  swhPrimTy : ∀ {pt}          → SyntacticWhnf {α = α} (TPrimTy pt)
  swhLit    : ∀ {lit}         → SyntacticWhnf {α = α} (TLit lit)
  swhLam    : ∀ {x b}         → SyntacticWhnf {α = α} (TLam x b)
  swhData   : ∀ {d ps ixs}    → SyntacticWhnf {α = α} (TData d ps ixs)
  swhRec    : ∀ {rn ps}       → SyntacticWhnf {α = α} (TRec rn ps)
  swhCon    : ∀ {d c fs}      → SyntacticWhnf {α = α} (TDataCon {d = d} c fs)
  swhRecCon : ∀ {rn fs}       → SyntacticWhnf {α = α} (TRecCon rn fs)

@0 syntacticWhnf-reduces : ∀ (sig₁ : Signature) (Γ : Context α) {t : Term α} →
  SyntacticWhnf t → ReducesTo {{globals}} {{sig₁}} Γ t t
syntacticWhnf-reduces sig₁ Γ swhPi     = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhSort   = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhLevel  = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhLZero  = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhLSuc   = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhLMax   = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhPrimTy = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhLit    = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhLam    = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhData   = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhRec    = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhCon    = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl
syntacticWhnf-reduces sig₁ Γ swhRecCon = redWhnf-gen {{globals}} {{sig₁}} Γ _ refl

-- Syntactic WHNF / `TAnn`-stripping reduction (independent of global bodies!).
data UFReduces (Γ : Context α) : Term α → Term α → Set where
  ufrWhnf : ∀ {t : Term α} → SyntacticWhnf t → UFReduces Γ t t
  ufrAnn  : ∀ {u w : Term α} (a : Type α) → UFReduces Γ u w → UFReduces Γ (TAnn u a) w

@0 transport-uf-reduces : ∀ (sig₁ : Signature) {Γ : Context α} {t w : Term α} →
  UFReduces Γ t w → ReducesTo {{globals}} {{sig₁}} Γ t w
transport-uf-reduces sig₁ {Γ = Γ} (ufrWhnf wh) = syntacticWhnf-reduces sig₁ Γ wh
transport-uf-reduces sig₁ {Γ = Γ} (ufrAnn a r) =
  tann-reduces-to {{globals}} {{sig₁}} Γ _ a _ (transport-uf-reduces sig₁ r)

-- Global-unfold-free level path & ordering (mirrors `LC.Path` / `LC.Below` / `LC.SortPath`).
data UFPath (Γ : Context α) : Term α → Index → Term α → Set where
  ufpAtZero   : ∀ {r : Term α} → UFReduces Γ r TLZero → UFPath Γ TLZero Zero r
  ufpAtSuc    : ∀ {r w : Term α} → UFReduces Γ r (TLSuc w) → UFPath Γ TLZero Zero r
  ufpLeftMax  : ∀ {l r r₁ r₂ : Term α} {k : Index} →
                UFReduces Γ r (TLMax r₁ r₂) → UFPath Γ l k r₁ → UFPath Γ l k r
  ufpRightMax : ∀ {l r r₁ r₂ : Term α} {k : Index} →
                UFReduces Γ r (TLMax r₁ r₂) → UFPath Γ l k r₂ → UFPath Γ l k r
  ufpStep     : ∀ {r w : Term α} {k : Index} →
                UFReduces Γ r (TLSuc w) → UFPath Γ TLZero k w → UFPath Γ TLZero (Suc k) r

data UFBelow (Γ : Context α) : Term α → Index → Term α → Set where
  ufbBottom : ∀ {l r : Term α} {k : Index} →
              UFReduces Γ l TLZero → UFPath Γ TLZero k r → UFBelow Γ l k r
  ufbMax    : ∀ {l l₁ l₂ r : Term α} {k : Index} →
              UFReduces Γ l (TLMax l₁ l₂) →
              UFBelow Γ l₁ k r → UFBelow Γ l₂ k r → UFBelow Γ l k r
  ufbSuc    : ∀ {l w r : Term α} {k : Index} →
              UFReduces Γ l (TLSuc w) → UFBelow Γ w (Suc k) r → UFBelow Γ l k r

data UFSortPath (Γ : Context α) : Sort α → Sort α → Set where
  ufspEqual : ∀ {s : Sort α} →
              (∀ (sig : Signature) → synEqSort {{globals}} {{sig}} s s ≡ Just (Erased refl)) →
              UFSortPath Γ s s
  ufspTypes : ∀ {l₁ l₂ : Term α} →
              UFBelow Γ l₁ Zero l₂ → UFBelow Γ l₂ Zero l₁ →
              UFSortPath Γ (STyp l₁) (STyp l₂)

data UFFragment (Γ : Context α) : Type α → Type α → Set where
  uffSame     : ∀ {a : Type α} →
                (∀ (sig : Signature) → synEqType {{globals}} {{sig}} a a ≡ Just (Erased refl)) →
                UFFragment Γ a a
  uffUniverse : ∀ {s₁ s₂ : Sort α} {t₁ t₂ : Term α} →
                UFSortPath Γ (sucSort s₁) (sucSort s₂) →
                UFSortPath Γ s₁ s₂ →
                UFReduces Γ t₁ (TSort s₁) →
                UFReduces Γ t₂ (TSort s₂) →
                UFFragment Γ (El (sucSort s₁) t₁) (El (sucSort s₂) t₂)

@0 transport-uf-path : ∀ (sig₁ : Signature) {Γ : Context α} {l r : Term α} {k : Index} →
  UFPath Γ l k r → LC.Path {{globals}} {{sig₁}} Γ l k r
transport-uf-path sig₁ (ufpAtZero r)     = LC.Path.at-zero (transport-uf-reduces sig₁ r)
transport-uf-path sig₁ (ufpAtSuc r)      = LC.Path.at-suc (transport-uf-reduces sig₁ r)
transport-uf-path sig₁ (ufpLeftMax r p)  = LC.Path.left-max (transport-uf-reduces sig₁ r) (transport-uf-path sig₁ p)
transport-uf-path sig₁ (ufpRightMax r p) = LC.Path.right-max (transport-uf-reduces sig₁ r) (transport-uf-path sig₁ p)
transport-uf-path sig₁ (ufpStep r p)     = LC.Path.consume (transport-uf-reduces sig₁ r) (transport-uf-path sig₁ p)

@0 transport-uf-below : ∀ (sig₁ : Signature) {Γ : Context α} {l r : Term α} {k : Index} →
  UFBelow Γ l k r → LC.Below {{globals}} {{sig₁}} Γ l k r
transport-uf-below sig₁ (ufbBottom r p)  = LC.Below.bottom (transport-uf-reduces sig₁ r) (transport-uf-path sig₁ p)
transport-uf-below sig₁ (ufbMax r b₁ b₂) =
  LC.Below.maximum-of (transport-uf-reduces sig₁ r) (transport-uf-below sig₁ b₁) (transport-uf-below sig₁ b₂)
transport-uf-below sig₁ (ufbSuc r b)     = LC.Below.successor (transport-uf-reduces sig₁ r) (transport-uf-below sig₁ b)

@0 transport-uf-sortPath : ∀ (sig₁ : Signature) {Γ : Context α} {s₁ s₂ : Sort α} →
  UFSortPath Γ s₁ s₂ → LC.SortPath {{globals}} {{sig₁}} Γ s₁ s₂
transport-uf-sortPath sig₁ (ufspEqual eq)      = LC.equal-sort (eq sig₁)
transport-uf-sortPath sig₁ (ufspTypes b₁ b₂)   =
  LC.SortPath.types (transport-uf-below sig₁ b₁) (transport-uf-below sig₁ b₂)

@0 transport-uf-fragment : ∀ (sig₁ : Signature) {Γ : Context α} {a b : Type α} →
  UFFragment Γ a b → Fragment {{globals}} {{sig₁}} Γ a b
transport-uf-fragment sig₁ (uffSame eq) = Fragment.same (eq sig₁)
transport-uf-fragment sig₁ (uffUniverse sp1 sp2 r1 r2) =
  Fragment.universe (transport-uf-sortPath sig₁ sp1) (transport-uf-sortPath sig₁ sp2)
    (transport-uf-reduces sig₁ r1) (transport-uf-reduces sig₁ r2)

-- =========================================================================
-- 3. Source-Signature Unfold-Free Bidirectional Checking (`UFCheck sig₀`)
-- =========================================================================

private
  @0 rew : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  rew _ refl p = p

-- Signature-independent `annotationLevel` (agrees definitionally with `Typing.annotationLevel` for every `sig`).
ufAnnotationLevel : Sort α → Term α
ufAnnotationLevel (STyp l)      = l
ufAnnotationLevel (SProp l)     = l
ufAnnotationLevel (SSSet l)     = l
ufAnnotationLevel (SInf _)      = TLZero
ufAnnotationLevel (SPropInf _)  = TLZero
ufAnnotationLevel (SSSetInf _)  = TLZero

@0 ufAnnotationLevel-eq : ∀ (sig : Signature) (s : Sort α) →
  ufAnnotationLevel s ≡ annotationLevel {{globals}} {{sig}} s
ufAnnotationLevel-eq _ (STyp _)     = refl
ufAnnotationLevel-eq _ (SProp _)    = refl
ufAnnotationLevel-eq _ (SSSet _)    = refl
ufAnnotationLevel-eq _ (SInf _)     = refl
ufAnnotationLevel-eq _ (SPropInf _) = refl
ufAnnotationLevel-eq _ (SSSetInf _) = refl

data UFSynth (sig₀ : Signature) : (Γ : Context α) → Term α → Type α → Set
data UFCheck (sig₀ : Signature) : (Γ : Context α) → Term α → Type α → Set

@0 UFForm : (sig₀ : Signature) → (Γ : Context α) → Type α → Set
UFForm sig₀ Γ a = UFCheck sig₀ Γ (unType a) (sortType (typeSort a))

@0 UFLevel : (sig₀ : Signature) → (Γ : Context α) → Sort α → Set
UFLevel sig₀ Γ s = UFCheck sig₀ Γ (ufAnnotationLevel s) levelType

data UFSynth sig₀ where
  ufsVar    : ∀ {Γ : Context α} {v : NameIn α} →
              UFSynth sig₀ Γ (TVar v) (lookupVar Γ v)
  ufsDef    : ∀ {Γ : Context α} {f : NameIn defScope} →
              UFSynth sig₀ Γ (TDef f) (getType sig₀ f)
  ufsLevel  : ∀ {Γ : Context α} → UFSynth sig₀ Γ TLevel (sortType levelSort)
  ufsLZero  : ∀ {Γ : Context α} → UFSynth sig₀ Γ TLZero levelType
  ufsLSuc   : ∀ {Γ : Context α} {u : Term α} →
              UFCheck sig₀ Γ u levelType → UFSynth sig₀ Γ (TLSuc u) levelType
  ufsLMax     : ∀ {Γ : Context α} {u v : Term α} →
                UFCheck sig₀ Γ u levelType → UFCheck sig₀ Γ v levelType →
                UFSynth sig₀ Γ (TLMax u v) levelType
  ufsUniverse : ∀ {Γ : Context α} {l : Term α} →
                UFCheck sig₀ Γ l levelType → UFSynth sig₀ Γ (TSort (STyp l)) (sortType (STyp (TLSuc l)))
  ufsPrimTy : ∀ {Γ : Context α} (pt : PrimType) → UFSynth sig₀ Γ (TPrimTy pt) (sortType levelSort)
  ufsLit    : ∀ {Γ : Context α} (l : Literal) → UFSynth sig₀ Γ (TLit l) (El levelSort (TPrimTy (litType l)))
  ufsPi     : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α} {u : Term α}
                {l : Sort (α ▸ x)} {v : Term (α ▸ x)} →
              UFLevel sig₀ Γ k → UFLevel sig₀ (Γ , x ∶ El k u) l →
              UFForm sig₀ Γ (El k u) → UFForm sig₀ (Γ , x ∶ El k u) (El l v) →
              UFSynth sig₀ Γ (TPi q x (El k u) (El l v)) (sortType (piSort k l))
  ufsAnn    : ∀ {Γ : Context α} {u : Term α} {a : Type α} →
              UFLevel sig₀ Γ (typeSort a) → UFForm sig₀ Γ a → UFCheck sig₀ Γ u a →
              UFSynth sig₀ Γ (TAnn u a) a
  ufsApp    : ∀ {Γ : Context α} {@0 q : Qty} {@0 x : Name} {k : Sort α}
                {b : Type α} {c : Type (α ▸ x)} {t u v : Term α} →
              UFSynth sig₀ Γ u (El k t) →
              UFReduces Γ t (TPi q x b c) →
              UFForm sig₀ Γ (El k (TPi q x b c)) →
              UFCheck sig₀ Γ v b →
              UFSynth sig₀ Γ (TApp u v) (substTop (singScope Γ) v c)

data UFCheck sig₀ where
  ufcVia   : ∀ {Γ : Context α} {u : Term α} {a b : Type α} →
             (∀ (sig : Signature) → Ordinary {{globals}} {{sig}} u) →
             UFSynth sig₀ Γ u a → UFFragment Γ a b →
             UFCheck sig₀ Γ u b
  ufcLam   : ∀ {Γ : Context α} {@0 q : Qty} {@0 x y : Name} {k : Sort α}
               {a : Type α} {b : Type (α ▸ y)} {t : Term α} {u : Term (α ▸ x)} →
             UFReduces Γ t (TPi q y a b) →
             UFForm sig₀ Γ a →
             UFForm sig₀ (Γ , x ∶ a) (renameTopType {x = y} {y = x} (singScope Γ) b) →
             UFCheck sig₀ (Γ , x ∶ a) u (renameTopType {x = y} {y = x} (singScope Γ) b) →
             UFSortPath Γ (piSort (typeSort a) (typeSort (renameTopType {x = y} {y = x} (singScope Γ) b))) k →
             UFCheck sig₀ Γ (TLam x u) (El k t)
  ufcLetAt : ∀ {Γ : Context α} {@0 x : Name} {u : Term α} {a b : Type α}
               {v : Term (α ▸ x)} →
             UFSynth sig₀ Γ u a →
             UFForm sig₀ Γ a →
             UFCheck sig₀ (CtxLet Γ x u a) v (weakenType (subBindDrop subRefl) b) →
             UFFragment Γ (substTop (singScope Γ) u (weakenType (subBindDrop {y = x} subRefl) b)) b →
             UFCheck sig₀ Γ (TLet x u v) b

-- =========================================================================
-- 4. MAIN PART VI TRANSPORT THEOREMS (`sig₀` → `sig₁` under `SameDefTypes`)
-- =========================================================================

@0 transport-uf-synth : ∀ {sig₀ sig₁ : Signature} →
  SameDefTypes sig₀ sig₁ →
  ∀ {Γ : Context α} {u : Term α} {a : Type α} →
  UFSynth sig₀ Γ u a → GenSynth {{globals}} {{sig₁}} Γ u a
@0 transport-uf-check : ∀ {sig₀ sig₁ : Signature} →
  SameDefTypes sig₀ sig₁ →
  ∀ {Γ : Context α} {u : Term α} {a : Type α} →
  UFCheck sig₀ Γ u a → GenCheck {{globals}} {{sig₁}} Γ u a

transport-uf-synth _ ufsVar = GenSynth.var
transport-uf-synth {sig₀ = sig₀} {sig₁ = sig₁} same (ufsDef {Γ = Γ} {f = f}) =
  rew (λ ty → GenSynth {{globals}} {{sig₁}} Γ (TDef f) ty) (sym (sameDefTypes-getType {sig₀ = sig₀} {sig₁ = sig₁} same f)) GenSynth.def
transport-uf-synth _ ufsLevel = GenSynth.level
transport-uf-synth _ ufsLZero = GenSynth.lzero
transport-uf-synth same (ufsLSuc hu) = GenSynth.lsuc (transport-uf-check same hu)
transport-uf-synth same (ufsLMax hu hv) = GenSynth.lmax (transport-uf-check same hu) (transport-uf-check same hv)
transport-uf-synth same (ufsUniverse hl) = GenSynth.universe (transport-uf-check same hl)
transport-uf-synth _ (ufsPrimTy pt) = GenSynth.prim-ty pt
transport-uf-synth _ (ufsLit l) = GenSynth.lit l
transport-uf-synth {sig₁ = sig₁} same (ufsPi {Γ = Γ} {k = k} {l = l} gl gk fa fb) =
  GenSynth.pi
    (rew (λ tm → GenCheck {{globals}} {{sig₁}} Γ tm levelType) (ufAnnotationLevel-eq sig₁ k) (transport-uf-check same gl))
    (rew (λ tm → GenCheck {{globals}} {{sig₁}} _ tm levelType) (ufAnnotationLevel-eq sig₁ l) (transport-uf-check same gk))
    (transport-uf-check same fa) (transport-uf-check same fb)
transport-uf-synth {sig₁ = sig₁} same (ufsAnn {Γ = Γ} {a = a} gl fa hu) =
  GenSynth.ann
    (rew (λ tm → GenCheck {{globals}} {{sig₁}} Γ tm levelType) (ufAnnotationLevel-eq sig₁ (typeSort a)) (transport-uf-check same gl))
    (transport-uf-check same fa) (transport-uf-check same hu)
transport-uf-synth {sig₁ = sig₁} same (ufsApp su rPi fPi hv) =
  GenSynth.app (transport-uf-synth same su) (transport-uf-reduces sig₁ rPi)
               (transport-uf-check same fPi) (transport-uf-check same hv)

transport-uf-check {sig₁ = sig₁} same (ufcVia ord su frg) =
  GenCheck.via (ord sig₁) (transport-uf-synth same su) (transport-uf-fragment sig₁ frg)
transport-uf-check {sig₁ = sig₁} same (ufcLam rPi fa fb hu sp) =
  GenCheck.lam (transport-uf-reduces sig₁ rPi)
               (transport-uf-check same fa) (transport-uf-check same fb)
               (transport-uf-check same hu) (transport-uf-sortPath sig₁ sp)
transport-uf-check {sig₁ = sig₁} same (ufcLetAt su fa hv frg) =
  GenCheck.let-at (transport-uf-synth same su) (transport-uf-check same fa)
                  (transport-uf-check same hv) (transport-uf-fragment sig₁ frg)

-- Convenient UF building blocks (reusable in source-program audits!):
@0 uf-lzero : ∀ {sig₀ : Signature} {Γ : Context α} → UFCheck sig₀ Γ TLZero levelType
uf-lzero = ufcVia (λ _ → tt) ufsLZero (uffSame (λ _ → refl))

@0 uf-form-level : ∀ {sig₀ : Signature} {Γ : Context α} → UFForm sig₀ Γ levelType
uf-form-level = ufcVia (λ _ → tt) ufsLevel (uffSame (λ _ → refl))

@0 uf-form-sort-zero : ∀ {sig₀ : Signature} {Γ : Context α} → UFForm sig₀ Γ (sortType levelSort)
uf-form-sort-zero = ufcVia (λ _ → tt) (ufsUniverse uf-lzero) (uffSame (λ _ → refl))
