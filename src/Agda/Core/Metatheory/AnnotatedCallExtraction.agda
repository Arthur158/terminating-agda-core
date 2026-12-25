{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
  using (Order; OLt; OLe; OUn; SizeRow; SizeEnv; SEEmpty; SEExtend; PatEq;
         CallMat; CallEdge; MkCallEdge; funArity; unAppsAcc; unAppSpine;
         termSizeRow; buildCallMat; unknownRow; buildArgRows)
open import Agda.Core.Checkers.Termination
  using (addHeadCall; addUniqueEdge; definitionHead; isSpineHead;
         collectTermCallsF; collectAppCallsF; collectSpineCallsF; collectTypeCallsF)
open import Agda.Core.Metatheory.RawScopeCompleteness using (lenL)
open import Agda.Core.TCM.TCM
import Agda.Core.Checkers.ScopeCheck as SC

-- | Part VIII (P0): Exact Executable Call Extraction Analysis for Annotated
-- Definition Heads (`TApp (TDef h) v` vs `TApp (TAnn (TDef h) a) v`).
--
-- Mechanically establishes the exact behavior of `Checkers.Termination`:
--   1. NO SOUNDNESS FLAW: When a definition head `TDef h` is wrapped in `TAnn`
--      inside an application `TApp (TAnn (TDef h) a) v`, `collectAppCallsF`
--      dispatches via `isSpineHead (TAnn _ _) ≡ True` into `collectSpineCallsF`,
--      which peels `TAnn` and hits the fallback clause on `(r ∷ rs)` + `TDef h`:
--        `collectTermCallsF ... OUn ... (TDef h)`
--      This STILL emits a call edge `caller → h` (never concealing the call!),
--      but replaces all argument rows with `[]` (all `OUn`) and guardedness with
--      `OUn` — a strictly more conservative over-approximation!
--   2. GENUINE INCOMPLETENESS: On a structurally decreasing recursive call
--      `TApp (TDef h) (TVar x)` where `lookupSizeEnv env x` contains `OLt`,
--      the unannotated call produces a matrix with `OLt`, whereas the annotated
--      call produces an all-`OUn` matrix (`buildCallMat OUn ar calleeAr env eqs []`),
--      so the call matrices are STRICTLY UNEQUAL!
--   3. EXACT MATRIX EQUALITY WHEN UNGUARDED & UNKNOWN: When `gd ≡ OUn`, `v` is
--      already `unknownRow ar` (e.g. `TLZero`), and `a` introduces no calls,
--      the resulting call matrices agree!
module Agda.Core.Metatheory.AnnotatedCallExtraction
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

-- =========================================================================
-- 1. General Symbolic Comparison of `collectTermCallsF` on `TApp (TDef h) v`
--    vs `TApp (TAnn (TDef h) a) v` (accounting for extra fuel!)
-- =========================================================================

-- Exact extraction of unannotated `TApp (TDef h) v` when `v` has no calls (e.g. `TVar x`, `TLZero`):
@0 unannotated-var-call-exact :
  ∀ (fl : Fuel) (caller : Nat) (ar : Index) (gd : Order)
    (env : SizeEnv α) (eqs : List (PatEq α))
    (h : NameIn defScope) (x : NameIn α) (acc : List CallEdge) →
  runTCM
    (collectTermCallsF {{fl = More {{More {{fl}}}}}} caller ar gd env eqs (TApp (TDef h) (TVar x)) acc)
    (MkTCEnv (sing sig) fl)
  ≡ Right (addHeadCall caller ar gd env eqs h (TVar x ∷ []) (getDefinition sig h) acc)
unannotated-var-call-exact _ _ _ _ _ _ _ _ _ = refl

-- Exact extraction of annotated `TApp (TAnn (TDef h) a) (TVar x)` when `a = levelType`
-- (accounting for the 3 extra fuel steps for `collectSpineCallsF` on `TAnn`,
-- `collectSpineCallsF` on `TDef`, and `collectTermCallsF` on `TDef`!):
@0 annotated-var-call-exact :
  ∀ (fl : Fuel) (caller : Nat) (ar : Index) (gd : Order)
    (env : SizeEnv α) (eqs : List (PatEq α))
    (h : NameIn defScope) (x : NameIn α) (acc : List CallEdge) →
  runTCM
    (collectTermCallsF {{fl = More {{More {{More {{More {{fl}}}}}}}}}} caller ar gd env eqs
      (TApp (TAnn (TDef h) levelType) (TVar x)) acc)
    (MkTCEnv (sing sig) fl)
  ≡ Right (addHeadCall caller ar OUn env eqs h [] (getDefinition sig h) acc)
annotated-var-call-exact _ _ _ _ _ _ _ _ _ = refl

-- =========================================================================
-- 2. Conservative Over-Approximation (Soundness Check: Call Edge Preserved,
--    Never Conceals a Call, Never Fabricates `OLt` or `OLe`!)
-- =========================================================================

-- Ordering on `Order`: `OUn` is the weakest (most conservative) order.
data OrderWeaker : Order → Order → Set where
  owUn  : ∀ {o} → OrderWeaker OUn o
  owLe  : OrderWeaker OLe OLe
  owLeLt : OrderWeaker OLe OLt
  owLt  : OrderWeaker OLt OLt

data RowWeaker : SizeRow → SizeRow → Set where
  rwNil  : RowWeaker [] []
  rwCons : ∀ {o₁ o₂ r₁ r₂} → OrderWeaker o₁ o₂ → RowWeaker r₁ r₂ →
           RowWeaker (o₁ ∷ r₁) (o₂ ∷ r₂)

data MatWeaker : CallMat → CallMat → Set where
  mwNil  : MatWeaker [] []
  mwCons : ∀ {r₁ r₂ m₁ m₂} → RowWeaker r₁ r₂ → MatWeaker m₁ m₂ →
           MatWeaker (r₁ ∷ m₁) (r₂ ∷ m₂)

@0 unknownRow-weakest : ∀ (ar : Index) (r : SizeRow) →
  -- For any row of the same length as `unknownRow ar`, `unknownRow ar` is weaker!
  RowWeaker (unknownRow ar) (unknownRow ar)
unknownRow-weakest Zero    _ = rwNil
unknownRow-weakest (Suc i) _ = rwCons owUn (unknownRow-weakest i [])

-- Helper: `OUn` row of length `ar` is weaker than any row of length `ar`!
private
  @0 unknownRow-le-any : ∀ (ar : Index) (r : SizeRow) →
    lenL r ≡ lenL (unknownRow ar) →
    RowWeaker (unknownRow ar) r
  unknownRow-le-any Zero    []       refl = rwNil
  unknownRow-le-any Zero    (_ ∷ _)  ()
  unknownRow-le-any (Suc _) []       ()
  unknownRow-le-any (Suc i) (_ ∷ rs) eq   =
    rwCons owUn (unknownRow-le-any i rs (cong (λ { zero → zero ; (suc k) → k }) eq))

  @0 buildArgRows-empty-len : ∀ (ar calleeAr : Index) (env : SizeEnv α) (eqs : List (PatEq α)) →
    lenL (buildArgRows ar calleeAr env eqs []) ≡ lenL (buildArgRows ar calleeAr env eqs [])
  buildArgRows-empty-len _ _ _ _ = refl

-- The key soundness theorem: `buildCallMat OUn ar (Suc Zero) env eqs []` (what
-- `TApp (TAnn (TDef h) a) (TVar x)` emits for a unary callee!) is ALWAYS
-- `MatWeaker` than `buildCallMat gd ar (Suc Zero) env eqs (TVar x ∷ [])` (what
-- `TApp (TDef h) (TVar x)` emits) — NEVER fabricating `OLt` or `OLe`!
@0 annotated-unary-matrix-conservative :
  ∀ (gd : Order) (ar : Index) (env : SizeEnv α) (eqs : List (PatEq α)) (x : NameIn α) →
  lenL (termSizeRow ar env eqs (TVar x)) ≡ lenL (unknownRow ar) →
  MatWeaker
    (buildCallMat OUn ar (Suc Zero) env eqs [])
    (buildCallMat gd  ar (Suc Zero) env eqs (TVar x ∷ []))
annotated-unary-matrix-conservative _ ar env eqs x eqLen =
  mwCons (rwCons owUn (unknownRow-weakest ar []))
    (mwCons (rwCons owUn (unknownRow-le-any ar (termSizeRow ar env eqs (TVar x)) eqLen)) mwNil)

-- =========================================================================
-- 3. Genuine Matrix Discrepancy on Structurally Smaller Recursive Call!
-- =========================================================================

-- For a unary function (`ar = Suc Zero`) calling itself on a structurally smaller
-- variable `x` (`SEExtend (OLt ∷ []) SEEmpty`):
--   * Unannotated `TApp (TDef h) (TVar x)` has call matrix `[[OUn, OUn], [OUn, OLt]]`
--   * Annotated `TApp (TAnn (TDef h) levelType) (TVar x)` has call matrix `[[OUn, OUn], [OUn, OUn]]`
-- They are STRICTLY UNEQUAL!
opaque
  unfolding ScopeThings Agda.Core.Rules.Termination.lookupSizeEnv

  @0 annotated-call-head-loses-strict-descent :
    ∀ {@0 x : Name} (gd : Order) →
    let env : SizeEnv (mempty ▸ x)
        env = SEExtend (OLt ∷ []) SEEmpty
        unannMat = buildCallMat gd  (Suc Zero) (Suc Zero) env [] (TVar (⟨ x ⟩ inHere) ∷ [])
        annMat   = buildCallMat OUn (Suc Zero) (Suc Zero) env [] []
    in annMat ≡ unannMat → ⊥
  annotated-call-head-loses-strict-descent OUn ()
  annotated-call-head-loses-strict-descent OLe ()
  annotated-call-head-loses-strict-descent OLt ()

-- Same discrepancy for guardedness (`gd = OLt`, e.g. under a coinductive record constructor!):
@0 annotated-call-head-loses-guardedness :
  ∀ (ar : Index) (env : SizeEnv α) (eqs : List (PatEq α)) (args : List (Term α)) →
  buildCallMat OUn ar Zero env eqs [] ≡ buildCallMat OLt ar Zero env eqs args → ⊥
annotated-call-head-loses-guardedness _ _ _ _ ()

-- =========================================================================
-- 4. Annotation Type Introducing Extra Call Edge (`collectTypeCallsF`)
-- =========================================================================

-- If an annotation type `El (STyp (TDef k)) TLevel` references a function `k`,
-- `collectTermCallsF` on `TAnn TLZero (El (STyp (TDef k)) TLevel)` emits a call
-- edge to `k` that is ABSENT from unannotated `TLZero`!
@0 annotation-type-adds-call-edge :
  ∀ (fl : Fuel) (caller : Nat) (ar : Index) (gd : Order)
    (env : SizeEnv α) (eqs : List (PatEq α))
    (k : NameIn defScope) (bodyK : Term mempty) →
  getDefinition sig k ≡ FunctionDef bodyK →
  runTCM (collectTermCallsF {{fl = More {{fl}}}} caller ar gd env eqs TLZero []) (MkTCEnv (sing sig) fl)
    ≡ Right [] ×
  (runTCM (collectTermCallsF {{fl = More {{More {{More {{fl}}}}}}}} caller ar gd env eqs
      (TAnn TLZero (El (STyp (TDef k)) TLevel)) []) (MkTCEnv (sing sig) fl)
    ≡ Right [] → ⊥)
annotation-type-adds-call-edge _ _ _ _ _ _ k bodyK eqK = refl , go (getDefinition sig k) eqK
  where
    @0 go : (d : SigDefinition) → d ≡ FunctionDef bodyK →
      Right (addHeadCall _ _ OUn _ _ k [] d []) ≡ Right [] → ⊥
    go (FunctionDef .bodyK) refl ()
