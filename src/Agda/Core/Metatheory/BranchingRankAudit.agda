{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Termination using
  (PatEq; MkPatEq; TermCallsCovered; extendSizeEnvR; SizeEnv; SEEmpty; SEExtend;
   unitRow; unknownRow; descRow; lookupSizeEnv; OLt; OLe; OUn; Order;
   CallEdge; CallMat; MkCallEdge; edgeInBool; appStrictOrder; descOrder)
open import Agda.Core.Checkers.Termination using (checkTermCallsF)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.CallAccessibility using (Access; enter)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CoreMetatheory using (≤ℕ-irrefl-suc; SatOrd; module Measures)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (_≤ℕ_; z≤n; s≤s; ≤ℕ-trans)
open import Agda.Core.Metatheory.SizeDomain using (module Paths)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCDefSome; EvCLam; EvCAppBeta; EvCCaseBranch; EvCDataCon; EvCLZero; EvCLSuc)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
import Agda.Core.Metatheory.MeasuredArguments as MA
import Agda.Core.Metatheory.MeasuredCalls as MC
import Agda.Core.Metatheory.NumericLevels as Numeric
import Agda.Core.Metatheory.TypedPredicativity as Typed
import Agda.Core.Metatheory.ReachableIndices as RI

module Agda.Core.Metatheory.BranchingRankAudit where

-- A tree with one branch for every natural number. Its nth child is a
-- chain of n steps. The recursive consumer selects its child under a lambda.
private
  set0 = RSTyp RLZero
  nat = REl set0 (RData 0 [] [])
  tree = REl set0 (RData 1 [] [])
  lev = REl set0 RLevel
  arr : RawType → RawType → RawType
  arr a b = REl set0 (RPi QOmega a b)
  rs = MkRawSignature
    (MkRawDefEntry "grow" QOmega (arr nat tree)
       (RFunctionDef (RLam (RCase 0 (RVar 0)
         (RBBranch 0 (RDataCon 1 0 []) ∷
          RBBranch 1 (RDataCon 1 1 (RApp (RDef 0) (RVar 0) ∷ [])) ∷ []) tree))) ∷
     MkRawDefEntry "run" QOmega (arr tree (arr nat lev))
       (RFunctionDef (RLam (RCase 1 (RVar 0)
         (RBBranch 0 (RLam RLZero) ∷
          RBBranch 1 (RLam (RLSuc (RApp (RApp (RDef 1) (RVar 1)) (RVar 0)))) ∷
          RBBranch 2 (RLam (RApp (RApp (RDef 1) (RApp (RVar 1) (RVar 0))) (RVar 0))) ∷ [])
         (arr nat lev)))) ∷
     MkRawDefEntry "root" QOmega tree (RFunctionDef (RDataCon 1 2 (RDef 0 ∷ []))) ∷ [])
    (MkRawDataEntry "N" set0 [] []
      (MkRawConEntry "z" [] [] ∷ MkRawConEntry "s" ((QOmega , nat) ∷ []) [] ∷ []) ∷
     MkRawDataEntry "Tree" set0 [] []
      (MkRawConEntry "leaf" [] [] ∷ MkRawConEntry "step" ((QOmega , tree) ∷ []) [] ∷
       MkRawConEntry "lim" ((QOmega , arr nat tree) ∷ []) [] ∷ []) ∷ []) []
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

  @0 empty-scope : Scope Name
  empty-scope = mempty

@0 audit-raw : RawSignature
audit-raw = rs

@0 audit-globals : Globals
audit-globals = ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings RI.Computational RI.read-index
  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 32)) tt)

  @0 N Tree : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)
  Tree = ⟨ "Tree" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 z s : NameDataCon N
  z = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  s = ⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

  @0 stepC lim : NameDataCon Tree
  stepC = ⟨ "step" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  lim = ⟨ "lim" ⟩ (Suc (Suc Zero) ⟨ IsSucR (IsSucR (IsZeroR refl)) ⟩)

  @0 grow root : Term mempty
  grow = TDef (⟨ "grow" ⟩ (Zero ⟨ IsZero refl ⟩))
  root = TDef (⟨ "root" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩))

  @0 numeral : Nat → Term mempty
  numeral zero = TDataCon {d = N} z TSNil
  numeral (suc n) = TDataCon {d = N} s (TSCons (numeral n) TSNil)

  @0 child : Nat → Term mempty
  child n = TApp grow (numeral n)

  @0 step-tree : Term mempty → Term mempty
  step-tree t = TDataCon {d = Tree} stepC (TSCons t TSNil)

  @0 limit : Term mempty → Term mempty
  limit f = TDataCon {d = Tree} lim (TSCons f TSNil)

  @0 root-head : ReducesTo CtxEmpty root (limit grow)
  root-head = ⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)

  @0 closed : ∀ {@0 α : Scope Name} (p : empty-scope ⊆ α) (θ : Subst α empty-scope) (k : Nat) →
    substTerm θ (weakenTerm p (numeral k)) ≡ numeral k
  closed p θ zero = refl
  closed {α} p θ (suc k) = cong (λ t → TDataCon {d = N} s (TSCons t TSNil)) (closed {α} p θ k)

  @0 child-head : ∀ n → ReducesTo CtxEmpty (child (suc n)) (step-tree (child n))
  child-head n = ⟨ sing sig ⟩ (fuel 14 ⟨ cong (λ t → Just (step-tree (TApp grow t)))
    (closed {α = empty-scope ▸ "x"} (subBindDrop subRefl)
      (envToSubst (singScope CtxEmpty) (EnvCons EnvNil "x" (numeral (suc n)))) n) ⟩)

  @0 treeTy natTy : Type mempty
  treeTy = El levelSort (TData Tree TSNil TSNil)
  natTy = El levelSort (TData N TSNil TSNil)

  @0 num-ok : ∀ n → CtxEmpty ⊢ numeral n ∶ natTy
  num-ok zero = TyDataCon {pars = TSNil} TyNil
  num-ok (suc n) = TyDataCon {pars = TSNil} (TyCons (num-ok n) TyNil)

  @0 root-ok : CtxEmpty ⊢ root ∶ treeTy
  root-ok = TyDef

  @0 child-ok : ∀ n → CtxEmpty ⊢ child n ∶ treeTy
  child-ok n = TyApp TyDef (num-ok n)

  @0 runTree : Term mempty
  runTree = TDef (⟨ "run" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩))

  @0 level-ok : ∀ n → CtxEmpty ⊢ TApp (TApp runTree root) (numeral n) ∶ levelType
  level-ok n = TyApp (TyApp TyDef root-ok) (num-ok n)

  -- The step branch uses a constructor field directly. The limit branch
  -- applies a function field to an arbitrary natural number.
  @0 direct-order : descOrder OLe ≡ OLt
  direct-order = refl

  @0 applied-order : appStrictOrder (descOrder OLe) ≡ OLt
  applied-order = refl

  -- A uniform interpretation of these two strict inequalities in SatOrd
  -- would bound every finite chain by the rank of one fixed root.
  @0 no-uniform-rank : (size : Term mempty → Nat)
    → (∀ t u → CtxEmpty ⊢ t ∶ treeTy → ReducesTo CtxEmpty t (step-tree u) → CtxEmpty ⊢ u ∶ treeTy
        → SatOrd (descOrder OLe) (size u) (size t))
    → (∀ t f n → CtxEmpty ⊢ t ∶ treeTy → ReducesTo CtxEmpty t (limit f)
        → CtxEmpty ⊢ TApp f (numeral n) ∶ treeTy
        → SatOrd (appStrictOrder (descOrder OLe)) (size (TApp f (numeral n))) (size t))
    → ⊥
  no-uniform-rank size smaller branch =
    ≤ℕ-irrefl-suc (≤ℕ-trans (s≤s (lower (size root))) (branch root grow (size root) root-ok root-head (child-ok (size root))))
    where
      lower : ∀ n → n ≤ℕ size (child n)
      lower zero = z≤n
      lower (suc n) = ≤ℕ-trans (s≤s (lower n))
        (smaller (child (suc n)) (child n) (child-ok (suc n)) (child-head n) (child-ok n))

  @0 leafC : NameDataCon Tree
  leafC = ⟨ "leaf" ⟩ (Zero ⟨ IsZeroR refl ⟩)

  @0 leaf-tree : Term mempty
  leaf-tree = TDataCon {d = Tree} leafC TSNil

  @0 grow-zero : EvalC (child zero) leaf-tree
  grow-zero = EvCAppBeta (EvCDefSome refl EvCLam) (EvCCaseBranch EvCDataCon refl EvCDataCon)

  @0 grow-next : ∀ n → EvalC (child (suc n)) (step-tree (child n))
  grow-next n = EvCAppBeta (EvCDefSome refl EvCLam) (EvCCaseBranch EvCDataCon refl EvCDataCon)

  @0 run : Term mempty → Nat → Term mempty
  run t n = TApp (TApp runTree t) (numeral n)

  @0 run-zero : ∀ m → EvalC (run (child zero) m) TLZero
  run-zero m = EvCAppBeta (EvCAppBeta (EvCDefSome refl EvCLam)
    (EvCCaseBranch grow-zero refl EvCLam)) EvCLZero

  @0 run-next : ∀ n m → EvalC (run (child (suc n)) m) (TLSuc (run (child n) m))
  run-next n m = EvCAppBeta (EvCAppBeta (EvCDefSome refl EvCLam)
    (EvCCaseBranch (grow-next n) refl EvCLam))
      (transport (λ t → EvalC (TLSuc (run (TApp grow t) m)) (TLSuc (run (child n) m)))
        (sym (closed {α = empty-scope ▸ "x"} (subBindDrop subRefl) (SNil ▹ "x" ↦ numeral m) n)) EvCLSuc)

  @0 run-root : ∀ n {v} → EvalC (run (child n) n) v → EvalC (run root n) v
  run-root n e = EvCAppBeta (EvCAppBeta (EvCDefSome refl EvCLam)
    (EvCCaseBranch (EvCDefSome refl EvCDataCon) refl EvCLam)) e

-- Accessibility permits an unbounded choice followed by finite descent.
data BranchStep : Maybe Nat → Maybe Nat → Set where
  choose : ∀ n → BranchStep Nothing (Just n)
  descend : ∀ n → BranchStep (Just (suc n)) (Just n)

@0 finite-branch : ∀ n → Access BranchStep (Just n)
finite-branch zero = enter λ _ ()
finite-branch (suc n) = enter λ where
  _ (descend .n) → finite-branch n

@0 accessible-root : Access BranchStep Nothing
accessible-root = enter λ where
  _ (choose n) → finite-branch n

@0 branch-wf : ∀ x → Access BranchStep x
branch-wf Nothing = accessible-root
branch-wf (Just n) = finite-branch n

module B = Paths BranchStep
module M = Measures {{ig}} {{sig}} (B.domain branch-wf)

-- The first coordinate is the guard. The second tracks the tree.
-- Its rank depends only on the tree, even before a branch is chosen.
@0 vector : Maybe Nat → M.VecVal
vector t Zero = Just zero
vector t (Suc _) = t

@0 matrix : Order → CallMat
matrix guard = (guard ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ []

module A = MA (B.domain branch-wf)

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig lookupSizeEnv grow root child numeral
  -- Read the number of successors in the selector of grow.
  @0 depth : Term mempty → Nat
  @0 fields-depth : ∀ {@0 r} → TermS mempty r → Nat
  depth (TDataCon _ args) = fields-depth args
  depth (TAnn t _) = depth t
  depth _ = zero
  fields-depth TSNil = zero
  fields-depth (TSCons t _) = suc (depth t)

  @0 count : ∀ n → depth (numeral n) ≡ n
  count zero = refl
  count (suc n) = cong suc (count n)

data Seen : Term mempty → List (Term mempty) → Maybe Nat → Set where
  top-tree : Seen root [] Nothing
  finite-tree : ∀ u → Seen (TApp grow u) [] (Just (depth u))
  selected : ∀ u → Seen grow (u ∷ []) (Just (depth u))

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig lookupSizeEnv grow root child numeral depth extScope extendSizeEnvR
  @0 finite : ∀ n → Seen (child n) [] (Just n)
  finite n = transport (λ k → Seen (child n) [] (Just k)) (count n) (finite-tree (numeral n))

  module O = A.Observe Seen

  @0 one : Index
  one = Suc Zero

  -- Match the checker-generated names for tree, field and selector.
  @0 locals : Scope Name
  locals = empty-scope ▸ "x" ▸ "f" ▸ "x"

  @0 sizes : SizeEnv locals
  sizes = SEExtend {x = "x"} (unknownRow one)
    (SEExtend {x = "f"} (descRow (unitRow Zero one)) (SEExtend {x = "x"} (unitRow Zero one) SEEmpty))

  @0 instantiateBranch : Term mempty → Term mempty → Nat → Subst locals mempty
  instantiateBranch tree f n = ((SNil ▹ "x" ↦ tree) ▹ "f" ↦ f) ▹ "x" ↦ numeral n

  @0 fvar sel : NameIn locals
  fvar = ⟨ "f" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  sel = ⟨ "x" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 child-size : ∀ n b → Seen (child n) [] b → b ≡ Just n
  child-size n _ (finite-tree _) = cong Just (count n)

  @0 open-branch : ∀ (t f : Term mempty) m a →
    (∀ b → Seen t [] b → b ≡ a) → Seen t [] a →
    (∀ xs b → Seen f xs b → B.Below b a) →
    O.Env (vector a) sizes (instantiateBranch t f m)
  open-branch t f m a same parent smaller =
    O.extend (P.branch (TVar (⟨ "x" ⟩ inHere))
      (sing (Erased "f" ∷ [])) (TSCons f TSNil)
      (O.extend O.empty (O.input Zero one same)) tt parent (smaller , tt))
      (O.untracked one)
    where
      module P = O.InScope one (SEExtend {x = "x"} (unitRow Zero one) SEEmpty) []
        (SNil ▹ "x" ↦ t) (vector a)

  @0 step-env : ∀ n m → O.Env (vector (Just (suc n))) sizes (instantiateBranch (child (suc n)) (child n) m)
  step-env n m = open-branch (child (suc n)) (child n) m (Just (suc n))
    (child-size (suc n)) (finite (suc n)) λ where
      [] _ (finite-tree _) → transport (λ k → B.Below (Just k) (Just (suc n)))
        (sym (count n)) (B.edge (descend n))

  @0 limit-env : ∀ n → O.Env (vector Nothing) sizes (instantiateBranch root grow n)
  limit-env n = open-branch root grow n Nothing (λ where _ top-tree → refl) top-tree λ where
    _ _ (selected _) → B.edge (choose _)

  -- The standalone comparison ignores the selector. The proof of calls
  -- below checks the actual selector m for every invocation.
  @0 sat-step : ∀ n → M.SatMat (matrix OUn) (vector (Just n)) (vector (Just (suc n)))
  sat-step n = S.matrix-sound {w = vector (Just n)} OUn {n = one} {args = TVar fvar ∷ TVar sel ∷ []}
    (step-env n zero) tt (S.arg tt (finite n) S.done)
    where module S = O.InScope one sizes [] (instantiateBranch (child (suc n)) (child n) zero) (vector (Just (suc n)))

  @0 sat-limit : ∀ n → M.SatMat (matrix OLe) (vector (Just n)) (vector Nothing)
  sat-limit n = S.matrix-sound {w = vector (Just n)} OLe {n = one} {args = TApp (TVar fvar) (TVar sel) ∷ TVar sel ∷ []}
    (limit-env n) (Left refl)
    (S.arg (tt , λ where [] _ (finite-tree u) → selected u) (finite n) S.done)
    where module S = O.InScope one sizes [] (instantiateBranch root grow n) (vector Nothing)

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig
  -- Check membership in the actual direct graph before transitive closure.
  @0 collected : Either String (List CallEdge)
  collected = collectAllDefCalls sig (fuel 32) singDefScope id []

  @0 graph : List CallEdge
  graph = extract collected tt

  @0 emitted : Order → Set
  emitted o = edgeInBool (MkCallEdge (suc zero) (Suc (Suc Zero)) (suc zero) (matrix o)) graph ≡ True

  @0 step-present : emitted OUn
  step-present = refl

  @0 limit-present : emitted OLe
  limit-present = refl

-- Keep the branch selector in the execution state. The size of the tree
-- is independent of it. At a limit the selector determines the next tree.
Invocation : Set
Invocation = Maybe Nat × Nat

data Call : Invocation → Invocation → Set where
  select : ∀ n → Call (Nothing , n) (Just n , n)
  peel : ∀ n m → Call (Just (suc n) , m) (Just n , m)

@0 measure : Invocation → M.VecVal
measure x = vector (fst x)

module Tracked = MC (B.domain branch-wf)
module Execution = Tracked.Execution Call graph (λ _ → suc zero) (λ _ → Suc Zero) measure

module Checked = O.Checked Call graph (λ _ → suc zero) (λ _ → Suc Zero) measure

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig graph collected sizes fvar sel locals one
    Tree stepC lim lookupSizeEnv instantiateBranch child grow numeral root depth

  @0 equations : NameDataCon Tree → List (PatEq locals)
  equations c = MkPatEq Tree c (fvar ∷ [])
    (⟨ "x" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) ∷ []

  @0 recur : Term locals → Term locals
  recur u = TApp (TApp (TDef (⟨ "run" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩))) u) (TVar sel)

  -- Replay the two open recursive calls against the graph collected from
  -- the checked signature, with the branch equation under the selector.
  @0 cover : ∀ gd c u → Either String
    (TermCallsCovered graph 1 one gd sizes (equations c) (recur u))
  cover gd c u = runTCM
    (checkTermCallsF {{fl = fuel 12}} graph 1 one gd sizes (equations c) (recur u))
    (MkTCEnv (sing sig) (fuel 12))

  @0 calls : ∀ x y → Call x y → Execution.Realizes x y
  calls _ _ (peel n m) = P.realize (extract (cover OUn stepC (TVar fvar)) tt)
    (step-env n m) tt (P.direct refl (Tracked.skip (Tracked.at refl))
      (P.S.arg tt (finite n) P.S.done))
    where
      module P = Checked.At (Just (suc n) , m) (Just n , m) one OUn sizes (equations stepC)
        (instantiateBranch (child (suc n)) (child n) m)
  calls _ _ (select n) = P.realize (extract (cover OLe lim (TApp (TVar fvar) (TVar sel))) tt)
    (limit-env n) (Left refl) (P.direct refl (Tracked.skip (Tracked.at refl))
      (P.S.arg (tt , λ where [] _ (finite-tree u) → selected u) (finite n) P.S.done))
    where
      module P = Checked.At (Nothing , n) (Just n , n) one OLe sizes (equations lim)
        (instantiateBranch root grow n)

@0 via-matrix : ∀ x → Access Call x
via-matrix = Execution.accessible calls

@0 term : Invocation → Term mempty
term (Nothing , n) = run root n
term (Just n , m) = run (child n) m

@0 answer : Invocation → Nat
answer (Nothing , n) = n
answer (Just n , m) = n

data Exact : Term mempty → Nat → Set where
  done : ∀ {t} → EvalC t TLZero → Exact t zero
  tick : ∀ {t u n} → EvalC t (TLSuc u) → Exact u n → Exact t (suc n)

@0 at-root : ∀ n → Exact (run (child n) n) n → Exact (run root n) n
at-root _ (done e) = done (run-root _ e)
at-root _ (tick e p) = tick (run-root _ e) p

-- Recursion is on accessibility obtained from the matrix interpretation.
@0 execute : ∀ x → Access Call x → Exact (term x) (answer x)
execute (Nothing , n) (enter rec) = at-root n (execute _ (rec _ (select n)))
execute (Just zero , m) _ = done (run-zero m)
execute (Just (suc n) , m) (enter rec) = tick (run-next n m) (execute _ (rec _ (peel n m)))

@0 computes : ∀ n → Exact (run root n) n
computes n = execute (Nothing , n) (via-matrix _)

@0 numeric : ∀ {t n} → Exact t n → Numeric.Numeric CtxEmpty t
numeric (done e) = Numeric.base (evalC-reduces e)
numeric (tick e p) = Numeric.rise (evalC-reduces e) (numeric p)

@0 height : ∀ {t n} (p : Exact t n) → Numeric.height (numeric p) ≡ Typed.index n
height (done _) = refl
height (tick _ p) = cong Suc (height p)

@0 no-cycle : ∀ n → CtxEmpty ⊢ TLSuc (run root n) +[ Zero ]≤ˡ run root n → ⊥
no-cycle n = Numeric.no-cycle (numeric (computes n))

@0 predicative : ∀ n → CtxEmpty ⊢ TSort (STyp (run root n)) ∶ sortType (STyp (run root n)) → ⊥
predicative n = Typed.no-self (STyp (run root n)) (Typed.numeric (numeric (computes n)))

-- For every branch, recover the full path of recursive run calls from
-- the direct graph, including the first selection and all subsequent steps.
@0 to-leaf : ∀ n k → Execution.Segment (Nothing , n) (Just k , n)
  → Execution.Segment (Nothing , n) (Just zero , n)
to-leaf n zero path = path
to-leaf n (suc k) path = to-leaf n k
  (Execution.append path (Execution.single (calls _ _ (peel k n))))

@0 full-path : ∀ n → Execution.Segment (Nothing , n) (Just zero , n)
full-path n = to-leaf n n (Execution.single (calls _ _ (select n)))

@0 full-descent : ∀ n → M.SatMat (Execution.Segment.matrix (full-path n))
  (vector (Just zero)) (vector Nothing)
full-descent n = Execution.endpoints (full-path n)
