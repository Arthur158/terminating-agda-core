{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.BranchingRankAudit
open import Agda.Core.Metatheory.SizeDomain using (Access; pullback)
open import Agda.Core.Metatheory.GraphWidths using (sized?)
open import Agda.Core.Metatheory.ReachableIndices as RI using ()
import Agda.Core.Metatheory.StoredCalls as Stored
import Agda.Core.Metatheory.SelectedCalls as Selected
import Agda.Core.Metatheory.ClosedCalls as CC
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvalC; EvCCaseBranch; EvCDefSome; EvCDataCon; EvCLam; EvCLZero)
import Agda.Core.Metatheory.InvocationAudit as Inv
open import Agda.Core.Metatheory.ConversionSubst using (lookupBranch-subst-just)
import Agda.Core.Metatheory.GlobalLevels as GL
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
import Agda.Core.Metatheory.SignatureTermination as ST

module Agda.Core.Metatheory.SignatureTerminationAudit where

private
  instance
    @0 ig : Globals
    ig = audit-globals

module @0 R = ST.Run audit-raw {{sig}} (B.domain branch-wf) (λ _ → suc zero) measure

-- Use the graph inside the full signature certificate. This proof
-- supplies neither a tracked coordinate nor a block length.
@0 stored : List CallEdge
stored = R.graph (R.certificate checked)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig checked RI.Computational RI.read-index
  @0 accepted : SC.Scoped.checkRawSignature audit-raw (fuel 32) ≡ Right (sig , checked)
  accepted = refl

  @0 widths : sized? stored ≡ True
  widths = refl

  @0 present : (o : Order) → Set
  present o = edgeInBool (MkCallEdge 1 (Suc (Suc Zero)) 1 (matrix o)) stored ≡ True

  @0 step-in : present OUn
  step-in = refl

  @0 limit-in : present OLe
  limit-in = refl

open module @0 Paths = Stored audit-raw using (arm; under-lambda; under-suc)
module @0 C = Stored.Read audit-raw {{sig}}
@0 closed-scope : Scope Name
closed-scope = mempty

module @0 I = CC.Calls.Interpret audit-raw {{sig}} (B.domain branch-wf)
  (λ _ → suc zero) measure term Seen
module @0 V = Selected.Select audit-raw {{sig}} {stored} {1} {one}

@0 Output : Set
Output = Σ[ t ∈ Term closed-scope ] V.Closed t

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig checked RI.Computational RI.read-index
    SC.listToScope extScope extendSizeEnvR GL.lookup-calls sizes fvar sel locals one
    Tree stepC lim lookupSizeEnv instantiateBranch child grow numeral root depth
    run runTree lookupBranch-subst-just step-tree limit leafC leaf-tree

  -- Follow the certificate for run through its peeled lambda and case.
  -- The only path needed here is the empty path to the peeled body.
  @0 run-name : NameIn (Globals.defScope audit-globals)
  run-name = ⟨ "run" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 run-entry : DefCallsCovered stored run-name
  run-entry = C.entry (R.certificate checked) run-name

  @0 path : List (Stored.Step audit-raw) → Either String (C.Focus stored 1 one)
  path steps = maybe (Left "absent") Right (C.locate run-entry steps)

  @0 node : C.Focus stored 1 one
  node = extract (path []) tt

  @0 run-case : V.Case node
  run-case = extract (maybe (Left "case expected") Right (V.inspect node)) tt

  -- The base case returns a lambda. No successor exists under it.
  @0 observed : Term closed-scope → Set
  observed t = Σ[ z ∈ Term closed-scope ] V.Visit (V.Case.table run-case) (SNil ▹ "x" ↦ t) t z

  @0 leaf-visit : observed (child zero)
  leaf-visit = _ , V.Case.follow run-case (SNil ▹ "x" ↦ child zero)
    (EvCCaseBranch {c = leafC} grow-zero refl EvCLam)

  @0 leaf-position : Nat
  leaf-position = V.Hit.position (V.Visit.selected (snd leaf-visit))

  @0 leaf-misses : path
    (arm leaf-position ∷ under-lambda ∷ under-suc ∷ []) ≡ Left "absent"
  leaf-misses = refl

  -- A recursive arm needs only a scrutinee evaluation and branch lookup.
  @0 entered : Term closed-scope → Set
  entered t = Σ[ z ∈ Term closed-scope ] V.Entry (V.Case.table run-case) (SNil ▹ "x" ↦ t) t z

  @0 step-entry : ∀ n → entered (child (suc n))
  step-entry n = _ , V.enter (V.Case.table run-case) (SNil ▹ "x" ↦ child (suc n))
    stepC (grow-next n) refl

  @0 limit-entry : entered root
  limit-entry = _ , V.enter (V.Case.table run-case) (SNil ▹ "x" ↦ root)
    lim (EvCDefSome refl EvCDataCon) refl

  -- Follow each selected lambda with its actual selector. The step arm
  -- returns a level successor, whose argument is a deeper observation.
  @0 leaf-result : Nat → Output
  leaf-result m =
    let body = V.branch-body (V.Visit.entry (snd leaf-visit))
        app = extract (maybe (Left "lambda expected") Right (V.apply-body body (numeral m))) tt
    in V.Applied.target app , V.Applied.after app

  @0 step-result : Nat → Nat → Output
  step-result n m =
    let body = V.branch-body (snd (step-entry n))
        app = extract (maybe (Left "lambda expected") Right (V.apply-body body (numeral m))) tt
        obs = extract (maybe (Left "successor expected") Right (V.observe-suc (V.Applied.after app))) tt
    in V.Successor.argument obs , V.Successor.inside obs

  @0 limit-result : Nat → Output
  limit-result n =
    let body = V.branch-body (snd limit-entry)
        app = extract (maybe (Left "lambda expected") Right (V.apply-body body (numeral n))) tt
    in V.Applied.target app , V.Applied.after app

  -- Report only direct calls at the selected observation point.
  @0 direct-target : Output → Maybe (Term closed-scope)
  direct-target (t , V.close (TCFunCall _ _ _ _ _ _ _) _ _) = Just t
  direct-target _ = Nothing

  @0 next-term : Invocation → Maybe (Term closed-scope)
  next-term (Nothing , n) = direct-target (limit-result n)
  next-term (Just zero , m) = direct-target (leaf-result m)
  next-term (Just (suc n) , m) = direct-target (step-result n m)

  @0 returns-zero : Output → Set
  returns-zero o = EvalC (fst o) TLZero

  @0 leaf-zero : ∀ m → returns-zero (leaf-result m)
  leaf-zero m = EvCLZero

  @0 step-target : ∀ n m → next-term (Just (suc n) , m) ≡ Just (term (Just n , m))
  step-target n m = refl

  @0 limit-target : ∀ n → next-term (Nothing , n) ≡ Just (term (Just n , n))
  limit-target n = refl

  @0 stopped : ∀ m → next-term (Just zero , m) ≡ Nothing
  stopped m = refl

  -- State observations are independent of the call site. Only the tree
  -- has a matrix row. The selector still occurs in the exact target above.
  @0 ready : ∀ x → I.Ready x
  ready (Nothing , n) = refl , (top-tree , tt)
  ready (Just n , m) = refl , (finite n , tt)

  @0 simulated : ∀ x y → Call x y → R.G.Related stored x y
  simulated _ _ (peel n m) = E.connect (snd (step-result n m)) refl (ready (Just n , m))
    (I.Local.direct (step-env n m) tt (tt , tt))
    where
      module @0 E = I.Edge stored (Just (suc n) , m) (Just n , m) one
  simulated _ _ (select n) = E.connect (snd (limit-result n)) refl (ready (Just n , n))
    (I.Local.direct (limit-env n) (Left refl)
      ((tt , λ where [] _ (finite-tree u) → selected u) , tt))
    where
      module @0 E = I.Edge stored (Nothing , n) (Just n , n) one

module @0 Trace = Inv.Trace next-term limit-target step-target stopped

@0 target-accessible : ∀ x → Access Trace.Follows x
target-accessible = R.from-raw (fuel 32) checked accepted Trace.Follows
  (λ x y eq → simulated x y (Trace.sound x y eq))

@0 accessible : ∀ x → Access Call x
accessible x = pullback (λ y → y) Trace.complete x (target-accessible x)

-- Execute using only the accessibility proof obtained from the full
-- signature and its stored coverage, for arbitrary inputs and selectors.
@0 stored-exact : ∀ x → Exact (term x) (answer x)
stored-exact x = execute x (accessible x)

@0 stored-root : ∀ n → Exact (run root n) n
stored-root n = stored-exact (Nothing , n)
