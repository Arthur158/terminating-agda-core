{-# OPTIONS --erasure #-}

-- | Part VI of C06: Indexed Branch Refinement Completeness.
--
-- Connects `StructuralIndexUnification` and `IndexPlanDiscovery` directly to
-- the production dependent case checker (`EliminationCompleteness.BranchOK`
-- via `NeutralCompleteness.Split`), eliminating the need to supply
-- `UnifyEventuallySolved` or hand-assembled `RSwapSeq` / `V.Plan` witnesses.
--
-- Key combinators:
--   1. `branch-structural-solved`: `StructuralSolvedProblem → Checks → BranchOK`
--   2. `branch-structural-absurd`: `StructuralConflictProblem → BranchOK (BAbsurd)`
--   3. `branch-discovered-solved`: `DiscoveredPlan (SO_Solved) → Checks → BranchOK`
--   4. `branch-discovered-absurd`: `DiscoveredPlan (SO_Conflict) → BranchOK (BAbsurd)`
--   5. `branch-auto-solved` / `branch-auto-absurd`: one-line automatic branch
--      refinement driven by `discoverIndexPlan`!
--   6. `branch-nonIndexed-var`: non-indexed branch wrapper.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.TypeCheck using (isEmptyTermS)
open import Agda.Core.Metatheory.DependentCompleteness using (Checks)
import Agda.Core.Metatheory.EliminationCompleteness as EC
import Agda.Core.Metatheory.NeutralCompleteness as NC
open import Agda.Core.Metatheory.StructuralIndexUnification
open import Agda.Core.Metatheory.IndexPlanDiscovery

module Agda.Core.Metatheory.IndexedBranchRefinement
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x : Name
  @0 α β : Scope Name

------------------------------------------------------------------------
-- 1. Structural Branch Refinement Combinators

-- | Non-indexed parameterized branch on a neutral variable scrutinee.
@0 branch-nonIndexed-var :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {rhs : Term (α ◂▸ dataFieldScope c)}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {y : NameIn α} {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
  ReducesTo Γ u (TVar y) →
  isEmptyTermS ixs ≡ True →
  (let con  = sigCons sig d c
       r    = sing (dataFieldScope c)
       Δ    = branchCtx Γ con ps
       goal = branchReturnType Γ c con r ps rt) →
  Checks (sing sig) Δ rhs goal →
  EC.BranchOK (sing sig) Γ (BBranch (sing c) (sing (dataFieldScope c)) rhs) ps ixs u rt
branch-nonIndexed-var = NC.Split.unindexed

-- | Indexed `BBranch` completeness from a `StructuralSolvedProblem`.
@0 branch-structural-solved :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {rhs : Term (α ◂▸ dataFieldScope c)}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {y : NameIn α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {Θ : Context β} {σ : (α ◂▸ dataFieldScope c) ⇒ β} →
  ReducesTo Γ u (TVar y) →
  isEmptyTermS ixs ≡ False →
  (let dt   = sigData sig d
       con  = sigCons sig d c
       r    = sing (dataFieldScope c)
       Δ    = branchCtx Γ con ps
       eqs  = branchIndexEq Γ dt con r ps ixs
       goal = branchReturnType Γ c con r ps rt) →
  StructuralSolvedProblem Δ eqs Θ σ →
  Checks (sing sig) Θ (subst σ rhs) (subst σ goal) →
  EC.BranchOK (sing sig) Γ (BBranch (sing c) (sing (dataFieldScope c)) rhs) ps ixs u rt
branch-structural-solved red neq plan body =
  NC.Split.solved red neq (structuralSolved-unify-complete plan) body

-- | Indexed impossible `BAbsurd` branch completeness from a `StructuralConflictProblem`.
@0 branch-structural-absurd :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {y : NameIn α} {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
  ReducesTo Γ u (TVar y) →
  (let dt  = sigData sig d
       con = sigCons sig d c
       r   = sing (dataFieldScope c)
       Δ   = branchCtx Γ con ps
       eqs = branchIndexEq Γ dt con r ps ixs) →
  StructuralConflictProblem Δ eqs →
  EC.BranchOK (sing sig) Γ (BAbsurd (sing c) (sing (dataFieldScope c))) ps ixs u rt
branch-structural-absurd red clash =
  NC.Split.index-clash red (structuralConflict-unify-complete clash)

------------------------------------------------------------------------
-- 2. Discovered-Plan Branch Refinement Combinators

-- | Indexed `BBranch` completeness directly from a `DiscoveredPlan` with `SO_Solved`.
@0 branch-discovered-solved :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {rhs : Term (α ◂▸ dataFieldScope c)}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {y : NameIn α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    (let dt   = sigData sig d
         con  = sigCons sig d c
         r    = sing (dataFieldScope c)
         Δ    = branchCtx Γ con ps
         eqs  = branchIndexEq Γ dt con r ps ixs
         goal = branchReturnType Γ c con r ps rt) →
  ReducesTo Γ u (TVar y) →
  isEmptyTermS ixs ≡ False →
  (dp : DiscoveredPlan Δ eqs) →
  dpOutcome dp ≡ SO_Solved →
  Checks (sing sig) (dpCtx dp) (subst (dpSubst dp) rhs) (subst (dpSubst dp) goal) →
  EC.BranchOK (sing sig) Γ (BBranch (sing c) (sing (dataFieldScope c)) rhs) ps ixs u rt
branch-discovered-solved red neq dp ok body =
  NC.Split.solved red neq (discovered-solved-complete dp ok) body

-- | Indexed impossible `BAbsurd` completeness directly from a `DiscoveredPlan` with `SO_Conflict`.
@0 branch-discovered-absurd :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {y : NameIn α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    (let dt  = sigData sig d
         con = sigCons sig d c
         r   = sing (dataFieldScope c)
         Δ   = branchCtx Γ con ps
         eqs = branchIndexEq Γ dt con r ps ixs) →
  ReducesTo Γ u (TVar y) →
  (dp : DiscoveredPlan Δ eqs) →
  dpOutcome dp ≡ SO_Conflict →
  EC.BranchOK (sing sig) Γ (BAbsurd (sing c) (sing (dataFieldScope c))) ps ixs u rt
branch-discovered-absurd red dp ok =
  NC.Split.index-clash red (discovered-conflict-complete dp ok)

------------------------------------------------------------------------
-- 3. Automatic One-Line Branch Combinators (`branch-auto-solved`, `branch-auto-absurd`)

@0 AutoBranchObligation :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    (rhs : Term (α ◂▸ dataFieldScope c))
    (ps : TermS α (dataParScope d)) (ixs : TermS α (dataIxScope d))
    (rt : Type (α ◂▸ dataIxScope d ▸ x))
    (let dt  = sigData sig d
         con = sigCons sig d c
         r   = sing (dataFieldScope c)
         Δ   = branchCtx Γ con ps
         eqs = branchIndexEq Γ dt con r ps ixs) →
    Maybe (DiscoveredPlan Δ eqs) → Set
AutoBranchObligation {Γ = Γ} {d = d} {c = c} rhs ps ixs rt (Just (mkDiscoveredPlan Θ σ SO_Solved _)) =
  let con  = sigCons sig d c
      r    = sing (dataFieldScope c)
      goal = branchReturnType Γ c con r ps rt
  in Checks (sing sig) Θ (subst σ rhs) (subst σ goal)
AutoBranchObligation _ _ _ _ _ = ⊥

@0 branch-auto-solved :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {rhs : Term (α ◂▸ dataFieldScope c)}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {y : NameIn α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    (let dt  = sigData sig d
         con = sigCons sig d c
         r   = sing (dataFieldScope c)
         Δ   = branchCtx Γ con ps
         eqs = branchIndexEq Γ dt con r ps ixs) →
  ReducesTo Γ u (TVar y) →
  isEmptyTermS ixs ≡ False →
  (m : Maybe (DiscoveredPlan Δ eqs)) →
  AutoBranchObligation {Γ = Γ} {d = d} {c = c} rhs ps ixs rt m →
  EC.BranchOK (sing sig) Γ (BBranch (sing c) (sing (dataFieldScope c)) rhs) ps ixs u rt
branch-auto-solved red neq (Just (mkDiscoveredPlan _ _ SO_Solved p)) body =
  branch-structural-solved red neq p body
branch-auto-solved _ _ (Just (mkDiscoveredPlan _ _ SO_Conflict _)) ()
branch-auto-solved _ _ (Just (mkDiscoveredPlan _ _ SO_Stuck _)) ()
branch-auto-solved _ _ Nothing ()

@0 AutoAbsurdObligation :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    (ps : TermS α (dataParScope d)) (ixs : TermS α (dataIxScope d))
    (let dt  = sigData sig d
         con = sigCons sig d c
         r   = sing (dataFieldScope c)
         Δ   = branchCtx Γ con ps
         eqs = branchIndexEq Γ dt con r ps ixs) →
    Maybe (DiscoveredPlan Δ eqs) → Set
AutoAbsurdObligation _ _ (Just (mkDiscoveredPlan _ _ SO_Conflict _)) = ⊤
AutoAbsurdObligation _ _ _ = ⊥

@0 branch-auto-absurd :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {y : NameIn α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    (let dt  = sigData sig d
         con = sigCons sig d c
         r   = sing (dataFieldScope c)
         Δ   = branchCtx Γ con ps
         eqs = branchIndexEq Γ dt con r ps ixs) →
  ReducesTo Γ u (TVar y) →
  (m : Maybe (DiscoveredPlan Δ eqs)) →
  AutoAbsurdObligation {Γ = Γ} {d = d} {c = c} ps ixs m →
  EC.BranchOK (sing sig) Γ (BAbsurd (sing c) (sing (dataFieldScope c))) ps ixs u rt
branch-auto-absurd red (Just (mkDiscoveredPlan _ _ SO_Conflict p)) tt =
  branch-structural-absurd red (_ , _ , _ , p)
branch-auto-absurd _ (Just (mkDiscoveredPlan _ _ SO_Solved _)) ()
branch-auto-absurd _ (Just (mkDiscoveredPlan _ _ SO_Stuck _)) ()
branch-auto-absurd _ Nothing ()

-- | Fuel-indexed wrappers so Agda unifies `Γ, d, c, ps, ixs` from the expected
-- `EC.BranchOK` type BEFORE reducing `discoverIndexPlan fuel Δ eqs`.
@0 branch-auto-solved-fuel :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {rhs : Term (α ◂▸ dataFieldScope c)}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {y : NameIn α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    (fuel : Nat)
    (let dt  = sigData sig d
         con = sigCons sig d c
         r   = sing (dataFieldScope c)
         Δ   = branchCtx Γ con ps
         eqs = branchIndexEq Γ dt con r ps ixs) →
  ReducesTo Γ u (TVar y) →
  isEmptyTermS ixs ≡ False →
  AutoBranchObligation {Γ = Γ} {d = d} {c = c} rhs ps ixs rt (discoverIndexPlan fuel Δ eqs) →
  EC.BranchOK (sing sig) Γ (BBranch (sing c) (sing (dataFieldScope c)) rhs) ps ixs u rt
branch-auto-solved-fuel fuel red neq body =
  branch-auto-solved red neq (discoverIndexPlan fuel _ _) body

@0 branch-auto-absurd-fuel :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {y : NameIn α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    (fuel : Nat)
    (let dt  = sigData sig d
         con = sigCons sig d c
         r   = sing (dataFieldScope c)
         Δ   = branchCtx Γ con ps
         eqs = branchIndexEq Γ dt con r ps ixs) →
  ReducesTo Γ u (TVar y) →
  AutoAbsurdObligation {Γ = Γ} {d = d} {c = c} ps ixs (discoverIndexPlan fuel Δ eqs) →
  EC.BranchOK (sing sig) Γ (BAbsurd (sing c) (sing (dataFieldScope c))) ps ixs u rt
branch-auto-absurd-fuel fuel red ok =
  branch-auto-absurd red (discoverIndexPlan fuel _ _) ok

------------------------------------------------------------------------
-- 4. Inductive (Injective!) Branch Wrappers for Bidirectional Elaboration
--
-- Because `EC.BranchOK` / `EC.BranchesOK` are transparent type synonyms,
-- Agda does not push `Γ, d, c, ps, ixs` into their arguments before checking.
-- Wrapping them in inductive datatypes makes `Γ, d, c, ps, ixs, rhs`
-- immediately available to `discoverIndexPlan fuel Δ eqs`!

data IndexedBranchOK (Γ : Context α) (d : NameData) (c : NameDataCon d)
    (ps : TermS α (dataParScope d)) (ixs : TermS α (dataIxScope d))
    (u : Term α) (rt : Type (α ◂▸ dataIxScope d ▸ x))
    : Branch α c → Set where
  ibAutoSolved :
    ∀ {rhs : Term (α ◂▸ dataFieldScope c)} {y : NameIn α}
      (fuel : Nat)
      (let dt  = sigData sig d
           con = sigCons sig d c
           r   = sing (dataFieldScope c)
           Δ   = branchCtx Γ con ps
           eqs = branchIndexEq Γ dt con r ps ixs) →
    ReducesTo Γ u (TVar y) →
    isEmptyTermS ixs ≡ False →
    AutoBranchObligation {Γ = Γ} {d = d} {c = c} rhs ps ixs rt (discoverIndexPlan fuel Δ eqs) →
    IndexedBranchOK Γ d c ps ixs u rt (BBranch (sing c) (sing (dataFieldScope c)) rhs)

  ibAutoAbsurd :
    ∀ {y : NameIn α}
      (fuel : Nat)
      (let dt  = sigData sig d
           con = sigCons sig d c
           r   = sing (dataFieldScope c)
           Δ   = branchCtx Γ con ps
           eqs = branchIndexEq Γ dt con r ps ixs) →
    ReducesTo Γ u (TVar y) →
    AutoAbsurdObligation {Γ = Γ} {d = d} {c = c} ps ixs (discoverIndexPlan fuel Δ eqs) →
    IndexedBranchOK Γ d c ps ixs u rt (BAbsurd (sing c) (sing (dataFieldScope c)))

  ibDirect :
    ∀ {b : Branch α c} →
    EC.BranchOK (sing sig) Γ b ps ixs u rt →
    IndexedBranchOK Γ d c ps ixs u rt b

data IndexedBranchesOK (Γ : Context α) (d : NameData)
    (ps : TermS α (dataParScope d)) (ixs : TermS α (dataIxScope d))
    (u : Term α) (rt : Type (α ◂▸ dataIxScope d ▸ x))
    : ∀ {cs : RScope (NameDataCon d)} → Branches α d cs → Set where
  ibNil  : IndexedBranchesOK Γ d ps ixs u rt BsNil
  ibCons : ∀ {c cs} {b : Branch α c} {bs : Branches α d cs} →
           IndexedBranchOK Γ d c ps ixs u rt b →
           IndexedBranchesOK Γ d ps ixs u rt bs →
           IndexedBranchesOK Γ d ps ixs u rt (BsCons b bs)

@0 toBranchOK :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)} {b : Branch α c} →
  IndexedBranchOK Γ d c ps ixs u rt b →
  EC.BranchOK (sing sig) Γ b ps ixs u rt
toBranchOK (ibAutoSolved fuel red neq body) = branch-auto-solved-fuel fuel red neq body
toBranchOK (ibAutoAbsurd fuel red ok)       = branch-auto-absurd-fuel fuel red ok
toBranchOK (ibDirect h)                     = h

@0 toBranchesOK :
  ∀ {Γ : Context α} {d : NameData} {cs : RScope (NameDataCon d)}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)} {bs : Branches α d cs} →
  IndexedBranchesOK Γ d ps ixs u rt bs →
  EC.BranchesOK (sing sig) Γ bs ps ixs u rt
toBranchesOK ibNil          = EC.Split.empty {rs = sing sig}
toBranchesOK (ibCons b bs)  = EC.Split.cons (toBranchOK b) (toBranchesOK bs)
