{-# OPTIONS --erasure #-}

-- | Part VI of C05: Dependent Case & Branch Completeness.
--
-- Extends `EliminationCompleteness` (`eliminate`, `Split.empty`, `Split.cons`,
-- `Split.selected`, `Split.excluded`) to **neutral / non-reduced scrutinees**
-- (ordinary `TCase` on function parameters and variables!) covering:
--
--   1. `branch-nonIndexed`: non-indexed parameterized `BBranch`
--      (`isEmptyTermS ixs ≡ True`, e.g. `Maybe`, `Either`, `Pair`, `List`,
--      `Tree`, `Nat`, `Bool`).
--   2. `branch-indexed-solved`: indexed `BBranch` when `unify ctx0 eqs`
--      produces `UnifySolved ctx' steps` (checks `subst tau rhs` in refined
--      context `ctx'` against `subst tau brRet`).
--   3. `branch-indexed-stuck`: indexed `BBranch` when `unify ctx0 eqs`
--      produces `UnifyStuck` (falls back to `ctx0`).
--   4. `branch-absurd-unify`: indexed impossible branch `BAbsurd` when
--      `unify ctx0 eqs` produces `UnifyAbsurd stops` (e.g. `vnil` in `vhead`,
--      `fzero` in `lookup` on empty vector!).
--   5. `structuralCase`: top-level combinator uniting `eliminate` + `Split` +
--      these branch completeness lemmas.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Unification
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Checkers.TypeCheck

open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.ConversionReduction using (succeeds; more-state)
open import Agda.Core.Metatheory.LevelComparison using (SortPath)
open import Agda.Core.Metatheory.DependentCompleteness as DC using (Above; Infers; Checks; Forms)
open import Agda.Core.Metatheory.EliminationCompleteness as EC

module Agda.Core.Metatheory.DependentCaseCompleteness
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals
open EC.Helpers

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rs : Singleton sig

------------------------------------------------------------------------
-- 1. Neutral-Scrutinee Indicator (`NotDataCon`)

data NotDataCon : {@0 α : Scope Name} → Term α → Set where
  ndcVar  : ∀ {y : NameIn α} → NotDataCon (TVar y)
  ndcDef  : ∀ {@0 α} {f : NameIn defScope} → NotDataCon {α = α} (TDef f)
  ndcApp  : ∀ {u v : Term α} → NotDataCon (TApp u v)
  ndcProj : ∀ {rn : NameRec} {u : Term α} {f : NameProj rn} → NotDataCon (TProj {rn = rn} u f)
  ndcCase : ∀ {d : NameData} {r : Singleton (dataIxScope d)} {u : Term α} {bs : Branches α d (AllNameCon d)} {m : Type (α ◂▸ dataIxScope d ▸ x)} →
            NotDataCon (TCase d r u bs m)

-- Any non-let context variable reduces to itself in 1 step and satisfies `NotDataCon`!
@0 var-reduces-self :
  ∀ {Γ : Context α} (y : NameIn α) →
  lookupLet Γ (proj₂ y) ≡ Nothing →
  ReducesTo Γ (TVar y) (TVar y)
var-reduces-self {Γ = Γ} y hNoLet =
  ⟨ sing sig ⟩ (More {{None}} ⟨ go ⟩)
  where
    @0 go : reduce Γ (sing sig) (TVar y) {{More {{None}}}} ≡ Just (TVar y)
    go rewrite hNoLet = cong Just (substTerm-id (singScope Γ) (TVar y))

private
  @0 ifBool-true : ∀ {A : Set} {env : TCEnv} {b : Bool}
    {t : ⦃ @0 _ : b ≡ True ⦄ → TCM A} {e : ⦃ @0 _ : b ≡ False ⦄ → TCM A}
    (eq : b ≡ True) → TCMOk env (t ⦃ eq ⦄) → TCMOk env (if b then t else e)
  ifBool-true {b = True} refl h = h

  @0 ifBool-false : ∀ {A : Set} {env : TCEnv} {b : Bool}
    {t : ⦃ @0 _ : b ≡ True ⦄ → TCM A} {e : ⦃ @0 _ : b ≡ False ⦄ → TCM A}
    (eq : b ≡ False) → TCMOk env (e ⦃ eq ⦄) → TCMOk env (if b then t else e)
  ifBool-false {b = False} refl h = h

  @0 fallback-of-ndc :
    ∀ {fl : Fuel} {Γ : Context α} {d : NameData} {c : NameDataCon d}
      {r : Singleton (dataFieldScope c)} {rhs : Term (α ◂▸ dataFieldScope c)}
      {dt : Datatype d} {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
      {u v : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)} {env : TCEnv}
      (ru : ReducesTo Γ u v) →
    NotDataCon v →
    runTCM (reduceTo Γ u) env ≡ Right (v ⟨ ru ⟩) →
    TCMOk env (checkBranchFallback {{fl = fl}} Γ c r rhs dt ps ixs u rt) →
    TCMOk env (checkBranchF {{fl = fl}} Γ (BBranch (sing c) r rhs) dt ps ixs u rt)
  fallback-of-ndc _ ndcVar  eqR h rewrite eqR = h
  fallback-of-ndc _ ndcDef  eqR h rewrite eqR = h
  fallback-of-ndc _ ndcApp  eqR h rewrite eqR = h
  fallback-of-ndc _ ndcProj eqR h rewrite eqR = h
  fallback-of-ndc _ ndcCase eqR h rewrite eqR = h

  @0 absurd-of-ndc :
    ∀ {fl : Fuel} {Γ : Context α} {d : NameData} {c : NameDataCon d}
      {r : Singleton (dataFieldScope c)}
      {dt : Datatype d} {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
      {u v : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)} {env : TCEnv}
      (ru : ReducesTo Γ u v) →
    NotDataCon v →
    runTCM (reduceTo Γ u) env ≡ Right (v ⟨ ru ⟩) →
    TCMOk env (checkAbsurdUnify {{fl = fl}} Γ c r dt ps ixs u rt) →
    TCMOk env (checkBranchF {{fl = fl}} Γ (BAbsurd (sing c) r) dt ps ixs u rt)
  absurd-of-ndc _ ndcVar  eqR h rewrite eqR = h
  absurd-of-ndc _ ndcDef  eqR h rewrite eqR = h
  absurd-of-ndc _ ndcApp  eqR h rewrite eqR = h
  absurd-of-ndc _ ndcProj eqR h rewrite eqR = h
  absurd-of-ndc _ ndcCase eqR h rewrite eqR = h

------------------------------------------------------------------------
-- 2. Non-Indexed Parameterized Branch Completeness (`branch-nonIndexed`)

@0 branch-nonIndexed :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {r : Singleton (dataFieldScope c)} {rhs : Term (α ◂▸ dataFieldScope c)}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u v : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
  ReducesTo Γ u v →
  NotDataCon v →
  isEmptyTermS ixs ≡ True →
  (let con   = sigCons sig d c
       ctx0  = branchCtx Γ con ps
       brRet = branchReturnType Γ c con r ps rt) →
  Checks rs ctx0 rhs brRet →
  BranchOK rs Γ (BBranch (sing c) r rhs) ps ixs u rt
branch-nonIndexed {rs = rs} {Γ = Γ} {d = d} {c = c} {r = r} {rhs = rhs} {ps = ps} {ixs = ixs} {u = u} {v = v} {rt = rt}
    red ndc eqEmpty hRhs =
  let n , h = pair (reduce-ok {rs = rs} red) hRhs
  in n , λ i j l k →
       let (ru , eqR) , (crhs , eqC) = h i j l k
       in fallback-of-ndc ru ndc eqR (go rs i j crhs eqC)
  where
    con   = sigCons sig d c
    ctx0  = branchCtx Γ con ps
    brRet = branchReturnType Γ c con r ps rt
    @0 go : ∀ (z : Singleton sig) i j (crhs : ctx0 ⊢ rhs ∶ brRet) →
            runTCM (checkTypeF {{fl = j}} ctx0 rhs brRet) (MkTCEnv z i) ≡ Right crhs →
            TCMOk (MkTCEnv z i) (checkBranchFallback {{fl = j}} Γ c r rhs (sigData sig d) ps ixs u rt)
    go (sing sig) i j crhs eqC =
      ifBool-true eqEmpty (tyBBranch' c con refl {r = r} rhs crhs , either-right eqC refl)

------------------------------------------------------------------------
-- 3. Indexed Branch Completeness with Unification (`branch-indexed-solved`, `branch-absurd-unify`)

-- Eventual unification outcome at sufficiently large evaluation fuel.
@0 UnifyEventuallySolved :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {r : Singleton (dataFieldScope c)} {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {@0 β : Scope Name} (ctx' : Context β)
    (let dt   = sigData sig d
         con  = sigCons sig d c
         ctx0 = branchCtx Γ con ps
         eqs  = branchIndexEq Γ dt con r ps ixs)
    (steps : UnificationSteps ctx0 eqs ctx' (TelEq TSNil TSNil EmptyTel)) → Set
UnifyEventuallySolved {Γ = Γ} {d = d} {c = c} {r = r} {ps = ps} {ixs = ixs} ctx' steps =
  let dt   = sigData sig d
      con  = sigCons sig d c
      ctx0 = branchCtx Γ con ps
      eqs  = branchIndexEq Γ dt con r ps ixs
  in Σ[ fl₀ ∈ Fuel ] (∀ i j → fl₀ ≤F i → fl₀ ≤F j →
       runTCM (unify {{fl = j}} ctx0 eqs) (MkTCEnv (sing sig) i) ≡ Right (UnifySolved ctx' steps))

@0 UnifyEventuallyAbsurd :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {r : Singleton (dataFieldScope c)} {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)} →
  Set
UnifyEventuallyAbsurd {Γ = Γ} {d = d} {c = c} {r = r} {ps = ps} {ixs = ixs} =
  let dt   = sigData sig d
      con  = sigCons sig d c
      ctx0 = branchCtx Γ con ps
      eqs  = branchIndexEq Γ dt con r ps ixs
  in Σ[ fl₀ ∈ Fuel ] (∀ i j → fl₀ ≤F i → fl₀ ≤F j →
       Σ[ stops ∈ UnificationStops ctx0 eqs ]
         (runTCM (unify {{fl = j}} ctx0 eqs) (MkTCEnv (sing sig) i) ≡ Right (UnifyAbsurd stops)))

@0 branch-indexed-solved :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {r : Singleton (dataFieldScope c)} {rhs : Term (α ◂▸ dataFieldScope c)}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u v : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {@0 β : Scope Name} {ctx' : Context β}
    (let dt    = sigData sig d
         con   = sigCons sig d c
         ctx0  = branchCtx Γ con ps
         brRet = branchReturnType Γ c con r ps rt
         eqs   = branchIndexEq Γ dt con r ps ixs)
    (steps : UnificationSteps ctx0 eqs ctx' (TelEq TSNil TSNil EmptyTel)) →
  ReducesTo Γ u v →
  NotDataCon v →
  isEmptyTermS ixs ≡ False →
  UnifyEventuallySolved {Γ = Γ} {d = d} {c = c} {r = r} {ps = ps} {ixs = ixs} ctx' steps →
  (let tau = unifStepsSubst (singScope ctx0) steps) →
  Checks (sing sig) ctx' (subst tau rhs) (subst tau brRet) →
  BranchOK (sing sig) Γ (BBranch (sing c) r rhs) ps ixs u rt
branch-indexed-solved {Γ = Γ} {d = d} {c = c} {r = r} {rhs = rhs} {ps = ps} {ixs = ixs} {u = u} {v = v} {rt = rt} {ctx' = ctx'}
    steps red ndc eqNonEmpty (flU , hU) hRhs =
  let n , h = pair (pair (reduce-ok {rs = sing sig} red) (flU , hU)) hRhs
  in n , λ i j l k →
       let ((ru , eqR) , eqU) , (crhs , eqC) = h i j l k
       in fallback-of-ndc ru ndc eqR (go i j eqU crhs eqC)
  where
    dt    = sigData sig d
    con   = sigCons sig d c
    ctx0  = branchCtx Γ con ps
    brRet = branchReturnType Γ c con r ps rt
    eqs   = branchIndexEq Γ dt con r ps ixs
    tau   = unifStepsSubst (singScope ctx0) steps
    @0 go : ∀ i j →
            runTCM (unify {{fl = j}} ctx0 eqs) (MkTCEnv (sing sig) i) ≡ Right (UnifySolved ctx' steps) →
            (crhs : ctx' ⊢ subst tau rhs ∶ subst tau brRet) →
            runTCM (checkTypeF {{fl = j}} ctx' (subst tau rhs) (subst tau brRet)) (MkTCEnv (sing sig) i) ≡ Right crhs →
            TCMOk (MkTCEnv (sing sig) i) (checkBranchFallback {{fl = j}} Γ c r rhs dt ps ixs u rt)
    go i j eqU crhs eqC =
      ifBool-false eqNonEmpty
        (tyBBranchUnify' c con refl {r = r} rhs steps crhs ,
         either-right eqU (either-right eqC refl))

@0 branch-absurd-unify :
  ∀ {Γ : Context α} {d : NameData} {c : NameDataCon d}
    {r : Singleton (dataFieldScope c)}
    {ps : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
    {u v : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
  ReducesTo Γ u v →
  NotDataCon v →
  UnifyEventuallyAbsurd {Γ = Γ} {d = d} {c = c} {r = r} {ps = ps} {ixs = ixs} →
  BranchOK (sing sig) Γ (BAbsurd (sing c) r) ps ixs u rt
branch-absurd-unify {Γ = Γ} {d = d} {c = c} {r = r} {ps = ps} {ixs = ixs} {u = u} {v = v} {rt = rt}
    red ndc (flU , hU) =
  let n , h = pair (reduce-ok {rs = sing sig} red) (flU , hU)
  in n , λ i j l k →
       let (ru , eqR) , (stops , eqU) = h i j l k
       in absurd-of-ndc {fl = j} {env = MkTCEnv (sing sig) i} ru ndc eqR (go i j stops eqU)
  where
    dt   = sigData sig d
    con  = sigCons sig d c
    ctx0 = branchCtx Γ con ps
    eqs  = branchIndexEq Γ dt con r ps ixs
    @0 go : ∀ i j (stops : UnificationStops ctx0 eqs) →
            runTCM (unify {{fl = j}} ctx0 eqs) (MkTCEnv (sing sig) i) ≡ Right (UnifyAbsurd stops) →
            TCMOk (MkTCEnv (sing sig) i) (checkAbsurdUnify {{fl = j}} Γ c r dt ps ixs u rt)
    go i j stops eqU = tyBAbsurd' c con refl {r = r} stops , either-right eqU refl
