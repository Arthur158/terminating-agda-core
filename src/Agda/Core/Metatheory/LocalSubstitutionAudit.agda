{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Unification
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.BranchAudit using
  (branch-globals; sig; B; no; yes; ff; tt'; bool; test; good; reduced; D; only; ix; nil; scr; impossible)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-DataCon; SubstDirectTy; ctxSubst-empty)
open import Agda.Core.Metatheory.IntrinsicLets using (alias-conversion)
open import Agda.Core.Metatheory.LocalSubstitution
import Agda.Core.Metatheory.LocalContraction as L
import Agda.Core.Metatheory.BranchFactor as BF
import Agda.Core.Metatheory.FreshSolution as F
import Agda.Core.Metatheory.TraceFactor as TF
import Agda.Core.Metatheory.UnificationReplay as UR
import Agda.Core.Metatheory.BranchAudit as B0

open import Agda.Core.Metatheory.ProofAutomation
import Agda.Core.Metatheory.SubstitutionImages as S
import Agda.Core.Metatheory.SubstitutionSearch as Search
open import Agda.Core.Metatheory.AuditSupport using (ok; fuel; extract)
open import Agda.Core.Checkers.Unifier using (checkIsCtxVar)
import Agda.Core.Metatheory.LocalSearch as LS
import Agda.Core.Metatheory.EquationConversion as EC
open import Agda.Core.Checkers.Converter using (synEqType; convertType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv; TCEnv)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ctxWk-extend)
import Agda.Core.Metatheory.PersistentTyping as P
module Agda.Core.Metatheory.LocalSubstitutionAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig B no yes ff tt' bool
    D only ix nil scr telescopeDrop shrinkFromCut shrinkContext idShrinkSubst
    TF.Open.check-solved TF.Open.Solved UR.shrink UR.swap Search.search S.Fits checkIsCtxVar
    substExtScopeKeep test good reduced extScope subExtScope subToSubst

  @0 old-excludes-case : SubstDirectTy good → ⊥
  old-excludes-case ()

  @0 regular : CtxEmpty ⊢ test ff ∶ bool
  regular = substitute ctxSubst-empty good

  @0 forced : CtxEmpty ⊢ test ff ∶ bool
  forced = substitute ctxSubst-empty reduced

  -- The branch body, unlike the scrutinee, really changes.
  @0 select : ∀ {@0 α} → Term α → Term α
  select t = TCase {x = "z"} B (sing (dataIxScope B)) ff
    (BsCons (BBranch (sing no) (sing (dataFieldScope {d = B} no)) t)
      (BsCons (BAbsurd (sing yes) (sing (dataFieldScope {d = B} yes))) BsNil)) bool

  @0 source : CtxEmpty , "x" ∶ bool ⊢ select (TVar (⟨ "x" ⟩ inHere)) ∶ bool
  source = TyCase {d = B} {pars = TSNil} {ixs = TSNil} refl
    (TyData TyNil TyNil)
    (TyBsCons (TyBBranch no _ TyTVar)
      (TyBsCons (TyBAbsurdRed yes no ReducesTo-refl-DataCon (λ ())) TyBsNil))
    (TyDataCon TyNil)

  @0 changed : CtxEmpty ⊢ select tt' ∶ bool
  changed = L.beta {u = tt'} (TyDataCon TyNil) source auto auto

  -- Inlining a type alias removes the only cast obligation, even
  -- when the term being cast is an ambient variable.
  @0 outer : Context (mempty ▸ "y")
  outer = CtxEmpty , "y" ∶ levelType

  @0 local : CtxLet outer "A" TLevel (sortType levelSort) ⊢
    TVar (⟨ "y" ⟩ inThere inHere) ∶ El levelSort (TVar (⟨ "A" ⟩ inHere))
  local = TyConv TyTVar (alias-conversion inHere refl tt)

  @0 checked-alias : ok (runTCM
    (LS.apply-images outer ((SNil ▹ "y" ↦ TVar (⟨ "y" ⟩ inHere)) ▹ "A" ↦ TLevel) local)
    (MkTCEnv (sing sig) (fuel 24)))
  checked-alias = tt

  @0 open-zeta : outer ⊢ TVar (⟨ "y" ⟩ inHere) ∶ levelType
  open-zeta = L.zeta TyLevel local auto auto

  -- The open branch from BranchAudit.open-unify-refuted. Its source
  -- solution fixes x to no. Substituting no changes solution to deletion.
  @0 xvar : Term (mempty ▸ "x")
  xvar = TVar (⟨ "x" ⟩ inHere)

  @0 pars : TermS (mempty ▸ "x") (dataParScope D)
  pars = TSNil
  @0 obj : Term (mempty ▸ "x")
  obj = TDataCon {d = D} only TSNil
  @0 body : Branch (mempty ▸ "x") only
  body = BBranch (sing only) (sing (dataFieldScope {d = D} only)) (test xvar)
  @0 result : Branch mempty only
  result = BBranch (sing only) (sing (dataFieldScope {d = D} only)) (test ff)

  @0 branch : TyBranch {x = "y"} (CtxExtend CtxEmpty "x" bool) (sigData sig D)
    pars (ix xvar) obj bool {c = only}
    body
  branch = TyBBranchUnify only (test xvar)
    (UStepsCons (USolutionR inHere IsVarHere ff refl refl) UStepsNil) good

  -- Supplying x = no deletes the equation in any target context.
  @0 filled : ∀ {@0 β} (Δ : Context β) → NeedsBranch (SNil ▹ "x" ↦ ff) Δ branch
  filled Δ = F.discharge ff ctxSubst-empty , auto

  @0 compatible : NeedsBranch (SNil ▹ "x" ↦ ff) CtxEmpty branch
  compatible = filled CtxEmpty

  @0 computed-compatible : ok (runTCM (LS.solve (planBranch (SNil ▹ "x" ↦ ff) CtxEmpty branch))
    (MkTCEnv (sing sig) (fuel 24)))
  computed-compatible = tt

  @0 conflict-in-live : ok (runTCM (LS.solve (planBranch (SNil ▹ "x" ↦ tt') CtxEmpty branch))
    (MkTCEnv (sing sig) (fuel 24))) → ⊥
  conflict-in-live ()

  @0 transported : TyBranch {x = "y"} CtxEmpty (sigData sig D)
    nil (ix ff) scr bool {c = only}
    result
  transported = TyBranch-local (L.bind-var {u = ff} (TyDataCon TyNil) tt) branch compatible

  -- Both variable images have the right type. Only one respects the solution.
  @0 incompatible : NeedsBranch (SNil ▹ "x" ↦ tt') CtxEmpty branch → ⊥
  incompatible h = impossible (TyBranch-local
    (L.bind-var {u = tt'} (TyDataCon TyNil) tt) branch h)

  @0 absurd-source : TyBranch {x = "y"} (CtxExtend CtxEmpty "x" bool) (sigData sig D)
    pars (ix tt') obj bool {c = only}
    (BAbsurd (sing only) (sing (dataFieldScope {d = D} only)))
  absurd-source = TyBAbsurd only (UStop UStepsNil (UConflictCon B no yes refl (λ ())))

  @0 absurd-target : TyBranch {x = "y"} CtxEmpty (sigData sig D)
    nil (ix tt') scr bool {c = only}
    (BAbsurd (sing only) (sing (dataFieldScope {d = D} only)))
  absurd-target = TyBranch-local (L.bind-var {u = ff} (TyDataCon TyNil) tt) absurd-source
    (extract (runTCM (LS.solve (planBranch (SNil ▹ "x" ↦ ff) CtxEmpty absurd-source))
      (MkTCEnv (sing sig) (fuel 24))) tt)

  @0 stuck-is-not-conflict : ok (runTCM
    (LS.solve (planBranch (SNil ▹ "x" ↦ ff) CtxEmpty absurd-source))
    (MkTCEnv (sing sig) (fuel 0))) → ⊥
  stuck-is-not-conflict ()

  @0 reusable : P.Valid (CtxExtend CtxEmpty "x" bool) (P.has (select xvar) bool)
  reusable = persistent source (λ _ → auto)

  @0 reusable-cast : P.Valid (CtxLet outer "A" TLevel (sortType levelSort))
    (P.has (TVar (⟨ "y" ⟩ inThere inHere)) (El levelSort (TVar (⟨ "A" ⟩ inHere))))
  reusable-cast = persistent local (λ _ → auto)

  -- No new transport lemma for a case underneath a lambda and let.
  @0 nested : Term (mempty ▸ "x")
  nested = TLam "a" (TLet "b" (TVar (⟨ "x" ⟩ inThere inHere))
    (select (TVar (⟨ "b" ⟩ inHere))))

  @0 arrow : ∀ {@0 α} → Type α
  arrow = El (piSort {x = "a"} levelSort levelSort) (TPi QOmega "a" bool bool)

  @0 nested-typing : CtxEmpty , "x" ∶ bool ⊢ nested ∶ arrow
  nested-typing = TyLam {a = bool} {b = bool} (TyLet {a = bool} {b = bool} TyTVar
    (TyCase {d = B} {pars = TSNil} {ixs = TSNil} refl (TyData TyNil TyNil)
      (TyBsCons (TyBBranch no _ TyTVar)
        (TyBsCons (TyBAbsurdRed yes no ReducesTo-refl-DataCon (λ ())) TyBsNil))
      (TyDataCon TyNil)))

  @0 nested-valid : P.Valid (CtxExtend CtxEmpty "x" bool) (P.has nested arrow)
  nested-valid = persistent nested-typing (λ _ → auto)

-- Unlike the closed audit, y survives the solution x = no. The
-- factor is computed from the traces, including its action on y.
opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig B no ff bool
    B0.right-solution B0.two-fields B0.right-eq telescopeDrop shrinkFromCut
    shrinkContext idShrinkSubst UR.shrink TF.Open.Solved S.Fits Search.search yes tt'

  @0 ambient : Context (mempty ▸ "y")
  ambient = CtxExtend CtxEmpty "y" bool

  @0 fixed : TelescopicEq (mempty ▸ "y") ("i" ◂ mempty)
  fixed = TelEq (TSCons ff TSNil) (TSCons ff TSNil) (ExtendTel QOmega "i" bool EmptyTel)

  @0 deletion : UnificationSteps ambient fixed ambient (TelEq TSNil TSNil EmptyTel)
  deletion = UStepsCons (UDeletion CRefl) UStepsNil

  @0 mapping : (mempty ▸ "y" ▸ "x") ⇒ (mempty ▸ "y")
  mapping = (SNil ▹ "y" ↦ TVar (⟨ "y" ⟩ inHere)) ▹ "x" ↦ ff

  module @0 OpenCase = BF.Compare B0.right-solution mapping deletion

  @0 open-square : Square mapping (unifStepsSubst (singScope B0.two-fields) B0.right-solution)
    ambient ambient fixed
  open-square = OpenCase.build auto

  @0 retains-variable : OpenCase.candidate ≡ idSubst (singScope ambient)
  retains-variable = refl

  @0 selected-open : ok (runTCM
    (Solver.refine LS.solver B0.right-solution mapping ambient fixed)
    (MkTCEnv (sing sig) (fuel 24)))
  selected-open = tt

  -- A successful unifier run alone cannot justify a surviving image.
  @0 selected-mistyped : ok (runTCM
    (Solver.refine LS.solver B0.right-solution ((SNil ▹ "y" ↦ TLZero) ▹ "x" ↦ ff) ambient fixed)
    (MkTCEnv (sing sig) (fuel 24))) → ⊥
  selected-mistyped ()

  @0 automatic-open : ok (runTCM OpenCase.synthesize (MkTCEnv (sing sig) (fuel 24)))
  automatic-open = tt

  module @0 Mistyped = BF.Compare B0.right-solution ((SNil ▹ "y" ↦ TLZero) ▹ "x" ↦ ff) deletion
  module @0 Disagrees = BF.Compare B0.right-solution
    ((SNil ▹ "y" ↦ TVar (⟨ "y" ⟩ inHere)) ▹ "x" ↦ tt') deletion

  @0 bad-image : ok (runTCM Mistyped.synthesize (MkTCEnv (sing sig) (fuel 24))) → ⊥
  bad-image ()

  @0 bad-index : ok (runTCM Disagrees.synthesize (MkTCEnv (sing sig) (fuel 24))) → ⊥
  bad-index ()

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig B D no ff bool
    B0.wrap B0.box B0.declared ix S.Fits Search.search good test

  @0 dependent : Context (mempty ▸ "A" ▸ "v")
  dependent = CtxExtend (CtxExtend CtxEmpty "A" (sortType levelSort))
    "v" (El levelSort (TVar (⟨ "A" ⟩ inHere)))

  @0 specialize : (mempty ▸ "A" ▸ "v") ⇒ mempty
  specialize = (SNil ▹ "A" ↦ TLevel) ▹ "v" ↦ TLZero

  @0 dependent-result : CtxEmpty ⊢ TLZero ∶ levelType
  dependent-result = instantiate CtxEmpty specialize
    (TyTVar {Γ = dependent} {x = ⟨ "v" ⟩ inHere})

  @0 checked-dependent : ok (runTCM (Search.validate CtxEmpty dependent specialize)
    (MkTCEnv (sing sig) (fuel 24)))
  checked-dependent = tt

  @0 alias : Context (mempty ▸ "x")
  alias = CtxLet CtxEmpty "x" TLZero levelType

  @0 let-result : CtxEmpty ⊢ TLZero ∶ levelType
  let-result = instantiate CtxEmpty (SNil ▹ "x" ↦ TLZero) (TyTVar {Γ = alias} {x = ⟨ "x" ⟩ inHere})

  @0 alias-ok : ok (runTCM (Search.validate CtxEmpty alias (SNil ▹ "x" ↦ TLZero))
    (MkTCEnv (sing sig) (fuel 24)))
  alias-ok = tt

  @0 alias-wrong : ok (runTCM (Search.validate CtxEmpty alias (SNil ▹ "x" ↦ TLSuc TLZero))
    (MkTCEnv (sing sig) (fuel 24))) → ⊥
  alias-wrong ()

  @0 lifted-case : CtxEmpty , "x" ∶ bool ⊢ test ff ∶ bool
  lifted-case = weaken-typing (ctxWk-extend {x = "x"} CtxEmpty bool) good

  @0 packed-case : S.Image CtxEmpty (test ff) bool
  packed-case = given good

  private
    instance
      @0 boolean-image : Build (S.Image CtxEmpty ff bool)
      boolean-image = supply (construct CtxEmpty no TSNil TSNil)

  @0 boxed : S.Image CtxEmpty (B0.box ff) B0.declared
  boxed = construct CtxEmpty B0.wrap TSNil (TSCons ff TSNil)

  -- The second field checks against the type given by the first.
  @0 dependent-fields : Fields CtxEmpty (TSCons TLevel (TSCons TLZero TSNil))
    (ExtendTel QOmega "A" (sortType levelSort)
      (ExtendTel QOmega "v" (El levelSort (TVar (⟨ "A" ⟩ inHere))) EmptyTel))
  dependent-fields = auto

-- A whole term, including a branch whose body is another case.
-- The target trace and the proof for its refined body are both computed.
opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig B D no yes ff tt' bool
    B0.wrap B0.box B0.safe-case B0.branches B0.unified B0.field-var only ix nil test good
    telescopeDrop shrinkFromCut shrinkContext idShrinkSubst checkIsCtxVar
    substExtScopeKeep extScope subExtScope subToSubst TF.Open.check-solved TF.Open.Solved
    UR.shrink UR.swap S.Fits Search.search nested nested-typing select arrow

  @0 indexed : CtxEmpty ⊢ B0.safe-case ∶ bool
  indexed = TyCase {d = D} {pars = nil} {ixs = ix ff} refl
    (TyData TyNil TyNil)
    (TyBsCons (TyBAbsurdRed only B0.wrap ReducesTo-refl-DataCon (λ ()))
      (TyBsCons (B0.unified ff) TyBsNil))
    (TyDataCon (TyCons (TyDataCon TyNil) TyNil))

  @0 inferred : CtxEmpty ⊢ B0.safe-case ∶ bool
  inferred = extract (runTCM (LS.apply-images CtxEmpty SNil indexed)
    (MkTCEnv (sing sig) (fuel 24))) tt

  @0 under-binders : ok (runTCM
    (LS.apply-images CtxEmpty (SNil ▹ "x" ↦ tt') nested-typing)
    (MkTCEnv (sing sig) (fuel 24)))
  under-binders = tt

  @0 solved-is-not-conflict : ok (runTCM
    (Solver.conflict LS.solver CtxEmpty
      (TelEq (TSCons ff TSNil) (TSCons ff TSNil) (ExtendTel QOmega "i" bool EmptyTel)))
    (MkTCEnv (sing sig) (fuel 24))) → ⊥
  solved-is-not-conflict ()

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig B no yes ff tt' bool
    test good S.Fits Search.search dependent specialize subExtScope extScope subToSubst
    substExtScopeKeep

  -- A case can be a substitution image, even though the stronger
  -- SubstDirectTy property was refuted for good above.
  @0 known-case : ok (runTCM (Search.from-typing good) (MkTCEnv (sing sig) (fuel 0)))
  known-case = tt

  -- Inference for a bare constructor scrutinee requires an annotation.
  @0 case-image : CtxEmpty ⊢ test (TAnn ff bool) ∶ bool
  case-image = extract (runTCM
    (LS.apply-images CtxEmpty (SNil ▹ "x" ↦ test (TAnn ff bool))
      (TyTVar {Γ = CtxExtend CtxEmpty "x" bool} {x = ⟨ "x" ⟩ inHere}))
    (MkTCEnv (sing sig) (fuel 24))) tt

  @0 wrong-case : ok (runTCM (Search.inspect CtxEmpty (test (TAnn tt' bool)) bool)
    (MkTCEnv (sing sig) (fuel 24))) → ⊥
  wrong-case ()

  -- A is neutral in the source. The annotation blocks syntax equality
  -- even after A becomes Level. Conversion must actually reduce it.
  @0 A : Term (mempty ▸ "A" ▸ "v")
  A = TVar (⟨ "A" ⟩ inThere inHere)

  @0 annotated : ∀ {@0 α} → Term α → Type α
  annotated u = El levelSort (TAnn u (sortType levelSort))

  @0 cv : dependent ⊢ El levelSort A ≅ᵀ annotated A
  cv = CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl)

  @0 nonstructural : EC.TypesOK cv → ⊥
  nonstructural (_ , () , _)

  @0 syntactically-distinct : synEqType levelType (annotated {mempty} TLevel) ≡ Nothing
  syntactically-distinct = refl

  @0 converted : CtxEmpty ⊢ TLZero ∶ annotated TLevel
  converted = extract (runTCM (LS.apply-images CtxEmpty specialize
    (TyConv (TyTVar {x = ⟨ "v" ⟩ inHere}) cv))
    (MkTCEnv (sing sig) (fuel 24))) tt

  @0 conversion-needs-fuel : ok (runTCM (Solver.cast LS.solver specialize CtxEmpty cv)
    (MkTCEnv (sing sig) (fuel 0))) → ⊥
  conversion-needs-fuel ()

opaque
  unfolding indexed B0.unified
  @0 unification-excluded : ok (runTCM (Search.from-typing indexed)
    (MkTCEnv (sing sig) (fuel 24))) → ⊥
  unification-excluded ()

opaque
  unfolding ScopeThings RScope sig dependent cv annotated A extScope subExtScope subToSubst

  -- The shared variable now denotes a computation, not a final answer.
  @0 code : Term mempty
  code = TAnn TLevel (sortType levelSort)

  @0 computing : (mempty ▸ "A" ▸ "v") ⇒ mempty
  computing = (SNil ▹ "A" ↦ code) ▹ "v" ↦ TLZero

  @0 small : CtxEmpty ⊢ TLZero ∶ annotated code
  small = extract (runTCM (LS.apply-images CtxEmpty computing
    (TyConv (TyTVar {x = ⟨ "v" ⟩ inHere}) cv))
    (MkTCEnv (sing sig) (fuel 24))) tt

  @0 tight : TCEnv
  tight = MkTCEnv (sing sig) (fuel 2)

  @0 replay-wins : Cast computing CtxEmpty cv
  replay-wins = extract (runTCM (Solver.cast LS.solver computing CtxEmpty cv) tight) tt

  @0 fresh-check-fails : ok (runTCM
    (convertType CtxEmpty (El levelSort code) (annotated code)) tight) → ⊥
  fresh-check-fails ()

  @0 paired : dependent ⊢ annotated A ≅ᵀ El levelSort (TLet "k" A (TVar (⟨ "k" ⟩ inHere)))
  paired = CType CSortRefl (CTRedL (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
    (CTRedR (⟨ sing sig ⟩ (fuel 5 ⟨ refl ⟩)) CTRefl))

  @0 two-prefixes : Cast computing CtxEmpty paired
  two-prefixes = extract (runTCM (LS.replay-cast computing CtxEmpty paired) tight) tt
