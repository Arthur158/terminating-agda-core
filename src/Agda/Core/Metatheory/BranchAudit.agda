{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reduce
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.Assumptions
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.ProofIndices
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
import Agda.Core.Metatheory.ReachableIndices as RI
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (composeSubst-extSubst; substTel-substTop; substType-substTop; ctxSubst-empty; ctxSubst-cons-extend; ReducesTo-refl-DataCon)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCAnn; EvalC; EvCCaseBranch; EvCDataCon; EvCAppBeta; EvCDefSome; EvCLam; EvCData)

open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
import Agda.Core.Metatheory.PersistentTyping as P
import Agda.Core.Metatheory.GuardedCase as GC
import Agda.Core.Metatheory.CheckedReduction as CR
open import Agda.Core.Metatheory.StableConversion using (TermEq; terms; proofs; same; common)
import Agda.Core.Metatheory.UnificationReplay as UR
import Agda.Core.Metatheory.TraceFactor as TF
import Agda.Core.Metatheory.BodyReplay as BR
import Agda.Core.Metatheory.DependentTransport as DT
open import Agda.Core.Checkers.Unifier using (checkIsCtxVar)
open import Agda.Core.Checkers.TypeCheck using (checkBranchFallback)
module Agda.Core.Metatheory.BranchAudit where

private
  pTy = REl (RSProp RLZero) (RData 0 [] [])
  s0 = RSTyp RLZero
  boolTy = REl s0 (RData 1 [] [])
  rs = MkRawSignature
    (MkRawDefEntry "idP" QOmega (REl (RSProp (RLMax RLZero RLZero)) (RPi QOmega pTy pTy))
      (RFunctionDef (RLam (RVar 0))) ∷ [])
    (MkRawDataEntry "P" (RSProp RLZero) [] []
       (MkRawConEntry "p" [] [] ∷ MkRawConEntry "q" [] [] ∷ [])
    ∷ MkRawDataEntry "B" s0 [] []
        (MkRawConEntry "no" [] [] ∷ MkRawConEntry "yes" [] [] ∷ [])
    ∷ MkRawDataEntry "D" s0 [] ((QOmega , boolTy) ∷ [])
        (MkRawConEntry "only" [] (RDataCon 1 0 [] ∷ [])
        ∷ MkRawConEntry "wrap" ((QOmega , boolTy) ∷ []) (RVar 0 ∷ []) ∷ [])
    ∷ []) []
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding RI.Computational RI.read-index ScopeThings RScope ScopeCheckThings telescopeDrop shrinkFromCut shrinkContext idShrinkSubst
  checked : ok (checkRawSignature (fuel 20))
  checked = tt
  instance
    @0 sig : Signature
    sig = fst (extract (checkRawSignature (fuel 20)) checked)

  @0 B D : NameData
  B = ⟨ "B" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  D = ⟨ "D" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)
  @0 no yes : NameDataCon B
  no = ⟨ "no" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  yes = ⟨ "yes" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 only wrap : NameDataCon D
  only = ⟨ "only" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  wrap = ⟨ "wrap" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 f : NameIn defScope
  f = ⟨ "idP" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 bool : ∀ {@0 α} → Type α
  bool = El levelSort (TData B TSNil TSNil)
  @0 ff tt' : ∀ {@0 α} → Term α
  ff = TDataCon {d = B} no TSNil
  tt' = TDataCon {d = B} yes TSNil

  @0 ix : ∀ {@0 α} → Term α → TermS α (dataIxScope D)
  ix v = TSCons v TSNil
  @0 dt : Term mempty → Term mempty
  dt v = TData D TSNil (ix v)

  @0 test : ∀ {@0 α} → Term α → Term α
  test u = TCase {x = "z"} B (sing (dataIxScope B)) u
    (BsCons (BBranch (sing no) (sing (dataFieldScope {d = B} no)) ff)
      (BsCons (BAbsurd (sing yes) (sing (dataFieldScope {d = B} yes))) BsNil)) bool

  @0 good : CtxEmpty ⊢ test ff ∶ bool
  good = TyCase {d = B} {pars = TSNil} {ixs = TSNil} refl
    (TyData TyNil TyNil)
    (TyBsCons (TyBBranch no ff (TyDataCon TyNil))
      (TyBsCons (TyBAbsurdRed yes no ReducesTo-refl-DataCon (λ ())) TyBsNil))
    (TyDataCon TyNil)

  -- Both branches use the scrutinee reduction. The certificate
  -- transports that evidence without rerunning the branch checker.
  @0 reduced : CtxEmpty ⊢ test ff ∶ bool
  reduced = TyCase {d = B} {pars = TSNil} {ixs = TSNil} refl
    (TyData TyNil TyNil)
    (TyBsCons (TyBBranchRed no ff ReducesTo-refl-DataCon (TyDataCon TyNil))
      (TyBsCons (TyBAbsurdRed yes no ReducesTo-refl-DataCon (λ ())) TyBsNil))
    (TyDataCon TyNil)
  @0 reduced-replay : ok (runTCM (CR.certify-typing reduced) (MkTCEnv (sing sig) (fuel 12)))
  reduced-replay = tt

  @0 bad : ∀ {@0 α} {Γ : Context α} {a} → Γ ⊢ test tt' ∶ a → ⊥
  bad (TyConv t _) = bad t
  bad (TyCase _ _ (TyBsCons _ (TyBsCons (TyBAbsurd _ st) _)) _) =
    proof-indices-cannot-conflict done st
  bad (TyCase _ _ (TyBsCons _ (TyBsCons (TyBAbsurdRed _ _ r neq) _)) _)
    with ReducesTo-det r ReducesTo-refl-DataCon
  ... | refl = neq refl

  -- In an open context the index x is solved by the nullary constructor.
  -- Substituting yes cannot give any of the three branch typing rules.
  @0 nil : TermS mempty (dataParScope D)
  nil = TSNil
  @0 scr : Term mempty
  scr = TDataCon {d = D} only TSNil
  @0 br : Branch mempty only
  br = BBranch (sing only) (sing (dataFieldScope {d = D} only)) (test tt')

  @0 impossible : TyBranch {x = "y"} CtxEmpty {d = D} (sigData sig D) nil (ix tt')
    scr bool {c = only}
    br → ⊥
  impossible (TyBBranch _ _ t) = bad t
  impossible (TyBBranchUnify _ _ _ t) = bad t
  impossible (TyBBranchRed _ _ _ t) = bad t

  @0 open-unify-refuted : FieldType ous-tyBranch-unify → ⊥
  open-unify-refuted h = impossible (h {y = "y"}
    {σ = SNil ▹ "x" ↦ tt'} {Γ = CtxExtend CtxEmpty "x" bool} {d = D} only
    {pars = TSNil} {ixs = ix (TVar (⟨ "x" ⟩ inHere))}
    {u = TDataCon {d = D} only TSNil} {ret = bool}
    {rhs = test (TVar (⟨ "x" ⟩ inHere))} {Γ' = CtxEmpty}
    (ctxSubst-cons-extend ctxSubst-empty (TyDataCon TyNil) tt)
    (UStepsCons (USolutionR inHere IsVarHere ff refl refl) UStepsNil) good)

  -- Same open branch as above, with its equation retained.
  @0 at-no : ∀ {@0 α} {Γ : Context α} {u} → TermEq Γ bool u ff → ReducesTo Γ u ff
  at-no (terms _ _ _ same) = ReducesTo-refl-DataCon
  at-no (terms _ _ _ (common p q _)) with ReducesTo-det q ReducesTo-refl-DataCon
  ... | refl = p
  at-no (proofs _ _ _ ())

  @0 body-at-no : ∀ {@0 α} {Γ : Context α} {u} → TermEq Γ bool u ff → Γ ⊢ test u ∶ bool
  body-at-no e@(terms _ t _ _) = TyCase {d = B} {pars = TSNil} {ixs = TSNil} refl
    (TyData TyNil TyNil)
    (TyBsCons (TyBBranch no ff (TyDataCon TyNil))
      (TyBsCons (TyBAbsurdRed yes no (at-no e) (λ ())) TyBsNil)) t
  body-at-no (proofs _ _ _ ())

  @0 guarded : P.Valid (CtxExtend CtxEmpty "x" bool)
    (P.under bool (TVar (⟨ "x" ⟩ inHere)) ff
      (P.has (test (TVar (⟨ "x" ⟩ inHere))) bool))
  guarded = P.valid body-at-no (λ _ → body-at-no)

  @0 no-env : P.Env (SNil ▹ "x" ↦ ff) (CtxExtend CtxEmpty "x" bool) CtxEmpty
  no-env = P.extend-env P.empty (TyDataCon TyNil) tt (λ _ → TyDataCon TyNil , tt)

  @0 yes-env : P.Env (SNil ▹ "x" ↦ tt') (CtxExtend CtxEmpty "x" bool) CtxEmpty
  yes-env = P.extend-env P.empty (TyDataCon TyNil) tt (λ _ → TyDataCon TyNil , tt)

  @0 matched : P.Valid CtxEmpty (P.has (test ff) bool)
  matched = P.discharge (P.instantiate no-env guarded)
    (P.term-eq (terms (TyData TyNil TyNil) (TyDataCon TyNil) (TyDataCon TyNil) same)
      ((tt , tt) , tt , tt))

  @0 mismatched : P.Valid CtxEmpty (P.under bool tt' ff P.impossible)
  mismatched = P.valid (λ e → bad (P.now (P.instantiate yes-env guarded) e))
    (λ cs e → bad (P.later (P.instantiate yes-env guarded) cs e))

  @0 box : ∀ {@0 α} → Term α → Term α
  box u = TDataCon {d = D} wrap (TSCons u TSNil)

  -- An actual case over D. The open body test field is only typable
  -- when the selected field is no. Neither check rechecks the body.
  @0 field-var : Term (mempty ◂▸ dataFieldScope wrap)
  field-var = TVar (⟨ "f" ⟩ inHere)

  @0 guards : GC.Guards (mempty ◂▸ dataFieldScope wrap)
  guards = GC.require bool field-var ff GC.done

  @0 open-body : P.Valid (branchCtx CtxEmpty (sigCons sig D wrap) nil)
    (GC.guard guards (P.has (test field-var) bool))
  open-body = P.valid body-at-no (λ _ → body-at-no)

  @0 accepts : Set
  accepts = ok (runTCM
    (GC.Selected.check {y = "z"} {d = D} wrap nil (TSCons ff TSNil) bool (test field-var)
      guards open-body (TyCons (TyDataCon TyNil) TyNil) (tt , tt) bool)
    (MkTCEnv (sing sig) (fuel 20)))
  @0 accept-no : accepts
  accept-no = tt

  @0 rejects : Set
  rejects = ok (runTCM
    (GC.Selected.check {y = "z"} {d = D} wrap nil (TSCons tt' TSNil) bool (test field-var)
      guards open-body (TyCons (TyDataCon TyNil) TyNil) (tt , tt) bool)
    (MkTCEnv (sing sig) (fuel 20)))
  @0 reject-yes : rejects → ⊥
  reject-yes ()

  @0 branches : Branches mempty D (AllNameCon D)
  branches = BsCons (BAbsurd (sing only) (sing (dataFieldScope {d = D} only)))
    (BsCons (BBranch (sing wrap) (sing (dataFieldScope {d = D} wrap)) (test field-var)) BsNil)

  @0 selected : CtxEmpty ⊢ test ff ∶ bool
  selected = GC.Selected.iota {y = "z"} {d = D} wrap nil (TSCons ff TSNil) bool (test field-var)
    guards open-body (TyCons (TyDataCon TyNil) TyNil) (tt , tt)
    (terms (TyData TyNil TyNil) (TyDataCon TyNil) (TyDataCon TyNil) same , tt)

  @0 safe-case : Term mempty
  safe-case = TCase {x = "z"} D (sing (dataIxScope D)) (box ff) branches bool

  @0 safe-source : CtxEmpty ⊢ safe-case ∶ bool
  safe-source = TyCase {d = D} {pars = nil} {ixs = ix ff} refl
    (TyData TyNil TyNil)
    (TyBsCons (TyBAbsurdRed only wrap ReducesTo-refl-DataCon (λ ()))
      (TyBsCons (GC.Selected.branch {y = "z"} {d = D} wrap nil (TSCons ff TSNil) bool (test field-var)
        ReducesTo-refl-DataCon selected) TyBsNil))
    (TyDataCon (TyCons (TyDataCon TyNil) TyNil))

  @0 safe-run : EvalC safe-case ff
  safe-run = EvCCaseBranch {c = wrap} EvCDataCon refl
    (EvCCaseBranch {c = no} EvCDataCon refl EvCDataCon)

  @0 safe-certificate : CR.Preserved safe-case bool
  safe-certificate = CR.certified (TyData TyNil TyNil) safe-source ff safe-run (TyDataCon TyNil)

  @0 safe-preservation : ∀ {v} → EvalC safe-case v → CtxEmpty ⊢ v ∶ bool
  safe-preservation = CR.Preserved.subject-reduction safe-certificate

  @0 program : Term mempty
  program = TCase {x = "z"} D (sing (dataIxScope D)) (box tt')
    (BsCons (BAbsurd (sing only) (sing (dataFieldScope {d = D} only)))
      (BsCons (BBranch (sing wrap) (sing (dataFieldScope {d = D} wrap))
        (box (test (TVar (⟨ "f" ⟩ inHere))))) BsNil))
    (El levelSort (TData D TSNil (ix ff)))

  @0 result : Term mempty
  result = box (test tt')

  @0 runs : EvalC program result
  runs = EvCCaseBranch {c = wrap} EvCDataCon refl EvCDataCon

  @0 untypable : ∀ {a} → CtxEmpty ⊢ result ∶ a → ⊥
  untypable (TyConv t _) = untypable t
  untypable (TyDataCon (TyCons t _)) = bad t

  @0 declared : Type mempty
  declared = El levelSort (dt ff)

  -- The only signature-specific fact needed for inversion is the
  -- computational type of D's first index.
  @0 position : RI.Slot (dataIxScope D)
  position = RI.first

  @0 bool-index : ∀ ps → RI.Computational position B (instDataIxTel (sigData sig D) ps)
  bool-index TSNil = RI.computational refl

  @0 wrong-index-impossible : CtxEmpty ⊢ box tt' ∶ declared → ⊥
  wrong-index-impossible t with RI.Family.reachable D t
  ... | RI.Family.reached TSNil _ path =
    RI.Observe.conflict D position B bool-index {c = yes} {c' = no}
      (λ ()) path ReducesTo-refl-DataCon ReducesTo-refl-DataCon

  @0 reachable : ∀ {u} → CtxEmpty ⊢ box u ∶ declared → TermEq CtxEmpty bool u ff
  reachable t with RI.Family.reachable D t
  ... | RI.Family.reached TSNil (TyCons tu TyNil) path =
    RI.Observe.equation D position B bool-index {a = bool} {c = no}
      (λ where TSNil → refl) path ReducesTo-refl-DataCon
      (TyData TyNil TyNil) tu (TyDataCon TyNil)

-- Exercise dispatch directly, so the general validator cannot mask a
-- failed guard by falling back to checking the instantiated body.
opaque
  unfolding ScopeThings RScope ScopeCheckThings telescopeDrop shrinkFromCut shrinkContext idShrinkSubst
    sig B D no yes wrap ff tt' bool box ix nil field-var test good checkIsCtxVar
    UR.guards UR.match UR.shrink UR.swap TF.check-solved TF.Solved CR.check-residual CR.close-refined BR.Replay.rebuild

  @0 unified : (i : Term mempty) → TyBranch {x = "z"} CtxEmpty (sigData sig D)
    nil (ix ff) (box i) bool (BBranch (sing wrap) (sing (dataFieldScope {d = D} wrap)) (test field-var))
  unified i = TyBBranchUnify wrap (test field-var)
    (UStepsCons (USolutionL inHere IsVarHere ff refl refl) UStepsNil) good

  -- A solved open equation still needs its guard. It cannot be
  -- certified for arbitrary substitutions by the structural path.
  @0 unguarded : ok (runTCM (CR.certify-branches {d = D} {x = "z"}
    (TyBsCons (unified ff) TyBsNil)) (MkTCEnv (sing sig) (fuel 20))) → ⊥
  unguarded ()

  @0 replay : (i : Term mempty) → Set
  replay i = ok (runTCM
    (CR.dispatch {y = "z"} {d = D} {u = box i} {c = wrap} {us = TSCons i TSNil}
      {pars = nil} {ixs = ix ff} {ret = bool} EvCDataCon (unified i))
    (MkTCEnv (sing sig) (fuel 20)))

  @0 replay-no : replay ff
  replay-no = tt

  @0 replay-yes-impossible : replay tt' → ⊥
  replay-yes-impossible ()

  -- Ask the actual checker to produce the unification trace.
  @0 field-result : Either String (TyBranch {x = "z"} CtxEmpty (sigData sig D)
    nil (ix ff) (box ff) bool (BBranch (sing wrap) (sing (dataFieldScope {d = D} wrap)) field-var))
  field-result = runTCM
    (checkBranchFallback {x = "z"} {{fl = fuel 20}} {d = D} CtxEmpty wrap (sing (dataFieldScope {d = D} wrap))
      field-var (sigData sig D) nil (ix ff) (box ff) bool)
    (MkTCEnv (sing sig) (fuel 20))

  @0 from-unifier : TyBranch {x = "z"} CtxEmpty (sigData sig D)
    nil (ix ff) (box ff) bool (BBranch (sing wrap) (sing (dataFieldScope {d = D} wrap)) field-var) → Set
  from-unifier t@(TyBBranchUnify _ _ _ _) = ok (runTCM
    (CR.dispatch {y = "z"} {d = D} {u = box ff} {c = wrap} {us = TSCons ff TSNil}
      {pars = nil} {ixs = ix ff} {ret = bool} EvCDataCon t)
    (MkTCEnv (sing sig) (fuel 20)))
  from-unifier _ = ⊥

  @0 field-accepted : ok field-result
  field-accepted = tt
  @0 automatic-replay : from-unifier (extract field-result field-accepted)
  automatic-replay = tt

  -- A right solution removes x while y survives. The refined body
  -- reads y, so replay must also validate the nonempty residual context.
  @0 two-fields : Context (mempty ▸ "y" ▸ "x")
  two-fields = CtxExtend (CtxExtend CtxEmpty "y" bool) "x" bool

  @0 right-eq : TelescopicEq (mempty ▸ "y" ▸ "x") ("i" ◂ mempty)
  right-eq = TelEq (TSCons ff TSNil) (TSCons (TVar (⟨ "x" ⟩ inHere)) TSNil)
    (ExtendTel QOmega "i" bool EmptyTel)

  @0 right-solution : UnificationSteps two-fields right-eq
    (CtxExtend CtxEmpty "y" bool) (TelEq TSNil TSNil EmptyTel)
  right-solution = UStepsCons (USolutionR inHere IsVarHere ff refl refl) UStepsNil

  @0 remaining-field : Set
  remaining-field = ok (runTCM
    (CR.refined right-solution ((SNil ▹ "y" ↦ tt') ▹ "x" ↦ ff)
      (TVar (⟨ "y" ⟩ inThere inHere)) bool bool TyTVar)
    (MkTCEnv (sing sig) (fuel 20)))
  @0 remaining-accepted : remaining-field
  remaining-accepted = tt

  -- x agrees with no, but the surviving y is a level, not a Boolean.
  @0 invalid-remaining : Set
  invalid-remaining = ok (runTCM
    (CR.refined right-solution ((SNil ▹ "y" ↦ TLZero) ▹ "x" ↦ ff)
      (TVar (⟨ "y" ⟩ inThere inHere)) bool bool TyTVar)
    (MkTCEnv (sing sig) (fuel 20)))
  @0 remaining-rejected : invalid-remaining → ⊥
  remaining-rejected ()

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig B D no wrap ff ix bool box declared
    field-var nil UR.guards test

  @0 reachable-body : ∀ {u} → CtxEmpty ⊢ box u ∶ declared → CtxEmpty ⊢ test u ∶ bool
  reachable-body t = body-at-no (reachable t)

  @0 generated-guards : GC.Guards (mempty ◂▸ dataFieldScope {d = D} wrap)
  generated-guards = UR.guards (singScope (branchCtx CtxEmpty (sigCons sig D wrap) nil))
    (branchIndexEq CtxEmpty (sigData sig D) (sigCons sig D wrap)
      (sing (dataFieldScope {d = D} wrap)) nil (ix ff))

  @0 actual-fields : Term mempty → (mempty ◂▸ dataFieldScope {d = D} wrap) ⇒ mempty
  actual-fields u = extSubst SNil (TSCons {x = "f"} u TSNil)

  @0 reachable-guards : ∀ {u} → CtxEmpty ⊢ box u ∶ declared
    → GC.Satisfied (actual-fields u) generated-guards
  reachable-guards t = reachable t , tt

-- A surviving lambda is not handled by synEqTerm. It is checked at
-- its function type, but need not be compared with itself.
opaque
  unfolding ScopeThings RScope ScopeCheckThings telescopeDrop shrinkFromCut shrinkContext idShrinkSubst
    sig B D no only tt' ff bool right-eq right-solution two-fields ix UR.guards UR.match
    UR.swap swapPosSubst swapPosSubst2 swapTopSubst UR.shrink TF.check-solved TF.Solved DT.compare-spine
    CR.check-residual CR.close-refined BR.Replay.rebuild box wrap
    substType-substTop substTel-substTop composeSubst-extSubst

  @0 fn : Type mempty
  fn = El (piSort {x = "z"} levelSort levelSort) (TPi QOmega "z" bool bool)
  @0 fn-ctx : Context (mempty ▸ "y")
  fn-ctx = CtxExtend CtxEmpty "y" fn
  @0 fn-steps : UnificationSteps (CtxExtend fn-ctx "x" bool) right-eq
    fn-ctx (TelEq TSNil TSNil EmptyTel)
  fn-steps = UStepsCons (USolutionR inHere IsVarHere ff refl refl) UStepsNil

  @0 fn-actual : Term mempty → (mempty ▸ "y" ▸ "x") ⇒ mempty
  fn-actual u = (SNil ▹ "y" ↦ TLam "z" (TVar (⟨ "z" ⟩ inHere))) ▹ "x" ↦ u

  @0 old-match-fails : ok (runTCM (UR.Trace.verify fn-steps (fn-actual ff))
    (MkTCEnv (sing sig) (fuel 24))) → ⊥
  old-match-fails ()

  @0 replay-fn : Term mempty → Set
  replay-fn u = ok (runTCM
    (CR.refined fn-steps (fn-actual u)
      (TApp (TVar (⟨ "y" ⟩ inThere inHere)) ff) bool bool
      (TyApp {x = "z"} {c = bool} {q = QOmega} {b = bool} TyTVar (TyDataCon TyNil)))
    (MkTCEnv (sing sig) (fuel 24)))

  @0 surviving-lambda : replay-fn ff
  surviving-lambda = tt

  -- A convertible solution satisfies the guard but fails exact
  -- reconstruction. Structural replay can still reuse the lambda.
  @0 annotated-no : Term mempty
  annotated-no = TAnn ff bool
  @0 guard-only : GC.Satisfied (fn-actual annotated-no)
    (UR.guards (singScope (CtxExtend fn-ctx "x" bool)) right-eq)
  guard-only = terms (TyData TyNil TyNil) (TyDataCon TyNil) (TyAnn TyLZero (TyData TyNil TyNil) (TyDataCon TyNil))
    (common ReducesTo-refl-DataCon (evalC-reduces (EvCAnn EvCDataCon)) tt) , tt

  @0 not-exact : TF.Plan.Exact (TF.trace fn-steps) (fn-actual annotated-no) → ⊥
  not-exact (() , _)
  @0 no-factor : ∀ ψ → composeSubst (UR.Trace.solution fn-steps (fn-actual annotated-no)) ψ
    ≡ fn-actual annotated-no → ⊥
  no-factor ψ eq = not-exact (TF.Plan.necessary (TF.trace fn-steps) {ψ = ψ} eq)
  @0 replay-without-factor : replay-fn annotated-no
  replay-without-factor = tt

  -- The same solution after moving x underneath the surviving y.
  @0 swapped : UnificationSteps (CtxExtend fn-ctx "x" bool) right-eq
    fn-ctx (TelEq TSNil TSNil EmptyTel)
  swapped = UStepsCons (USwap SPTop (SwapTop {ax' = bool} refl))
    (UStepsCons (USolutionR (inThere inHere) (IsVarThereExt IsVarHere) ff refl refl) UStepsNil)

  @0 swapped-accepted : ok (runTCM (TF.verify swapped (fn-actual ff))
    (MkTCEnv (sing sig) (fuel 24)))
  swapped-accepted = tt

  -- The solved variable changes the dependent result type D x.
  -- The branch body itself is unchanged, so a local cast suffices.
  @0 replay-index : Term mempty → Set
  replay-index u = ok (runTCM
    (CR.refined right-solution ((SNil ▹ "y" ↦ ff) ▹ "x" ↦ u)
      (TDataCon {d = D} only TSNil)
      (El levelSort (TData D TSNil (ix (TVar (⟨ "x" ⟩ inHere)))))
      (El levelSort (TData D TSNil (ix u))) (TyDataCon TyNil))
    (MkTCEnv (sing sig) (fuel 24)))
  @0 convertible-index : replay-index annotated-no
  convertible-index = tt
  @0 wrong-index : replay-index tt' → ⊥
  wrong-index ()

  -- The guard supplies typing for the actual annotated endpoint.
  @0 changed : Set
  changed = ok (runTCM
    (CR.refined right-solution ((SNil ▹ "y" ↦ ff) ▹ "x" ↦ annotated-no)
      (TVar (⟨ "x" ⟩ inHere)) bool bool (TyDataCon TyNil))
    (MkTCEnv (sing sig) (fuel 24)))
  @0 changed-body : changed
  changed-body = tt

  @0 changed-app : Set
  changed-app = ok (runTCM
    (CR.refined fn-steps (fn-actual annotated-no)
      (TApp (TVar (⟨ "y" ⟩ inThere inHere)) (TVar (⟨ "x" ⟩ inHere))) bool bool
      (TyApp {x = "z"} {c = bool} {q = QOmega} {b = bool} TyTVar (TyDataCon TyNil)))
    (MkTCEnv (sing sig) (fuel 24)))
  @0 changed-argument : changed-app
  changed-argument = tt

  @0 changed-box : Set
  changed-box = ok (runTCM
    (CR.refined right-solution ((SNil ▹ "y" ↦ ff) ▹ "x" ↦ annotated-no)
      (box (TVar (⟨ "x" ⟩ inHere)))
      (El levelSort (TData D TSNil (ix (TVar (⟨ "x" ⟩ inHere)))))
      (El levelSort (TData D TSNil (ix annotated-no)))
      (TyDataCon (TyCons (TyDataCon TyNil) TyNil)))
    (MkTCEnv (sing sig) (fuel 24)))
  @0 changed-field : changed-box
  changed-field = tt

  -- A valid guard elsewhere cannot replace no with yes.
  @0 replace-no : Term mempty → Set
  replace-no v = ok (runTCM
    (BR.Replay.rebuild (fn-actual annotated-no)
      (UR.guards (singScope (CtxExtend fn-ctx "x" bool)) right-eq) guard-only CR.lift-closed CR.certify-typing
      v bool (TyDataCon {d = B} {c = no} {pars = TSNil} TyNil))
    (MkTCEnv (sing sig) (fuel 24)))
  @0 unrelated : replace-no tt' → ⊥
  unrelated ()

  -- The distant edge comes first and points backwards. Both endpoints
  -- reduce to no, even when the middle edge is absent.
  @0 twice thrice : Term mempty
  twice = TAnn annotated-no bool
  thrice = TAnn twice bool

  @0 path : GC.Guards mempty → GC.Guards mempty
  path middle = GC.require bool thrice twice (GC.require bool ff annotated-no middle)

  @0 across : (gs : GC.Guards mempty) → GC.Satisfied SNil gs → Set
  across gs ps = ok (runTCM
    (BR.Replay.rebuild SNil gs ps CR.lift-closed CR.certify-typing thrice bool
      (TyDataCon {d = B} {c = no} {pars = TSNil} TyNil))
    (MkTCEnv (sing sig) (fuel 24)))

  @0 far : TermEq CtxEmpty bool thrice twice
  far = terms (TyData TyNil TyNil)
    (TyAnn TyLZero (TyData TyNil TyNil) (TyAnn TyLZero (TyData TyNil TyNil) (TyAnn TyLZero (TyData TyNil TyNil) (TyDataCon TyNil)))) (TyAnn TyLZero (TyData TyNil TyNil) (TyAnn TyLZero (TyData TyNil TyNil) (TyDataCon TyNil)))
    (common (evalC-reduces (EvCAnn (EvCAnn (EvCAnn EvCDataCon))))
            (evalC-reduces (EvCAnn (EvCAnn EvCDataCon))) tt)

  @0 near : TermEq CtxEmpty bool ff annotated-no
  near = fst guard-only

  @0 middle : TermEq CtxEmpty bool twice annotated-no
  middle = terms (TyData TyNil TyNil)
    (TyAnn TyLZero (TyData TyNil TyNil) (TyAnn TyLZero (TyData TyNil TyNil) (TyDataCon TyNil))) (TyAnn TyLZero (TyData TyNil TyNil) (TyDataCon TyNil))
    (common (evalC-reduces (EvCAnn (EvCAnn EvCDataCon)))
            (evalC-reduces (EvCAnn EvCDataCon)) tt)

  @0 linked : Set
  linked = across (path (GC.require bool twice annotated-no GC.done))
    (far , near , middle , tt)
  @0 connected : linked
  connected = tt

  @0 split-path : Set
  split-path = across (path GC.done) (far , near , tt)
  @0 disconnected : split-path → ⊥
  disconnected ()

  -- The closed guards may be used underneath z, but cannot supply z.
  @0 beneath : Term (mempty ▸ "z") → Set
  beneath v = ok (runTCM
    (BR.Replay.rebuild SNil (path (GC.require bool twice annotated-no GC.done))
      (far , near , middle , tt) CR.lift-closed CR.certify-typing (TLam "z" v) fn
      (TyLam {x = "z"} {a = bool} {b = bool} {q = QOmega} (TyDataCon {d = B} {c = no} {pars = TSNil} TyNil)))
    (MkTCEnv (sing sig) (fuel 24)))
  @0 weakened-chain : beneath (substTerm SNil thrice)
  weakened-chain = tt
  @0 no-capture : beneath (TVar (⟨ "z" ⟩ inHere)) → ⊥
  no-capture ()

  @0 lambda-branch : Set
  lambda-branch = ok (runTCM
    (CR.refined right-solution ((SNil ▹ "y" ↦ ff) ▹ "x" ↦ annotated-no)
      (TLam "z" (TVar (⟨ "x" ⟩ inThere inHere)))
      (El (piSort {x = "z"} levelSort levelSort) (TPi QOmega "z" bool bool))
      fn (TyLam (TyDataCon TyNil)))
    (MkTCEnv (sing sig) (fuel 24)))
  @0 changed-lambda : lambda-branch
  changed-lambda = tt

@0 branch-globals : Globals
branch-globals = ig
