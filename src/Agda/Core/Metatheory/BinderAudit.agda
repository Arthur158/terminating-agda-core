{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.TCM.Instances
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ctxSubst-keep-extend; ctxSubst-cons-extend)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (weakenType-id; weakenTerm-id)
open import Agda.Core.Metatheory.BranchAudit
open import Agda.Core.Metatheory.StableConversion using (TermEq)
import Agda.Core.Metatheory.GuardChain as Chain
import Agda.Core.Metatheory.GuardedCase as GC
import Agda.Core.Metatheory.BodyReplay as BR
import Agda.Core.Metatheory.BinderTransport as BT
import Agda.Core.Metatheory.DependentTransport as DT
import Agda.Core.Metatheory.CheckedReduction as CR
import Agda.Core.Metatheory.UnificationReplay as UR
import Agda.Core.Metatheory.TraceFactor as TF
import Agda.Core.Metatheory.PairedBinders as PB
import Agda.Core.Metatheory.TypedSubstitution as TS
import Agda.Core.Metatheory.SubstitutionCongruence as C
import Agda.Core.Metatheory.PersistentTyping as P
open import Agda.Core.Metatheory.CoreSubjectReduction using (ctxSubst-empty; ReducesTo-refl-DataCon)
open import Agda.Core.Metatheory.StableConversion using (common)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCAnn; EvCDataCon)

module Agda.Core.Metatheory.BinderAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig B D no yes wrap ff tt' bool ix box
    annotated-no right-eq right-solution two-fields UR.guards UR.match UR.shrink UR.swap
    TF.check-solved TF.Solved CR.check-residual CR.close-refined BR.Replay.rebuild
    DT.compare-spine BT.extend telescopeDrop shrinkFromCut shrinkContext idShrinkSubst
    ctxSubst-keep-extend ctxSubst-cons-extend weakenType-id weakenTerm-id coerce-subRefl
    PB.align extScope substExtScopeKeep

  @0 indexed : ∀ {@0 α} → Term α → Type α
  indexed u = El levelSort (TData D TSNil (ix u))

  @0 endo : ∀ {@0 α} → Term α → Type α
  endo i = El (piSort {x = "z"} levelSort levelSort)
    (TPi QOmega "z" (indexed i) (indexed (weakenTerm (subBindDrop subRefl) i)))

  @0 ident : ∀ {@0 α} → Term α
  ident = TLam "z" (TVar (⟨ "z" ⟩ inHere))

  @0 original : CtxEmpty ⊢ ident ∶ endo ff
  original = TyLam TyTVar

  -- This test invokes rebind without the whole-function cast fallback.
  @0 rebuild-id : Term mempty → Set
  rebuild-id i = ok (runTCM (BT.rebind CR.certify-typing (endo i) original)
    (MkTCEnv (sing sig) (fuel 48)))
  @0 new-variable : rebuild-id annotated-no
  new-variable = tt
  @0 wrong-domain : rebuild-id tt' → ⊥
  wrong-domain ()

  @0 function-cast : Term mempty → Set
  function-cast i = ok (runTCM (DT.bridge CtxEmpty (endo ff) (endo i))
    (MkTCEnv (sing sig) (fuel 48)))
  @0 changed-function : function-cast annotated-no
  changed-function = tt
  @0 wrong-function : function-cast tt' → ⊥
  wrong-function ()

  -- The unifier eliminates x. Both the domain and codomain mention x.
  @0 branch-id : Set
  branch-id = ok (runTCM
    (CR.refined right-solution ((SNil ▹ "y" ↦ ff) ▹ "x" ↦ annotated-no)
      ident (endo (TVar (⟨ "x" ⟩ inHere))) (endo annotated-no) (TyLam TyTVar))
    (MkTCEnv (sing sig) (fuel 48)))
  @0 changed-binder : branch-id
  changed-binder = tt

  -- The target also changes inside the syntax of the annotation.
  @0 branch-ann : Set
  branch-ann = ok (runTCM
    (CR.refined right-solution ((SNil ▹ "y" ↦ ff) ▹ "x" ↦ annotated-no)
      (TAnn ident (endo (TVar (⟨ "x" ⟩ inHere))))
      (endo (TVar (⟨ "x" ⟩ inHere))) (endo annotated-no) (TyAnn (TyLMax TyLZero TyLZero) (TyPi TyLZero TyLZero (TyData TyNil (TyCons (TyDataCon TyNil) TyNil)) (TyData TyNil (TyCons (TyDataCon TyNil) TyNil))) (TyLam TyTVar)))
    (MkTCEnv (sing sig) (fuel 48)))
  @0 changed-annotation : branch-ann
  changed-annotation = tt

  -- The middle term has two different types along the path.
  @0 mixed : TCM (TermEq CtxEmpty (indexed annotated-no)
    (TAnn (box ff) (indexed ff)) (TAnn (box ff) (indexed annotated-no)))
  mixed = do
    let l = TAnn (box ff) (indexed ff)
        r = TAnn (box ff) (indexed annotated-no)
        gs = GC.require (indexed ff) l (box ff)
          (GC.require (indexed annotated-no) (box ff) r GC.done)
    ps ← GC.solve SNil gs
    reached ← Chain.closure SNil gs ps l
    case Chain.find (indexed annotated-no) r reached of λ where
      Nothing → tcError "Missing mixed path"
      (Just p) → return p

  @0 mixed-success : ok (runTCM mixed (MkTCEnv (sing sig) (fuel 48)))
  mixed-success = tt

  -- x is instantiated by two convertible Booleans. Under z : B the
  -- second field depends on z, while the third still depends on x.
  @0 images : TS.Pair (CtxExtend CtxEmpty "x" bool) CtxEmpty
    (SNil ▹ "x" ↦ ff) (SNil ▹ "x" ↦ annotated-no)
  images = TS.pair
    (ctxSubst-cons-extend ctxSubst-empty (TyDataCon TyNil) tt)
    (ctxSubst-cons-extend ctxSubst-empty (TyAnn TyLZero (TyData TyNil TyNil) (TyDataCon TyNil)) (tt , (tt , tt) , tt))
    (C.extend C.empty (common ReducesTo-refl-DataCon (evalC-reduces (EvCAnn EvCDataCon)) tt))

  @0 shape : RScope Name
  shape = "z" ◂ "w" ◂ "t" ◂ mempty {{iMonoidRScope}}
  @0 source : Telescope (mempty ▸ "x") shape
  source = ExtendTel QOmega "z" bool
    (ExtendTel QOmega "w" (indexed (TVar (⟨ "z" ⟩ inHere)))
      (ExtendTel QOmega "t" (indexed (TVar (⟨ "x" ⟩ inThere (inThere inHere)))) EmptyTel))

  @0 target : Qty → Term (mempty ▸ "z" ▸ "w") → Telescope mempty shape
  target q i = ExtendTel QOmega "z" bool
    (ExtendTel QOmega "w" (indexed (TVar (⟨ "z" ⟩ inHere)))
      (ExtendTel q "t" (indexed i) EmptyTel))

  @0 lifted : Qty → Term (mempty ▸ "z" ▸ "w") → Set
  lifted q i = ok (runTCM (PB.align images (sing shape) source (target q i))
    (MkTCEnv (sing sig) (fuel 48)))
  @0 third-domain : lifted QOmega (TAnn (TAnn ff bool) bool)
  third-domain = tt
  @0 wrong-tail : lifted QOmega tt' → ⊥
  wrong-tail ()
  @0 wrong-quantity : lifted Q0 ff → ⊥
  wrong-quantity ()

  -- Obtain both typings of the final field at D no from its original
  -- variable derivation, with the three target variables still open.
  @0 common-goal : Set
  common-goal =
    (let ctx = addContextTel CtxEmpty (target QOmega (TAnn (TAnn ff bool) bool))
         t : Term (mempty {{iMonoidScope}} ▸ "z" ▸ "w" ▸ "t")
         t = TVar (⟨ "t" ⟩ inHere)
     in (ctx ⊢ t ∶ indexed ff) × (ctx ⊢ t ∶ indexed ff))
  @0 common-type : TCM common-goal
  common-type = do
    env ← PB.align images (sing shape) source (target QOmega (TAnn (TAnn ff bool) bool))
    p ← CR.certify-typing {Γ = addContextTel (CtxExtend CtxEmpty "x" bool) source}
      {u = TVar (⟨ "t" ⟩ inHere)} TyTVar
    cv ← DT.bridge (addContextTel CtxEmpty (target QOmega (TAnn (TAnn ff bool) bool)))
      (indexed (TAnn ff bool)) (indexed ff)
    return (PB.at-left env p cv)

  @0 both-fields : ok (runTCM common-type (MkTCEnv (sing sig) (fuel 48)))
  both-fields = tt

  -- A correct domain alone must not justify the wrong codomain.
  @0 bad-result : Set
  bad-result = ok (runTCM
    (BT.rebind CR.certify-typing
      (El (piSort {x = "z"} levelSort levelSort)
        (TPi QOmega "z" (indexed annotated-no) (indexed tt'))) original)
    (MkTCEnv (sing sig) (fuel 48)))
  @0 wrong-codomain : bad-result → ⊥
  wrong-codomain ()

  -- In (z : B) → (w : D z) → D i, the second domain depends on
  -- the first variable. Only the innermost codomain changes.
  @0 nested : Term (mempty ▸ "z" ▸ "w") → Type mempty
  nested i = El (piSort {x = "z"} levelSort (piSort {x = "w"} levelSort levelSort))
    (TPi QOmega "z" bool (El (piSort {x = "w"} levelSort levelSort)
      (TPi QOmega "w" (indexed (TVar (⟨ "z" ⟩ inHere))) (indexed i))))
  @0 nested-cast : Term (mempty ▸ "z" ▸ "w") → Set
  nested-cast i = ok (runTCM (DT.bridge CtxEmpty (nested ff) (nested i))
    (MkTCEnv (sing sig) (fuel 48)))
  @0 nested-accepted : nested-cast (TAnn ff bool)
  nested-accepted = tt
  @0 nested-rejected : nested-cast tt' → ⊥
  nested-rejected ()

  @0 type-images : TCM (TS.Formed CtxEmpty (indexed ff) (indexed annotated-no))
  type-images = do
    p ← CR.certify-typing {Γ = CtxExtend CtxEmpty "x" bool}
      {u = TData D TSNil (ix (TVar (⟨ "x" ⟩ inHere)))} {a = sortType levelSort}
      (TyData TyNil (TyCons TyTVar TyNil))
    cv ← DT.bridge CtxEmpty (indexed ff) (indexed annotated-no)
    return (PB.formed {a = indexed (TVar (⟨ "x" ⟩ inHere))} images p cv)

  @0 formed-images : ok (runTCM type-images (MkTCEnv (sing sig) (fuel 48)))
  formed-images = tt
