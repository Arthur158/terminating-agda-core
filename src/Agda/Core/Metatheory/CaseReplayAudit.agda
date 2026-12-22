{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
import Agda.Core.Metatheory.FrameCompleteness as FC
import Agda.Core.Metatheory.NeutralSearchBound as NB
import Agda.Core.Metatheory.ConversionArguments as Arg
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk; TCMOk; _≤F_)
open import Agda.Core.Name
open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Converter using (convertNeutral)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract; ok)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations)
import Agda.Core.Metatheory.NeutralImages as N
import Agda.Core.Metatheory.EquationConversion as C
import Agda.Core.Metatheory.ReverseDomain as R
import Agda.Core.Metatheory.NeutralTransport as Forward
import Agda.Core.Metatheory.ComputingApplication as Compute

module Agda.Core.Metatheory.CaseReplayAudit where

private
  lev : Qty × RawType
  lev = QOmega , REl (RSTyp RLZero) RLevel
  rs = MkRawSignature []
    (MkRawDataEntry "D" (RSTyp RLZero) [] (lev ∷ [])
      (MkRawConEntry "k" (lev ∷ []) (RVar 0 ∷ []) ∷
       MkRawConEntry "other" [] (RLZero ∷ []) ∷ []) ∷
     MkRawDataEntry "E" (RSTyp RLZero) [] (lev ∷ []) [] ∷ []) []
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope
  checked : ok (checkRawSignature (fuel 24))
  checked = tt

  instance
    @0 sig : Signature
    sig = fst (extract (checkRawSignature (fuel 24)) checked)

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig extScope subExtScope subToSubst
    substExtScopeKeep
  @0 D : NameData
  D = ⟨ "D" ⟩ (Zero ⟨ IsZero refl ⟩)
  @0 k other : NameDataCon D
  k = ⟨ "k" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  other = ⟨ "other" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

  @0 atIndex : Term mempty → Type mempty
  atIndex l = El levelSort (TData D TSNil (TSCons {x = "i"} l TSNil))

  @0 result : ∀ {@0 α} → Term α → Type α
  result l = sortType (STyp (TLSuc l))

  -- Keep an annotation on only one side, both in the motive and the
  -- constructor branch. Replaying the saved reductions should suffice.
  @0 mark : ∀ {@0 α} → Bool → Type α → Type α
  mark False a = a
  mark True (El s u) = El s (TAnn u (sortType s))

  @0 motive : ∀ {@0 α} (x : Name) → Type (α ◂▸ dataIxScope D ▸ x)
  motive x = result (TVar (⟨ "i" ⟩ (inThere inHere)))

  @0 wrap : ∀ {@0 α} → Bool → Term α → Term α
  wrap False l = TSort (STyp l)
  wrap True l = TAnn (TSort (STyp l)) (result l)

  @0 arms : ∀ {@0 α} → Bool → Branches α D (AllNameCon D)
  arms b = BsCons (BBranch (sing k) (sing (dataFieldScope {d = D} k))
      (wrap b (TVar (⟨ "f" ⟩ inHere))))
    (BsCons (BBranch (sing other) (sing []) (wrap False TLZero)) BsNil)

  @0 split : (v x : Name) → Bool → Term (mempty ▸ v)
  split v x b = TCase {x = x} D (sing (dataIxScope D)) (TVar (⟨ v ⟩ inHere))
    (arms b) (mark b (motive x))

  @0 source : CtxExtend CtxEmpty "u" (atIndex TLZero) ⊢
    split "u" "x" False ~ split "u" "y" True ∶ result TLZero
  source = CNCase D (sing _) (sing _) (arms False) (arms True) (motive "x") (mark True (motive "y"))
    (CNVar refl) ReducesTo-refl-Data
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl))
    (CBranchesCons (CBBranch k (sing k) (sing _) (sing _) _ _
      (CRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CRefl))
    (CBranchesCons (CBBranch other (sing other) (sing _) (sing _) _ _ CRefl) CBranchesNil))

  @0 attempt : (b : Type mempty) → TCM (Σ[ t ∈ Type (mempty ▸ "v") ]
    CtxExtend CtxEmpty "v" b ⊢ split "v" "y" True ~ split "v" "x" False ∶ t)
  attempt b = R.Target.rebuild {Δ = CtxExtend CtxEmpty "v" b}
    (C.rebind (atIndex TLZero) b (equations (R.unit-law CtxEmpty)) ,
     N.lift (atIndex TLZero) b (N.unit CtxEmpty)) source

  @0 reindexed : CtxExtend CtxEmpty "v" (atIndex (TLSuc TLZero)) ⊢
    split "v" "y" True ~ split "v" "x" False ∶ mark True (result (TLSuc TLZero))
  reindexed = snd (extract (runTCM (attempt (atIndex (TLSuc TLZero)))
    (MkTCEnv (sing sig) (fuel 0))) tt)

  @0 rejected : ok (runTCM (attempt levelType) (MkTCEnv (sing sig) (fuel 8))) → ⊥
  rejected ()

  @0 fresh-fails : ok (runTCM (convertNeutral {{fl = None}}
    (CtxExtend CtxEmpty "v" (atIndex (TLSuc TLZero))) (split "v" "y" True)
    (split "v" "x" False)) (MkTCEnv (sing sig) (fuel 0))) → ⊥
  fresh-fails ()

  @0 E : NameData
  E = ⟨ "E" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 other-type : Type mempty
  other-type = El levelSort (TData E TSNil (TSCons {x = "i"} TLZero TSNil))

  @0 wrong-family : ok (runTCM (attempt other-type) (MkTCEnv (sing sig) (fuel 8))) → ⊥
  wrong-family ()

  @0 left-typed : ok (runTCM (checkType (CtxExtend CtxEmpty "v" (atIndex (TLSuc TLZero)))
    (split "v" "y" True) (mark True (result (TLSuc TLZero)))) (MkTCEnv (sing sig) (fuel 32)))
  left-typed = tt

  @0 right-typed : ok (runTCM (checkType (CtxExtend CtxEmpty "v" (atIndex (TLSuc TLZero)))
    (split "v" "x" False) (result (TLSuc TLZero))) (MkTCEnv (sing sig) (fuel 32)))
  right-typed = tt

  -- Instantiate an actual free index and rename the scrutinee. Both the
  -- constructor field and the index bound by the motive must stay fresh.
  @0 openCtx : Context (mempty ▸ "n" ▸ "u")
  openCtx = CtxExtend (CtxExtend CtxEmpty "n" levelType) "u"
    (El levelSort (TData D TSNil (TSCons {x = "i"} (TVar (⟨ "n" ⟩ inHere)) TSNil)))

  @0 openSplit : (x : Name) → Bool → Term (mempty ▸ "n" ▸ "u")
  openSplit x b = TCase {x = x} D (sing _) (TVar (⟨ "u" ⟩ inHere))
    (arms b) (mark b (motive x))

  @0 indexed : openCtx ⊢ openSplit "x" False ~ openSplit "y" True ∶
    result (TVar (⟨ "n" ⟩ inThere inHere))
  indexed = CNCase D (sing _) (sing _) (arms False) (arms True) (motive "x") (mark True (motive "y"))
    (CNVar refl) ReducesTo-refl-Data
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl))
    (CBranchesCons (CBBranch k (sing k) (sing _) (sing _) _ _
      (CRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CRefl))
    (CBranchesCons (CBBranch other (sing other) (sing _) (sing _) _ _ CRefl) CBranchesNil))

  @0 forward-law : (b : Type mempty) →
    Equations ((SNil ▹ "n" ↦ TLSuc TLZero) ▹ "u" ↦ TVar (⟨ "v" ⟩ inHere))
      openCtx (CtxExtend CtxEmpty "v" b)
  forward-law b = equations λ where
    (Zero ⟨ IsZero refl ⟩) _ ()
    (Suc _ ⟨ IsSuc (IsZero refl) ⟩) _ ()
    (Suc _ ⟨ IsSuc (IsSuc ()) ⟩)

  @0 forward : (b : Type mempty) → TCM (CtxExtend CtxEmpty "v" b ⊢
    split "v" "x" False ~ split "v" "y" True ∶ result (TLSuc TLZero))
  forward b = Forward.At.transport-spine (forward-law b) indexed

  @0 neutral-bound : ∀ i → fuel 0 ≤F i →
    TCMOk (MkTCEnv (sing sig) i) (forward (atIndex (TLSuc TLZero)))
  neutral-bound = snd (NB.At.Bound.transport-ok (forward-law (atIndex (TLSuc TLZero)))
    (sing sig) indexed ((refl , tt) , tt , tt))

  @0 transported : CtxExtend CtxEmpty "v" (atIndex (TLSuc TLZero)) ⊢
    split "v" "x" False ~ split "v" "y" True ∶ result (TLSuc TLZero)
  transported = extract (runTCM (forward (atIndex (TLSuc TLZero))) (MkTCEnv (sing sig) (fuel 0))) tt

  @0 stale-index : ok (runTCM (forward (atIndex TLZero)) (MkTCEnv (sing sig) (fuel 32))) → ⊥
  stale-index ()

  -- The same open comparison also works when the scrutinee computes.
  @0 closed : (t : Term mempty) (x : Name) → Bool → Term mempty
  closed t x b = TCase {x = x} D (sing _) t (arms b) (mark b (motive x))

  @0 close-law : (l t : Term mempty) →
    Equations ((SNil ▹ "n" ↦ l) ▹ "u" ↦ t) openCtx CtxEmpty
  close-law l t = equations λ where
    (Zero ⟨ IsZero refl ⟩) _ ()
    (Suc _ ⟨ IsSuc (IsZero refl) ⟩) _ ()
    (Suc _ ⟨ IsSuc (IsSuc ()) ⟩)

  @0 evaluate : (l t : Term mempty) → TCM (CtxEmpty ⊢
    closed t "x" False ≅ closed t "y" True ∶ result l)
  evaluate l t = Compute.recover (close-law l t) indexed

  @0 one : Term mempty
  one = TLSuc TLZero

  @0 first second : Term mempty
  first = TAnn (TDataCon {d = D} k (TSCons {x = "f"} one TSNil)) (atIndex one)
  second = TAnn (TDataCon {d = D} other TSNil) (atIndex TLZero)

  @0 with-field : CtxEmpty ⊢ closed first "x" False ≅ closed first "y" True ∶ result one
  with-field = extract (runTCM (evaluate one first) (MkTCEnv (sing sig) (fuel 24))) tt

  @0 without-field : CtxEmpty ⊢ closed second "x" False ≅ closed second "y" True ∶ result TLZero
  without-field = extract (runTCM (evaluate TLZero second) (MkTCEnv (sing sig) (fuel 24))) tt

  @0 stuck-selection : ok (runTCM (evaluate TLZero TLZero) (MkTCEnv (sing sig) (fuel 24))) → ⊥
  stuck-selection ()

  @0 typed : (l t : Term mempty) → Set
  typed l t = ok (runTCM (checkType CtxEmpty (closed t "x" False) (result l))
      (MkTCEnv (sing sig) (fuel 48))) ×
    ok (runTCM (checkType CtxEmpty (closed t "y" True) (mark True (result l)))
      (MkTCEnv (sing sig) (fuel 48)))

  @0 checked-field : typed one first
  checked-field = tt , tt

  @0 checked-nullary : typed TLZero second
  checked-nullary = tt , tt

  @0 bare-first : Term mempty
  bare-first = TDataCon {d = D} k (TSCons {x = "f"} one TSNil)

  @0 expose-first : ReducesTo CtxEmpty first bare-first
  expose-first = ⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)

  @0 field-bound : EventuallyOk (sing sig) (λ _ → evaluate one first)
  field-bound = FC.At.recover-ok (close-law one first) (sing sig) indexed
    (FC.runs {p = TSort (STyp one)} {q = TSort (STyp one)}
      (FC.fires expose-first refl) (FC.fires expose-first refl)
      (FC.whole (⟨ sing sig ⟩ (fuel 8 ⟨ refl ⟩))) (FC.whole (⟨ sing sig ⟩ (fuel 8 ⟨ refl ⟩))) (Arg.identical refl))
