{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Converter using (convertNeutral)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract; ok)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data)
open import Agda.Core.Metatheory.ReductionSubst using (equations)
import Agda.Core.Metatheory.NeutralImages as N
import Agda.Core.Metatheory.EquationConversion as C
import Agda.Core.Metatheory.ReverseDomain as R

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
