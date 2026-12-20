{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.ConversionFragment using (same)
open import Agda.Core.Metatheory.LevelComparison using (equal-sort)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data; ReducesTo-refl-DataCon)
open import Agda.Core.Metatheory.DependentFragment

import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.IndexOutcome as I
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier using (checkIsCtxVar)
module Agda.Core.Metatheory.IndexConflictAudit where

private
  n : Qty × RawType
  n = QOmega , REl (RSTyp RLZero) (RData 0 [] [])
  zeroN = RDataCon 0 0 []
  oneN = RDataCon 0 1 (zeroN ∷ [])
  rs = MkRawSignature []
    (MkRawDataEntry "N" (RSTyp RLZero) [] []
       (MkRawConEntry "base" [] [] ∷
        MkRawConEntry "next" ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ []) [] ∷ []) ∷
     MkRawDataEntry "D" (RSTyp RLZero) [] (n ∷ n ∷ n ∷ n ∷ [])
       (MkRawConEntry "ok" (n ∷ []) (RVar 0 ∷ RVar 0 ∷ oneN ∷ zeroN ∷ []) ∷
        MkRawConEntry "diag" (n ∷ n ∷ []) (RVar 0 ∷ RVar 0 ∷ RVar 1 ∷ RVar 1 ∷ []) ∷ []) ∷ []) []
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
    telescopeDrop shrinkFromCut shrinkContext idShrinkSubst checkIsCtxVar

  @0 N D : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)
  D = ⟨ "D" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 base next : NameDataCon N
  base = ⟨ "base" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  next = ⟨ "next" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 good diag : NameDataCon D
  good = ⟨ "ok" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  diag = ⟨ "diag" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

  @0 natTy : ∀ {α} → Type α
  natTy = El levelSort (TData N TSNil TSNil)
  @0 z one : ∀ {α} → Term α
  z = TDataCon {d = N} base TSNil
  one = TDataCon {d = N} next (TSCons {x = "f"} z TSNil)
  @0 indices : ∀ {α} → Term α → TermS α (dataIxScope D)
  indices m = TSCons {x = "i"} m (TSCons {x = "i"} m
    (TSCons {x = "i"} one (TSCons {x = "i"} z TSNil)))
  @0 Γ : Context (mempty ▸ "y" ▸ "v")
  Γ = CtxExtend (CtxExtend CtxEmpty "y" natTy) "v"
    (El levelSort (TData D TSNil (indices (TVar (⟨ "y" ⟩ inHere)))))
  @0 v y : Term (mempty ▸ "y" ▸ "v")
  v = TVar (⟨ "v" ⟩ inHere)
  y = TVar (⟨ "y" ⟩ (inThere inHere))
  @0 ps : TermS (mempty ▸ "y" ▸ "v") (dataParScope D)
  ps = TSNil
  @0 bs : Branches (mempty ▸ "y" ▸ "v") D (AllNameCon D)
  bs = BsCons (BBranch (sing good) (sing (dataFieldScope {d = D} good)) TLZero)
    (BsCons (BAbsurd (sing diag) (sing (dataFieldScope {d = D} diag))) BsNil)

  -- Both branches solve the newest field against y and delete y = y.
  -- Only diag needs another cut. It forces the older field to one, so
  -- the final equation becomes next base = base in the smaller context.
  @0 branch : Arms Γ {d = D} ps (indices y) v {x = "z"} levelType bs
  branch = index-refine {y = ⟨ "v" ⟩ inHere} {c = good} {Θ = Γ}
    (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) refl
    (V.cut-left {y = "f"} {xp = inHere} {iv = IsVarHere} {v₀ = y}
      (V.later-left {z = "y"} {yp = inThere (inThere inHere)} (λ ()) refl)
      (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-Data refl refl refl
      (V.delete-var {y = ⟨ "y" ⟩ (inThere inHere)}
        (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-Data
        (V.cancel {d = N} {c = next} ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data
          (V.cancel {d = N} {c = base} ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data
            (V.cancel {d = N} {c = base} ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data V.done)))))
    (via tt lzero (same refl))
    (index-clash {y = ⟨ "v" ⟩ inHere} {Θ = Γ} {c = diag} (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
      (V.cut-left {y = "f"} {xp = inHere} {iv = IsVarHere}
        {v₀ = TVar (⟨ "y" ⟩ (inThere (inThere inHere)))}
        (V.later-left {z = "y"} {yp = inThere (inThere (inThere inHere))} (λ ()) refl)
        (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-Data refl refl refl
        (V.delete-var {y = ⟨ "y" ⟩ (inThere (inThere inHere))}
          (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-Data
          (V.cut-left {y = "f"} {xp = inHere} {iv = IsVarHere} {v₀ = one} (V.con {d = N} {c = next})
            (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-DataCon ReducesTo-refl-Data refl refl refl
            (V.clash (I.different {d = N} {c = next} {c′ = base}
              ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data (λ ())))))) done)

  @0 term : Term (mempty ▸ "y" ▸ "v")
  term = TCase {x = "z"} D (sing (dataIxScope D)) v bs levelType
  @0 formation : Form Γ (El levelSort (TData D ps (indices y)))
  formation = via tt (family nil (cons (via tt var (same refl)) (cons (via tt var (same refl))
    (cons (construct ReducesTo-refl-Data nil
      (cons (construct ReducesTo-refl-Data nil nil (same refl)) nil) (same refl))
      (cons (construct ReducesTo-refl-Data nil nil (same refl)) nil))))) (same refl)
  @0 example : Synth Γ term levelType
  example = split {x = "z"} {d = D} {rt = levelType} var ReducesTo-refl-Data refl formation
    (equal-sort refl) (via tt level (same refl)) branch
  @0 checked-case : Solve.Runs (sing sig) Γ term levelType
  checked-case = Solve.both (sing sig) example (via tt example (same refl)) (via tt level (same refl)) (via tt lzero (same refl))
