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
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier using (checkIsCtxVar)
module Agda.Core.Metatheory.IndexChainAudit where

private
  rs = MkRawSignature []
    (MkRawDataEntry "N" (RSTyp RLZero) [] []
       (MkRawConEntry "base" [] [] ∷
        MkRawConEntry "next" ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ []) [] ∷ []) ∷
     MkRawDataEntry "D" (RSTyp RLZero) [] ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ (QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ [])
       (MkRawConEntry "wrap" ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ []) (RVar 0 ∷ RDataCon 0 1 (RDataCon 0 0 [] ∷ []) ∷ []) ∷ []) ∷ []) []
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
  @0 wrap : NameDataCon D
  wrap = ⟨ "wrap" ⟩ (Zero ⟨ IsZeroR refl ⟩)

  @0 natTy : ∀ {α} → Type α
  natTy = El levelSort (TData N TSNil TSNil)
  @0 z : ∀ {α} → Term α
  z = TDataCon {d = N} base TSNil
  @0 s : ∀ {α} → Term α → Term α
  s n = TDataCon {d = N} next (TSCons {x = "f"} n TSNil)
  @0 indices : ∀ {α} → Term α → Term α → TermS α (dataIxScope D)
  indices m n = TSCons {x = "i"} m (TSCons {x = "i"} n TSNil)
  @0 box : ∀ {α} → Term α → Term α → Type α
  box m n = El levelSort (TData D TSNil (indices m n))

  -- In y : N, v : D (next y) (next y), matching wrap f first solves f = next y.
  -- Cancelling next in next base = next y exposes base = y. This refines
  -- v and the earlier solution.
  @0 Γ : Context (mempty ▸ "y" ▸ "v")
  Γ = CtxExtend (CtxExtend CtxEmpty "y" natTy) "v"
    (box (s (TVar (⟨ "y" ⟩ inHere))) (s (TVar (⟨ "y" ⟩ inHere))))
  @0 Δ : Context (mempty ▸ "v")
  Δ = CtxExtend CtxEmpty "v" (box (s z) (s z))
  @0 v y : Term (mempty ▸ "y" ▸ "v")
  v = TVar (⟨ "v" ⟩ inHere)
  y = TVar (⟨ "y" ⟩ (inThere inHere))
  @0 ps : TermS (mempty ▸ "y" ▸ "v") (dataParScope D)
  ps = TSNil
  @0 motive : Type ((mempty ▸ "y" ▸ "v") ◂▸ dataIxScope D ▸ "z")
  motive = box (TVar (⟨ "i" ⟩ (inThere (inThere inHere)))) (TVar (⟨ "i" ⟩ (inThere inHere)))
  @0 bs : Branches (mempty ▸ "y" ▸ "v") D (AllNameCon D)
  bs = BsCons (BBranch (sing wrap) (sing (dataFieldScope {d = D} wrap))
    (TDataCon {d = D} wrap (TSCons {x = "f"} (TVar (⟨ "f" ⟩ inHere)) TSNil))) BsNil

  -- Fix all three images explicitly, including the surviving variable.
  @0 images : (mempty ▸ "y" ▸ "v" ▸ "f") ⇒ (mempty ▸ "v")
  images = SCons (SCons (SCons SNil z) (TVar (⟨ "v" ⟩ inHere))) (s z)
  @0 one-ok : Check Δ (s z) natTy
  one-ok = construct ReducesTo-refl-Data nil
    (cons (construct ReducesTo-refl-Data nil nil (same refl)) nil) (same refl)
  @0 branch : Arms Γ {d = D} ps (indices (s y) (s y)) v {x = "z"} motive bs
  branch = index-refine {y = ⟨ "v" ⟩ inHere} {c = wrap} {Θ = Δ} {σ = images}
    (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) refl
    (V.cut-left {y = "f"} {xp = inHere} {iv = IsVarHere} {v₀ = s y} (V.con {d = N} {c = next})
      (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-DataCon ReducesTo-refl-Data refl refl refl
      (V.cancel {d = N} {c = next} ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data
       (V.cut-right {y = "y"} {xp = inThere inHere} {iv = IsVarThereExt IsVarHere}
        {v₀ = z} (V.con {d = N} {c = base}) ReducesTo-refl-DataCon
        (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-Data refl refl refl V.done)))
    (construct ReducesTo-refl-Data nil (cons one-ok nil) (same refl)) done

  @0 term : Term (mempty ▸ "y" ▸ "v")
  term = TCase {x = "z"} D (sing (dataIxScope D)) v bs motive
  @0 wf : Form Γ (box (s y) (s y))
  wf = via tt (family nil
    (cons (construct ReducesTo-refl-Data nil (cons (via tt var (same refl)) nil) (same refl))
      (cons (construct ReducesTo-refl-Data nil (cons (via tt var (same refl)) nil) (same refl)) nil))) (same refl)
  @0 example : Synth Γ term (box (s y) (s y))
  example = split {x = "z"} {d = D} {rt = motive} var ReducesTo-refl-Data refl wf
    (equal-sort refl) (via tt (family nil (cons (via tt var (same refl))
      (cons (via tt var (same refl)) nil))) (same refl)) branch
  @0 refined-runs : Solve.Runs (sing sig) Γ term (box (s y) (s y))
  refined-runs = Solve.both (sing sig) example (via tt example (same refl)) wf (via tt lzero (same refl))
