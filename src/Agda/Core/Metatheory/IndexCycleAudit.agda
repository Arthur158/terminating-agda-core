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
open import Agda.Core.Checkers.Unifier using (checkIsCtxVar; RSCons; RSNil; swapVarTerm; swapVarListGo; swapVars; swapHighest; swapTwoLast)
module Agda.Core.Metatheory.IndexCycleAudit where

private
  n : Qty × RawType
  n = QOmega , REl (RSTyp RLZero) (RData 0 [] [])
  rs = MkRawSignature []
    (MkRawDataEntry "N" (RSTyp RLZero) [] []
       (MkRawConEntry "base" [] [] ∷
        MkRawConEntry "next" ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ []) [] ∷ []) ∷
     MkRawDataEntry "D" (RSTyp RLZero) [] (n ∷ n ∷ [])
       (MkRawConEntry "wrap" (n ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ RVar 0 ∷ []) ∷ []) ∷ []) []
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
    swapVarTerm swapVarListGo swapVars swapHighest swapTwoLast swapTopSubst swapPosSubst
    telescopeDrop shrinkFromCut shrinkContext idShrinkSubst checkIsCtxVar

  @0 N D : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)
  D = ⟨ "D" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 next : NameDataCon N
  next = ⟨ "next" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 wrap : NameDataCon D
  wrap = ⟨ "wrap" ⟩ (Zero ⟨ IsZeroR refl ⟩)

  @0 natTy : ∀ {α} → Type α
  natTy = El levelSort (TData N TSNil TSNil)
  @0 successor : ∀ {α} → Term α → Term α
  successor m = TDataCon {d = N} next (TSCons {x = "f"} m TSNil)
  @0 indices : ∀ {α} → Term α → TermS α (dataIxScope D)
  indices m = TSCons {x = "i"} m (TSCons {x = "i"} m TSNil)
  @0 diagonal : ∀ {α} → Term α → Type α
  diagonal m = El levelSort (TData D TSNil (indices m))
  @0 Γ : Context (mempty ▸ "y" ▸ "v")
  Γ = CtxExtend (CtxExtend CtxEmpty "y" natTy) "v"
    (El levelSort (TData D TSNil (indices (TVar (⟨ "y" ⟩ inHere)))))
  @0 v y : Term (mempty ▸ "y" ▸ "v")
  v = TVar (⟨ "v" ⟩ inHere)
  y = TVar (⟨ "y" ⟩ (inThere inHere))
  @0 ps : TermS (mempty ▸ "y" ▸ "v") (dataParScope D)
  ps = TSNil
  @0 bs : Branches (mempty ▸ "y" ▸ "v") D (AllNameCon D)
  bs = BsCons (BAbsurd (sing wrap) (sing (dataFieldScope {d = D} wrap))) BsNil

  -- v depends on y. Move f across both while preserving that dependency.
  @0 middle : Context (mempty ▸ "y" ▸ "f" ▸ "v")
  middle = CtxExtend (CtxExtend (CtxExtend CtxEmpty "y" natTy) "f" natTy) "v"
    (diagonal (TVar (⟨ "y" ⟩ (inThere inHere))))
  @0 moved : Context (mempty ▸ "f" ▸ "y" ▸ "v")
  moved = CtxExtend (CtxExtend (CtxExtend CtxEmpty "f" natTy) "y" natTy) "v"
    (diagonal (TVar (⟨ "y" ⟩ inHere)))
  @0 f : Term (mempty ▸ "f")
  f = TVar (⟨ "f" ⟩ inHere)
  @0 residual : Context (mempty ▸ "f" ▸ "v")
  residual = CtxExtend (CtxExtend CtxEmpty "f" natTy) "v" (diagonal (successor f))

  -- wrap f : D (next f) f against D y y. Solving y = next f exposes f = next f.
  @0 branch : Arms Γ {d = D} ps (indices y) v {x = "z"} levelType bs
  branch = index-clash {y = ⟨ "v" ⟩ inHere} {Θ = residual} {c = wrap}
    (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
    (V.swap-right {y = "y"} {xp = inThere (inThere inHere)} {iv = IsVarThereExt (IsVarThereExt IsVarHere)}
      {Θ = moved} {ss = RSCons SPTop middle (SwapTop {ax' = natTy} refl)
        (RSCons (SPBind SPTop) moved (SwapExt (SwapTop {ax' = natTy} refl)) RSNil)}
      (V.con {d = N} {c = next}) ReducesTo-refl-DataCon (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
      ReducesTo-refl-Data refl refl refl refl
      (V.cut-right {y = "y"} {xp = inThere inHere} {iv = IsVarThereExt IsVarHere} {v₀ = successor f}
        (V.con {d = N} {c = next}) ReducesTo-refl-DataCon (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
        ReducesTo-refl-Data refl refl refl
        (V.cycle-left {y = "f"} {xp = inThere inHere} {iv = IsVarThereExt IsVarHere}
          (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-DataCon ReducesTo-refl-Data refl
          (BasicCycle next DirectInTermS)))) done

  @0 term : Term (mempty ▸ "y" ▸ "v")
  term = TCase {x = "z"} D (sing (dataIxScope D)) v bs levelType
  @0 formation : Form Γ (El levelSort (TData D ps (indices y)))
  formation = via tt (family nil (cons (via tt var (same refl)) (cons (via tt var (same refl)) nil))) (same refl)
  @0 example : Synth Γ term levelType
  example = split {x = "z"} {d = D} {rt = levelType} var ReducesTo-refl-Data refl formation
    (equal-sort refl) (via tt level (same refl)) branch
  @0 checked-case : Solve.Runs (sing sig) Γ term levelType
  checked-case = Solve.both (sing sig) example (via tt example (same refl)) (via tt level (same refl)) (via tt lzero (same refl))
