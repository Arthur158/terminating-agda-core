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
import Agda.Core.Metatheory.IndexLevels as L
open import Agda.Core.Metatheory.NumericLevels using (base; rise)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-Level; ReducesTo-refl-LZero; ReducesTo-refl-LSuc)
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier using (checkIsCtxVar; RSCons; RSNil; swapVarTerm; swapVarListGo; swapVars; swapHighest; swapTwoLast)
module Agda.Core.Metatheory.IndexStuckAudit where

private
  n : Qty × RawType
  n = QOmega , REl (RSTyp RLZero) (RData 0 [] [])
  rs = MkRawSignature []
    (MkRawDataEntry "N" (RSTyp RLZero) [] []
       (MkRawConEntry "base" [] [] ∷
        MkRawConEntry "next" ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ []) [] ∷ []) ∷
     MkRawDataEntry "D" (RSTyp RLZero) [] (n ∷ (QOmega , REl (RSTyp RLZero) RLevel) ∷ [])
       (MkRawConEntry "wrap" (n ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ RLSuc RLZero ∷ []) ∷ []) ∷ []) []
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
  indices m = TSCons {x = "i"} m (TSCons {x = "i"} TLZero TSNil)
  @0 atZero : ∀ {α} → Term α → Type α
  atZero m = El levelSort (TData D TSNil (indices m))
  @0 Γ : Context (mempty ▸ "y" ▸ "v")
  Γ = CtxExtend (CtxExtend CtxEmpty "y" natTy) "v"
    (El levelSort (TData D TSNil (indices (TVar (⟨ "y" ⟩ inHere)))))
  @0 v y : Term (mempty ▸ "y" ▸ "v")
  v = TVar (⟨ "v" ⟩ inHere)
  y = TVar (⟨ "y" ⟩ (inThere inHere))
  @0 ps : TermS (mempty ▸ "y" ▸ "v") (dataParScope D)
  ps = TSNil
  @0 bs : Branches (mempty ▸ "y" ▸ "v") D (AllNameCon D)
  bs = BsCons (BBranch (sing wrap) (sing (dataFieldScope {d = D} wrap))
    (TVar (⟨ "y" ⟩ (inThere (inThere inHere))))) BsNil

  -- v depends on y. Move f across both while preserving that dependency.
  @0 middle : Context (mempty ▸ "y" ▸ "f" ▸ "v")
  middle = CtxExtend (CtxExtend (CtxExtend CtxEmpty "y" natTy) "f" natTy) "v"
    (atZero (TVar (⟨ "y" ⟩ (inThere inHere))))
  @0 moved : Context (mempty ▸ "f" ▸ "y" ▸ "v")
  moved = CtxExtend (CtxExtend (CtxExtend CtxEmpty "f" natTy) "y" natTy) "v"
    (atZero (TVar (⟨ "y" ⟩ inHere)))
  @0 f : Term (mempty ▸ "f")
  f = TVar (⟨ "f" ⟩ inHere)
  @0 residual : Context (mempty ▸ "f" ▸ "v")
  residual = CtxExtend (CtxExtend CtxEmpty "f" natTy) "v" (atZero (successor f))

  -- Solving y = next f removes y, then suc 0 = 0 gets stuck. The
  -- original body refers to y and can be checked in the restored context.
  @0 branch : Arms Γ {d = D} ps (indices y) v {x = "z"} natTy bs
  branch = index-stuck {y = ⟨ "v" ⟩ inHere} {c = wrap} {Θ = residual}
    (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
    refl
    (V.swap-right {y = "y"} {xp = inThere (inThere inHere)} {iv = IsVarThereExt (IsVarThereExt IsVarHere)}
      {Θ = moved} {ss = RSCons SPTop middle (SwapTop {ax' = natTy} refl)
        (RSCons (SPBind SPTop) moved (SwapExt (SwapTop {ax' = natTy} refl)) RSNil)}
      (V.con {d = N} {c = next}) ReducesTo-refl-DataCon (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
      ReducesTo-refl-Data refl refl refl refl
      (V.cut-right {y = "y"} {xp = inThere inHere} {iv = IsVarThereExt IsVarHere} {v₀ = successor f}
        (V.con {d = N} {c = next}) ReducesTo-refl-DataCon (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
        ReducesTo-refl-Data refl refl refl
        (V.mismatch (L.unequal (rise ReducesTo-refl-LSuc (base ReducesTo-refl-LZero))
          (base ReducesTo-refl-LZero) (λ ()) ReducesTo-refl-Level))))
    (via tt var (same refl)) done

  @0 term : Term (mempty ▸ "y" ▸ "v")
  term = TCase {x = "z"} D (sing (dataIxScope D)) v bs natTy
  @0 formation : Form Γ (El levelSort (TData D ps (indices y)))
  formation = via tt (family nil (cons (via tt var (same refl)) (cons (via tt lzero (same refl)) nil))) (same refl)
  @0 example : Synth Γ term natTy
  example = split {x = "z"} {d = D} {rt = natTy} var ReducesTo-refl-Data refl formation
    (equal-sort refl) (via tt (family nil nil) (same refl)) branch
  @0 checked-case : Solve.Runs (sing sig) Γ term natTy
  checked-case = Solve.both (sing sig) example (via tt example (same refl)) (via tt (family nil nil) (same refl)) (via tt lzero (same refl))
