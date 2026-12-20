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
module Agda.Core.Metatheory.IndexSolutionAudit where

private
  rs = MkRawSignature []
    (MkRawDataEntry "N" (RSTyp RLZero) [] []
       (MkRawConEntry "base" [] [] ∷
        MkRawConEntry "next" ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ []) [] ∷ []) ∷
     MkRawDataEntry "D" (RSTyp RLZero) [] ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ [])
       (MkRawConEntry "wrap" ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ []) (RVar 0 ∷ []) ∷ []) ∷ []) []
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

  @0 one : ∀ {α} → Term α
  one = TDataCon {d = N} next (TSCons {x = "f"} (TDataCon {d = N} base TSNil) TSNil)
  @0 box : ∀ {α} → Term α → Type α
  box i = El levelSort (TData D TSNil (TSCons {x = "i"} i TSNil))
  @0 Γ : Context (mempty ▸ "v")
  Γ = CtxExtend CtxEmpty "v" (box one)
  @0 v : Term (mempty ▸ "v")
  v = TVar (⟨ "v" ⟩ inHere)
  @0 ps : TermS (mempty ▸ "v") (dataParScope D)
  ps = TSNil
  @0 ix : TermS (mempty ▸ "v") (dataIxScope D)
  ix = TSCons {x = "i"} one TSNil

  -- The motive mentions the index, and the body uses the field. Solving
  -- f = next base removes f from the branch context and changes both.
  @0 motive : Type ((mempty ▸ "v") ◂▸ dataIxScope D ▸ "z")
  motive = box (TVar (⟨ "i" ⟩ (inThere inHere)))
  @0 bs : Branches (mempty ▸ "v") D (AllNameCon D)
  bs = BsCons (BBranch (sing wrap) (sing (dataFieldScope {d = D} wrap))
    (TDataCon {d = D} wrap (TSCons {x = "f"} (TVar (⟨ "f" ⟩ inHere)) TSNil))) BsNil

  @0 natTy : Type (mempty ▸ "v")
  natTy = El levelSort (TData N TSNil TSNil)
  @0 one-ok : Check Γ one natTy
  one-ok = construct ReducesTo-refl-Data nil
    (cons (construct ReducesTo-refl-Data nil nil (same refl)) nil) (same refl)
  @0 branch : Arms Γ {d = D} ps ix v {x = "z"} motive bs
  branch = index-refine {y = ⟨ "v" ⟩ inHere} {c = wrap} {Θ = Γ}
    (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) refl
    (V.cut-left {y = "f"} {xp = inHere} {iv = IsVarHere} {v₀ = one} (V.con {d = N} {c = next})
      (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-DataCon ReducesTo-refl-Data refl refl refl V.done)
    (construct ReducesTo-refl-Data nil (cons one-ok nil) (same refl)) done

  @0 term : Term (mempty ▸ "v")
  term = TCase {x = "z"} D (sing (dataIxScope D)) v bs motive
  @0 wf : Form Γ (box one)
  wf = via tt (family nil (cons one-ok nil)) (same refl)
  @0 example : Synth Γ term (box one)
  example = split {x = "z"} {d = D} {rt = motive} var ReducesTo-refl-Data refl wf
    (equal-sort refl) (via tt (family nil (cons (via tt var (same refl)) nil)) (same refl)) branch
  @0 refined-runs : Solve.Runs (sing sig) Γ term (box one)
  refined-runs = Solve.both (sing sig) example (via tt example (same refl)) wf (via tt lzero (same refl))
