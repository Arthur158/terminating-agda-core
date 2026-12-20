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
open import Agda.Core.Metatheory.DependentFragment

open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-Data; ReducesTo-refl-Level; ReducesTo-refl-LZero; ReducesTo-refl-LMax; ReducesTo-refl-LSuc)
import Agda.Core.Metatheory.OpenLevels as O
import Agda.Core.Metatheory.OpenIndexLevels as L
import Agda.Core.Metatheory.IndexFallback as F
open import Agda.Core.Metatheory.OpenUniverses using (directions)
open import Agda.Core.Metatheory.ConversionArguments using (levels)
import Agda.Core.Metatheory.IndexSolution as V

module Agda.Core.Metatheory.OpenLevelAudit where

private
  lev : Qty × RawType
  lev = QOmega , REl (RSTyp RLZero) RLevel
  rs = MkRawSignature []
    (MkRawDataEntry "D" (RSTyp RLZero) (lev ∷ []) (lev ∷ [])
      (MkRawConEntry "same" [] (RLMax RLZero (RLSuc (RVar 0)) ∷ []) ∷
       MkRawConEntry "other" [] (RLSuc RLZero ∷ []) ∷ []) ∷ []) []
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

  @0 D : NameData
  D = ⟨ "D" ⟩ (Zero ⟨ IsZero refl ⟩)
  @0 sameC other : NameDataCon D
  sameC = ⟨ "same" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  other = ⟨ "other" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 ix : ∀ {α} → Term α → TermS α (dataIxScope D)
  ix x = TSCons {x = "i"} (TLSuc x) TSNil
  @0 params : ∀ {α} → Term α → TermS α (dataParScope D)
  params x = TSCons {x = "p"} x TSNil
  @0 Γ : Context (mempty ▸ "x" ▸ "v")
  Γ = CtxExtend (CtxExtend CtxEmpty "x" levelType) "v"
    (El levelSort (TData D (params (TVar (⟨ "x" ⟩ inHere))) (ix (TVar (⟨ "x" ⟩ inHere)))))
  @0 v x : Term (mempty ▸ "x" ▸ "v")
  v = TVar (⟨ "v" ⟩ inHere)
  x = TVar (⟨ "x" ⟩ (inThere inHere))
  @0 sx : O.Expr Γ (TLSuc x)
  sx = O.rise (O.var refl)
  @0 bs : Branches (mempty ▸ "x" ▸ "v") D (AllNameCon D)
  bs = BsCons (BBranch (sing sameC) (sing (dataFieldScope {d = D} sameC)) TLZero)
    (BsCons (BBranch (sing other) (sing (dataFieldScope {d = D} other)) TLZero) BsNil)

  -- Both constructor indices agree at x = 0. Only the first agrees
  -- for all assignments. Setting x to one separates the second.
  @0 branch : Arms Γ {d = D} (params x) (ix x) v {x = "z"} levelType bs
  branch =
    let p , q = directions (O.join O.base sx) sx (λ _ → refl)
    in index-refine {y = ⟨ "v" ⟩ inHere} {c = sameC} {Θ = Γ}
      (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) refl
      (V.delete-conv ReducesTo-refl-LMax ReducesTo-refl-LSuc ReducesTo-refl-Level
        F.max-suc (levels p q) V.done)
      (via tt lzero (same refl))
      (index-stuck {y = ⟨ "v" ⟩ inHere} {c = other}
        (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) refl
        (V.mismatch (L.mismatch F.suc-suc (O.rise O.base) sx ((λ _ → suc zero) , (λ ()))))
        (via tt lzero (same refl)) done)

  @0 term : Term (mempty ▸ "x" ▸ "v")
  term = TCase {x = "z"} D (sing (dataIxScope D)) v bs levelType
  @0 formation : Form Γ (El levelSort (TData D (params x) (ix x)))
  formation = via tt (family (cons (via tt var (same refl)) nil)
    (cons (via tt (lsuc (via tt var (same refl))) (same refl)) nil)) (same refl)
  @0 example : Synth Γ term levelType
  example = split {x = "z"} {d = D} {rt = levelType} var ReducesTo-refl-Data refl formation
    (equal-sort refl) (via tt level (same refl)) branch
  @0 checked-case : Solve.Runs (sing sig) Γ term levelType
  checked-case = Solve.both (sing sig) example (via tt example (same refl)) (via tt level (same refl)) (via tt lzero (same refl))
