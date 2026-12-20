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
open import Agda.Core.Metatheory.NumericLevels using (base; rise; join)
import Agda.Core.Metatheory.IndexLevels as L
import Agda.Core.Metatheory.IndexSolution as V

module Agda.Core.Metatheory.IndexLevelAudit where

private
  rs = MkRawSignature []
    (MkRawDataEntry "D" (RSTyp RLZero) [] ((QOmega , REl (RSTyp RLZero) RLevel) ∷ [])
      (MkRawConEntry "same" [] (RLMax RLZero RLZero ∷ []) ∷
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
  @0 ix : ∀ {α} → TermS α (dataIxScope D)
  ix = TSCons {x = "i"} TLZero TSNil
  @0 Γ : Context (mempty ▸ "v")
  Γ = CtxExtend CtxEmpty "v" (El levelSort (TData D TSNil ix))
  @0 v : Term (mempty ▸ "v")
  v = TVar (⟨ "v" ⟩ inHere)
  @0 ps : TermS (mempty ▸ "v") (dataParScope D)
  ps = TSNil
  @0 bs : Branches (mempty ▸ "v") D (AllNameCon D)
  bs = BsCons (BBranch (sing sameC) (sing (dataFieldScope {d = D} sameC)) TLZero)
    (BsCons (BBranch (sing other) (sing (dataFieldScope {d = D} other)) TLZero) BsNil)

  -- max 0 0 = 0 goes through conversion. suc 0 = 0 is stably stuck,
  -- so the second ordinary body is checked without a refinement.
  @0 branch : Arms Γ {d = D} ps ix v {x = "z"} levelType bs
  branch = index-refine {y = ⟨ "v" ⟩ inHere} {c = sameC} {Θ = Γ}
    (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) refl
    (L.delete-level (join ReducesTo-refl-LMax (base ReducesTo-refl-LZero) (base ReducesTo-refl-LZero))
      (base ReducesTo-refl-LZero) refl ReducesTo-refl-Level V.done)
    (via tt lzero (same refl))
    (index-stuck {y = ⟨ "v" ⟩ inHere} {c = other}
      (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) refl
      (V.mismatch (L.unequal (rise ReducesTo-refl-LSuc (base ReducesTo-refl-LZero))
        (base ReducesTo-refl-LZero) (λ ()) ReducesTo-refl-Level))
      (via tt lzero (same refl)) done)

  @0 term : Term (mempty ▸ "v")
  term = TCase {x = "z"} D (sing (dataIxScope D)) v bs levelType
  @0 formation : Form Γ (El levelSort (TData D ps ix))
  formation = via tt (family nil (cons (via tt lzero (same refl)) nil)) (same refl)
  @0 example : Synth Γ term levelType
  example = split {x = "z"} {d = D} {rt = levelType} var ReducesTo-refl-Data refl formation
    (equal-sort refl) (via tt level (same refl)) branch
  @0 checked-case : Solve.Runs (sing sig) Γ term levelType
  checked-case = Solve.both (sing sig) example (via tt example (same refl)) (via tt level (same refl)) (via tt lzero (same refl))
