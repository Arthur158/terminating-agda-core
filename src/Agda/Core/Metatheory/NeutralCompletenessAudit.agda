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

import Agda.Core.Metatheory.IndexOutcome as I
import Agda.Core.Metatheory.IndexSolution as V
module Agda.Core.Metatheory.NeutralCompletenessAudit where

private
  lev : Qty × RawType
  lev = QOmega , REl (RSTyp RLZero) RLevel
  rs = MkRawSignature []
    (MkRawDataEntry "N" (RSTyp RLZero) [] []
       (MkRawConEntry "base" [] [] ∷
        MkRawConEntry "next" ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ []) [] ∷ []) ∷
     MkRawDataEntry "D" (RSTyp RLZero) [] ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ [])
       (MkRawConEntry "one" (lev ∷ []) (RDataCon 0 1 (RDataCon 0 0 [] ∷ []) ∷ []) ∷
        MkRawConEntry "atTwo" [] (RDataCon 0 1 (RDataCon 0 1 (RDataCon 0 0 [] ∷ []) ∷ []) ∷ []) ∷ []) ∷ []) []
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

  @0 N D : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)
  D = ⟨ "D" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 base next : NameDataCon N
  base = ⟨ "base" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  next = ⟨ "next" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 one atTwo : NameDataCon D
  one = ⟨ "one" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  atTwo = ⟨ "atTwo" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

  @0 indices : ∀ {α} → TermS α (dataIxScope D)
  indices = TSCons {x = "i"} (TDataCon {d = N} next (TSCons {x = "f"} (TDataCon {d = N} base TSNil) TSNil)) TSNil
  @0 Γ Δ : Context (mempty ▸ "v")
  Γ = CtxExtend CtxEmpty "v" (El levelSort (TData D TSNil indices))
  Δ = CtxExtend CtxEmpty "v" (El levelSort (TData N TSNil TSNil))
  @0 v : Term (mempty ▸ "v")
  v = TVar (⟨ "v" ⟩ inHere)

  @0 bs : Branches (mempty ▸ "v") D (AllNameCon D)
  bs = BsCons (BBranch (sing one) (sing (dataFieldScope {d = D} one)) (TVar (⟨ "f" ⟩ inHere)))
    (BsCons (BAbsurd (sing atTwo) (sing (dataFieldScope {d = D} atTwo))) BsNil)
  @0 pars : TermS (mempty ▸ "v") (dataParScope D)
  pars = TSNil
  @0 arms-ok : Arms Γ {d = D} pars indices v {x = "z"} levelType bs
  arms-ok = index-match {y = ⟨ "v" ⟩ inHere} {c = one} (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) refl
    (I.cancel {d = N} {c = next} ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data
      (I.cancel {d = N} {c = base} ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data I.end))
    (via tt var (same refl))
    (index-clash {y = ⟨ "v" ⟩ inHere} {c = atTwo} (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
      (V.clash (I.cancel {d = N} {c = next} ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data
        (I.different {d = N} {c = next} {c′ = base}
          ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data (λ ())))) done)

  @0 term : Term (mempty ▸ "v")
  term = TCase {x = "z"} D (sing (dataIxScope D)) v bs levelType
  @0 example : Synth Γ term levelType
  example = split {x = "z"} {d = D} {rt = levelType} var ReducesTo-refl-Data refl
    (via tt (family nil (cons (construct ReducesTo-refl-Data nil
      (cons (construct ReducesTo-refl-Data nil nil (same refl)) nil) (same refl)) nil)) (same refl))
    (equal-sort refl) (via tt level (same refl)) arms-ok

  @0 indexed-runs : Solve.Runs (sing sig) Γ term levelType
  indexed-runs = Solve.both (sing sig) example (via tt example (same refl)) (via tt level (same refl)) (via tt lzero (same refl))

  @0 ns : Branches (mempty ▸ "v") N (AllNameCon N)
  ns = BsCons (BBranch (sing base) (sing (dataFieldScope {d = N} base)) TLZero)
    (BsCons (BBranch (sing next) (sing (dataFieldScope {d = N} next)) (TLSuc TLZero)) BsNil)
  @0 ordinary : Term (mempty ▸ "v")
  ordinary = TCase {x = "z"} N (sing (dataIxScope N)) v ns levelType
  @0 simple : Synth Δ ordinary levelType
  simple = split {x = "z"} {d = N} {rt = levelType} var ReducesTo-refl-Data refl
    (via tt (family nil nil) (same refl)) (equal-sort refl) (via tt level (same refl))
    (unindexed {y = ⟨ "v" ⟩ inHere} {c = base} (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) refl
      (via tt lzero (same refl))
      (unindexed {y = ⟨ "v" ⟩ inHere} {c = next} (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) refl
        (via tt (lsuc (via tt lzero (same refl))) (same refl)) done))

  @0 unindexed-runs : Solve.Runs (sing sig) Δ ordinary levelType
  unindexed-runs = Solve.both (sing sig) simple (via tt simple (same refl)) (via tt level (same refl)) (via tt lzero (same refl))
