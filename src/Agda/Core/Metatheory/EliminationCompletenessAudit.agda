{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
import Agda.Core.Metatheory.FrameCompleteness as FC
import Agda.Core.Metatheory.ConversionArguments as Arg
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOk)
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion using (ConvNeutral; ConvTerm; CNProj; CNVar)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations)
import Agda.Core.Metatheory.ComputingApplication as Compute
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.TypeCheck using (inferType; checkType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Reduce using (reduce; ReducesTo)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.ConversionFragment using (same)
open import Agda.Core.Metatheory.LevelComparison using (equal-sort)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data; ReducesTo-refl-Rec)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCAnn; EvCDataCon)
open import Agda.Core.Metatheory.DependentFragment

module Agda.Core.Metatheory.EliminationCompletenessAudit where

private
  lev : Qty × RawType
  lev = QOmega , REl (RSTyp RLZero) RLevel
  rs = MkRawSignature []
    (MkRawDataEntry "D" (RSTyp RLZero) [] (lev ∷ [])
      (MkRawConEntry "k" (lev ∷ []) (RVar 0 ∷ []) ∷
       MkRawConEntry "other" [] (RLZero ∷ []) ∷ []) ∷ [])
    (MkRawRecEntry "Box" (RSTyp RLZero) False False [] (lev ∷ []) ∷ [])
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
  @0 k other : NameDataCon D
  k = ⟨ "k" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  other = ⟨ "other" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 box : NameRec
  box = ⟨ "Box" ⟩ (Zero ⟨ IsZero refl ⟩)
  @0 field₀ : NameProj box
  field₀ = ⟨ "f" ⟩ (Zero ⟨ IsZeroR refl ⟩)

  @0 zero-ok : Check CtxEmpty TLZero levelType
  zero-ok = via tt lzero (same refl)

  @0 box-ty : Type mempty
  box-ty = El levelSort (TRec box TSNil)
  @0 box-wf : Form CtxEmpty box-ty
  box-wf = via tt (record-type nil) (same refl)

  @0 boxed : Term mempty
  boxed = TAnn (TRecCon box (TSCons {x = "f"} TLZero TSNil)) box-ty

  @0 boxed-ok : Synth CtxEmpty boxed box-ty
  boxed-ok = ann zero-ok box-wf (build-record ReducesTo-refl-Rec nil (cons zero-ok nil) (same refl))

  @0 projected : Synth CtxEmpty (TProj {rn = box} boxed field₀) levelType
  projected = project boxed-ok ReducesTo-refl-Rec box-wf refl

  @0 ix : TermS mempty (dataIxScope D)
  ix = TSCons {x = "i"} TLZero TSNil
  @0 dt : Type mempty
  dt = El levelSort (TData D TSNil ix)
  @0 dt-wf : Form CtxEmpty dt
  dt-wf = via tt (family nil (cons zero-ok nil)) (same refl)

  @0 scrut : Term mempty
  scrut = TAnn (TDataCon {d = D} k (TSCons {x = "f"} TLZero TSNil)) dt
  @0 scrut-ok : Synth CtxEmpty scrut dt
  scrut-ok = ann zero-ok dt-wf (construct ReducesTo-refl-Data nil (cons zero-ok nil) (same refl))

  -- The motive refers to the index. The selected branch refers to the
  -- constructor field. Both instantiate to level zero along different paths.
  @0 motive : Type (mempty ◂▸ dataIxScope D ▸ "z")
  motive = sortType (STyp (TLSuc (TVar (⟨ "i" ⟩ (inThere inHere)))))

  @0 bs : Branches mempty D (AllNameCon D)
  bs = BsCons (BBranch (sing k) (sing (dataFieldScope {d = D} k)) (TSort (STyp (TVar (⟨ "f" ⟩ inHere)))))
    (BsCons (BAbsurd (sing other) (sing (dataFieldScope {d = D} other))) BsNil)

  @0 pars : TermS mempty (dataParScope D)
  pars = TSNil

  @0 branches : Arms CtxEmpty {d = D} pars ix scrut {x = "z"} motive bs
  branches = selected {c = k} {args = TSCons {x = "f"} TLZero TSNil} (evalC-reduces (EvCAnn EvCDataCon)) (via tt (universe zero-ok) (same refl))
    (excluded {c = other} {k = k} {args = TSCons {x = "f"} TLZero TSNil} (evalC-reduces (EvCAnn EvCDataCon)) (λ ()) done)

  @0 term : Term mempty
  term = TCase {x = "z"} D (sing (dataIxScope D)) scrut bs motive
  @0 result : Type mempty
  result = sortType (STyp (TLSuc TLZero))

  @0 example : Synth CtxEmpty term result
  example = split {x = "z"} {d = D} {rt = motive} scrut-ok ReducesTo-refl-Data refl dt-wf
    (equal-sort refl)
    (via tt (universe (via tt (lsuc (via tt var (same refl))) (same refl))) (same refl)) branches

  @0 output-ok : Form CtxEmpty result
  output-ok = via tt (universe (via tt (lsuc zero-ok) (same refl))) (same refl)

  @0 computed : Term mempty
  computed = TProj {rn = box} boxed field₀

  @0 level-ok : Form CtxEmpty levelType
  level-ok = via tt level (same refl)

  @0 projection-runs : Solve.Runs (sing sig) CtxEmpty computed levelType
  projection-runs = Solve.both (sing sig) projected (via tt projected (same refl)) level-ok (via tt lzero (same refl))

  @0 case-runs : Solve.Runs (sing sig) CtxEmpty term result
  case-runs = Solve.both (sing sig) example (via tt example (same refl)) output-ok (via tt (lsuc (via tt (lsuc zero-ok) (same refl))) (same refl))

  @0 case-unique : ∀ {a} → Synth CtxEmpty term a → a ≡ result
  case-unique p = unique p example

  @0 projected-value : reduce CtxEmpty (sing sig) computed {{fuel 24}} ≡ Just TLZero
  projected-value = refl

  @0 selected-value : reduce CtxEmpty (sing sig) term {{fuel 24}} ≡ Just (TSort levelSort)
  selected-value = refl

  -- Both constructors can have index zero. It is the scrutinee reduction,
  -- not an impossible index, that rules out the second branch.
  @0 impossible : Branches mempty D (AllNameCon D)
  impossible = BsCons (BAbsurd (sing k) (sing (dataFieldScope {d = D} k)))
    (BsCons (BAbsurd (sing other) (sing (dataFieldScope {d = D} other))) BsNil)

  @0 wrong : Term mempty
  wrong = TCase {x = "z"} D (sing (dataIxScope D)) scrut impossible motive

  @0 rejected : ok (runTCM (inferType CtxEmpty wrong) (MkTCEnv (sing sig) (fuel 24))) → ⊥
  rejected ()

  @0 no-evidence : Arms CtxEmpty {d = D} pars ix scrut {x = "z"} motive impossible → ⊥
  no-evidence (excluded p neq _) with ReducesTo-det p (evalC-reduces (EvCAnn EvCDataCon))
  ... | refl = neq refl

  @0 read-box : ∀ {@0 α} → Term α → Term α
  read-box u = TProj {rn = box} u field₀

  @0 variable-box : Term (mempty ▸ "r")
  variable-box = TVar (⟨ "r" ⟩ inHere)

  @0 neutral-field : CtxExtend CtxEmpty "r" box-ty ⊢
    read-box variable-box ~ read-box variable-box ∶ levelType
  neutral-field = CNProj (sing _) (CNVar refl) ReducesTo-refl-Rec

  @0 install-box : Equations (SNil ▹ "r" ↦ boxed) (CtxExtend CtxEmpty "r" box-ty) CtxEmpty
  install-box = equations λ where
    (Zero ⟨ IsZero refl ⟩) _ ()
    (Suc _ ⟨ IsSuc () ⟩)

  @0 computed-field : CtxEmpty ⊢ read-box boxed ≅ read-box boxed ∶ levelType
  computed-field = extract (runTCM (Compute.recover install-box neutral-field)
    (MkTCEnv (sing sig) (fuel 12))) tt

  @0 bare : Term mempty
  bare = TRecCon box (TSCons {x = "f"} TLZero TSNil)

  @0 exposed : ReducesTo CtxEmpty boxed bare
  exposed = ⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)

  @0 projected-run : ReducesTo CtxEmpty (read-box boxed) TLZero
  projected-run = ⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)

  @0 projection-bound : EventuallyOk (sing sig) (λ _ → Compute.recover install-box neutral-field)
  projection-bound = FC.At.recover-ok install-box (sing sig) neutral-field
    (FC.runs (FC.fires exposed refl) (FC.fires exposed refl)
      (FC.whole projected-run) (FC.whole projected-run) (Arg.identical refl))
