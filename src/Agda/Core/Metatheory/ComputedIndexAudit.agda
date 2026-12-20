{-# OPTIONS --erasure #-}

-- A family with different datatype heads in the two branches.
import Agda.Core.Metatheory.CaseContext as CC
import Agda.Core.Metatheory.UnificationReplay as UR
import Agda.Core.Metatheory.GuardedCase as GC
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reduce
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Unification
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data; ReducesTo-refl-DataCon)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCAnn; EvCCaseBranch; EvCAppBeta; EvCLam; EvCDataCon)
open import Agda.Core.Metatheory.StableConversion using (TermEq; proofs; terms; common; same)
import Agda.Core.Metatheory.ReachableIndices as RI
import Agda.Core.Metatheory.DependentIndices as DI

module Agda.Core.Metatheory.ComputedIndexAudit where

private
  low = RSTyp RLZero
  high = RSTyp (RLSuc RLZero)
  choice = RCase 0 (RVar 0)
    (RBBranch 0 (RData 0 [] []) ∷ RBBranch 1 (RData 1 [] []) ∷ [])
    (REl high (RSort low))
  pair : List (Qty × RawType)
  pair = (QOmega , REl low (RData 0 [] [])) ∷ (QOmega , REl low choice) ∷ []
  rs = MkRawSignature []
    (MkRawDataEntry "B" low [] []
       (MkRawConEntry "no" [] [] ∷ MkRawConEntry "yes" [] [] ∷ [])
    ∷ MkRawDataEntry "U" low [] [] (MkRawConEntry "unit" [] [] ∷ [])
    ∷ MkRawDataEntry "D" low [] pair
       (MkRawConEntry "wrap" pair (RVar 1 ∷ RVar 0 ∷ []) ∷ [])
    ∷ []) []
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

@0 audit-globals : Globals
audit-globals = ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings shrinkFromCut shrinkContext idShrinkSubst UR.guards telescopeDrop RI.read-index RI.Computational DI.slot-type
  checked : ok (checkRawSignature (fuel 24))
  checked = tt
  instance
    @0 sig : Signature
    sig = fst (extract (checkRawSignature (fuel 24)) checked)

  @0 B U D : NameData
  B = ⟨ "B" ⟩ (Zero ⟨ IsZero refl ⟩)
  U = ⟨ "U" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  D = ⟨ "D" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)
  @0 wrap : NameDataCon D
  wrap = ⟨ "wrap" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 noC yesC : NameDataCon B
  noC = ⟨ "no" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  yesC = ⟨ "yes" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 bool unitTy no yes : Term mempty
  bool = TData B TSNil TSNil
  unitTy = TData U TSNil TSNil
  no = TDataCon {d = B} noC TSNil
  yes = TDataCon {d = B} yesC TSNil

  @0 branches : ∀ {@0 α} → Branches α B (AllNameCon B)
  branches =
    BsCons (BBranch (sing noC) (sing (dataFieldScope {d = B} noC)) (TData B TSNil TSNil))
      (BsCons (BBranch (sing yesC) (sing (dataFieldScope {d = B} yesC)) (TData U TSNil TSNil)) BsNil)

  @0 motive : ∀ {@0 α} → Type α
  motive = El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))
  @0 frame : ∀ {@0 α} → Frame α
  frame = FCase {x = "x"} B (sing (dataIxScope B)) branches motive

  @0 natural : ∀ {@0 α β} (p : α ⊆ β) → weakenFrame p frame ≡ frame
  natural p = refl

  @0 choose : Term mempty → Term mempty
  choose = unFrame frame

  @0 finish-no : ∀ {@0 α} (e : Environment mempty α) (us : TermS α (dataFieldScope {d = B} noC))
    → CC.Runs (MkState e (TDataCon {d = B} noC us) (frame ∷ [])) bool
  finish-no e TSNil = fuel 2 , refl

  @0 finish-yes : ∀ {@0 α} (e : Environment mempty α) (us : TermS α (dataFieldScope {d = B} yesC))
    → CC.Runs (MkState e (TDataCon {d = B} yesC us) (frame ∷ [])) unitTy
  finish-yes e TSNil = fuel 2 , refl

  @0 at-no : ∀ {u} → RI.Tag.Seen B noC u → ReducesTo CtxEmpty (choose u) bool
  at-no (RI.Tag.exposes r) with CC.Under.Select.select frame natural B noC bool finish-no r
  ... | f , p = ⟨ sing sig ⟩ (More {{f}} ⟨ p ⟩)

  @0 at-yes : ∀ {u} → RI.Tag.Seen B yesC u → ReducesTo CtxEmpty (choose u) unitTy
  at-yes (RI.Tag.exposes r) with CC.Under.Select.select frame natural B yesC unitTy finish-yes r
  ... | f , p = ⟨ sing sig ⟩ (More {{f}} ⟨ p ⟩)

  @0 flag item : RI.Slot (dataIxScope D)
  flag = RI.first
  item = RI.next RI.first
  @0 level : Sort mempty
  level = STyp TLZero
  @0 wrapped : Term mempty → Term mempty → Term mempty
  wrapped x u = TDataCon {d = D} wrap (TSCons x (TSCons u TSNil))
  @0 goal : TermS mempty (dataIxScope D)
  goal = TSCons no (TSCons no TSNil)
  @0 target : Type mempty
  target = El level (TData D TSNil goal)

  @0 formed : ∀ {x} → CtxEmpty ⊢ x ∶ El level bool
    → CtxEmpty ⊢ choose x ∶ sortType level
  formed tx = TyCase {d = B} {pars = TSNil} {ixs = TSNil} {return = motive}
    refl (TyType TyLZero)
    (TyBsCons (TyBBranch noC bool (TyData TyNil TyNil))
      (TyBsCons (TyBBranch yesC unitTy (TyData TyNil TyNil)) TyBsNil)) tx

  @0 generated : GC.Guards (mempty ◂▸ dataFieldScope {d = D} wrap)
  generated = UR.guards (singScope (branchCtx CtxEmpty (sigCons sig D wrap) TSNil))
    (branchIndexEq CtxEmpty (sigData sig D) (sigCons sig D wrap)
      (sing (dataFieldScope {d = D} wrap)) TSNil goal)

  @0 actual : Term mempty → Term mempty → (mempty ◂▸ dataFieldScope {d = D} wrap) ⇒ mempty
  actual x u = extSubst SNil (TSCons {x = "f"} x (TSCons {x = "f"} u TSNil))

  module @0 Pick = DI.Computed flag item level choose B noC bool at-no

  @0 convert : ∀ {xs ys} ps → CtxEmpty ⊢ˢ xs ⇔ ys ∶ instDataIxTel (sigData sig D) ps
    → Pick.selected ys → Pick.selected xs × DI.Layer level item Pick.family xs ys
  convert {TSCons x (TSCons u TSNil)} TSNil cs =
    Pick.compare-step (RI.computational refl) (DI.payload refl) cs

  @0 guards : ∀ {x u} → CtxEmpty ⊢ wrapped x u ∶ target → GC.Satisfied (actual x u) generated
  guards {x} t with RI.Family.reachable D t
  ... | RI.Family.reached TSNil (TyCons tx (TyCons tu TyNil)) path =
    let h : RI.Tag.Seen B noC no
        h = RI.Tag.exposes ReducesTo-refl-DataCon
        selection = Pick.follow-indices (λ xs → xs) convert path h
        driver = RI.Project.index-chain D B flag (λ where TSNil → RI.computational refl) path
    in RI.chain-equation {b = B} {a = El level bool} {c = noC} {args = TSNil}
         (λ where TSNil → refl) driver ReducesTo-refl-DataCon
         (TyData TyNil TyNil) tx (TyDataCon TyNil) ,
       Pick.payload-guard {b = B} {k = noC} {args = TSNil}
         (λ where TSNil → refl) refl h selection ReducesTo-refl-DataCon
         (formed tx) tu (TyDataCon TyNil) , tt

  @0 boolTy : ∀ {@0 α} → Type α
  boolTy = El (STyp TLZero) (TData B TSNil TSNil)
  @0 rhs : Term (mempty ◂▸ dataFieldScope {d = D} wrap)
  rhs = TVar (⟨ "f" ⟩ inHere)
  @0 unpack : Term mempty → Term mempty
  unpack v = TCase {x = "z"} D (sing (dataIxScope D)) v
    (BsCons (BBranch (sing wrap) (sing (dataFieldScope {d = D} wrap)) rhs) BsNil) boolTy

  -- The unification trace solves the selector and then the payload.
  @0 source : ∀ {v} → CtxEmpty ⊢ v ∶ target → CtxEmpty ⊢ unpack v ∶ boolTy
  source t = TyCase {d = D} {pars = TSNil} {ixs = goal} refl (TyData TyNil TyNil)
    (TyBsCons (TyBBranchUnify wrap rhs
      (UStepsCons (USolutionL (inThere inHere) (IsVarThereExt IsVarHere)
        (TDataCon {d = B} noC TSNil) refl refl)
        (UStepsCons (USolutionL inHere IsVarHere no refl refl) UStepsNil))
      (TyDataCon TyNil)) TyBsNil) t

  @0 to-no : ∀ {v a} → TermEq CtxEmpty (El level a) v no → ReducesTo CtxEmpty v no
  to-no (proofs _ _ _ ())
  to-no (terms _ _ _ same) = ReducesTo-refl-DataCon
  to-no (terms _ _ _ (common p q _)) with ReducesTo-det q ReducesTo-refl-DataCon
  ... | refl = p

  -- The branch body returns the second field at B. Its original type
  -- is choose x, so the first guard is needed before returning it.
  @0 preserve : ∀ {x u} → CtxEmpty ⊢ wrapped x u ∶ target
    → CtxEmpty ⊢ substTerm (actual x u) rhs ∶ boolTy
  preserve t with guards t
  ... | p , terms _ tu _ _ , _ =
    TyConv tu (CType CSortRefl (CTRedL (at-no (RI.Tag.exposes (to-no p))) CTRefl))
  ... | _ , proofs _ _ _ () , _

  @0 wrong-flag : ∀ {u} → CtxEmpty ⊢ wrapped yes u ∶ target → ⊥
  wrong-flag t with ReducesTo-det (to-no (fst (guards t))) ReducesTo-refl-DataCon
  ... | ()

  @0 wrong-value : ∀ {x} → CtxEmpty ⊢ wrapped x yes ∶ target → ⊥
  wrong-value t with ReducesTo-det (to-no (fst (snd (guards t)))) ReducesTo-refl-DataCon
  ... | ()

  -- Any evaluation of this elimination returns the declared payload.
  -- The second guard supplies the reduction even if the body was
  -- instantiated with a non-canonical expression.
  @0 result-no : ∀ {x u v} → CtxEmpty ⊢ wrapped x u ∶ target
    → EvalC (unpack (wrapped x u)) v → v ≡ no
  result-no t (EvCCaseBranch EvCDataCon refl ev) =
    ReducesTo-det (evalC-reduces ev) (to-no (fst (snd (guards t))))

  @0 subject-reduction : ∀ {x u v} → CtxEmpty ⊢ wrapped x u ∶ target
    → EvalC (unpack (wrapped x u)) v → CtxEmpty ⊢ v ∶ boolTy
  subject-reduction t ev rewrite result-no t ev = TyDataCon TyNil

  -- A beta redex in the selector extends the environment while the
  -- case frame is waiting. The payload also needs a reduction.
  @0 selector argument : Term mempty
  selector = TApp (TLam "y" (TVar (⟨ "y" ⟩ inHere))) no
  argument = TAnn no boolTy

  @0 selector-red : ReducesTo CtxEmpty selector no
  selector-red = evalC-reduces (EvCAppBeta EvCLam EvCDataCon)

  @0 chosen : ReducesTo CtxEmpty (choose selector) bool
  chosen = at-no (RI.Tag.exposes selector-red)

  @0 accepted : CtxEmpty ⊢ wrapped selector argument ∶ target
  accepted = TyConv
    (TyDataCon {pars = TSNil}
      (TyCons (TyApp {c = boolTy} {b = boolTy}
        (TyLam {q = QOmega} TyTVar) (TyDataCon TyNil))
        (TyCons (TyConv (TyAnn TyLZero (TyData TyNil TyNil) (TyDataCon TyNil)) (CType CSortRefl (CTRedR chosen CTRefl))) TyNil)))
    (CType CSortRefl (CTData D CSNil (CSCons (CRedL selector-red CRefl)
      (CSCons (CTyRed chosen (CRedL (evalC-reduces (EvCAnn EvCDataCon)) CRefl)) CSNil))))

  @0 runs : EvalC (unpack (wrapped selector argument)) no
  runs = EvCCaseBranch {c = wrap} EvCDataCon refl (EvCAnn EvCDataCon)

  @0 checked-input : CtxEmpty ⊢ unpack (wrapped selector argument) ∶ boolTy
  checked-input = source accepted
  @0 checked-output : CtxEmpty ⊢ no ∶ boolTy
  checked-output = subject-reduction accepted runs

  @0 other-branch : ReducesTo CtxEmpty (choose (TAnn yes boolTy)) unitTy
  other-branch = at-yes (RI.Tag.exposes (evalC-reduces (EvCAnn EvCDataCon)))

  -- The induction step for an arbitrary scrutinee only needs
  -- preservation for its own evaluation. No premise about the
  -- instantiated body or the unification equations is required.
  @0 case-step : ∀ {scrut v}
    → (∀ {w} → EvalC scrut w → CtxEmpty ⊢ w ∶ target)
    → EvalC (unpack scrut) v → CtxEmpty ⊢ v ∶ boolTy
  case-step ih (EvCCaseBranch {c = ⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)}
    {args = TSCons x (TSCons u TSNil)} e refl ev) =
    subject-reduction (ih e) (EvCCaseBranch {c = wrap} EvCDataCon refl ev)
  case-step ih (EvCCaseBranch {c = ⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩)} _ _ _)

  @0 annotated-case : CtxEmpty ⊢ no ∶ boolTy
  annotated-case = case-step {scrut = TAnn (wrapped selector argument) target}
    (λ where (EvCAnn EvCDataCon) → accepted)
    (EvCCaseBranch {c = wrap} (EvCAnn EvCDataCon) refl (EvCAnn EvCDataCon))
