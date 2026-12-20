{-# OPTIONS --erasure #-}

-- Dyn stores a type and an inhabitant. The payload may have any
-- small type. Only the declared index exposes the Boolean head.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reduce
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data; ReducesTo-refl-DataCon)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCAnn; EvCData; EvCDataCon; EvCLevel)
open import Agda.Core.Metatheory.StableConversion using (TermEq; proofs; terms; common; same)
import Agda.Core.Metatheory.ReachableIndices as RI
import Agda.Core.Metatheory.DependentIndices as DI

module Agda.Core.Metatheory.DependentIndexAudit where

private
  low = RSTyp RLZero
  high = RSTyp (RLSuc RLZero)
  pair : List (Qty × RawType)
  pair = (QOmega , REl high (RSort low)) ∷ (QOmega , REl low (RVar 0)) ∷ []
  rs = MkRawSignature []
    (MkRawDataEntry "B" low [] []
       (MkRawConEntry "no" [] [] ∷ MkRawConEntry "yes" [] [] ∷ [])
    ∷ MkRawDataEntry "Dyn" high [] [] (MkRawConEntry "pack" pair [] ∷ [])
    ∷ MkRawDataEntry "D" high [] ((QOmega , REl high (RData 1 [] [])) ∷ [])
       (MkRawConEntry "wrap" pair (RDataCon 1 0 (RVar 1 ∷ RVar 0 ∷ []) ∷ []) ∷ [])
    ∷ []) []
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings RI.read-index RI.Computational DI.slot-type
  checked : ok (checkRawSignature (fuel 24))
  checked = tt
  instance
    @0 sig : Signature
    sig = fst (extract (checkRawSignature (fuel 24)) checked)

  @0 B Dyn D : NameData
  B = ⟨ "B" ⟩ (Zero ⟨ IsZero refl ⟩)
  Dyn = ⟨ "Dyn" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  D = ⟨ "D" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)
  @0 pack : NameDataCon Dyn
  pack = ⟨ "pack" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 wrap : NameDataCon D
  wrap = ⟨ "wrap" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 noC : NameDataCon B
  noC = ⟨ "no" ⟩ (Zero ⟨ IsZeroR refl ⟩)

  @0 bool no yes : Term mempty
  bool = TData B TSNil TSNil
  no = TDataCon {d = B} noC TSNil
  yes = TDataCon {d = B} (⟨ "yes" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) TSNil
  @0 small : Term mempty → Type mempty
  small a = El (STyp TLZero) a
  @0 packed wrapped : Term mempty → Term mempty → Term mempty
  packed a u = TDataCon {d = Dyn} pack (TSCons a (TSCons u TSNil))
  wrapped a u = TDataCon {d = D} wrap (TSCons a (TSCons u TSNil))
  @0 target : Type mempty
  target = El (STyp (TLSuc TLZero)) (TData D TSNil (TSCons (packed bool no) TSNil))

  @0 index : RI.Slot (dataIxScope D)
  index = RI.first
  @0 tag item : RI.Slot (dataFieldScope {d = Dyn} pack)
  tag = RI.first
  item = RI.next RI.first

  @0 dyn-index : ∀ ps → RI.Computational index Dyn (instDataIxTel (sigData sig D) ps)
  dyn-index TSNil = RI.computational refl

  @0 step-pair : ∀ {xs ys} ps
    → CtxEmpty ⊢ˢ xs ⇔ ys ∶ instConIndTel (sigCons sig Dyn pack) ps
    → DI.Layer (STyp TLZero) item (RI.read-index tag) xs ys
  step-pair {TSCons a (TSCons u TSNil)} TSNil cs =
    DI.from-type-slot tag item (DI.kind refl) (DI.payload refl) cs

  -- Both the stored type and the actual item are recovered from
  -- constructor typing, with no supplied typing at B.
  @0 recover : ∀ {a u} → CtxEmpty ⊢ wrapped a u ∶ target
    → ReducesTo CtxEmpty a bool × TermEq CtxEmpty (small bool) u no
  recover t with RI.Family.reachable D t
  ... | RI.Family.reached TSNil (TyCons ta (TyCons tu TyNil)) path =
    let p = RI.Project.index-chain D Dyn index dyn-index path
        fs = RI.inject p ReducesTo-refl-DataCon ReducesTo-refl-DataCon
        tr = DI.fields step-pair fs
        at = fst (DI.Recover.rewind-trace B tr
          (RI.Family.at-data ReducesTo-refl-Data RI.Family.origin))
    in bool-head at , DI.Recover.equation B {c = noC} {args = TSNil}
         (λ where TSNil → refl) tr ReducesTo-refl-Data ReducesTo-refl-DataCon
         (TyData TyNil TyNil) tu (TyDataCon TyNil)
    where
      @0 bool-head : ∀ {a} → RI.Family.At B TSNil TSNil a → ReducesTo CtxEmpty a bool
      bool-head (RI.Family.at-data {ps = TSNil} {is = TSNil} r _) = r

  @0 annotated-type annotated-no : Term mempty
  annotated-type = TAnn bool (sortType (STyp TLZero))
  annotated-no = TAnn no (small bool)

  @0 type-red : ReducesTo CtxEmpty annotated-type bool
  type-red = evalC-reduces (EvCAnn EvCData)

  @0 accepted : CtxEmpty ⊢ wrapped annotated-type annotated-no ∶ target
  accepted = TyConv
    (TyDataCon {pars = TSNil}
      (TyCons (TyAnn (TyLSuc TyLZero) (TyType TyLZero) (TyData TyNil TyNil))
        (TyCons (TyConv (TyAnn TyLZero (TyData TyNil TyNil) (TyDataCon TyNil))
          (CType CSortRefl (CTRedR type-red CTRefl))) TyNil)))
    (CType CSortRefl (CTData D CSNil
      (CSCons (CDataCon pack
        (CSCons (CTypeTerm (CTRedL type-red CTRefl))
          (CSCons (CTyRed type-red (CRedL (evalC-reduces (EvCAnn EvCDataCon)) CRefl))
            CSNil))) CSNil)))

  @0 recovered : TermEq CtxEmpty (small bool) annotated-no no
  recovered = snd (recover accepted)

  @0 wrong-payload : ∀ {a} → CtxEmpty ⊢ wrapped a yes ∶ target → ⊥
  wrong-payload t with snd (recover t)
  ... | proofs _ _ _ ()
  ... | terms _ _ _ (common r w _) with ReducesTo-det r ReducesTo-refl-DataCon
  ...   | refl with ReducesTo-det w ReducesTo-refl-DataCon
  ...     | ()

  @0 wrong-type : ∀ {u} → CtxEmpty ⊢ wrapped TLevel u ∶ target → ⊥
  wrong-type t with ReducesTo-det (fst (recover t)) (evalC-reduces EvCLevel)
  ... | ()


  @0 proof-excluded : ∀ {l u a} → DI.Payload (SProp l) u a → ⊥
  proof-excluded (DI.payload ())
