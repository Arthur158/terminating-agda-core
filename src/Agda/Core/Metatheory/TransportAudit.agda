{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reduce
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.Assumptions
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-PrimTy; ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCAppBeta; EvCDefSome; EvCLam; EvCPrimTy; EvCRecCon; EvCData; EvCDataCon; EvalC)

-- A checked signature with a constructor field and a record field of
-- type F String. Untyped applications of idP let conversion identify
-- two operators whose applications reduce to distinct primitive types.
module Agda.Core.Metatheory.TransportAudit where

private
  pTy = REl (RSProp RLZero) (RData 0 [] [])
  s0 = RSTyp RLZero
  s1 = RSTyp (RLSuc RLZero)
  universe = REl s1 (RSort s0)
  op fld : Qty × RawType
  op = QOmega , REl s1 (RPi QOmega universe universe)
  fld = QOmega , REl s0 (RApp (RVar 0) (RPrimTy PTString))
  rs = MkRawSignature
    (MkRawDefEntry "idP" QOmega (REl (RSProp (RLMax RLZero RLZero)) (RPi QOmega pTy pTy))
      (RFunctionDef (RLam (RVar 0))) ∷ [])
    (MkRawDataEntry "P" (RSProp RLZero) [] []
       (MkRawConEntry "p" [] [] ∷ MkRawConEntry "q" [] [] ∷ [])
    ∷ MkRawDataEntry "Wrap" s1 (op ∷ []) (op ∷ [])
        (MkRawConEntry "wrap" (fld ∷ []) (RVar 1 ∷ []) ∷ [])
    ∷ []) (MkRawRecEntry "Box" s1 False False (op ∷ []) (fld ∷ []) ∷ [])
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings lookupNameRinTel
  checked : ok (checkRawSignature (fuel 20))
  checked = tt
  instance
    @0 sig : Signature
    sig = fst (extract (checkRawSignature (fuel 20)) checked)

  @0 P D : NameData
  P = ⟨ "P" ⟩ (Zero ⟨ IsZero refl ⟩)
  D = ⟨ "Wrap" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 c : NameDataCon D
  c = ⟨ "wrap" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 rn : NameRec
  rn = ⟨ "Box" ⟩ (Zero ⟨ IsZero refl ⟩)
  @0 f : NameIn defScope
  f = ⟨ "idP" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 opAt : PrimType → Term mempty
  opAt pt = TApp (TDef f) (TLam "x" (TPrimTy pt))
  @0 applyOp : PrimType → Term mempty
  applyOp pt = TApp (opAt pt) (TPrimTy PTString)
  @0 computes : ∀ {pt} → EvalC (applyOp pt) (TPrimTy pt)
  computes {pt} = EvCAppBeta {y = "x"} {b = TPrimTy pt} (EvCAppBeta (EvCDefSome {f = f} {body = idPrimTerm "x"} refl EvCLam) EvCLam) EvCPrimTy

data Side (pt : PrimType) : Term mempty → Set where
  app : Side pt (applyOp pt)
  val : Side pt (TPrimTy pt)

opaque
  unfolding ScopeThings RScope ScopeCheckThings lookupNameRinTel sig f D c rn opAt applyOp
  @0 stepSide : ∀ {pt u v} → Side pt u → ReducesTo CtxEmpty u v → Side pt v
  stepSide app r with ReducesTo-det r (evalC-reduces computes)
  ... | refl = val
  stepSide val r with ReducesTo-det r ReducesTo-refl-PrimTy
  ... | refl = val

  @0 blocked : ∀ {pt u v a} → Side pt u → CtxEmpty ⊢ u ~ v ∶ a → ⊥
  blocked val ()
  blocked app (CNApp (CNApp (CNDef ()) _ _) _ _)

  @0 different : ∀ {u} → Side PTString u → Side PTChar u → ⊥
  different val ()
  different app ()

  @0 separate : ∀ {u v} → Side PTString u → Side PTChar v → CtxEmpty ⊢ u ≅ᵀᵐ v → ⊥
  separate l r CTRefl = different l r
  separate l r (CTRedL d ct) = separate (stepSide l d) r ct
  separate l r (CTRedR d ct) = separate l (stepSide r d) ct
  separate l r (CTNeu n) = blocked l n
  separate val val (CTPrimTy _ _ ())

  @0 params : PrimType → TermS mempty (dataParScope D)
  params pt = TSCons (opAt pt) TSNil

  @0 args : TermS mempty (dataFieldScope {d = D} c)
  args = TSCons (TLit (LString "value")) TSNil

  @0 fields : PrimType → Telescope mempty (dataFieldScope {d = D} c)
  fields pt = instConIndTel (sigCons sig D c) (params pt)

  @0 fits : CtxEmpty ⊢ˢ args ∶ fields PTString
  fits = TyCons (TyConv (TyLit (LString "value"))
    (CType CSortRefl (CTRedR (evalC-reduces computes) CTRefl))) TyNil

  @0 incompatible : ConvTelEq CtxEmpty args (fields PTString) (fields PTChar) → ⊥
  incompatible (CTECons (CType _ ct) _) = separate app app ct

  @0 proj : NameProj rn
  proj = ⟨ "f" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  @0 box : Term mempty
  box = TRecCon rn args
  @0 boxTy : PrimType → Type mempty
  boxTy pt = El (STyp (TLSuc TLZero)) (TRec rn (params pt))
  @0 invalid : CtxEmpty ⊢ El levelSort (applyOp PTString) ≅ᵀ El levelSort (applyOp PTChar) → ⊥
  invalid (CType _ ct) = separate app app ct

  @0 ix : PrimType → TermS mempty (dataIxScope D)
  ix pt = TSCons (opAt pt) TSNil

  @0 obj : Term mempty
  obj = TDataCon {d = D} c args

  @0 wrapTy : PrimType → Type mempty
  wrapTy pt = dataType D (STyp (TLSuc TLZero)) (params PTString) (ix pt)

  @0 atString : CtxEmpty ⊢ obj ∶ wrapTy PTString
  atString = TyDataCon {d = D} {c = c} {pars = params PTString} fits
  -- Retain the incompatible field types as a regression. The former
  -- constructor, projection and motive attacks all needed this spine.
  @0 operator-not-neutral : ∀ {pt v a} → CtxEmpty ⊢ opAt pt ~ v ∶ a → ⊥
  operator-not-neutral (CNApp (CNDef ()) _ _)
