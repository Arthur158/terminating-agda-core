{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.Assumptions
open import Agda.Core.Metatheory.AuditSupport
import Agda.Core.Metatheory.ObligationAudit as Audit
open import Agda.Core.Metatheory.ProofIndices
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces; ConvTypeTerm-TData-inv-closed)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-PrimTy; ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCAppBeta; EvCDefSome; EvCLam; EvCPrimTy; EvCRec)

module Agda.Core.Metatheory.CheckedObligations where

private
  pTy = REl (RSProp RLZero) (RData 0 [] [])
  rs = MkRawSignature
    (MkRawDefEntry "idP" QOmega (REl (RSProp (RLMax RLZero RLZero)) (RPi QOmega pTy pTy))
      (RFunctionDef (RLam (RVar 0))) ∷ [])
    (MkRawDataEntry "P" (RSProp RLZero) [] []
       (MkRawConEntry "p" [] [] ∷ MkRawConEntry "q" [] [] ∷ [])
    ∷ MkRawDataEntry "D" (RSTyp RLZero) [] ((QOmega , pTy) ∷ [])
       (MkRawConEntry "c" [] (RDataCon 0 0 [] ∷ []) ∷ [])
    ∷ MkRawDataEntry "Pair" (RSTyp (RLSuc RLZero))
       ((QOmega , REl (RSTyp (RLSuc RLZero)) (RSort (RSTyp RLZero)))
       ∷ (QOmega , REl (RSTyp RLZero) (RVar 0)) ∷ []) [] []
    ∷ []) (MkRawRecEntry "Unit" (RSTyp RLZero) True False [] [] ∷ [])
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings
  checked : ok (checkRawSignature (fuel 20))
  checked = tt
  instance
    @0 sig : Signature
    sig = fst (extract (checkRawSignature (fuel 20)) checked)

  @0 P D : NameData
  P = ⟨ "P" ⟩ (Zero ⟨ IsZero refl ⟩)
  D = ⟨ "D" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  @0 p q : NameDataCon P
  p = ⟨ "p" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  q = ⟨ "q" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 c : NameDataCon D
  c = ⟨ "c" ⟩ (Zero ⟨ IsZeroR refl ⟩)

  @0 f : NameIn defScope
  f = ⟨ "idP" ⟩ (Zero ⟨ IsZero refl ⟩)

  -- c : D p also inhabits D q. A conflict at this index would contradict
  -- us-absurd-impossible even though both indices really are proofs.
  @0 ix : TermS mempty (dataIxScope D)
  ix = TSCons {x = "i"} (TDataCon {d = P} q TSNil) TSNil

  @0 target : Type mempty
  target = dataType D (STyp TLZero) TSNil ix
  @0 witness : Term mempty
  witness = TDataCon {d = D} c TSNil

  @0 reachable : CtxEmpty ⊢ witness ∶ target
  reachable = TyConv (TyDataCon {d = D} {c = c} {pars = TSNil} TyNil)
    (CType CSortRefl (CTData D CSNil (CSCons (CPropIrrel refl) CSNil)))

  @0 eqs : TelescopicEq mempty (dataIxScope D)
  eqs =
    (branchIndexEq CtxEmpty {d = D} {c = c} (sigData sig D) (sigCons sig D c) (sing (dataFieldScope {d = D} c))
       TSNil ix)
  @0 no-conflict : UnificationStops CtxEmpty eqs → ⊥
  no-conflict = proof-indices-cannot-conflict (more refl done)

  -- Pair has parameters (A : Set) (x : A). CSCons checks the second
  -- comparison at the left A. Reversing the parameters changes its type.
  @0 pair : NameData
  pair = ⟨ "Pair" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)
  @0 unit : NameRec
  unit = ⟨ "Unit" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 paramsL paramsR : TermS mempty (dataParScope pair)
  paramsL = TSCons (TApp (TDef f) (TRec unit TSNil)) (TSCons (TPrimTy PTString) TSNil)
  paramsR = TSCons (TApp (TDef f) (TPrimTy PTString)) (TSCons (TPrimTy PTChar) TSNil)
  @0 lhs rhs : Type mempty
  lhs = El (STyp (TLSuc TLZero)) (TData pair paramsL TSNil)
  rhs = El (STyp (TLSuc TLZero)) (TData pair paramsR TSNil)

  @0 apart : CtxEmpty ⊢ TPrimTy PTChar ≅ TPrimTy PTString ∶ El (STyp TLZero) (TPrimTy PTString) → ⊥
  apart (CRedL r cv) with ReducesTo-det r ReducesTo-refl-PrimTy
  ... | refl = apart cv
  apart (CRedR r cv) with ReducesTo-det r ReducesTo-refl-PrimTy
  ... | refl = apart cv
  apart (CTyRed r cv) with ReducesTo-det r ReducesTo-refl-PrimTy
  ... | refl = apart cv
  apart (CPropIrrel ())
  apart (CNeu ())

  @0 apart-app : CtxEmpty ⊢ TPrimTy PTChar ≅ TPrimTy PTString ∶
    El (STyp TLZero) (TApp (TDef f) (TPrimTy PTString)) → ⊥
  apart-app (CRedL r cv) with ReducesTo-det r ReducesTo-refl-PrimTy
  ... | refl = apart-app cv
  apart-app (CRedR r cv) with ReducesTo-det r ReducesTo-refl-PrimTy
  ... | refl = apart-app cv
  apart-app (CTyRed r cv) with ReducesTo-det r
    (evalC-reduces (EvCAppBeta (EvCDefSome refl EvCLam) EvCPrimTy))
  ... | refl = apart cv
  apart-app (CPropIrrel ())
  apart-app (CNeu ())

  @0 reverse-impossible : CtxEmpty ⊢ rhs ≅ᵀ lhs → ⊥
  reverse-impossible (CType _ ct) with fst (ConvTypeTerm-TData-inv-closed ct refl refl)
  ... | CSCons _ (CSCons cv _) = apart-app cv

  @0 old-spine-excluded : ∀ {u v a} → CtxEmpty ⊢ TApp (TDef f) u ~ v ∶ a → ⊥
  old-spine-excluded (CNApp h _ _) = Audit.defined-not-neutral refl h
