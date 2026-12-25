{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; start; keep; embed)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.GlobalUnification as Unify
import Agda.Core.Metatheory.GlobalMachine as Machine
import Agda.Core.Metatheory.GlobalSubstitution as Sub
import Agda.Core.Metatheory.ScopedSignatureExtension as Map

module Agda.Core.Metatheory.GlobalTermConversionAudit where

private
  lev = REl (RSTyp RLZero) RLevel
  f = MkRawDefEntry "f" QOmega lev (RFunctionDef RLZero)
  g = MkRawDefEntry "g" QOmega lev (RFunctionDef RLZero)
  p : Prefix (f ∷ []) (f ∷ g ∷ [])
  p = keep start
  src = MkRawSignature (f ∷ []) [] []
  dst = MkRawSignature (f ∷ g ∷ []) [] []
  instance
    @0 ig : Globals
    ig = SC.buildGlobals src

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToScope SC.lookupList
    Map.term Map.context Machine.Machine.Bodies embed
  @0 old : Signature
  old = fst (extract (SC.Scoped.checkRawSignature src (fuel 20)) tt)
  @0 new : Signature {{SC.buildGlobals dst}}
  new = fst (extract (SC.Scoped.checkRawSignature dst (fuel 20)) tt)
  module U = Unify.Lift p [] [] old new
  module C = U.W.A

  @0 stable : U.M.Bodies
  stable (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = refl
  stable (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

  @0 lhs rhs : Term mempty
  lhs = TDef (⟨ "f" ⟩ (Zero ⟨ IsZero refl ⟩))
  rhs = TAnn TLZero levelType

  @0 left-run : U.M.A.ReducesTo CtxEmpty lhs TLZero
  left-run = ⟨ sing old ⟩ (More {{More {{None}}}} ⟨ refl ⟩)
  @0 right-run : U.M.A.ReducesTo CtxEmpty rhs TLZero
  right-run = ⟨ sing old ⟩ (More {{More {{None}}}} ⟨ refl ⟩)

  -- Both reductions are inside the conversion, with no URed steps.
  @0 initial : U.A.TelescopicEq mempty ("i" ◂ mempty)
  initial = U.A.TelEq (TSCons lhs TSNil) (TSCons rhs TSNil)
    (ExtendTel QOmega "i" levelType EmptyTel)
  @0 done : U.A.TelescopicEq mempty mempty
  done = U.A.TelEq TSNil TSNil EmptyTel

  opaque
    unfolding U.A.telescopeDrop subToSubst Sub.images
    @0 deletion : U.A.UnificationSteps CtxEmpty initial CtxEmpty done
    deletion = U.A.UStepsCons
      (U.A.UDeletion (C.CRedL left-run (C.CRedR right-run (C.CLevel C.LLZero C.LLZero))))
      U.A.UStepsNil

    @0 moved : U.Replay CtxEmpty (U.equations initial) CtxEmpty (U.equations done) SNil
    moved = U.play stable deletion ((tt , tt) , tt)
