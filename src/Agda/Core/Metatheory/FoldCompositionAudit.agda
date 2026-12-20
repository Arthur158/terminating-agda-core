{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon; EvalC; EvalC-det)
open import Agda.Core.Metatheory.SpineReplay using (Same; compose; equal; backward)
import Agda.Core.Metatheory.CheckedReduction as SR
import Agda.Core.Metatheory.FoldUpdate as U
import Agda.Core.Metatheory.ListFoldPreservation as LF
import Agda.Core.Metatheory.FoldComposition as FC

module Agda.Core.Metatheory.FoldCompositionAudit where

private
  set0 = RSTyp RLZero
  nat = REl set0 (RData 0 [] [])
  ns = REl set0 (RData 1 [] [])
  ty : RawType → RawType
  ty a = REl set0 (RPi QOmega a (REl set0 (RPi QOmega ns a)))
  body : Nat → RawType → RawTerm → RawTerm
  body i a op = RLam (RLam (RCase 1 (RVar 0)
    (RBBranch 0 (RVar 1) ∷ RBBranch 1 (RApp (RApp (RDef i) op) (RVar 0)) ∷ []) a))
  entry : Name → Nat → RawType → RawTerm → RawDefEntry
  entry name i a op = MkRawDefEntry name QOmega (ty a) (RFunctionDef (body i a op))

raw : RawSignature
raw = MkRawSignature
    (entry "reverse" 0 ns (RDataCon 1 1 (RVar 1 ∷ RVar 3 ∷ [])) ∷
     entry "lengthAcc" 1 nat (RDataCon 0 1 (RVar 3 ∷ [])) ∷
     entry "last" 2 nat (RVar 1) ∷ [])
    (MkRawDataEntry "N" set0 [] []
       (MkRawConEntry "z" [] [] ∷ MkRawConEntry "s" ((QOmega , nat) ∷ []) [] ∷ []) ∷
     MkRawDataEntry "List" set0 [] []
       (MkRawConEntry "nil" [] [] ∷
        MkRawConEntry "cons" ((QOmega , nat) ∷ (QOmega , ns) ∷ []) [] ∷ []) ∷ []) []

private
  open SC.Scoped raw
  instance
    @0 ig : Globals
    ig = buildGlobals raw
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope
  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 24)) tt)

  @0 accepted : checkRawSignature (fuel 24) ≡ Right (sig , checked)
  accepted = refl

  @0 rev count last-name : NameIn defScope
  rev = ⟨ "reverse" ⟩ (Zero ⟨ IsZero refl ⟩)
  count = ⟨ "lengthAcc" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  last-name = ⟨ "last" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)

  @0 N L : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)
  L = ⟨ "List" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

module @0 F = FC.Checked raw {{sig}} (fuel 24) checked accepted
module @0 C = F.C
private
  @0 ε : Scope Name
  ε = mempty

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked rev count last-name N L
    extScope subExtScope G.AllNameCon extendSizeEnvR lookupSizeEnv rScopeVars
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 producer : C.Automatic.Result rev
  producer = extract (maybe (Left "reverse") Right (C.Automatic.infer rev)) tt
  @0 consumer : C.Automatic.Result count
  consumer = extract (maybe (Left "length") Right (C.Automatic.infer count)) tt
  @0 selector : C.Automatic.Result last-name
  selector = extract (maybe (Left "last") Right (C.Automatic.infer last-name)) tt

module @0 Length = F.Link rev count producer consumer
module @0 Last = F.Link rev last-name producer selector
module @0 P = Length.P
module @0 Q = Length.Q

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev count last-name N L
    extScope subExtScope G.AllNameCon producer consumer selector
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 law : P.Push
  law = extract (maybe (Left "missing push proof") Right (C.Automatic.output rev producer)) tt

  @0 link : Length.Compatible
  link = extract (maybe (Left "incompatible length") Right Length.check) tt

  -- A typed head alone cannot be used as an evaluated result.
  @0 missing-evaluation : Last.check ≡ Nothing
  missing-evaluation = refl
