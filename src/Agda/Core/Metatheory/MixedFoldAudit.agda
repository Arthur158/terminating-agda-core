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
import Agda.Core.Metatheory.FoldPipeline as FP

module Agda.Core.Metatheory.MixedFoldAudit where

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
     entry "revInc" 1 ns
       (RDataCon 1 1 (RDataCon 0 1 (RVar 1 ∷ []) ∷ RVar 3 ∷ [])) ∷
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

  @0 rev inc : NameIn defScope
  rev = ⟨ "reverse" ⟩ (Zero ⟨ IsZero refl ⟩)
  inc = ⟨ "revInc" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 select-name : NameIn defScope
  select-name = ⟨ "last" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)

  @0 N L : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)
  L = ⟨ "List" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

module @0 F = FP.Checked raw {{sig}} (fuel 24) checked accepted
module @0 C = F.C
private
  @0 ε : Scope Name
  ε = mempty

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked rev inc N L
    extScope subExtScope G.AllNameCon extendSizeEnvR lookupSizeEnv rScopeVars
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 producer : C.Automatic.Result rev
  producer = extract (maybe (Left "reverse") Right (C.Automatic.infer rev)) tt
  @0 second : C.Automatic.Result inc
  second = extract (maybe (Left "revInc") Right (C.Automatic.infer inc)) tt

module @0 R = C.Run rev (C.Automatic.scheme rev producer) using (Push)

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev inc N L
    extScope subExtScope G.AllNameCon producer
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty
  @0 law : R.Push
  law = extract (maybe (Left "reverse push") Right (C.Automatic.output rev producer)) tt

module @0 B = F.Base rev producer law
module @0 M = B.Other inc second
module @0 P = B.P
module @0 T = M.To

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev inc N L
    extScope subExtScope G.AllNameCon producer second
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 different : C.Automatic.output inc second ≡ Nothing
  different = refl

  @0 next : Term ε → Term ε
  next m = TDataCon {d = N} (⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) (TSCons m TSNil)

  @0 initial : SR.Preserved P.empty T.A.A
  initial =
    let t = TyDataCon {d = L} {c = ⟨ "nil" ⟩ (Zero ⟨ IsZeroR refl ⟩)} {pars = TSNil} TyNil
    in SR.certified (TyData {d = L} TyNil TyNil) t _ EvCDataCon t

  @0 z : Term ε
  z = TDataCon {d = N} (⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)) TSNil

  @0 element : (m : Term ε) → Maybe (T.A.E m)
  element m = do
    Erased refl ← synEqTerm m z
    Just (TyDataCon {d = N} {c = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)} {pars = TSNil} TyNil)

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev inc N L
    extScope subExtScope G.AllNameCon producer second M.verify
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 dropped-increment : M.verify U.item ≡ Nothing
  dropped-increment = refl

  @0 inferred : B.Entry inc
  inferred = extract (maybe (Left "mapping not derived") Right M.mapped) tt

@0 registry : (g : NameIn defScope) → Maybe (B.Entry g)
registry g = ifDec (decNamesIn g inc) (λ where {{refl}} → Just inferred) (B.only g)

module @0 Mixed = B.Scan registry initial element
module @0 Single = B.Scan B.only initial element

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev inc N L
    extScope subExtScope G.AllNameCon producer second law next z element inferred M.verify
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 one : Term ε
  one = P.pair z P.empty

  @0 sample : Term ε
  sample = C.call rev (C.call inc P.empty one)
    (C.call inc one (C.call rev P.empty one))

  @0 unregistered : Single.recover sample ≡ Nothing
  unregistered = refl

  @0 checked-sample : B.Result sample
  checked-sample = extract (maybe (Left "mixed producers") Right (Mixed.recover sample)) tt

  @0 size : B.Result.size checked-sample ≡ 3
  size = refl

  @0 order : B.Result.terms checked-sample ≡ (z ∷ next z ∷ next z ∷ [])
  order = refl
