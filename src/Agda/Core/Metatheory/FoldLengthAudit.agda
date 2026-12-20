{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances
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
open import Agda.Core.Metatheory.FoldCompositionAudit

module Agda.Core.Metatheory.FoldLengthAudit where

private
  open SC.Scoped raw
  instance
    @0 ig : Globals
    ig = buildGlobals raw
  open module @0 G = Globals ig
  @0 ε : Scope Name
  ε = mempty

module @0 Use = Length.Use link
module @0 Compose = Use.Produce law
module @0 O = Compose.O

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig N L
  @0 numeral : Nat → Term ε
  numeral zero = TDataCon {d = N} (⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)) TSNil
  numeral (suc n) = TDataCon {d = N} (⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩))
    (TSCons (numeral n) TSNil)

  @0 self : ∀ n → EvalC (numeral n) (numeral n)
  self zero = EvCDataCon
  self (suc n) = EvCDataCon

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev count N L
    extScope subExtScope G.AllNameCon producer consumer numeral
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 initial : SR.Preserved P.empty Length.A.A
  initial =
    let t = TyDataCon {d = L} {c = ⟨ "nil" ⟩ (Zero ⟨ IsZeroR refl ⟩)} {pars = TSNil} TyNil
    in SR.certified (TyData {d = L} TyNil TyNil) t _ EvCDataCon t

  @0 z : SR.Preserved (numeral zero) Length.B.A
  z =
    let t = TyDataCon {d = N} {c = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)} {pars = TSNil} TyNil
    in SR.certified (TyData {d = N} TyNil TyNil) t _ EvCDataCon t

  @0 increment : ∀ n m → Length.B.change (numeral n) m ≡ numeral (suc n)
  increment n m = refl

@0 empty : P.Finite P.empty zero
empty = P.finite initial (P.stop (O.source initial) EvCDataCon)

@0 program : Term ε → Term ε
program xs = C.call count (numeral zero) (C.call rev P.empty xs)

@0 kept : ∀ {xs k} → P.Items xs k → SR.Preserved (program xs) Length.B.A
kept = Compose.compose z empty

-- The numeric model depends only on the spine length. It never needs a
-- list of literal heads or the normal form of the intermediate reverse.
@0 model : ∀ {xs k} (ts : Q.Items xs k) n →
  Q.fold ts (numeral n) ≡ numeral (P.size k n)
model (Q.stop _ _) n = refl
model (Q.cell {m = m} _ _ _ tail) n =
  trans (cong (Q.fold tail) (increment n m)) (model tail (suc n))

@0 exact : ∀ {xs k} → P.Items xs k → EvalC (program xs) (numeral k)
exact {k = k} ts =
  let out = O.produce empty ts
      input = Use.transfer (P.Finite.items out)
      size = trans (P.size-zero (P.size k zero)) (P.size-zero k)
      eq = trans (model input zero) (cong numeral size)
  in backward (compose (Q.simulate input (numeral zero)) (equal eq)) (self k)

@0 correct : ∀ {xs k} (ts : P.Items xs k) → SR.Preserved.valueC (kept ts) ≡ numeral k
correct ts = EvalC-det (SR.Preserved.runs (kept ts)) (exact ts)

-- Use the ordinary type checker on heads. No request to evaluate a
-- natural expression is made by either of these two recursive functions.
opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev N L
    extScope subExtScope G.AllNameCon producer
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 number : Type ε
  number = El levelSort (TData N TSNil TSNil)

  @0 element : (m : Term ε) → Maybe (Length.A.E m)
  element m with runTCM (checkType CtxEmpty m number) (MkTCEnv (sing sig) (fuel 24))
  ... | Right t = Just t
  ... | Left _ = Nothing

module @0 Search = Compose.Search initial element

record Outcome (xs : Term ε) : Set where
  constructor result
  field
    length : Nat
    input : P.Items xs length
    certificate : SR.Preserved (program xs) Length.B.A
    value : SR.Preserved.valueC certificate ≡ numeral length

@0 run : ∀ xs → Maybe (Outcome xs)
run xs = do
  k , acc ← Search.S.recover xs
  let ts = P.Finite.items acc
  Just (result k ts (kept ts) (correct ts))

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev count N L
    extScope subExtScope G.AllNameCon producer consumer numeral number element
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  -- A computed tail and an unevaluated numeric call in head position.
  @0 sample : Term ε
  sample = P.pair (C.call count (numeral 0) P.empty)
    (C.call rev (P.pair (numeral 1) P.empty) (P.pair (numeral 2) P.empty))

  @0 three : Outcome sample
  three = extract (maybe (Left "length of reverse") Right (run sample)) tt

  @0 test : Outcome.length three ≡ 3
  test = refl

  @0 direct : SR.Preserved (program sample) Length.B.A
  direct = extract (maybe (Left "composed scan") Right
    (Search.certify z (C.call rev P.empty sample))) tt

  @0 rejected : run (P.pair P.empty P.empty) ≡ Nothing
  rejected = refl
