{-# OPTIONS --erasure #-}

-- | Restricted structural recursion completeness (C03 Sections 16 & 17).
--
-- Extends `AcyclicSignatureTermination` from purely acyclic signatures to
-- genuinely recursive definitions (both single-function recursion such as
-- `add`/`length` and mutually recursive groups) sharing a designated
-- strictly decreasing structural argument position `decArg : Nat → Index`
-- within each topological stratum `ord : DefOrder`:
--
--   1. `StructRecEdge ord decArg e`:
--        EITHER `ord (callDst e) < ord (callSrc e)` (call to a lower stratum),
--        OR `ord (callDst e) == ord (callSrc e)` AND the call matrix entry at
--        `(Suc (decArg (callDst e)), Suc (decArg (callSrc e)))` is `OLt`!
--   2. `compEdge-preserves-structRec`: `StructRecEdge` is closed under
--      `compEdge` (because `compOrder OLt OLt = OLt` and `minOrder OLt _ = OLt`).
--   3. `structRec-isTerminatingGraph`: every graph satisfying `StructRecEdge`
--      has `isTerminatingGraph g ≡ True` (every self-loop has `OLt` on the
--      diagonal at `Suc (decArg (callSrc e))`, so `hasStrictDiag ≡ True`).
--   4. `checkWfTermination-structRec-complete`: plugs directly into
--      `checkWfTermination-from-invariant` to prove `EventuallyEither (checkWfTermination sig)`!
--   5. `acyclic-to-structRec`: every acyclic call graph is a special case.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Termination
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.PositivityRelaxation
  using (⊥-elim; AllList; allNil; allCons; nat-eq-refl; nat-eq-to-≡; nat-<-irrefl; nat-<-≤-trans; nat-<-to-≤)
import Agda.Core.Metatheory.AcyclicTerminationCompleteness
import Agda.Core.Metatheory.DefinitionDependencies
import Agda.Core.Metatheory.CallClosureCompleteness
import Agda.Core.Metatheory.CallExtractionCompleteness
import Agda.Core.Metatheory.AcyclicSignatureTermination

module Agda.Core.Metatheory.StructuralRecursionCompleteness
    (rs  : RawSignature)
    (sig : Signature {{SC.buildGlobals rs}})
  where

open SC.Scoped rs
private open module @0 G = Globals (SC.buildGlobals rs)
private
  instance
    @0 iGlob : Globals
    iGlob = SC.buildGlobals rs
    iSig : Signature
    iSig = sig

open Agda.Core.Metatheory.AcyclicTerminationCompleteness rs sig
open Agda.Core.Metatheory.DefinitionDependencies rs sig
open Agda.Core.Metatheory.CallClosureCompleteness rs sig
open Agda.Core.Metatheory.CallExtractionCompleteness rs sig
open Agda.Core.Metatheory.AcyclicSignatureTermination rs sig

------------------------------------------------------------------------
-- 1. Matrix entry lookup & `OLt` preservation under `mulRowMat` / `mulMat`

matRowNth : Index → CallMat → SizeRow
matRowNth _       []       = []
matRowNth Zero    (r ∷ _)  = r
matRowNth (Suc i) (_ ∷ rs) = matRowNth i rs

matEntry : Index → Index → CallMat → Order
matEntry i j m = rowNth j (matRowNth i m)

@0 rowNth-scaleRow-OLt :
  ∀ j r → rowNth j r ≡ OLt → rowNth j (scaleRow OLt r) ≡ OLt
rowNth-scaleRow-OLt _       []       ()
rowNth-scaleRow-OLt Zero    (o ∷ _)  h rewrite h = refl
rowNth-scaleRow-OLt (Suc j) (_ ∷ rs) h = rowNth-scaleRow-OLt j rs h

@0 rowNth-joinRows-OLt-L :
  ∀ j r1 r2 → rowNth j r1 ≡ OLt → rowNth j (joinRows r1 r2) ≡ OLt
rowNth-joinRows-OLt-L _       []       _        ()
rowNth-joinRows-OLt-L j       (x ∷ xs) []       h = h
rowNth-joinRows-OLt-L Zero    (x ∷ _)  (_ ∷ _)  h rewrite h = refl
rowNth-joinRows-OLt-L (Suc j) (_ ∷ xs) (_ ∷ ys) h = rowNth-joinRows-OLt-L j xs ys h

@0 minOrder-R-OLt : ∀ o → minOrder o OLt ≡ OLt
minOrder-R-OLt OLt = refl
minOrder-R-OLt OLe = refl
minOrder-R-OLt OUn = refl

@0 rowNth-joinRows-OLt-R :
  ∀ j r1 r2 → rowNth j r2 ≡ OLt → rowNth j (joinRows r1 r2) ≡ OLt
rowNth-joinRows-OLt-R _       []       _        h = h
rowNth-joinRows-OLt-R _       (_ ∷ _)  []       ()
rowNth-joinRows-OLt-R Zero    (x ∷ _)  (y ∷ _)  h rewrite h = minOrder-R-OLt x
rowNth-joinRows-OLt-R (Suc j) (_ ∷ xs) (_ ∷ ys) h = rowNth-joinRows-OLt-R j xs ys h

@0 rowNth-mulRowMat-OLt :
  ∀ ar k j r2 m1 →
  rowNth k r2 ≡ OLt →
  matEntry k j m1 ≡ OLt →
  rowNth j (mulRowMat ar r2 m1) ≡ OLt
rowNth-mulRowMat-OLt _ _ _ [] _ () _
rowNth-mulRowMat-OLt _ _ _ (_ ∷ _) [] _ ()
rowNth-mulRowMat-OLt ar Zero j (c ∷ cs) (r ∷ rows) hc hr rewrite hc =
  rowNth-joinRows-OLt-L j (scaleRow OLt r) (mulRowMat ar cs rows) (rowNth-scaleRow-OLt j r hr)
rowNth-mulRowMat-OLt ar (Suc k) j (c ∷ cs) (r ∷ rows) hc hr =
  rowNth-joinRows-OLt-R j (scaleRow c r) (mulRowMat ar cs rows) (rowNth-mulRowMat-OLt ar k j cs rows hc hr)

@0 matRowNth-mulMat :
  ∀ ar i m2 m1 →
  (matRowNth i m2 ≡ [] → ⊥) →
  matRowNth i (mulMat ar m2 m1) ≡ mulRowMat ar (matRowNth i m2) m1
matRowNth-mulMat _ _       []       _  hNil = ⊥-elim (hNil refl)
matRowNth-mulMat _ Zero    (_ ∷ _)  _  _    = refl
matRowNth-mulMat ar (Suc i) (_ ∷ rs) m1 hNil = matRowNth-mulMat ar i rs m1 hNil

@0 matEntry-mulMat-OLt :
  ∀ ar i k j m2 m1 →
  matEntry i k m2 ≡ OLt →
  matEntry k j m1 ≡ OLt →
  matEntry i j (mulMat ar m2 m1) ≡ OLt
matEntry-mulMat-OLt ar i k j m2 m1 h2 h1 =
  transport (λ r → rowNth j r ≡ OLt) (sym (matRowNth-mulMat ar i m2 m1 hNonEmpty))
            (rowNth-mulRowMat-OLt ar k j (matRowNth i m2) m1 h2 h1)
  where
    @0 hNonEmpty : matRowNth i m2 ≡ [] → ⊥
    hNonEmpty eq with transport (λ r → rowNth k r ≡ OLt) eq h2
    ... | ()

------------------------------------------------------------------------
-- 2. Diagonal `OLt` implies `hasStrictDiag m ≡ True`

addIdx : Index → Index → Index
addIdx a Zero    = a
addIdx a (Suc b) = Suc (addIdx a b)

@0 addIdx-suc : ∀ a b → Suc (addIdx a b) ≡ addIdx (Suc a) b
addIdx-suc _ Zero    = refl
addIdx-suc a (Suc b) = cong Suc (addIdx-suc a b)

@0 addIdx-zero : ∀ k → addIdx Zero k ≡ k
addIdx-zero Zero    = refl
addIdx-zero (Suc k) = cong Suc (addIdx-zero k)

@0 hasStrictDiagFrom-entry-OLt :
  ∀ i k m →
  matEntry k (addIdx i k) m ≡ OLt →
  hasStrictDiagFrom i m ≡ True
hasStrictDiagFrom-entry-OLt _ _ [] ()
hasStrictDiagFrom-entry-OLt i Zero (r ∷ rs) h rewrite h = refl
hasStrictDiagFrom-entry-OLt i (Suc k) (r ∷ rs) h =
  or-introR (hasStrictDiagFrom-entry-OLt (Suc i) k rs
    (transport (λ j → rowNth j (matRowNth k rs) ≡ OLt) (addIdx-suc i k) h))

@0 hasStrictDiag-from-diag-OLt :
  ∀ k m → matEntry k k m ≡ OLt → hasStrictDiag m ≡ True
hasStrictDiag-from-diag-OLt k m h =
  hasStrictDiagFrom-entry-OLt Zero k m
    (transport (λ j → matEntry k j m ≡ OLt) (sym (addIdx-zero k)) h)

------------------------------------------------------------------------
-- 3. `StructRecEdge`: stratified acyclic + designated decreasing argument!

data StructRecEdge (ord : DefOrder) (decArg : Nat → Index) (e : CallEdge) : Set where
  sreAcyclic : (ord (callDst e) < ord (callSrc e)) ≡ True →
               StructRecEdge ord decArg e
  sreDec     : (ord (callDst e) == ord (callSrc e)) ≡ True →
               matEntry (Suc (decArg (callDst e))) (Suc (decArg (callSrc e))) (callMat e) ≡ OLt →
               StructRecEdge ord decArg e

@0 StructRecGraph : DefOrder → (Nat → Index) → List CallEdge → Set
StructRecGraph ord decArg g = AllList (StructRecEdge ord decArg) g

@0 nat-<-trans' : ∀ {a b c : Nat} → (a < b) ≡ True → (b < c) ≡ True → (a < c) ≡ True
nat-<-trans' {a} {b} {c} h1 h2 = nat-<-≤-trans {a} {b} {c} h1 (nat-<-to-≤ {b} {c} h2)

-- `StructRecEdge` is closed under `compEdge`!
@0 compEdge-preserves-structRec :
  ∀ ord decArg {e1 e2 : CallEdge} →
  callDst e1 ≡ callSrc e2 →
  StructRecEdge ord decArg e1 →
  StructRecEdge ord decArg e2 →
  StructRecEdge ord decArg (compEdge e2 e1)
compEdge-preserves-structRec ord _ {e1} {e2} eq (sreAcyclic h1) (sreAcyclic h2) =
  sreAcyclic (nat-<-trans' {ord (callDst e2)} {ord (callSrc e2)} {ord (callSrc e1)} h2
               (transport (λ k → (ord k < ord (callSrc e1)) ≡ True) eq h1))
compEdge-preserves-structRec ord _ {e1} {e2} eq (sreAcyclic h1) (sreDec hEq2 _) =
  sreAcyclic (transport (λ k → (k < ord (callSrc e1)) ≡ True)
               (sym (nat-eq-to-≡ {ord (callDst e2)} {ord (callSrc e2)} hEq2))
               (transport (λ k → (ord k < ord (callSrc e1)) ≡ True) eq h1))
compEdge-preserves-structRec ord _ {e1} {e2} eq (sreDec hEq1 _) (sreAcyclic h2) =
  sreAcyclic (transport (λ k → (ord (callDst e2) < k) ≡ True)
               (nat-eq-to-≡ {ord (callDst e1)} {ord (callSrc e1)} hEq1)
               (transport (λ k → (ord (callDst e2) < ord k) ≡ True) (sym eq) h2))
compEdge-preserves-structRec ord decArg {e1} {e2} eq (sreDec hEq1 hMat1) (sreDec hEq2 hMat2) =
  let eqOrd : ord (callDst e2) ≡ ord (callSrc e1)
      eqOrd = trans (nat-eq-to-≡ {ord (callDst e2)} {ord (callSrc e2)} hEq2)
                (trans (cong ord (sym eq))
                       (nat-eq-to-≡ {ord (callDst e1)} {ord (callSrc e1)} hEq1))
      hMat1' : matEntry (Suc (decArg (callSrc e2))) (Suc (decArg (callSrc e1))) (callMat e1) ≡ OLt
      hMat1' = transport (λ k → matEntry (Suc (decArg k)) (Suc (decArg (callSrc e1))) (callMat e1) ≡ OLt) eq hMat1
  in sreDec (transport (λ k → (k == ord (callSrc e1)) ≡ True) (sym eqOrd) (nat-eq-refl (ord (callSrc e1))))
            (matEntry-mulMat-OLt (callSrcAr e1)
               (Suc (decArg (callDst e2))) (Suc (decArg (callSrc e2))) (Suc (decArg (callSrc e1)))
               (callMat e2) (callMat e1) hMat2 hMat1')

-- Every `StructRecGraph` satisfies `isTerminatingGraph g ≡ True`!
@0 structRec-isTerminatingGraph :
  ∀ ord decArg g →
  StructRecGraph ord decArg g →
  isTerminatingGraph g ≡ True
structRec-isTerminatingGraph _ _ [] allNil = refl
structRec-isTerminatingGraph ord decArg (e ∷ es) (allCons (sreAcyclic hlt) rest) =
  and-intro (or-introL (go (bool-dec (callSrc e == callDst e))))
            (structRec-isTerminatingGraph ord decArg es rest)
  where
    @0 go : Either ((callSrc e == callDst e) ≡ False) ((callSrc e == callDst e) ≡ True) →
            not (isIdempotentEdge e) ≡ True
    go (Left  nf) rewrite nf = refl
    go (Right eq) =
      ⊥-elim (nat-<-irrefl {ord (callSrc e)}
        (transport (λ k → (ord k < ord (callSrc e)) ≡ True) (sym (nat-eq-to-≡ {callSrc e} {callDst e} eq)) hlt))
structRec-isTerminatingGraph ord decArg (e ∷ es) (allCons (sreDec _ hMat) rest) =
  and-intro (go (bool-dec (callSrc e == callDst e)))
            (structRec-isTerminatingGraph ord decArg es rest)
  where
    @0 go : Either ((callSrc e == callDst e) ≡ False) ((callSrc e == callDst e) ≡ True) →
            (not (isIdempotentEdge e) || hasStrictDiag (callMat e)) ≡ True
    go (Left nf) rewrite nf = refl
    go (Right eq) =
      let eqSD : callDst e ≡ callSrc e
          eqSD = sym (nat-eq-to-≡ {callSrc e} {callDst e} eq)
          hDiag : matEntry (Suc (decArg (callSrc e))) (Suc (decArg (callSrc e))) (callMat e) ≡ OLt
          hDiag = transport (λ k → matEntry (Suc (decArg k)) (Suc (decArg (callSrc e))) (callMat e) ≡ OLt) eqSD hMat
      in or-introR (hasStrictDiag-from-diag-OLt (Suc (decArg (callSrc e))) (callMat e) hDiag)

------------------------------------------------------------------------
-- 4. MAIN STRUCTURAL RECURSION COMPLETENESS THEOREM!

@0 checkWfTermination-structRec-complete :
  ∀ (ord : DefOrder) (decArg : Nat → Index) →
  StructRecGraph ord decArg extractedCallGraph →
  EventuallyEither (checkWfTermination sig)
checkWfTermination-structRec-complete ord decArg hInit =
  checkWfTermination-from-invariant
    (compEdge-preserves-structRec ord decArg)
    hInit
    (structRec-isTerminatingGraph ord decArg)

-- Single-function recursion convenience specialization:
-- A single recursive function `recIdx` with decreasing argument `p` (all other calls acyclic).
@0 checkWfTermination-singleRec-complete :
  ∀ (ord : DefOrder) (p : Index) →
  StructRecGraph ord (λ _ → p) extractedCallGraph →
  EventuallyEither (checkWfTermination sig)
checkWfTermination-singleRec-complete ord p = checkWfTermination-structRec-complete ord (λ _ → p)

-- Backward compatibility: every `AcyclicGraph ord g` is a `StructRecGraph ord decArg g`!
@0 acyclic-to-structRec :
  ∀ ord decArg {g} → AcyclicGraph ord g → StructRecGraph ord decArg g
acyclic-to-structRec _ _ allNil         = allNil
acyclic-to-structRec ord d (allCons h t) = allCons (sreAcyclic h) (acyclic-to-structRec ord d t)
