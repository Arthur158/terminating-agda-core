{-# OPTIONS --erasure #-}

-- | Part X of C04: Extended Size-Change Completeness (Lexicographic & Weak-Then-Strict Mutual Recursion).
--
-- Strictly generalizes C03's `StructRecGraph` with TWO independently proved,
-- `compEdge`-closed terminating size-change fragments accepted by the actual
-- production `checkWfTermination`:
--
--   1. **2-Component Lexicographic + Alternating-Position Recursion**
--      (`LexStructRecEdge ord arg1 arg2 e`):
--        Within each stratum `ord`, each function `f` has two designated
--        argument positions `(arg1 f, arg2 f)` (which may differ across
--        mutually recursive functions). Every intra-stratum call either:
--          - strictly decreases the primary component (`OLt` at `(arg1 dst, arg1 src)`),
--            with the secondary component completely unrestricted (e.g. Ackermann
--            `ack (suc m) (suc n) → ack m (ack (suc m) n)`), OR
--          - weakly preserves the primary component (`OLe` or `OLt` at `(arg1 dst, arg1 src)`)
--            AND strictly decreases the secondary component (`OLt` at `(arg2 dst, arg2 src)`).
--      Proves `compEdge-preserves-lexStructRec`, `lexStructRec-isTerminatingGraph`,
--      and `checkWfTermination-lexStructRec-complete`.
--
--   2. **Weak-Then-Strict Mutual Recursion** (`PhaseRecEdge ord phase decArg e`):
--        Within each stratum `ord`, functions are assigned a secondary phase
--        `phase : Nat → Nat`. Intra-stratum calls may be:
--          - weakly decreasing (`OLe` or `OLt`) on `decArg` while strictly
--            descending in `phase` (`phase dst < phase src`), OR
--          - strictly decreasing (`OLt`) on `decArg` with unrestricted `phase`.
--      Any cycle must contain at least one strict edge, so every composed
--      self-loop has `OLt` on the diagonal!
--      Proves `compEdge-preserves-phaseRec`, `phaseRec-isTerminatingGraph`,
--      and `checkWfTermination-phaseRec-complete`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.PositivityRelaxation
  using (⊥-elim; AllList; allNil; allCons; nat-eq-refl; nat-eq-to-≡; nat-<-irrefl; nat-<-≤-trans; nat-<-to-≤)
import Agda.Core.Metatheory.DefinitionDependencies
import Agda.Core.Metatheory.CallClosureCompleteness
import Agda.Core.Metatheory.AcyclicSignatureTermination
import Agda.Core.Metatheory.StructuralRecursionCompleteness
import Agda.Core.Metatheory.SourceStructuralDescent

module Agda.Core.Metatheory.ExtendedStructuralRecursion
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

open Agda.Core.Metatheory.DefinitionDependencies rs sig
open Agda.Core.Metatheory.CallClosureCompleteness rs sig
open Agda.Core.Metatheory.AcyclicSignatureTermination rs sig
open Agda.Core.Metatheory.StructuralRecursionCompleteness rs sig
open Agda.Core.Metatheory.SourceStructuralDescent rs sig

------------------------------------------------------------------------
-- 1. Matrix multiplication algebra for `NonIncreasing` (`OLe` or `OLt`) and `OLt`

@0 minOrder-L-nonInc : ∀ {o1} o2 → NonIncreasing o1 → NonIncreasing (minOrder o1 o2)
minOrder-L-nonInc _   niLt = niLt
minOrder-L-nonInc OLt niLe = niLt
minOrder-L-nonInc OLe niLe = niLe
minOrder-L-nonInc OUn niLe = niLe

@0 minOrder-R-nonInc' : ∀ o1 {o2} → NonIncreasing o2 → NonIncreasing (minOrder o1 o2)
minOrder-R-nonInc' OLt _    = niLt
minOrder-R-nonInc' OLe niLt = niLt
minOrder-R-nonInc' OLe niLe = niLe
minOrder-R-nonInc' OUn niLt = niLt
minOrder-R-nonInc' OUn niLe = niLe

@0 rowNth-joinRows-nonInc-L :
  ∀ j r1 r2 → NonIncreasing (rowNth j r1) → NonIncreasing (rowNth j (joinRows r1 r2))
rowNth-joinRows-nonInc-L _       []       _        ()
rowNth-joinRows-nonInc-L j       (x ∷ xs) []       h = h
rowNth-joinRows-nonInc-L Zero    (x ∷ _)  (y ∷ _)  h = minOrder-L-nonInc y h
rowNth-joinRows-nonInc-L (Suc j) (_ ∷ xs) (_ ∷ ys) h = rowNth-joinRows-nonInc-L j xs ys h

@0 rowNth-joinRows-nonInc-R' :
  ∀ j r1 r2 → NonIncreasing (rowNth j r2) → NonIncreasing (rowNth j (joinRows r1 r2))
rowNth-joinRows-nonInc-R' _       []       _        h  = h
rowNth-joinRows-nonInc-R' _       (_ ∷ _)  []       ()
rowNth-joinRows-nonInc-R' Zero    (x ∷ _)  (y ∷ _)  h  = minOrder-R-nonInc' x h
rowNth-joinRows-nonInc-R' (Suc j) (_ ∷ xs) (_ ∷ ys) h  = rowNth-joinRows-nonInc-R' j xs ys h

@0 rowNth-scaleRow-OLt-nonInc :
  ∀ j r → NonIncreasing (rowNth j r) → rowNth j (scaleRow OLt r) ≡ OLt
rowNth-scaleRow-OLt-nonInc _       []       ()
rowNth-scaleRow-OLt-nonInc Zero    (o ∷ _)  niLt = refl
rowNth-scaleRow-OLt-nonInc Zero    (o ∷ _)  niLe = refl
rowNth-scaleRow-OLt-nonInc (Suc j) (_ ∷ rs) h    = rowNth-scaleRow-OLt-nonInc j rs h

@0 rowNth-scaleRow-nonInc-OLt :
  ∀ {c} j r → NonIncreasing c → rowNth j r ≡ OLt → rowNth j (scaleRow c r) ≡ OLt
rowNth-scaleRow-nonInc-OLt _       []       _    ()
rowNth-scaleRow-nonInc-OLt Zero    (o ∷ _)  niLt h rewrite h = refl
rowNth-scaleRow-nonInc-OLt Zero    (o ∷ _)  niLe h rewrite h = refl
rowNth-scaleRow-nonInc-OLt (Suc j) (_ ∷ rs) hc   h = rowNth-scaleRow-nonInc-OLt j rs hc h

@0 rowNth-scaleRow-nonInc :
  ∀ {c} j r → NonIncreasing c → NonIncreasing (rowNth j r) → NonIncreasing (rowNth j (scaleRow c r))
rowNth-scaleRow-nonInc _       []       _    ()
rowNth-scaleRow-nonInc Zero    (o ∷ _)  niLt niLt = niLt
rowNth-scaleRow-nonInc Zero    (o ∷ _)  niLt niLe = niLt
rowNth-scaleRow-nonInc Zero    (o ∷ _)  niLe niLt = niLt
rowNth-scaleRow-nonInc Zero    (o ∷ _)  niLe niLe = niLe
rowNth-scaleRow-nonInc (Suc j) (_ ∷ rs) hc   h    = rowNth-scaleRow-nonInc j rs hc h

@0 rowNth-mulRowMat-OLt-nonInc :
  ∀ ar k j r2 m1 →
  rowNth k r2 ≡ OLt →
  NonIncreasing (matEntry k j m1) →
  rowNth j (mulRowMat ar r2 m1) ≡ OLt
rowNth-mulRowMat-OLt-nonInc _ _ _ [] _ () _
rowNth-mulRowMat-OLt-nonInc _ _ _ (_ ∷ _) [] _ ()
rowNth-mulRowMat-OLt-nonInc ar Zero j (c ∷ cs) (r ∷ rows) hc hr rewrite hc =
  rowNth-joinRows-OLt-L j (scaleRow OLt r) (mulRowMat ar cs rows) (rowNth-scaleRow-OLt-nonInc j r hr)
rowNth-mulRowMat-OLt-nonInc ar (Suc k) j (c ∷ cs) (r ∷ rows) hc hr =
  rowNth-joinRows-OLt-R j (scaleRow c r) (mulRowMat ar cs rows) (rowNth-mulRowMat-OLt-nonInc ar k j cs rows hc hr)

@0 rowNth-mulRowMat-nonInc-OLt :
  ∀ ar k j r2 m1 →
  NonIncreasing (rowNth k r2) →
  matEntry k j m1 ≡ OLt →
  rowNth j (mulRowMat ar r2 m1) ≡ OLt
rowNth-mulRowMat-nonInc-OLt _ _ _ [] _ () _
rowNth-mulRowMat-nonInc-OLt _ _ _ (_ ∷ _) [] _ ()
rowNth-mulRowMat-nonInc-OLt ar Zero j (c ∷ cs) (r ∷ rows) hc hr =
  rowNth-joinRows-OLt-L j (scaleRow c r) (mulRowMat ar cs rows) (rowNth-scaleRow-nonInc-OLt j r hc hr)
rowNth-mulRowMat-nonInc-OLt ar (Suc k) j (c ∷ cs) (r ∷ rows) hc hr =
  rowNth-joinRows-OLt-R j (scaleRow c r) (mulRowMat ar cs rows) (rowNth-mulRowMat-nonInc-OLt ar k j cs rows hc hr)

@0 rowNth-mulRowMat-nonInc :
  ∀ ar k j r2 m1 →
  NonIncreasing (rowNth k r2) →
  NonIncreasing (matEntry k j m1) →
  NonIncreasing (rowNth j (mulRowMat ar r2 m1))
rowNth-mulRowMat-nonInc _ _ _ [] _ () _
rowNth-mulRowMat-nonInc _ _ _ (_ ∷ _) [] _ ()
rowNth-mulRowMat-nonInc ar Zero j (c ∷ cs) (r ∷ rows) hc hr =
  rowNth-joinRows-nonInc-L j (scaleRow c r) (mulRowMat ar cs rows) (rowNth-scaleRow-nonInc j r hc hr)
rowNth-mulRowMat-nonInc ar (Suc k) j (c ∷ cs) (r ∷ rows) hc hr =
  rowNth-joinRows-nonInc-R' j (scaleRow c r) (mulRowMat ar cs rows) (rowNth-mulRowMat-nonInc ar k j cs rows hc hr)

@0 matEntry-mulMat-OLt-nonInc :
  ∀ ar i k j m2 m1 →
  matEntry i k m2 ≡ OLt →
  NonIncreasing (matEntry k j m1) →
  matEntry i j (mulMat ar m2 m1) ≡ OLt
matEntry-mulMat-OLt-nonInc ar i k j m2 m1 h2 h1 =
  transport (λ r → rowNth j r ≡ OLt) (sym (matRowNth-mulMat ar i m2 m1 hNonEmpty))
            (rowNth-mulRowMat-OLt-nonInc ar k j (matRowNth i m2) m1 h2 h1)
  where
    @0 hNonEmpty : matRowNth i m2 ≡ [] → ⊥
    hNonEmpty eq with transport (λ r → rowNth k r ≡ OLt) eq h2
    ... | ()

@0 matEntry-mulMat-nonInc-OLt :
  ∀ ar i k j m2 m1 →
  NonIncreasing (matEntry i k m2) →
  matEntry k j m1 ≡ OLt →
  matEntry i j (mulMat ar m2 m1) ≡ OLt
matEntry-mulMat-nonInc-OLt ar i k j m2 m1 h2 h1 =
  transport (λ r → rowNth j r ≡ OLt) (sym (matRowNth-mulMat ar i m2 m1 hNonEmpty))
            (rowNth-mulRowMat-nonInc-OLt ar k j (matRowNth i m2) m1 h2 h1)
  where
    @0 hNonEmpty : matRowNth i m2 ≡ [] → ⊥
    hNonEmpty eq with transport (λ r → NonIncreasing (rowNth k r)) eq h2
    ... | ()

@0 matEntry-mulMat-nonInc :
  ∀ ar i k j m2 m1 →
  NonIncreasing (matEntry i k m2) →
  NonIncreasing (matEntry k j m1) →
  NonIncreasing (matEntry i j (mulMat ar m2 m1))
matEntry-mulMat-nonInc ar i k j m2 m1 h2 h1 =
  transport (λ r → NonIncreasing (rowNth j r)) (sym (matRowNth-mulMat ar i m2 m1 hNonEmpty))
            (rowNth-mulRowMat-nonInc ar k j (matRowNth i m2) m1 h2 h1)
  where
    @0 hNonEmpty : matRowNth i m2 ≡ [] → ⊥
    hNonEmpty eq with transport (λ r → NonIncreasing (rowNth k r)) eq h2
    ... | ()

------------------------------------------------------------------------
-- 2. Fragment A: 2-Component Lexicographic + Alternating-Position Recursion

data LexStructRecEdge (ord : DefOrder) (arg1 arg2 : Nat → Index) (e : CallEdge) : Set where
  lsreAcyclic :
    (ord (callDst e) < ord (callSrc e)) ≡ True →
    LexStructRecEdge ord arg1 arg2 e
  lsrePrimary :
    (ord (callDst e) == ord (callSrc e)) ≡ True →
    matEntry (Suc (arg1 (callDst e))) (Suc (arg1 (callSrc e))) (callMat e) ≡ OLt →
    LexStructRecEdge ord arg1 arg2 e
  lsreSecondary :
    (ord (callDst e) == ord (callSrc e)) ≡ True →
    NonIncreasing (matEntry (Suc (arg1 (callDst e))) (Suc (arg1 (callSrc e))) (callMat e)) →
    matEntry (Suc (arg2 (callDst e))) (Suc (arg2 (callSrc e))) (callMat e) ≡ OLt →
    LexStructRecEdge ord arg1 arg2 e

@0 LexStructRecGraph : DefOrder → (Nat → Index) → (Nat → Index) → List CallEdge → Set
LexStructRecGraph ord arg1 arg2 g = AllList (LexStructRecEdge ord arg1 arg2) g

private
  @0 eqOrd-trans :
    ∀ (ord : DefOrder) {s1 d1 s2 d2 : Nat} →
    d1 ≡ s2 →
    (ord d1 == ord s1) ≡ True →
    (ord d2 == ord s2) ≡ True →
    (ord d2 == ord s1) ≡ True
  eqOrd-trans ord {s1} {d1} {s2} {d2} eq h1 h2 =
    let eqOrd : ord d2 ≡ ord s1
        eqOrd = trans (nat-eq-to-≡ {ord d2} {ord s2} h2)
                  (trans (cong ord (sym eq))
                         (nat-eq-to-≡ {ord d1} {ord s1} h1))
    in transport (λ k → (k == ord s1) ≡ True) (sym eqOrd) (nat-eq-refl (ord s1))

  @0 lt-eq-trans :
    ∀ (ord : DefOrder) {s1 d1 s2 d2 : Nat} →
    d1 ≡ s2 →
    (ord d1 < ord s1) ≡ True →
    (ord d2 == ord s2) ≡ True →
    (ord d2 < ord s1) ≡ True
  lt-eq-trans ord {s1} {d1} {s2} {d2} eq h1 h2 =
    transport (λ k → (k < ord s1) ≡ True)
      (sym (nat-eq-to-≡ {ord d2} {ord s2} h2))
      (transport (λ k → (ord k < ord s1) ≡ True) eq h1)

  @0 eq-lt-trans :
    ∀ (ord : DefOrder) {s1 d1 s2 d2 : Nat} →
    d1 ≡ s2 →
    (ord d1 == ord s1) ≡ True →
    (ord d2 < ord s2) ≡ True →
    (ord d2 < ord s1) ≡ True
  eq-lt-trans ord {s1} {d1} {s2} {d2} eq h1 h2 =
    transport (λ k → (ord d2 < k) ≡ True)
      (nat-eq-to-≡ {ord d1} {ord s1} h1)
      (transport (λ k → (ord d2 < ord k) ≡ True) (sym eq) h2)

-- `LexStructRecEdge` is closed under `compEdge`!
@0 compEdge-preserves-lexStructRec :
  ∀ ord arg1 arg2 {e1 e2 : CallEdge} →
  callDst e1 ≡ callSrc e2 →
  LexStructRecEdge ord arg1 arg2 e1 →
  LexStructRecEdge ord arg1 arg2 e2 →
  LexStructRecEdge ord arg1 arg2 (compEdge e2 e1)
compEdge-preserves-lexStructRec ord _ _ {e1} {e2} eq (lsreAcyclic h1) (lsreAcyclic h2) =
  lsreAcyclic (nat-<-trans' {ord (callDst e2)} {ord (callSrc e2)} {ord (callSrc e1)} h2
                (transport (λ k → (ord k < ord (callSrc e1)) ≡ True) eq h1))
compEdge-preserves-lexStructRec ord _ _ eq (lsreAcyclic h1) (lsrePrimary h2 _) =
  lsreAcyclic (lt-eq-trans ord eq h1 h2)
compEdge-preserves-lexStructRec ord _ _ eq (lsreAcyclic h1) (lsreSecondary h2 _ _) =
  lsreAcyclic (lt-eq-trans ord eq h1 h2)
compEdge-preserves-lexStructRec ord _ _ eq (lsrePrimary h1 _) (lsreAcyclic h2) =
  lsreAcyclic (eq-lt-trans ord eq h1 h2)
compEdge-preserves-lexStructRec ord _ _ eq (lsreSecondary h1 _ _) (lsreAcyclic h2) =
  lsreAcyclic (eq-lt-trans ord eq h1 h2)
compEdge-preserves-lexStructRec ord arg1 _ {e1} {e2} eq (lsrePrimary h1 m1) (lsrePrimary h2 m2) =
  lsrePrimary (eqOrd-trans ord eq h1 h2)
    (matEntry-mulMat-OLt (callSrcAr e1)
       (Suc (arg1 (callDst e2))) (Suc (arg1 (callSrc e2))) (Suc (arg1 (callSrc e1)))
       (callMat e2) (callMat e1) m2
       (transport (λ k → matEntry (Suc (arg1 k)) (Suc (arg1 (callSrc e1))) (callMat e1) ≡ OLt) eq m1))
compEdge-preserves-lexStructRec ord arg1 _ {e1} {e2} eq (lsrePrimary h1 m1) (lsreSecondary h2 m2 _) =
  lsrePrimary (eqOrd-trans ord eq h1 h2)
    (matEntry-mulMat-nonInc-OLt (callSrcAr e1)
       (Suc (arg1 (callDst e2))) (Suc (arg1 (callSrc e2))) (Suc (arg1 (callSrc e1)))
       (callMat e2) (callMat e1) m2
       (transport (λ k → matEntry (Suc (arg1 k)) (Suc (arg1 (callSrc e1))) (callMat e1) ≡ OLt) eq m1))
compEdge-preserves-lexStructRec ord arg1 _ {e1} {e2} eq (lsreSecondary h1 m1 _) (lsrePrimary h2 m2) =
  lsrePrimary (eqOrd-trans ord eq h1 h2)
    (matEntry-mulMat-OLt-nonInc (callSrcAr e1)
       (Suc (arg1 (callDst e2))) (Suc (arg1 (callSrc e2))) (Suc (arg1 (callSrc e1)))
       (callMat e2) (callMat e1) m2
       (transport (λ k → NonIncreasing (matEntry (Suc (arg1 k)) (Suc (arg1 (callSrc e1))) (callMat e1))) eq m1))
compEdge-preserves-lexStructRec ord arg1 arg2 {e1} {e2} eq (lsreSecondary h1 m1a m1b) (lsreSecondary h2 m2a m2b) =
  lsreSecondary (eqOrd-trans ord eq h1 h2)
    (matEntry-mulMat-nonInc (callSrcAr e1)
       (Suc (arg1 (callDst e2))) (Suc (arg1 (callSrc e2))) (Suc (arg1 (callSrc e1)))
       (callMat e2) (callMat e1) m2a
       (transport (λ k → NonIncreasing (matEntry (Suc (arg1 k)) (Suc (arg1 (callSrc e1))) (callMat e1))) eq m1a))
    (matEntry-mulMat-OLt (callSrcAr e1)
       (Suc (arg2 (callDst e2))) (Suc (arg2 (callSrc e2))) (Suc (arg2 (callSrc e1)))
       (callMat e2) (callMat e1) m2b
       (transport (λ k → matEntry (Suc (arg2 k)) (Suc (arg2 (callSrc e1))) (callMat e1) ≡ OLt) eq m1b))

-- Every `LexStructRecGraph` satisfies `isTerminatingGraph g ≡ True`!
@0 lexStructRec-isTerminatingGraph :
  ∀ ord arg1 arg2 g →
  LexStructRecGraph ord arg1 arg2 g →
  isTerminatingGraph g ≡ True
lexStructRec-isTerminatingGraph _ _ _ [] allNil = refl
lexStructRec-isTerminatingGraph ord arg1 arg2 (e ∷ es) (allCons (lsreAcyclic hlt) rest) =
  and-intro (or-introL (go (bool-dec (callSrc e == callDst e))))
            (lexStructRec-isTerminatingGraph ord arg1 arg2 es rest)
  where
    @0 go : Either ((callSrc e == callDst e) ≡ False) ((callSrc e == callDst e) ≡ True) →
            not (isIdempotentEdge e) ≡ True
    go (Left  nf) rewrite nf = refl
    go (Right eq) =
      ⊥-elim (nat-<-irrefl {ord (callSrc e)}
        (transport (λ k → (ord k < ord (callSrc e)) ≡ True) (sym (nat-eq-to-≡ {callSrc e} {callDst e} eq)) hlt))
lexStructRec-isTerminatingGraph ord arg1 arg2 (e ∷ es) (allCons (lsrePrimary _ hMat) rest) =
  and-intro (go (bool-dec (callSrc e == callDst e)))
            (lexStructRec-isTerminatingGraph ord arg1 arg2 es rest)
  where
    @0 go : Either ((callSrc e == callDst e) ≡ False) ((callSrc e == callDst e) ≡ True) →
            (not (isIdempotentEdge e) || hasStrictDiag (callMat e)) ≡ True
    go (Left nf) rewrite nf = refl
    go (Right eq) =
      let eqSD = sym (nat-eq-to-≡ {callSrc e} {callDst e} eq)
          hDiag = transport (λ k → matEntry (Suc (arg1 k)) (Suc (arg1 (callSrc e))) (callMat e) ≡ OLt) eqSD hMat
      in or-introR (hasStrictDiag-from-diag-OLt (Suc (arg1 (callSrc e))) (callMat e) hDiag)
lexStructRec-isTerminatingGraph ord arg1 arg2 (e ∷ es) (allCons (lsreSecondary _ _ hMat) rest) =
  and-intro (go (bool-dec (callSrc e == callDst e)))
            (lexStructRec-isTerminatingGraph ord arg1 arg2 es rest)
  where
    @0 go : Either ((callSrc e == callDst e) ≡ False) ((callSrc e == callDst e) ≡ True) →
            (not (isIdempotentEdge e) || hasStrictDiag (callMat e)) ≡ True
    go (Left nf) rewrite nf = refl
    go (Right eq) =
      let eqSD = sym (nat-eq-to-≡ {callSrc e} {callDst e} eq)
          hDiag = transport (λ k → matEntry (Suc (arg2 k)) (Suc (arg2 (callSrc e))) (callMat e) ≡ OLt) eqSD hMat
      in or-introR (hasStrictDiag-from-diag-OLt (Suc (arg2 (callSrc e))) (callMat e) hDiag)

-- MAIN LEXICOGRAPHIC COMPLETENESS THEOREM!
@0 checkWfTermination-lexStructRec-complete :
  ∀ (ord : DefOrder) (arg1 arg2 : Nat → Index) →
  LexStructRecGraph ord arg1 arg2 extractedCallGraph →
  EventuallyEither (checkWfTermination sig)
checkWfTermination-lexStructRec-complete ord arg1 arg2 hInit =
  checkWfTermination-from-invariant
    (compEdge-preserves-lexStructRec ord arg1 arg2)
    hInit
    (lexStructRec-isTerminatingGraph ord arg1 arg2)

-- Backward compatibility: every `StructRecGraph` is a `LexStructRecGraph`!
@0 structRec-to-lexStructRec :
  ∀ ord decArg arg2 {g} → StructRecGraph ord decArg g → LexStructRecGraph ord decArg arg2 g
structRec-to-lexStructRec _ _ _ allNil = allNil
structRec-to-lexStructRec ord d a2 (allCons (sreAcyclic h) t) =
  allCons (lsreAcyclic h) (structRec-to-lexStructRec ord d a2 t)
structRec-to-lexStructRec ord d a2 (allCons (sreDec h m) t) =
  allCons (lsrePrimary h m) (structRec-to-lexStructRec ord d a2 t)

------------------------------------------------------------------------
-- 3. Fragment B: Weak-Then-Strict Mutual Recursion (`PhaseRecEdge`)

data PhaseRecEdge (ord phase : DefOrder) (decArg : Nat → Index) (e : CallEdge) : Set where
  preAcyclic :
    (ord (callDst e) < ord (callSrc e)) ≡ True →
    PhaseRecEdge ord phase decArg e
  preStrict :
    (ord (callDst e) == ord (callSrc e)) ≡ True →
    matEntry (Suc (decArg (callDst e))) (Suc (decArg (callSrc e))) (callMat e) ≡ OLt →
    PhaseRecEdge ord phase decArg e
  preWeakPhase :
    (ord (callDst e) == ord (callSrc e)) ≡ True →
    (phase (callDst e) < phase (callSrc e)) ≡ True →
    NonIncreasing (matEntry (Suc (decArg (callDst e))) (Suc (decArg (callSrc e))) (callMat e)) →
    PhaseRecEdge ord phase decArg e

@0 PhaseRecGraph : DefOrder → DefOrder → (Nat → Index) → List CallEdge → Set
PhaseRecGraph ord phase decArg g = AllList (PhaseRecEdge ord phase decArg) g

@0 compEdge-preserves-phaseRec :
  ∀ ord phase decArg {e1 e2 : CallEdge} →
  callDst e1 ≡ callSrc e2 →
  PhaseRecEdge ord phase decArg e1 →
  PhaseRecEdge ord phase decArg e2 →
  PhaseRecEdge ord phase decArg (compEdge e2 e1)
compEdge-preserves-phaseRec ord _ _ {e1} {e2} eq (preAcyclic h1) (preAcyclic h2) =
  preAcyclic (nat-<-trans' {ord (callDst e2)} {ord (callSrc e2)} {ord (callSrc e1)} h2
               (transport (λ k → (ord k < ord (callSrc e1)) ≡ True) eq h1))
compEdge-preserves-phaseRec ord _ _ eq (preAcyclic h1) (preStrict h2 _) =
  preAcyclic (lt-eq-trans ord eq h1 h2)
compEdge-preserves-phaseRec ord _ _ eq (preAcyclic h1) (preWeakPhase h2 _ _) =
  preAcyclic (lt-eq-trans ord eq h1 h2)
compEdge-preserves-phaseRec ord _ _ eq (preStrict h1 _) (preAcyclic h2) =
  preAcyclic (eq-lt-trans ord eq h1 h2)
compEdge-preserves-phaseRec ord _ _ eq (preWeakPhase h1 _ _) (preAcyclic h2) =
  preAcyclic (eq-lt-trans ord eq h1 h2)
compEdge-preserves-phaseRec ord _ decArg {e1} {e2} eq (preStrict h1 m1) (preStrict h2 m2) =
  preStrict (eqOrd-trans ord eq h1 h2)
    (matEntry-mulMat-OLt (callSrcAr e1)
       (Suc (decArg (callDst e2))) (Suc (decArg (callSrc e2))) (Suc (decArg (callSrc e1)))
       (callMat e2) (callMat e1) m2
       (transport (λ k → matEntry (Suc (decArg k)) (Suc (decArg (callSrc e1))) (callMat e1) ≡ OLt) eq m1))
compEdge-preserves-phaseRec ord _ decArg {e1} {e2} eq (preStrict h1 m1) (preWeakPhase h2 _ m2) =
  preStrict (eqOrd-trans ord eq h1 h2)
    (matEntry-mulMat-nonInc-OLt (callSrcAr e1)
       (Suc (decArg (callDst e2))) (Suc (decArg (callSrc e2))) (Suc (decArg (callSrc e1)))
       (callMat e2) (callMat e1) m2
       (transport (λ k → matEntry (Suc (decArg k)) (Suc (decArg (callSrc e1))) (callMat e1) ≡ OLt) eq m1))
compEdge-preserves-phaseRec ord _ decArg {e1} {e2} eq (preWeakPhase h1 _ m1) (preStrict h2 m2) =
  preStrict (eqOrd-trans ord eq h1 h2)
    (matEntry-mulMat-OLt-nonInc (callSrcAr e1)
       (Suc (decArg (callDst e2))) (Suc (decArg (callSrc e2))) (Suc (decArg (callSrc e1)))
       (callMat e2) (callMat e1) m2
       (transport (λ k → NonIncreasing (matEntry (Suc (decArg k)) (Suc (decArg (callSrc e1))) (callMat e1))) eq m1))
compEdge-preserves-phaseRec ord phase decArg {e1} {e2} eq (preWeakPhase h1 p1 m1) (preWeakPhase h2 p2 m2) =
  preWeakPhase (eqOrd-trans ord eq h1 h2)
    (nat-<-trans' {phase (callDst e2)} {phase (callSrc e2)} {phase (callSrc e1)} p2
      (transport (λ k → (phase k < phase (callSrc e1)) ≡ True) eq p1))
    (matEntry-mulMat-nonInc (callSrcAr e1)
       (Suc (decArg (callDst e2))) (Suc (decArg (callSrc e2))) (Suc (decArg (callSrc e1)))
       (callMat e2) (callMat e1) m2
       (transport (λ k → NonIncreasing (matEntry (Suc (decArg k)) (Suc (decArg (callSrc e1))) (callMat e1))) eq m1))

@0 phaseRec-isTerminatingGraph :
  ∀ ord phase decArg g →
  PhaseRecGraph ord phase decArg g →
  isTerminatingGraph g ≡ True
phaseRec-isTerminatingGraph _ _ _ [] allNil = refl
phaseRec-isTerminatingGraph ord phase decArg (e ∷ es) (allCons (preAcyclic hlt) rest) =
  and-intro (or-introL (go (bool-dec (callSrc e == callDst e))))
            (phaseRec-isTerminatingGraph ord phase decArg es rest)
  where
    @0 go : Either ((callSrc e == callDst e) ≡ False) ((callSrc e == callDst e) ≡ True) →
            not (isIdempotentEdge e) ≡ True
    go (Left  nf) rewrite nf = refl
    go (Right eq) =
      ⊥-elim (nat-<-irrefl {ord (callSrc e)}
        (transport (λ k → (ord k < ord (callSrc e)) ≡ True) (sym (nat-eq-to-≡ {callSrc e} {callDst e} eq)) hlt))
phaseRec-isTerminatingGraph ord phase decArg (e ∷ es) (allCons (preStrict _ hMat) rest) =
  and-intro (go (bool-dec (callSrc e == callDst e)))
            (phaseRec-isTerminatingGraph ord phase decArg es rest)
  where
    @0 go : Either ((callSrc e == callDst e) ≡ False) ((callSrc e == callDst e) ≡ True) →
            (not (isIdempotentEdge e) || hasStrictDiag (callMat e)) ≡ True
    go (Left nf) rewrite nf = refl
    go (Right eq) =
      let eqSD = sym (nat-eq-to-≡ {callSrc e} {callDst e} eq)
          hDiag = transport (λ k → matEntry (Suc (decArg k)) (Suc (decArg (callSrc e))) (callMat e) ≡ OLt) eqSD hMat
      in or-introR (hasStrictDiag-from-diag-OLt (Suc (decArg (callSrc e))) (callMat e) hDiag)
phaseRec-isTerminatingGraph ord phase decArg (e ∷ es) (allCons (preWeakPhase _ hPh _) rest) =
  and-intro (or-introL (go (bool-dec (callSrc e == callDst e))))
            (phaseRec-isTerminatingGraph ord phase decArg es rest)
  where
    @0 go : Either ((callSrc e == callDst e) ≡ False) ((callSrc e == callDst e) ≡ True) →
            not (isIdempotentEdge e) ≡ True
    go (Left  nf) rewrite nf = refl
    go (Right eq) =
      ⊥-elim (nat-<-irrefl {phase (callSrc e)}
        (transport (λ k → (phase k < phase (callSrc e)) ≡ True) (sym (nat-eq-to-≡ {callSrc e} {callDst e} eq)) hPh))

-- MAIN WEAK-THEN-STRICT MUTUAL RECURSION COMPLETENESS THEOREM!
@0 checkWfTermination-phaseRec-complete :
  ∀ (ord phase : DefOrder) (decArg : Nat → Index) →
  PhaseRecGraph ord phase decArg extractedCallGraph →
  EventuallyEither (checkWfTermination sig)
checkWfTermination-phaseRec-complete ord phase decArg hInit =
  checkWfTermination-from-invariant
    (compEdge-preserves-phaseRec ord phase decArg)
    hInit
    (phaseRec-isTerminatingGraph ord phase decArg)
