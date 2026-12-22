{-# OPTIONS --erasure #-}

-- | Finite weighted path infrastructure for positivity graphs (C03 Section 4).
--
-- Extends `Agda.Core.Metatheory.PositivityRelaxation` (`PosNode`, `PosEdge`,
-- `PosPath`, `ValidRanks`, `strict-cycle-no-valid-ranks`) with:
--
--   1. Decidable equality on `PosNode` (`eqPosNode-refl`, `eqPosNode-to-≡`,
--      `decEqPosNode`).
--   2. Edge weights (`edgeWeight`), path lengths (`pathLen`), path concatenation
--      (`pathConcat`) with endpoint, length, and weight additivity laws.
--   3. Vertex lists (`pathNodes`), pairwise-distinctness (`NoDup`), and
--      simple paths (`SimplePath`).
--   4. Constructive path splitting at a visited vertex (`splitPathAt`) and
--      zero-weight cycle removal (`simplifyPath`):
--        - If `NoStrictCycle edges`, every `PosPath edges u v w` simplifies to a
--          `SimplePath` with the same endpoints and weight.
--        - Constructive contrapositive (`path-not-simple-or-cycle`): any path
--          either simplifies to a simple path of equal weight, or yields a
--          concrete strict cycle `PosPath edges x x (suc k)`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.Positivity
open import Agda.Core.Metatheory.PositivityRelaxation

module Agda.Core.Metatheory.PositivityPaths
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

------------------------------------------------------------------------
-- 1. Decidable equality on PosNode

@0 bool-dec : ∀ (b : Bool) → Either (b ≡ False) (b ≡ True)
bool-dec False = Left refl
bool-dec True  = Right refl

@0 eqPosNode-refl : ∀ (u : PosNode) → eqPosNode u u ≡ True
eqPosNode-refl (PNData i) = nat-eq-refl i
eqPosNode-refl (PNRec  i) = nat-eq-refl i
eqPosNode-refl (PNDef  i) = nat-eq-refl i

@0 eqPosNode-to-≡ : ∀ {u v : PosNode} → eqPosNode u v ≡ True → u ≡ v
eqPosNode-to-≡ {PNData i} {PNData j} h = cong PNData (nat-eq-to-≡ {i} {j} h)
eqPosNode-to-≡ {PNRec  i} {PNRec  j} h = cong PNRec  (nat-eq-to-≡ {i} {j} h)
eqPosNode-to-≡ {PNDef  i} {PNDef  j} h = cong PNDef  (nat-eq-to-≡ {i} {j} h)
eqPosNode-to-≡ {PNData _} {PNRec  _} ()
eqPosNode-to-≡ {PNData _} {PNDef  _} ()
eqPosNode-to-≡ {PNRec  _} {PNData _} ()
eqPosNode-to-≡ {PNRec  _} {PNDef  _} ()
eqPosNode-to-≡ {PNDef  _} {PNData _} ()
eqPosNode-to-≡ {PNDef  _} {PNRec  _} ()

@0 eqPosNode-false-≢ : ∀ {u v : PosNode} → eqPosNode u v ≡ False → u ≡ v → ⊥
eqPosNode-false-≢ {u} hf refl with trans (sym (eqPosNode-refl u)) hf
... | ()

@0 decEqPosNode : ∀ (u v : PosNode) → Either (u ≡ v) (u ≡ v → ⊥)
decEqPosNode u v with eqPosNode u v in eq
... | True  = Left  (eqPosNode-to-≡ eq)
... | False = Right (eqPosNode-false-≢ eq)

------------------------------------------------------------------------
-- 2. Edge weights, path lengths, and path concatenation

edgeWeight : Bool → Nat
edgeWeight False = 0
edgeWeight True  = 1

pathLen : ∀ {edges u v w} → PosPath edges u v w → Nat
pathLen ppNil         = 0
pathLen (ppStep _ p)  = suc (pathLen p)

-- Concatenate `p : u →* v` (weight w₁) with `q : v →* z` (weight w₂)
-- to obtain a path `u →* z` of weight `w₁ + w₂`.
@0 pathConcat :
  ∀ {edges u v z w₁ w₂} →
  PosPath edges u v w₁ →
  PosPath edges v z w₂ →
  PosPath edges u z (w₁ + w₂)
pathConcat ppNil q = q
pathConcat (ppStep {b = False} e p) q = ppStep e (pathConcat p q)
pathConcat (ppStep {b = True}  e p) q = ppStep e (pathConcat p q)

@0 pathLen-concat :
  ∀ {edges u v z w₁ w₂}
  (p : PosPath edges u v w₁)
  (q : PosPath edges v z w₂) →
  pathLen (pathConcat p q) ≡ pathLen p + pathLen q
pathLen-concat ppNil _ = refl
pathLen-concat (ppStep {b = False} _ p) q = cong suc (pathLen-concat p q)
pathLen-concat (ppStep {b = True}  _ p) q = cong suc (pathLen-concat p q)

-- Single-edge path helper
@0 ppSingle :
  ∀ {edges u v b} →
  InList (MkPosEdge u v b) edges →
  PosPath edges u v (edgeWeight b)
ppSingle {b = False} mem = ppStep mem ppNil
ppSingle {b = True}  mem = ppStep mem ppNil

-- Reachability predicate
@0 Reachable : List PosEdge → PosNode → PosNode → Set
Reachable edges u v = Σ[ w ∈ Nat ] PosPath edges u v w

-- Strict cycle (positive-weight cycle) and absence thereof
@0 StrictCycle : List PosEdge → Set
StrictCycle edges = Σ[ u ∈ PosNode ] Σ[ w ∈ Nat ] PosPath edges u u (suc w)

@0 NoStrictCycle : List PosEdge → Set
NoStrictCycle edges = StrictCycle edges → ⊥

@0 validRanks-no-strict-cycle :
  ∀ {edges pr} →
  ValidRanks edges pr →
  NoStrictCycle edges
validRanks-no-strict-cycle hv (_ , _ , cyc) = strict-cycle-no-valid-ranks cyc hv

------------------------------------------------------------------------
-- 3. Path vertices, NoDup, and SimplePath

pathNodes : ∀ {edges u v w} → PosPath edges u v w → List PosNode
pathNodes (ppNil {u = u})      = u ∷ []
pathNodes (ppStep {u = u} _ p) = u ∷ pathNodes p

@0 pathNodes-len :
  ∀ {edges u v w} (p : PosPath edges u v w) →
  listLen (pathNodes p) ≡ suc (pathLen p)
pathNodes-len ppNil        = refl
pathNodes-len (ppStep _ p) = cong suc (pathNodes-len p)

@0 pathNodes-start :
  ∀ {edges u v w} (p : PosPath edges u v w) →
  InList u (pathNodes p)
pathNodes-start ppNil        = elemHere
pathNodes-start (ppStep _ _) = elemHere

@0 pathNodes-end :
  ∀ {edges u v w} (p : PosPath edges u v w) →
  InList v (pathNodes p)
pathNodes-end ppNil        = elemHere
pathNodes-end (ppStep _ p) = elemThere (pathNodes-end p)

-- Decidable membership in a list of PosNodes
@0 decInList : ∀ (x : PosNode) (xs : List PosNode) → Either (InList x xs) (InList x xs → ⊥)
decInList _ [] = Right (λ ())
decInList x (y ∷ ys) with decEqPosNode x y
... | Left  refl = Left elemHere
... | Right neq  with decInList x ys
...   | Left  mem  = Left (elemThere mem)
...   | Right nmem = Right (λ { elemHere → neq refl ; (elemThere m) → nmem m })

-- Pairwise distinctness of a list of PosNodes
data NoDup : List PosNode → Set where
  ndNil  : NoDup []
  ndCons : ∀ {x xs} → (InList x xs → ⊥) → NoDup xs → NoDup (x ∷ xs)

@0 SimplePath : ∀ {edges u v w} → PosPath edges u v w → Set
SimplePath p = NoDup (pathNodes p)

@0 simpleNil : ∀ {edges u} → SimplePath (ppNil {edges = edges} {u = u})
simpleNil = ndCons (λ ()) ndNil

------------------------------------------------------------------------
-- 4. Path splitting at a visited vertex (preserving simplicity!)

record PathSplit (edges : List PosEdge) (u x v : PosNode) (w : Nat) : Set where
  constructor mkPathSplit
  field
    psW1    : Nat
    psW2    : Nat
    psPre   : PosPath edges u x psW1
    psSuf   : PosPath edges x v psW2
    psWeq   : (psW1 + psW2) ≡ w
    psSufND : SimplePath psSuf

open PathSplit public

@0 splitSimplePathAt :
  ∀ {edges u v w}
  (p : PosPath edges u v w) →
  SimplePath p →
  ∀ {x} → InList x (pathNodes p) →
  PathSplit edges u x v w
splitSimplePathAt ppNil nd elemHere =
  mkPathSplit 0 0 ppNil ppNil refl nd
splitSimplePathAt ppNil _ (elemThere ())
splitSimplePathAt (ppStep e p) nd elemHere =
  mkPathSplit 0 _ ppNil (ppStep e p) refl nd
splitSimplePathAt (ppStep {b = False} e p) (ndCons _ ndp) (elemThere mem) =
  let sp = splitSimplePathAt p ndp mem
  in mkPathSplit (psW1 sp) (psW2 sp) (ppStep e (psPre sp)) (psSuf sp) (psWeq sp) (psSufND sp)
splitSimplePathAt (ppStep {b = True} e p) (ndCons _ ndp) (elemThere mem) =
  let sp = splitSimplePathAt p ndp mem
  in mkPathSplit (suc (psW1 sp)) (psW2 sp) (ppStep e (psPre sp)) (psSuf sp)
                 (cong suc (psWeq sp)) (psSufND sp)

------------------------------------------------------------------------
-- 5. Constructive zero-weight cycle removal & strict-cycle extraction

-- Every path either:
--   - Left:  simplifies to a `SimplePath` with the SAME endpoints and SAME weight, OR
--   - Right: exhibits a concrete `StrictCycle edges`!
@0 simplifyOrCycle :
  ∀ {edges u v w} →
  PosPath edges u v w →
  Either (Σ[ p' ∈ PosPath edges u v w ] SimplePath p') (StrictCycle edges)
simplifyOrCycle {edges = edges} {u = u} ppNil = Left (ppNil , simpleNil {edges = edges} {u = u})
simplifyOrCycle {edges = edges} (ppStep {u = u} {v = v} {z = z} {b = b} {w = wq} e q)
  with simplifyOrCycle q
... | Right cyc = Right cyc
... | Left (q' , ndq') with decInList u (pathNodes q')
...   | Right notIn = Left (ppStep e q' , ndCons notIn ndq')
...   | Left  isIn  =
        let sp = splitSimplePathAt q' ndq' isIn
        in go b e (psW1 sp) (psW2 sp) (psPre sp) (psSuf sp) (psWeq sp) (psSufND sp)
        where
          @0 go : (b' : Bool) → InList (MkPosEdge u v b') edges → (w1 w2 : Nat) →
                  PosPath edges v u w1 →
                  (suf : PosPath edges u z w2) →
                  (w1 + w2) ≡ wq →
                  SimplePath suf →
                  Either (Σ[ p' ∈ PosPath edges u z (if b' then suc wq else wq) ] SimplePath p')
                         (StrictCycle edges)
          go True e' w1 _ pre _ _ _ =
            -- Strict edge `u → v` plus path `v →* u` is a strict cycle!
            Right (u , w1 , ppStep e' pre)
          go False e' (suc w1) _ pre _ _ _ =
            -- Non-strict edge `u → v` plus positive-weight path `v →* u` is a strict cycle!
            Right (u , w1 , ppStep e' pre)
          go False _ zero w2 _ suf eqW ndSuf =
            -- Zero-weight cycle removed: `w2 ≡ wq`, suffix `suf` is already simple!
            Left (transport (λ k → Σ[ p' ∈ PosPath edges u z k ] SimplePath p') eqW (suf , ndSuf))

-- Direct corollary: under `NoStrictCycle edges`, every path simplifies to a
-- `SimplePath` with identical endpoints and weight!
@0 simplifyPath :
  ∀ {edges u v w} →
  NoStrictCycle edges →
  PosPath edges u v w →
  Σ[ p' ∈ PosPath edges u v w ] SimplePath p'
simplifyPath hNoCyc p with simplifyOrCycle p
... | Left  res = res
... | Right cyc = ⊥-elim (hNoCyc cyc)
