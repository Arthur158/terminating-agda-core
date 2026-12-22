{-# OPTIONS --erasure #-}

-- | Finite simple-path length bound for positivity graphs (C03 Section 5).
--
-- Proves constructively that in a positivity rank table `pr` with
-- `N = totalNodes pr = listLen (dataRanks pr) + listLen (recRanks pr) + listLen (defRanks pr)`:
--
--   1. `allNodes pr` enumerates all in-bounds `PosNode`s with exact length `N`.
--   2. Constructive pigeonhole (`noDup-subset-len`): any duplicate-free list
--      whose elements all belong to `ys` has length ≤ `listLen ys`.
--   3. `simplePath-len-bound`: any non-empty simple path whose endpoints lie
--      in bounds of `pr` has `suc (pathLen p) <= totalNodes pr`, hence
--      `pathLen p <= pred (totalNodes pr)`.
--   4. `simplePath-len-bound-any`: for ANY simple path (empty or non-empty)
--      in a graph with `AllEndpointsInBounds pr edges`,
--      `pathLen p <= pred (totalNodes pr)`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.Positivity
open import Agda.Core.Metatheory.PositivityRelaxation
open import Agda.Core.Metatheory.PositivityPaths

module Agda.Core.Metatheory.PositivityPathBound
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

------------------------------------------------------------------------
-- 1. Graph well-formedness: all edge endpoints in bounds & total node count

@0 EdgeEndpointsInBounds : PosRanks → PosEdge → Set
EdgeEndpointsInBounds pr e = InBoundsNode pr (peFrom e) × InBoundsNode pr (peTo e)

@0 AllEndpointsInBounds : PosRanks → List PosEdge → Set
AllEndpointsInBounds pr edges = AllList (EdgeEndpointsInBounds pr) edges

@0 allEndpoints-to-allSrc :
  ∀ {pr edges} →
  AllEndpointsInBounds pr edges →
  AllSrcInBounds pr edges
allEndpoints-to-allSrc allNil        = allNil
allEndpoints-to-allSrc (allCons h t) = allCons (fst h) (allEndpoints-to-allSrc t)

@0 allEndpoints-sameLen :
  ∀ {pr₁ pr₂ edges} →
  SameLengths pr₁ pr₂ →
  AllEndpointsInBounds pr₁ edges →
  AllEndpointsInBounds pr₂ edges
allEndpoints-sameLen _   allNil = allNil
allEndpoints-sameLen hsl (allCons (h1 , h2) rest) =
  allCons (sameLen-preserves-bounds hsl h1 , sameLen-preserves-bounds hsl h2)
          (allEndpoints-sameLen hsl rest)

totalNodes : PosRanks → Nat
totalNodes (MkPosRanks dr rr fr) = listLen dr + (listLen rr + listLen fr)

predNat : Nat → Nat
predNat zero    = zero
predNat (suc n) = n

@0 totalNodes-sameLen :
  ∀ {pr₁ pr₂} →
  SameLengths pr₁ pr₂ →
  totalNodes pr₁ ≡ totalNodes pr₂
totalNodes-sameLen {MkPosRanks dr₁ rr₁ fr₁} {MkPosRanks dr₂ rr₂ fr₂} (ed , er , ef) =
  trans (cong (λ k → k + (listLen rr₁ + listLen fr₁)) ed)
        (cong (λ k → listLen dr₂ + k)
          (trans (cong (λ k → k + listLen fr₁) er)
                 (cong (λ k → listLen rr₂ + k) ef)))

------------------------------------------------------------------------
-- 2. Finite node enumeration `allNodes pr`

rangeFrom : (Nat → PosNode) → Nat → Nat → List PosNode
rangeFrom _ _ zero    = []
rangeFrom f k (suc n) = f k ∷ rangeFrom f (suc k) n

@0 listLen-append : ∀ {A : Set} (xs ys : List A) → listLen (xs ++ ys) ≡ listLen xs + listLen ys
listLen-append []       ys = refl
listLen-append (_ ∷ xs) ys = cong suc (listLen-append xs ys)

@0 listLen-rangeFrom : ∀ (f : Nat → PosNode) (k n : Nat) → listLen (rangeFrom f k n) ≡ n
listLen-rangeFrom _ _ zero    = refl
listLen-rangeFrom f k (suc n) = cong suc (listLen-rangeFrom f (suc k) n)

@0 inList-append-L : ∀ {A : Set} {x : A} {xs ys : List A} → InList x xs → InList x (xs ++ ys)
inList-append-L elemHere      = elemHere
inList-append-L (elemThere m) = elemThere (inList-append-L m)

@0 inList-append-R : ∀ {A : Set} {x : A} (xs : List A) {ys : List A} → InList x ys → InList x (xs ++ ys)
inList-append-R []       m = m
inList-append-R (_ ∷ xs) m = elemThere (inList-append-R xs m)

@0 nat-<-suc-cases : ∀ {a b : Nat} → (a < suc b) ≡ True → Either (a ≡ 0) (Σ[ a' ∈ Nat ] (a ≡ suc a' × (a' < b) ≡ True))
nat-<-suc-cases {zero}  {_} _ = Left refl
nat-<-suc-cases {suc a} {b} h = Right (a , refl , h)

@0 inRangeFrom-shift :
  ∀ (f : Nat → PosNode) (k n i : Nat) →
  (i < n) ≡ True →
  InList (f (k + i)) (rangeFrom f k n)
inRangeFrom-shift f k zero    _     ()
inRangeFrom-shift f k (suc n) zero  _ =
  transport (λ z → InList (f z) (f k ∷ rangeFrom f (suc k) n)) (sym (nat-+-zero k)) elemHere
inRangeFrom-shift f k (suc n) (suc i) h =
  transport (λ z → InList (f z) (f k ∷ rangeFrom f (suc k) n)) (sym (nat-+-suc k i))
            (elemThere (inRangeFrom-shift f (suc k) n i h))

allNodes : PosRanks → List PosNode
allNodes (MkPosRanks dr rr fr) =
  rangeFrom PNData 0 (listLen dr)
  ++ (rangeFrom PNRec 0 (listLen rr)
      ++ rangeFrom PNDef 0 (listLen fr))

@0 listLen-allNodes : ∀ (pr : PosRanks) → listLen (allNodes pr) ≡ totalNodes pr
listLen-allNodes (MkPosRanks dr rr fr) =
  trans (listLen-append (rangeFrom PNData 0 (listLen dr))
                        (rangeFrom PNRec 0 (listLen rr) ++ rangeFrom PNDef 0 (listLen fr)))
        (trans (cong (λ k → k + listLen (rangeFrom PNRec 0 (listLen rr) ++ rangeFrom PNDef 0 (listLen fr)))
                     (listLen-rangeFrom PNData 0 (listLen dr)))
               (cong (λ k → listLen dr + k)
                 (trans (listLen-append (rangeFrom PNRec 0 (listLen rr)) (rangeFrom PNDef 0 (listLen fr)))
                        (trans (cong (λ k → k + listLen (rangeFrom PNDef 0 (listLen fr)))
                                     (listLen-rangeFrom PNRec 0 (listLen rr)))
                               (cong (λ k → listLen rr + k)
                                     (listLen-rangeFrom PNDef 0 (listLen fr)))))))

@0 nodeInBounds-in-allNodes :
  ∀ (pr : PosRanks) (u : PosNode) →
  InBoundsNode pr u →
  InList u (allNodes pr)
nodeInBounds-in-allNodes (MkPosRanks dr rr fr) (PNData i) hi =
  inList-append-L (inRangeFrom-shift PNData 0 (listLen dr) i hi)
nodeInBounds-in-allNodes (MkPosRanks dr rr fr) (PNRec i) hi =
  inList-append-R (rangeFrom PNData 0 (listLen dr))
    (inList-append-L (inRangeFrom-shift PNRec 0 (listLen rr) i hi))
nodeInBounds-in-allNodes (MkPosRanks dr rr fr) (PNDef i) hi =
  inList-append-R (rangeFrom PNData 0 (listLen dr))
    (inList-append-R (rangeFrom PNRec 0 (listLen rr))
      (inRangeFrom-shift PNDef 0 (listLen fr) i hi))

------------------------------------------------------------------------
-- 3. Constructive pigeonhole: `NoDup xs` subset of `ys` → `len xs ≤ len ys`

-- Remove one occurrence of `x` from `ys` (given `InList x ys`), decreasing length by 1
-- and preserving membership of every `z ≠ x`.
@0 removeOne :
  ∀ {x : PosNode} {ys : List PosNode} →
  InList x ys →
  Σ[ ys' ∈ List PosNode ]
    (listLen ys ≡ suc (listLen ys')
     × (∀ {z} → (z ≡ x → ⊥) → InList z ys → InList z ys'))
removeOne {ys = _ ∷ ys} elemHere =
  ys , refl , λ { neq elemHere → ⊥-elim (neq refl) ; _ (elemThere m) → m }
removeOne {x = x} {ys = y ∷ ys} (elemThere m) =
  let (ys' , eqLen , keep) = removeOne m
  in (y ∷ ys') , cong suc eqLen ,
     λ { _ elemHere → elemHere ; neq (elemThere m') → elemThere (keep neq m') }

@0 noDup-subset-len :
  ∀ (xs ys : List PosNode) →
  NoDup xs →
  (∀ {z} → InList z xs → InList z ys) →
  (listLen xs <= listLen ys) ≡ True
noDup-subset-len [] ys _ _ = nat-zero-≤ (listLen ys)
noDup-subset-len (x ∷ xs) ys (ndCons notIn ndXs) sub =
  let (ys' , eqLen , keep) = removeOne (sub elemHere)
      sub' : ∀ {z} → InList z xs → InList z ys'
      sub' {z} mz = keep (λ { refl → notIn mz }) (sub (elemThere mz))
      ih : (listLen xs <= listLen ys') ≡ True
      ih = noDup-subset-len xs ys' ndXs sub'
  in transport (λ k → (suc (listLen xs) <= k) ≡ True) (sym eqLen) ih

------------------------------------------------------------------------
-- 4. Finite simple-path length bound

-- Every vertex on a path whose start is in-bounds is in-bounds!
@0 pathNodes-inBounds :
  ∀ {pr edges u v w} →
  AllEndpointsInBounds pr edges →
  InBoundsNode pr u →
  (p : PosPath edges u v w) →
  ∀ {x} → InList x (pathNodes p) →
  InBoundsNode pr x
pathNodes-inBounds _ hu ppNil elemHere = hu
pathNodes-inBounds _ _  ppNil (elemThere ())
pathNodes-inBounds _ hu (ppStep _ _) elemHere = hu
pathNodes-inBounds he _ (ppStep mem q) (elemThere m) =
  pathNodes-inBounds he (snd (allList-lookup he mem)) q m

@0 suc-≤-to-≤-pred : ∀ {a b : Nat} → (suc a <= b) ≡ True → (a <= predNat b) ≡ True
suc-≤-to-≤-pred {zero}  {zero}  ()
suc-≤-to-≤-pred {zero}  {suc b} _  = nat-zero-≤ b
suc-≤-to-≤-pred {suc _} {zero}  ()
suc-≤-to-≤-pred {suc a} {suc b} h  = h

-- MAIN SIMPLE-PATH BOUND:
-- For ANY simple path `p` in an in-bounds graph `edges`, `pathLen p <= predNat (totalNodes pr)`.
-- Notice:
--   - If `p = ppNil`, `pathLen p = 0 <= predNat (totalNodes pr)` unconditionally (even when `N = 0` or `u` is out-of-bounds!).
--   - If `p = ppStep mem q`, `u` is `peFrom` of `mem` so `InBoundsNode pr u` holds automatically,
--     hence all `suc (pathLen p)` distinct vertices lie in `allNodes pr` (length `totalNodes pr`),
--     giving `suc (pathLen p) <= totalNodes pr` and therefore `pathLen p <= predNat (totalNodes pr)`!
@0 simplePath-len-bound :
  ∀ {pr edges u v w} →
  AllEndpointsInBounds pr edges →
  (p : PosPath edges u v w) →
  SimplePath p →
  (pathLen p <= predNat (totalNodes pr)) ≡ True
simplePath-len-bound {pr = pr} _ ppNil _ = nat-zero-≤ (predNat (totalNodes pr))
simplePath-len-bound {pr = pr} he (ppStep mem q) nd =
  let p = ppStep mem q
      sub : ∀ {z} → InList z (pathNodes p) → InList z (allNodes pr)
      sub mz = nodeInBounds-in-allNodes pr _ (pathNodes-inBounds he (fst (allList-lookup he mem)) p mz)
      hlen : (listLen (pathNodes p) <= listLen (allNodes pr)) ≡ True
      hlen = noDup-subset-len (pathNodes p) (allNodes pr) nd sub
      hlen' : (suc (pathLen p) <= totalNodes pr) ≡ True
      hlen' = transport (λ k → (k <= totalNodes pr) ≡ True) (pathNodes-len p)
                (transport (λ k → (listLen (pathNodes p) <= k) ≡ True) (listLen-allNodes pr) hlen)
  in suc-≤-to-≤-pred {pathLen p} {totalNodes pr} hlen'

-- Combined simplification + bound theorem:
-- Under `NoStrictCycle edges` and `AllEndpointsInBounds pr edges`, EVERY path
-- has a simple equivalent of the SAME weight and length ≤ `predNat (totalNodes pr)`!
@0 bounded-simple-equivalent :
  ∀ {pr edges u v w} →
  AllEndpointsInBounds pr edges →
  NoStrictCycle edges →
  PosPath edges u v w →
  Σ[ p' ∈ PosPath edges u v w ]
    (SimplePath p' × ((pathLen p' <= predNat (totalNodes pr)) ≡ True))
bounded-simple-equivalent he hNoCyc p =
  let (p' , nd') = simplifyPath hNoCyc p
  in p' , nd' , simplePath-len-bound he p' nd'

-- Constructive dichotomy: every path EITHER has a simple equivalent of length ≤ `predNat (totalNodes pr)`,
-- OR yields a concrete `StrictCycle edges`!
@0 bounded-simple-or-cycle :
  ∀ {pr edges u v w} →
  AllEndpointsInBounds pr edges →
  PosPath edges u v w →
  Either
    (Σ[ p' ∈ PosPath edges u v w ] (SimplePath p' × ((pathLen p' <= predNat (totalNodes pr)) ≡ True)))
    (StrictCycle edges)
bounded-simple-or-cycle he p with simplifyOrCycle p
... | Left (p' , nd') = Left (p' , nd' , simplePath-len-bound he p' nd')
... | Right cyc       = Right cyc
