{-# OPTIONS --erasure #-}

-- | General Bellman-Ford convergence and constructive cycle extraction for
-- `relaxPosRanks` (C03 Sections 6 & 7).
--
-- Eliminates the C02 rank-sum bound (`spBoundSum`) completely by proving:
--
--   1. `PathWitnessed edges init pr`: every rank entry is upper-bounded by
--      `getNodeRank init v + w` along some directed path `PosPath edges u v w`.
--   2. `DominatesUpTo edges init k pr`: after `k` complete relaxation passes,
--      every path of length ≤ `k` is dominated by `pr`.
--   3. `relaxPosRanks-bellman-ford`: under `AllEndpointsInBounds init edges`
--      and `predNat (totalNodes init) <= listLen fuel`, `relaxPosRanks` EITHER
--      converges to a valid rank table `Right res`, OR returns `Left err`
--      together with a concrete `StrictCycle edges`!
--   4. `relaxPosRanks-converges-noCycle` & `relaxPosRanks-converges`:
--      unconditional convergence whenever `NoStrictCycle edges` (or any
--      `ValidRanks edges bound` exists), with ZERO rank-sum restriction.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Checkers.Positivity
open import Agda.Core.Metatheory.PositivityRelaxation
open import Agda.Core.Metatheory.PositivityPaths
open import Agda.Core.Metatheory.PositivityPathBound

module Agda.Core.Metatheory.PositivityConvergence
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

------------------------------------------------------------------------
-- 1. Lookup/update lemmas for `getListNat` / `setListNat` / `setNodeRank`

@0 getListNat-setListNat-le :
  ∀ cur i v xs →
  (getListNat cur i (setListNat cur i v xs) <= v) ≡ True
getListNat-setListNat-le _ _ v [] = nat-zero-≤ v
getListNat-setListNat-le cur i v (x ∷ xs) with bool-dec (cur == i)
... | Right eqI rewrite eqI | eqI = nat-≤-refl v
... | Left  neI rewrite neI | neI = getListNat-setListNat-le (cur + 1) i v xs

@0 getListNat-setListNat-hit :
  ∀ cur i v xs →
  (i < cur + listLen xs) ≡ True →
  (cur <= i) ≡ True →
  getListNat cur i (setListNat cur i v xs) ≡ v
getListNat-setListNat-hit cur i _ [] hlt hle =
  ⊥-elim (nat-<-irrefl {i}
    (nat-<-≤-trans {i} {cur} {i}
      (transport (λ k → (i < k) ≡ True) (nat-+-zero cur) hlt) hle))
getListNat-setListNat-hit cur i v (x ∷ xs) hlt hle with bool-dec (cur == i)
... | Right eqI rewrite eqI | eqI = refl
... | Left  neI rewrite neI | neI =
  let hlt' : (i < (cur + 1) + listLen xs) ≡ True
      hlt' = transport (λ k → (i < k) ≡ True) (sym eqAdd) hlt
      hle' : ((cur + 1) <= i) ≡ True
      hle' = nat-<-to-plus1-≤ {cur} {i} (or-false-L hle)
  in getListNat-setListNat-hit (cur + 1) i v xs hlt' hle'
  where
    @0 eqAdd : ((cur + 1) + listLen xs) ≡ (cur + suc (listLen xs))
    eqAdd = trans (nat-+-assoc cur 1 (listLen xs))
                  (cong (λ k → cur + k) (trans (nat-+-comm 1 (listLen xs))
                                               (trans (nat-+-suc (listLen xs) 0)
                                                      (cong suc (nat-+-zero (listLen xs))))))
    @0 or-false-L : ∀ {b : Bool} → (b || False) ≡ True → b ≡ True
    or-false-L {True}  _ = refl
    or-false-L {False} ()

@0 getListNat-setListNat-miss :
  ∀ cur i j v xs →
  (j ≡ i → ⊥) →
  getListNat cur j (setListNat cur i v xs) ≡ getListNat cur j xs
getListNat-setListNat-miss _ _ _ _ [] _ = refl
getListNat-setListNat-miss cur i j v (x ∷ xs) neq with bool-dec (cur == i)
... | Right eqI rewrite eqI with bool-dec (cur == j)
...   | Right eqJ = ⊥-elim (neq (trans (sym (nat-eq-to-≡ {cur} {j} eqJ)) (nat-eq-to-≡ {cur} {i} eqI)))
...   | Left  neJ rewrite neJ = refl
getListNat-setListNat-miss cur i j v (x ∷ xs) neq | Left neI rewrite neI with bool-dec (cur == j)
... | Right eqJ rewrite eqJ = refl
... | Left  neJ rewrite neJ = getListNat-setListNat-miss (cur + 1) i j v xs neq

@0 getNodeRank-setNodeRank-le :
  ∀ n v pr → (getNodeRank (setNodeRank n v pr) n <= v) ≡ True
getNodeRank-setNodeRank-le (PNData i) v (MkPosRanks dr _  _) = getListNat-setListNat-le 0 i v dr
getNodeRank-setNodeRank-le (PNRec  i) v (MkPosRanks _  rr _) = getListNat-setListNat-le 0 i v rr
getNodeRank-setNodeRank-le (PNDef  i) v (MkPosRanks _  _  fr) = getListNat-setListNat-le 0 i v fr

@0 getNodeRank-setNodeRank-hit :
  ∀ n v pr → InBoundsNode pr n → getNodeRank (setNodeRank n v pr) n ≡ v
getNodeRank-setNodeRank-hit (PNData i) v (MkPosRanks dr _  _) hi = getListNat-setListNat-hit 0 i v dr hi (nat-zero-≤ i)
getNodeRank-setNodeRank-hit (PNRec  i) v (MkPosRanks _  rr _) hi = getListNat-setListNat-hit 0 i v rr hi (nat-zero-≤ i)
getNodeRank-setNodeRank-hit (PNDef  i) v (MkPosRanks _  _  fr) hi = getListNat-setListNat-hit 0 i v fr hi (nat-zero-≤ i)

@0 getNodeRank-setNodeRank-miss :
  ∀ u n v pr → (u ≡ n → ⊥) → getNodeRank (setNodeRank n v pr) u ≡ getNodeRank pr u
getNodeRank-setNodeRank-miss (PNData j) (PNData i) v (MkPosRanks dr _  _) neq =
  getListNat-setListNat-miss 0 i j v dr (λ eq → neq (cong PNData eq))
getNodeRank-setNodeRank-miss (PNRec  j) (PNRec  i) v (MkPosRanks _  rr _) neq =
  getListNat-setListNat-miss 0 i j v rr (λ eq → neq (cong PNRec eq))
getNodeRank-setNodeRank-miss (PNDef  j) (PNDef  i) v (MkPosRanks _  _  fr) neq =
  getListNat-setListNat-miss 0 i j v fr (λ eq → neq (cong PNDef eq))
getNodeRank-setNodeRank-miss (PNData _) (PNRec  _) _ (MkPosRanks _ _ _) _ = refl
getNodeRank-setNodeRank-miss (PNData _) (PNDef  _) _ (MkPosRanks _ _ _) _ = refl
getNodeRank-setNodeRank-miss (PNRec  _) (PNData _) _ (MkPosRanks _ _ _) _ = refl
getNodeRank-setNodeRank-miss (PNRec  _) (PNDef  _) _ (MkPosRanks _ _ _) _ = refl
getNodeRank-setNodeRank-miss (PNDef  _) (PNData _) _ (MkPosRanks _ _ _) _ = refl
getNodeRank-setNodeRank-miss (PNDef  _) (PNRec  _) _ (MkPosRanks _ _ _) _ = refl

------------------------------------------------------------------------
-- 2. Invariant 1: Every rank in `pr` is witnessed by a path from `init`

@0 PathWitnessed : List PosEdge → PosRanks → PosRanks → Set
PathWitnessed edges init pr =
  ∀ (u : PosNode) →
  Σ[ v ∈ PosNode ] Σ[ w ∈ Nat ]
    (PosPath edges u v w × ((getNodeRank pr u <= (getNodeRank init v + w)) ≡ True))

@0 pathWitnessed-init : ∀ edges init → PathWitnessed edges init init
pathWitnessed-init _ init u =
  u , 0 , ppNil ,
  transport (λ k → (getNodeRank init u <= k) ≡ True) (sym (nat-+-zero (getNodeRank init u)))
            (nat-≤-refl (getNodeRank init u))

@0 edgeNeeded-plus-eq : ∀ a w → ((a + w) + 1) ≡ (a + suc w)
edgeNeeded-plus-eq a w =
  trans (trans (nat-+-suc (a + w) 0) (cong suc (nat-+-zero (a + w))))
        (sym (nat-+-suc a w))

@0 pathWitnessed-set-edge :
  ∀ {edges init pr src dst b} →
  InList (MkPosEdge src dst b) edges →
  PathWitnessed edges init pr →
  PathWitnessed edges init (setNodeRank src (edgeNeeded pr (MkPosEdge src dst b)) pr)
pathWitnessed-set-edge {edges} {init} {pr} {src} {dst} {b} mem hw u with decEqPosNode u src
... | Right neq =
      let (v , w , p , hle) = hw u
      in v , w , p ,
         transport (λ k → (k <= (getNodeRank init v + w)) ≡ True)
                   (sym (getNodeRank-setNodeRank-miss u src (edgeNeeded pr (MkPosEdge src dst b)) pr neq))
                   hle
... | Left refl =
      let (v , w , q , hq) = hw dst
          needed = edgeNeeded pr (MkPosEdge src dst b)
          hset : (getNodeRank (setNodeRank src needed pr) src <= needed) ≡ True
          hset = getNodeRank-setNodeRank-le src needed pr
      in go b mem v w q hq hset
      where
        @0 go : (b' : Bool) → InList (MkPosEdge src dst b') edges →
                (v : PosNode) (w : Nat) →
                PosPath edges dst v w →
                ((getNodeRank pr dst <= (getNodeRank init v + w)) ≡ True) →
                ((getNodeRank (setNodeRank src (edgeNeeded pr (MkPosEdge src dst b')) pr) src
                  <= edgeNeeded pr (MkPosEdge src dst b')) ≡ True) →
                Σ[ v' ∈ PosNode ] Σ[ w' ∈ Nat ]
                  (PosPath edges src v' w'
                   × ((getNodeRank (setNodeRank src (edgeNeeded pr (MkPosEdge src dst b')) pr) src
                       <= (getNodeRank init v' + w')) ≡ True))
        go False mem' v w q hq hset =
          v , w , ppStep mem' q ,
          nat-≤-trans {getNodeRank (setNodeRank src (getNodeRank pr dst) pr) src}
                      {getNodeRank pr dst} {getNodeRank init v + w} hset hq
        go True mem' v w q hq hset =
          let h1 : ((getNodeRank pr dst + 1) <= ((getNodeRank init v + w) + 1)) ≡ True
              h1 = nat-≤-plus-mono {getNodeRank pr dst} {getNodeRank init v + w} {1} {1} hq refl
              h2 : ((getNodeRank pr dst + 1) <= (getNodeRank init v + suc w)) ≡ True
              h2 = transport (λ k → ((getNodeRank pr dst + 1) <= k) ≡ True)
                             (edgeNeeded-plus-eq (getNodeRank init v) w) h1
          in v , suc w , ppStep mem' q ,
             nat-≤-trans {getNodeRank (setNodeRank src (getNodeRank pr dst + 1) pr) src}
                         {getNodeRank pr dst + 1} {getNodeRank init v + suc w} hset h2

@0 SubEdges : List PosEdge → List PosEdge → Set
SubEdges es edges = ∀ {e} → InList e es → InList e edges

@0 relaxOnce-preserves-witnessed :
  ∀ es edges init pr →
  SubEdges es edges →
  PathWitnessed edges init pr →
  PathWitnessed edges init (snd (relaxOnce es pr))
relaxOnce-preserves-witnessed [] _ _ _ _ hw = hw
relaxOnce-preserves-witnessed (MkPosEdge src dst b ∷ es) edges init pr sub hw
  with bool-dec (getNodeRank pr src < edgeNeeded pr (MkPosEdge src dst b))
... | Left  nlt rewrite nlt =
      relaxOnce-preserves-witnessed es edges init pr (λ m → sub (elemThere m)) hw
... | Right lt  rewrite lt  =
      let pr1 = setNodeRank src (edgeNeeded pr (MkPosEdge src dst b)) pr
          hw1 = pathWitnessed-set-edge (sub elemHere) hw
          ih  = relaxOnce-preserves-witnessed es edges init pr1 (λ m → sub (elemThere m)) hw1
      in transport (λ x → PathWitnessed edges init x) (sym (snd-case-eq (relaxOnce es pr1))) ih
      where
        @0 snd-case-eq : ∀ (p : Bool × PosRanks) → snd (case_of_ {b = Bool × PosRanks} p (λ { (_ , pr') → (True , pr') })) ≡ snd p
        snd-case-eq (_ , _) = refl

------------------------------------------------------------------------
-- 3. Invariant 2: After `k` passes, `pr` dominates every path of length ≤ `k`

@0 DominatesUpTo : List PosEdge → PosRanks → Nat → PosRanks → Set
DominatesUpTo edges init k pr =
  ∀ {u v w} (p : PosPath edges u v w) →
  (pathLen p <= k) ≡ True →
  ((getNodeRank init v + w) <= getNodeRank pr u) ≡ True

@0 dominates-zero : ∀ edges init → DominatesUpTo edges init 0 init
dominates-zero _ init {u} ppNil _ =
  transport (λ k → (k <= getNodeRank init u) ≡ True) (sym (nat-+-zero (getNodeRank init u)))
            (nat-≤-refl (getNodeRank init u))
dominates-zero _ _ (ppStep _ _) ()

-- A single `relaxOnce es pr` pass covers every edge `e ∈ es` whose source is in-bounds!
@0 relaxOnce-covers-edge :
  ∀ es pr e →
  InList e es →
  InBoundsNode pr (peFrom e) →
  (edgeNeeded pr e <= getNodeRank (snd (relaxOnce es pr)) (peFrom e)) ≡ True
relaxOnce-covers-edge (MkPosEdge src dst b ∷ es) pr .(MkPosEdge src dst b) elemHere hIn
  with bool-dec (getNodeRank pr src < edgeNeeded pr (MkPosEdge src dst b))
... | Left nlt rewrite nlt =
      nat-≤-trans {edgeNeeded pr (MkPosEdge src dst b)} {getNodeRank pr src}
                  {getNodeRank (snd (relaxOnce es pr)) src}
                  (nat-not-<-to-≤ {getNodeRank pr src} {edgeNeeded pr (MkPosEdge src dst b)} nlt)
                  (relaxOnce-mono es pr src)
... | Right lt rewrite lt =
      let needed = edgeNeeded pr (MkPosEdge src dst b)
          pr1    = setNodeRank src needed pr
          hhit   : getNodeRank pr1 src ≡ needed
          hhit   = getNodeRank-setNodeRank-hit src needed pr hIn
          hmono  : (needed <= getNodeRank (snd (relaxOnce es pr1)) src) ≡ True
          hmono  = transport (λ k → (k <= getNodeRank (snd (relaxOnce es pr1)) src) ≡ True) hhit
                             (relaxOnce-mono es pr1 src)
      in transport (λ x → (needed <= getNodeRank x src) ≡ True)
                   (sym (snd-case-eq (relaxOnce es pr1))) hmono
      where
        @0 snd-case-eq : ∀ (p : Bool × PosRanks) → snd (case_of_ {b = Bool × PosRanks} p (λ { (_ , pr') → (True , pr') })) ≡ snd p
        snd-case-eq (_ , _) = refl
relaxOnce-covers-edge (MkPosEdge src0 dst0 b0 ∷ es) pr e (elemThere mem) hIn
  with bool-dec (getNodeRank pr src0 < edgeNeeded pr (MkPosEdge src0 dst0 b0))
... | Left nlt rewrite nlt =
      relaxOnce-covers-edge es pr e mem hIn
... | Right lt rewrite lt =
      let needed0 = edgeNeeded pr (MkPosEdge src0 dst0 b0)
          pr1     = setNodeRank src0 needed0 pr
          hIn1    : InBoundsNode pr1 (peFrom e)
          hIn1    = sameLen-preserves-bounds (sameLen-sym (setNodeRank-sameLen src0 needed0 pr)) hIn
          hle01   : RanksLe pr pr1
          hle01   = setNodeRank-mono pr src0 needed0 (nat-<-to-≤ {getNodeRank pr src0} {needed0} lt)
          hneed   : (edgeNeeded pr e <= edgeNeeded pr1 e) ≡ True
          hneed   = edgeNeeded-mono hle01 e
          ih      : (edgeNeeded pr1 e <= getNodeRank (snd (relaxOnce es pr1)) (peFrom e)) ≡ True
          ih      = relaxOnce-covers-edge es pr1 e mem hIn1
      in transport (λ x → (edgeNeeded pr e <= getNodeRank x (peFrom e)) ≡ True)
                   (sym (snd-case-eq (relaxOnce es pr1)))
                   (nat-≤-trans {edgeNeeded pr e} {edgeNeeded pr1 e}
                                {getNodeRank (snd (relaxOnce es pr1)) (peFrom e)} hneed ih)
      where
        @0 snd-case-eq : ∀ (p : Bool × PosRanks) → snd (case_of_ {b = Bool × PosRanks} p (λ { (_ , pr') → (True , pr') })) ≡ snd p
        snd-case-eq (_ , _) = refl

@0 relaxOnce-step-dominates :
  ∀ edges init k pr →
  AllSrcInBounds pr edges →
  DominatesUpTo edges init k pr →
  DominatesUpTo edges init (suc k) (snd (relaxOnce edges pr))
relaxOnce-step-dominates edges init k pr _ hdom {u} ppNil _ =
  nat-≤-trans {getNodeRank init u + 0} {getNodeRank pr u} {getNodeRank (snd (relaxOnce edges pr)) u}
              (hdom (ppNil {u = u}) (nat-zero-≤ k))
              (relaxOnce-mono edges pr u)
relaxOnce-step-dominates edges init k pr hSrc hdom (ppStep {u = u} {v = v} {z = z} {b = False} {w = wq} mem q) hlen =
  let ih   : ((getNodeRank init z + wq) <= getNodeRank pr v) ≡ True
      ih   = hdom q hlen
      hcov : (getNodeRank pr v <= getNodeRank (snd (relaxOnce edges pr)) u) ≡ True
      hcov = relaxOnce-covers-edge edges pr (MkPosEdge u v False) mem (allList-lookup hSrc mem)
  in nat-≤-trans {getNodeRank init z + wq} {getNodeRank pr v} {getNodeRank (snd (relaxOnce edges pr)) u} ih hcov
relaxOnce-step-dominates edges init k pr hSrc hdom (ppStep {u = u} {v = v} {z = z} {b = True} {w = wq} mem q) hlen =
  let ih   : ((getNodeRank init z + wq) <= getNodeRank pr v) ≡ True
      ih   = hdom q hlen
      h1   : (((getNodeRank init z + wq) + 1) <= (getNodeRank pr v + 1)) ≡ True
      h1   = nat-≤-plus-mono {getNodeRank init z + wq} {getNodeRank pr v} {1} {1} ih refl
      h2   : ((getNodeRank init z + suc wq) <= (getNodeRank pr v + 1)) ≡ True
      h2   = transport (λ m → (m <= (getNodeRank pr v + 1)) ≡ True)
                       (edgeNeeded-plus-eq (getNodeRank init z) wq) h1
      hcov : ((getNodeRank pr v + 1) <= getNodeRank (snd (relaxOnce edges pr)) u) ≡ True
      hcov = relaxOnce-covers-edge edges pr (MkPosEdge u v True) mem (allList-lookup hSrc mem)
  in nat-≤-trans {getNodeRank init z + suc wq} {getNodeRank pr v + 1}
                 {getNodeRank (snd (relaxOnce edges pr)) u} h2 hcov

------------------------------------------------------------------------
-- 4. Violated-edge extraction when `fst (relaxOnce es pr) ≡ True`

@0 relaxOnce-true-violated-edge :
  ∀ es pr →
  fst (relaxOnce es pr) ≡ True →
  Σ[ e ∈ PosEdge ] (InList e es × ((getNodeRank pr (peFrom e) < edgeNeeded pr e) ≡ True))
relaxOnce-true-violated-edge [] _ ()
relaxOnce-true-violated-edge (MkPosEdge src dst b ∷ es) pr hTrue
  with bool-dec (getNodeRank pr src < edgeNeeded pr (MkPosEdge src dst b))
... | Right lt = MkPosEdge src dst b , elemHere , lt
... | Left nlt rewrite nlt =
      let (e , mem , hlt) = relaxOnce-true-violated-edge es pr hTrue
      in e , elemThere mem , hlt

------------------------------------------------------------------------
-- 5. Main Bellman-Ford Dichotomy & Unconditional Convergence Theorems

@0 relaxPosRanks-bellman-ford :
  ∀ fuel edges init k pr →
  AllEndpointsInBounds pr edges →
  PathWitnessed edges init pr →
  DominatesUpTo edges init k pr →
  (predNat (totalNodes pr) <= (k + listLen fuel)) ≡ True →
  Either
    (Σ[ res ∈ PosRanks ]
       (relaxPosRanks fuel edges pr ≡ Right res
        × (ValidRanks edges res × RanksLe pr res)))
    (Σ[ err ∈ String ]
       (relaxPosRanks fuel edges pr ≡ Left err × StrictCycle edges))
relaxPosRanks-bellman-ford [] edges init k pr hEnd hWit hDom hBud with relaxOnce edges pr in eqR
... | (False , pr1) =
      let eqId : pr ≡ pr1
          eqId = trans (sym (relaxOnce-false-id edges pr (cong fst eqR))) (cong snd eqR)
          hv   : ValidRanks edges pr1
          hv   = transport (λ x → ValidRanks edges x) eqId
                           (relaxOnce-false-valid edges pr (cong fst eqR))
          hl   : RanksLe pr pr1
          hl   = transport (λ x → RanksLe pr x) (cong snd eqR) (relaxOnce-mono edges pr)
      in Left (pr1 , refl , hv , hl)
... | (True , pr1) =
      let (MkPosEdge src dst b , mem , hlt) = relaxOnce-true-violated-edge edges pr (cong fst eqR)
          (v , wq , q , hq) = hWit dst
          hk : (predNat (totalNodes pr) <= k) ≡ True
          hk = transport (λ m → (predNat (totalNodes pr) <= m) ≡ True) (nat-+-zero k) hBud
          cyc : StrictCycle edges
          cyc = go src dst b mem hlt v wq q hq hk
      in Right ("mutual non-strictly-positive datatype/record cycle detected" , refl , cyc)
      where
        @0 go : (src dst : PosNode) (b : Bool) →
                InList (MkPosEdge src dst b) edges →
                ((getNodeRank pr src < edgeNeeded pr (MkPosEdge src dst b)) ≡ True) →
                (v : PosNode) (wq : Nat) →
                PosPath edges dst v wq →
                ((getNodeRank pr dst <= (getNodeRank init v + wq)) ≡ True) →
                ((predNat (totalNodes pr) <= k) ≡ True) →
                StrictCycle edges
        go src dst False mem' hlt' v wq q hq hk with bounded-simple-or-cycle hEnd (ppStep mem' q)
        ... | Right c = c
        ... | Left (p' , _ , hplen) =
              let hd : ((getNodeRank init v + wq) <= getNodeRank pr src) ≡ True
                  hd = hDom p' (nat-≤-trans {pathLen p'} {predNat (totalNodes pr)} {k} hplen hk)
                  himp : (getNodeRank pr src < getNodeRank pr src) ≡ True
                  himp = nat-<-≤-trans {getNodeRank pr src} {getNodeRank pr dst} {getNodeRank pr src}
                           hlt' (nat-≤-trans {getNodeRank pr dst} {getNodeRank init v + wq} {getNodeRank pr src} hq hd)
              in ⊥-elim (nat-<-irrefl {getNodeRank pr src} himp)
        go src dst True mem' hlt' v wq q hq hk with bounded-simple-or-cycle hEnd (ppStep mem' q)
        ... | Right c = c
        ... | Left (p' , _ , hplen) =
              let hd : ((getNodeRank init v + suc wq) <= getNodeRank pr src) ≡ True
                  hd = hDom p' (nat-≤-trans {pathLen p'} {predNat (totalNodes pr)} {k} hplen hk)
                  h1 : ((getNodeRank pr dst + 1) <= (getNodeRank init v + suc wq)) ≡ True
                  h1 = transport (λ m → ((getNodeRank pr dst + 1) <= m) ≡ True)
                                 (edgeNeeded-plus-eq (getNodeRank init v) wq)
                                 (nat-≤-plus-mono {getNodeRank pr dst} {getNodeRank init v + wq} {1} {1} hq refl)
                  himp : (getNodeRank pr src < getNodeRank pr src) ≡ True
                  himp = nat-<-≤-trans {getNodeRank pr src} {getNodeRank pr dst + 1} {getNodeRank pr src}
                           hlt' (nat-≤-trans {getNodeRank pr dst + 1} {getNodeRank init v + suc wq} {getNodeRank pr src} h1 hd)
              in ⊥-elim (nat-<-irrefl {getNodeRank pr src} himp)
relaxPosRanks-bellman-ford (x ∷ rest) edges init k pr hEnd hWit hDom hBud with relaxOnce edges pr in eqR
... | (False , pr1) =
      let eqId : pr ≡ pr1
          eqId = trans (sym (relaxOnce-false-id edges pr (cong fst eqR))) (cong snd eqR)
          hv   : ValidRanks edges pr1
          hv   = transport (λ z → ValidRanks edges z) eqId
                           (relaxOnce-false-valid edges pr (cong fst eqR))
          hl   : RanksLe pr pr1
          hl   = transport (λ z → RanksLe pr z) (cong snd eqR) (relaxOnce-mono edges pr)
      in Left (pr1 , refl , hv , hl)
... | (True , pr1) =
      let sl01  : SameLengths pr pr1
          sl01  = sameLen-sym (transport (λ z → SameLengths z pr) (cong snd eqR) (relaxOnce-sameLen edges pr))
          hEnd1 : AllEndpointsInBounds pr1 edges
          hEnd1 = allEndpoints-sameLen sl01 hEnd
          hWit1 : PathWitnessed edges init pr1
          hWit1 = transport (λ z → PathWitnessed edges init z) (cong snd eqR)
                            (relaxOnce-preserves-witnessed edges edges init pr (λ m → m) hWit)
          hDom1 : DominatesUpTo edges init (suc k) pr1
          hDom1 = transport (λ z → DominatesUpTo edges init (suc k) z) (cong snd eqR)
                            (relaxOnce-step-dominates edges init k pr (allEndpoints-to-allSrc hEnd) hDom)
          hBud1 : (predNat (totalNodes pr1) <= (suc k + listLen rest)) ≡ True
          hBud1 = transport (λ m → (predNat m <= (suc k + listLen rest)) ≡ True)
                            (totalNodes-sameLen sl01)
                            (transport (λ m → (predNat (totalNodes pr) <= m) ≡ True)
                                       (nat-+-suc k (listLen rest)) hBud)
      in case relaxPosRanks-bellman-ford rest edges init (suc k) pr1 hEnd1 hWit1 hDom1 hBud1 of λ where
           (Left (res , eq' , hv , hle')) →
             let hle01 = transport (λ z → RanksLe pr z) (cong snd eqR) (relaxOnce-mono edges pr)
             in Left (res , eq' , hv , ranksLe-trans hle01 hle')
           (Right (err , eq' , cyc)) →
             Right (err , eq' , cyc)

-- MAIN THEOREM 1 (NO rank-sum bound, NO supplied upper bound!):
-- Under `AllEndpointsInBounds init edges`, `NoStrictCycle edges`, and
-- `predNat (totalNodes init) <= listLen fuel`, `relaxPosRanks` ALWAYS converges!
@0 relaxPosRanks-converges-noCycle :
  ∀ fuel edges init →
  AllEndpointsInBounds init edges →
  NoStrictCycle edges →
  (predNat (totalNodes init) <= listLen fuel) ≡ True →
  Σ[ res ∈ PosRanks ]
    (relaxPosRanks fuel edges init ≡ Right res
     × (ValidRanks edges res × RanksLe init res))
relaxPosRanks-converges-noCycle fuel edges init hEnd hNoCyc hBud
  with relaxPosRanks-bellman-ford fuel edges init 0 init hEnd
         (pathWitnessed-init edges init) (dominates-zero edges init) hBud
... | Left  res       = res
... | Right (_ , _ , cyc) = ⊥-elim (hNoCyc cyc)

-- MAIN THEOREM 2 (With supplied valid upper bound — directly supersedes C02's `relaxPosRanks-converges-sum`!):
@0 relaxPosRanks-converges :
  ∀ fuel edges init bound →
  AllEndpointsInBounds init edges →
  ValidRanks edges bound →
  RanksLe init bound →
  (predNat (totalNodes init) <= listLen fuel) ≡ True →
  Σ[ res ∈ PosRanks ]
    (relaxPosRanks fuel edges init ≡ Right res
     × (ValidRanks edges res × RanksLe res bound))
relaxPosRanks-converges fuel edges init bound hEnd hvB hleIB hBud =
  let (res , eq , hv , _) =
        relaxPosRanks-converges-noCycle fuel edges init hEnd (validRanks-no-strict-cycle hvB) hBud
      hmin : RanksLe res bound
      hmin = relaxPosRanks-minimal fuel edges init res bound eq hvB hleIB
  in res , eq , hv , hmin

-- Helper: `predNat n <= n` always holds (so `listLen fuel ≡ totalNodes init` always suffices!)
@0 predNat-≤-self : ∀ (n : Nat) → (predNat n <= n) ≡ True
predNat-≤-self zero    = refl
predNat-≤-self (suc n) = nat-<-to-≤ {n} {suc n} (nat-suc-≤-to-< {n} {suc n} (nat-≤-refl (suc n)))
