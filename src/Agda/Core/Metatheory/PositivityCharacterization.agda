{-# OPTIONS --erasure #-}

-- | Exact characterization, minimality, and uniqueness of positivity rank
-- relaxation (C03 Section 8).
--
-- Under `AllEndpointsInBounds init edges` and `predNat (totalNodes init) <= listLen fuel`:
--
--   1. `relax-succeeds-iff-no-strict-cycle`:
--        (Σ[ res ] relaxPosRanks fuel edges init ≡ Right res) ↔ NoStrictCycle edges
--   2. `relax-succeeds-iff-valid-exists`:
--        (Σ[ res ] relaxPosRanks fuel edges init ≡ Right res) ↔ (Σ[ b ] ValidRanks edges b)
--   3. `valid-exists-iff-no-strict-cycle`:
--        (Σ[ b ] ValidRanks edges b) ↔ NoStrictCycle edges
--   4. `relax-rejects-iff-strict-cycle`:
--        (Σ[ err ] relaxPosRanks fuel edges init ≡ Left err) ↔ StrictCycle edges
--   5. Minimality & uniqueness:
--        - `relaxPosRanks-is-least`: converged result is the least valid rank
--          assignment ≥ `init`.
--        - `least-ranks-unique-pointwise`: any two least valid rank assignments
--          agree pointwise at every `PosNode`.
--        - `least-ranks-unique-eq`: any two same-length least valid rank
--          assignments are propositionally equal (`r₁ ≡ r₂`, no funext needed!).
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
open import Agda.Core.Metatheory.PositivityConvergence

module Agda.Core.Metatheory.PositivityCharacterization
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

------------------------------------------------------------------------
-- 1. Exact characterization equivalences

-- (a) Relaxation succeeds ↔ no strict cycle
@0 relax-succeeds-to-no-strict-cycle :
  ∀ {fuel edges init res} →
  relaxPosRanks fuel edges init ≡ Right res →
  NoStrictCycle edges
relax-succeeds-to-no-strict-cycle {fuel} {edges} {init} {res} eq =
  validRanks-no-strict-cycle (fst (relaxPosRanks-sound fuel edges init res eq))

@0 relax-succeeds-iff-no-strict-cycle :
  ∀ fuel edges init →
  AllEndpointsInBounds init edges →
  (predNat (totalNodes init) <= listLen fuel) ≡ True →
  ((Σ[ res ∈ PosRanks ] (relaxPosRanks fuel edges init ≡ Right res)) → NoStrictCycle edges)
  × (NoStrictCycle edges → Σ[ res ∈ PosRanks ] (relaxPosRanks fuel edges init ≡ Right res))
relax-succeeds-iff-no-strict-cycle fuel edges init hEnd hBud =
  (λ { (_ , eq) → relax-succeeds-to-no-strict-cycle {fuel = fuel} {edges = edges} {init = init} eq }) ,
  (λ hNoCyc →
    let (res , eq , _) = relaxPosRanks-converges-noCycle fuel edges init hEnd hNoCyc hBud
    in res , eq)

-- (b) Relaxation succeeds ↔ a valid finite rank assignment exists
@0 relax-succeeds-iff-valid-exists :
  ∀ fuel edges init →
  AllEndpointsInBounds init edges →
  (predNat (totalNodes init) <= listLen fuel) ≡ True →
  ((Σ[ res ∈ PosRanks ] (relaxPosRanks fuel edges init ≡ Right res)) → Σ[ b ∈ PosRanks ] ValidRanks edges b)
  × ((Σ[ b ∈ PosRanks ] ValidRanks edges b) → Σ[ res ∈ PosRanks ] (relaxPosRanks fuel edges init ≡ Right res))
relax-succeeds-iff-valid-exists fuel edges init hEnd hBud =
  (λ { (res , eq) → res , fst (relaxPosRanks-sound fuel edges init res eq) }) ,
  (λ { (_ , hv) →
    let (res , eq , _) = relaxPosRanks-converges-noCycle fuel edges init hEnd (validRanks-no-strict-cycle hv) hBud
    in res , eq })

-- (c) A valid finite rank assignment exists ↔ no strict cycle
@0 valid-exists-iff-no-strict-cycle :
  ∀ fuel edges init →
  AllEndpointsInBounds init edges →
  (predNat (totalNodes init) <= listLen fuel) ≡ True →
  ((Σ[ b ∈ PosRanks ] ValidRanks edges b) → NoStrictCycle edges)
  × (NoStrictCycle edges → Σ[ b ∈ PosRanks ] ValidRanks edges b)
valid-exists-iff-no-strict-cycle fuel edges init hEnd hBud =
  (λ { (_ , hv) → validRanks-no-strict-cycle hv }) ,
  (λ hNoCyc →
    let (res , _ , hv , _) = relaxPosRanks-converges-noCycle fuel edges init hEnd hNoCyc hBud
    in res , hv)

-- (d) Relaxation rejects ↔ graph contains a concrete strict cycle!
@0 relax-rejects-to-strict-cycle :
  ∀ fuel edges init err →
  AllEndpointsInBounds init edges →
  (predNat (totalNodes init) <= listLen fuel) ≡ True →
  relaxPosRanks fuel edges init ≡ Left err →
  StrictCycle edges
relax-rejects-to-strict-cycle fuel edges init err hEnd hBud eqL
  with relaxPosRanks-bellman-ford fuel edges init 0 init hEnd
         (pathWitnessed-init edges init) (dominates-zero edges init) hBud
... | Right (_ , _ , cyc) = cyc
... | Left  (_ , eqR , _) with trans (sym eqL) eqR
...   | ()

@0 relax-rejects-iff-strict-cycle :
  ∀ fuel edges init →
  AllEndpointsInBounds init edges →
  (predNat (totalNodes init) <= listLen fuel) ≡ True →
  ((Σ[ err ∈ String ] (relaxPosRanks fuel edges init ≡ Left err)) → StrictCycle edges)
  × (StrictCycle edges → Σ[ err ∈ String ] (relaxPosRanks fuel edges init ≡ Left err))
relax-rejects-iff-strict-cycle fuel edges init hEnd hBud =
  (λ { (err , eqL) → relax-rejects-to-strict-cycle fuel edges init err hEnd hBud eqL }) ,
  (λ { (_ , _ , cyc) → relaxPosRanks-rejects-strict-cycle cyc fuel init })

------------------------------------------------------------------------
-- 2. Minimality & Uniqueness of the least valid rank assignment

@0 IsLeastValidAbove : List PosEdge → PosRanks → PosRanks → Set
IsLeastValidAbove edges init res =
  ValidRanks edges res
  × (RanksLe init res
     × (∀ bound → ValidRanks edges bound → RanksLe init bound → RanksLe res bound))

@0 relaxPosRanks-is-least :
  ∀ fuel edges init res →
  relaxPosRanks fuel edges init ≡ Right res →
  IsLeastValidAbove edges init res
relaxPosRanks-is-least fuel edges init res eq =
  let (hv , hle) = relaxPosRanks-sound fuel edges init res eq
  in hv , hle , λ bound hvB hleIB → relaxPosRanks-minimal fuel edges init res bound eq hvB hleIB

-- Pointwise uniqueness: any two least valid rank assignments agree at EVERY `PosNode`!
@0 least-ranks-unique-pointwise :
  ∀ {edges init r₁ r₂} →
  IsLeastValidAbove edges init r₁ →
  IsLeastValidAbove edges init r₂ →
  ∀ (n : PosNode) → getNodeRank r₁ n ≡ getNodeRank r₂ n
least-ranks-unique-pointwise {r₁ = r₁} {r₂ = r₂} (hv1 , hle1 , hmin1) (hv2 , hle2 , hmin2) n =
  nat-≤-antisym {getNodeRank r₁ n} {getNodeRank r₂ n}
                (hmin1 r₂ hv2 hle2 n)
                (hmin2 r₁ hv1 hle1 n)

-- Structural propositional equality of same-length rank tables from pointwise lookup agreement!
-- (No functional extensionality needed.)
@0 listNat-eq-from-getListNat :
  ∀ cur (xs ys : List Nat) →
  listLen xs ≡ listLen ys →
  (∀ i → getListNat cur i xs ≡ getListNat cur i ys) →
  xs ≡ ys
listNat-eq-from-getListNat _ []       []       _     _   = refl
listNat-eq-from-getListNat _ []       (_ ∷ _)  ()    _
listNat-eq-from-getListNat _ (_ ∷ _)  []       ()    _
listNat-eq-from-getListNat cur (x ∷ xs) (y ∷ ys) eqLen hget =
  let hxy : x ≡ y
      hxy = transport (λ b → (if b then x else getListNat (cur + 1) cur xs)
                             ≡ (if b then y else getListNat (cur + 1) cur ys))
                      (nat-eq-refl cur) (hget cur)
      eqLen' : listLen xs ≡ listLen ys
      eqLen' = suc-inj eqLen
  in trans (cong (λ a → a ∷ xs) hxy) (cong (λ zs → y ∷ zs) (listNat-eq-from-getListNat (cur + 1) xs ys eqLen' htail))
  where
    @0 suc-inj : ∀ {a b : Nat} → suc a ≡ suc b → a ≡ b
    suc-inj refl = refl
    @0 go-zero : ∀ c k zs → (k < c) ≡ True → getListNat c k zs ≡ 0
    go-zero _ _ []       _   = refl
    go-zero c k (_ ∷ zs) hlt with bool-dec (c == k)
    ... | Right eq' = ⊥-elim (nat-<-irrefl {k} (transport (λ z → (k < z) ≡ True) (nat-eq-to-≡ {c} {k} eq') hlt))
    ... | Left  ne' rewrite ne' =
          go-zero (c + 1) k zs
            (nat-<-≤-trans {k} {c} {c + 1} hlt
              (transport (λ z → (c <= z) ≡ True)
                         (sym (trans (nat-+-suc c 0) (cong suc (nat-+-zero c))))
                         (nat-<-to-≤ {c} {suc c} (nat-suc-≤-to-< {c} {suc c} (nat-≤-refl (suc c))))))
    @0 htail : ∀ i → getListNat (cur + 1) i xs ≡ getListNat (cur + 1) i ys
    htail i with bool-dec (cur == i)
    ... | Left ne =
            transport (λ b → (if b then x else getListNat (cur + 1) i xs)
                             ≡ (if b then y else getListNat (cur + 1) i ys))
                      ne (hget i)
    ... | Right eq =
            let hlt : (i < cur + 1) ≡ True
                hlt = transport (λ k → (k < cur + 1) ≡ True) (nat-eq-to-≡ {cur} {i} eq)
                                (nat-suc-≤-to-< {cur} {cur + 1}
                                  (transport (λ z → (suc cur <= z) ≡ True)
                                             (sym (trans (nat-+-suc cur 0) (cong suc (nat-+-zero cur))))
                                             (nat-≤-refl (suc cur))))
            in trans (go-zero (cur + 1) i xs hlt) (sym (go-zero (cur + 1) i ys hlt))

@0 least-ranks-unique-eq :
  ∀ {edges init r₁ r₂} →
  SameLengths r₁ r₂ →
  IsLeastValidAbove edges init r₁ →
  IsLeastValidAbove edges init r₂ →
  r₁ ≡ r₂
least-ranks-unique-eq {r₁ = MkPosRanks d1 r1 f1} {r₂ = MkPosRanks d2 r2 f2} (ed , er , ef) h1 h2 =
  let eqd = listNat-eq-from-getListNat 0 d1 d2 ed (λ i → least-ranks-unique-pointwise h1 h2 (PNData i))
      eqr = listNat-eq-from-getListNat 0 r1 r2 er (λ i → least-ranks-unique-pointwise h1 h2 (PNRec  i))
      eqf = listNat-eq-from-getListNat 0 f1 f2 ef (λ i → least-ranks-unique-pointwise h1 h2 (PNDef  i))
  in trans (cong (λ x → MkPosRanks x r1 f1) eqd)
           (trans (cong (λ x → MkPosRanks d2 x f1) eqr)
                  (cong (λ x → MkPosRanks d2 r2 x) eqf))
