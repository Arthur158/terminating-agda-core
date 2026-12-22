{-# OPTIONS --erasure #-}

-- | General call-graph closure convergence (C03 Section 13).
--
-- Proves that `closeGraphF` from `Agda.Core.Checkers.Termination` ALWAYS
-- terminates for ANY finite well-dimensioned call graph (acyclic OR cyclic!),
-- producing a transitively closed superset `g*` (`isClosedGraph g* ≡ True`)
-- that preserves any `compEdge`-closed edge invariant `Inv`.
--
-- Proof strategy (finite matrix-universe saturation):
--   1. Equivalence laws for `eqOrder`, `eqRow`, `eqMat`, `eqEdge`, and `edgeInBool`.
--   2. Matrix dimension invariant `MatDim h w m` and `WellDimEdge maxN maxH maxW e`,
--      preserved by `compEdge`.
--   3. Explicit finite enumeration `edgeUniverse maxN maxH maxW` of all
--      well-dimensioned call edges (using 3^w rows and 3^(h*w) matrices).
--   4. Remaining-edges counter `missing U g`: strictly decreases whenever
--      `closeStepGo` sets `chg ≡ True` (because every newly added edge `c`
--      belongs to `U` and satisfies `edgeInBool c g ≡ False`).
--   5. When `chg ≡ False`, `closeStepGo g g (g , False)` returns `(g , False)`
--      and `isClosedGraph g ≡ True`!
--   6. `closeGraphF-converges`: induction on `missing U g` yields an explicit
--      fuel threshold `fl₀` above which `closeGraphF {{fl}} g` returns a closed,
--      invariant-preserving superset `g*`.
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
  using (⊥-elim; AllList; allNil; allCons; InList; elemHere; elemThere; allList-lookup;
         listLen; nat-eq-refl; nat-eq-to-≡; nat-eq-sym; nat-zero-≤; nat-≤-refl; nat-≤-trans;
         nat-<-to-≤; nat-<-to-suc-≤; nat-suc-≤-to-<; nat-<-irrefl; nat-<-≤-trans; nat-+-zero; nat-+-suc)

module Agda.Core.Metatheory.CallClosureCompleteness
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

------------------------------------------------------------------------
-- 1. Boolean, `eqOrder`, `eqRow`, `eqMat`, `eqEdge`, `edgeInBool` algebra

@0 bool-dec : ∀ (b : Bool) → Either (b ≡ False) (b ≡ True)
bool-dec False = Left refl
bool-dec True  = Right refl

@0 and-intro : ∀ {a b : Bool} → a ≡ True → b ≡ True → (a && b) ≡ True
and-intro refl refl = refl

@0 and-elimL : ∀ {a b : Bool} → (a && b) ≡ True → a ≡ True
and-elimL {True}  _ = refl
and-elimL {False} ()

@0 and-elimR : ∀ {a b : Bool} → (a && b) ≡ True → b ≡ True
and-elimR {True}  h = h
and-elimR {False} ()

@0 or-introL : ∀ {a b : Bool} → a ≡ True → (a || b) ≡ True
or-introL refl = refl

@0 or-introR : ∀ {a b : Bool} → b ≡ True → (a || b) ≡ True
or-introR {False} refl = refl
or-introR {True}  _    = refl

@0 eqOrder-refl : ∀ (o : Order) → eqOrder o o ≡ True
eqOrder-refl OLt = refl
eqOrder-refl OLe = refl
eqOrder-refl OUn = refl

@0 eqOrder-to-≡ : ∀ {o1 o2 : Order} → eqOrder o1 o2 ≡ True → o1 ≡ o2
eqOrder-to-≡ {OLt} {OLt} _ = refl
eqOrder-to-≡ {OLe} {OLe} _ = refl
eqOrder-to-≡ {OUn} {OUn} _ = refl
eqOrder-to-≡ {OLt} {OLe} ()
eqOrder-to-≡ {OLt} {OUn} ()
eqOrder-to-≡ {OLe} {OLt} ()
eqOrder-to-≡ {OLe} {OUn} ()
eqOrder-to-≡ {OUn} {OLt} ()
eqOrder-to-≡ {OUn} {OLe} ()

@0 eqRow-refl : ∀ (r : SizeRow) → eqRow r r ≡ True
eqRow-refl []       = refl
eqRow-refl (o ∷ os) = and-intro (eqOrder-refl o) (eqRow-refl os)

@0 eqRow-to-≡ : ∀ {r1 r2 : SizeRow} → eqRow r1 r2 ≡ True → r1 ≡ r2
eqRow-to-≡ {[]}     {[]}     _ = refl
eqRow-to-≡ {[]}     {_ ∷ _}  ()
eqRow-to-≡ {_ ∷ _}  {[]}     ()
eqRow-to-≡ {x ∷ xs} {y ∷ ys} h =
  trans (cong (λ a → a ∷ xs) (eqOrder-to-≡ (and-elimL h)))
        (cong (λ zs → y ∷ zs) (eqRow-to-≡ (and-elimR h)))

@0 eqMat-refl : ∀ (m : CallMat) → eqMat m m ≡ True
eqMat-refl []       = refl
eqMat-refl (r ∷ rs) = and-intro (eqRow-refl r) (eqMat-refl rs)

@0 eqMat-to-≡ : ∀ {m1 m2 : CallMat} → eqMat m1 m2 ≡ True → m1 ≡ m2
eqMat-to-≡ {[]}     {[]}     _ = refl
eqMat-to-≡ {[]}     {_ ∷ _}  ()
eqMat-to-≡ {_ ∷ _}  {[]}     ()
eqMat-to-≡ {x ∷ xs} {y ∷ ys} h =
  trans (cong (λ a → a ∷ xs) (eqRow-to-≡ (and-elimL h)))
        (cong (λ zs → y ∷ zs) (eqMat-to-≡ (and-elimR h)))

@0 eqEdge-refl : ∀ (e : CallEdge) → eqEdge e e ≡ True
eqEdge-refl (MkCallEdge s _ d m) =
  and-intro (nat-eq-refl s) (and-intro (nat-eq-refl d) (eqMat-refl m))

@0 and3-elim : ∀ {a b c : Bool} → (a && (b && c)) ≡ True → a ≡ True × (b ≡ True × c ≡ True)
and3-elim {True}  {True}  {True}  _ = refl , (refl , refl)
and3-elim {False} {_}     {_}     ()
and3-elim {True}  {False} {_}     ()
and3-elim {True}  {True}  {False} ()

@0 eqEdge-sym : ∀ {e1 e2 : CallEdge} → eqEdge e1 e2 ≡ True → eqEdge e2 e1 ≡ True
eqEdge-sym {MkCallEdge s1 _ d1 m1} {MkCallEdge s2 _ d2 m2} h =
  let (h1 , (h2 , h3)) = and3-elim {s1 == s2} {d1 == d2} {eqMat m1 m2} h
      hs = nat-eq-to-≡ {s1} {s2} h1
      hd = nat-eq-to-≡ {d1} {d2} h2
      hm = eqMat-to-≡ h3
  in transport (λ s → ((s2 == s) && ((d2 == d1) && eqMat m2 m1)) ≡ True) (sym hs)
     (transport (λ d → ((s2 == s2) && ((d2 == d) && eqMat m2 m1)) ≡ True) (sym hd)
     (transport (λ m → ((s2 == s2) && ((d2 == d2) && eqMat m2 m)) ≡ True) (sym hm)
       (and-intro (nat-eq-refl s2) (and-intro (nat-eq-refl d2) (eqMat-refl m2)))))

@0 eqEdge-trans : ∀ {e1 e2 e3 : CallEdge} → eqEdge e1 e2 ≡ True → eqEdge e2 e3 ≡ True → eqEdge e1 e3 ≡ True
eqEdge-trans {MkCallEdge s1 _ d1 m1} {MkCallEdge s2 _ d2 m2} {MkCallEdge s3 _ d3 m3} h12 h23 =
  let (h1a , (h2a , h3a)) = and3-elim {s1 == s2} {d1 == d2} {eqMat m1 m2} h12
      (h1b , (h2b , h3b)) = and3-elim {s2 == s3} {d2 == d3} {eqMat m2 m3} h23
      hs = trans (nat-eq-to-≡ {s1} {s2} h1a) (nat-eq-to-≡ {s2} {s3} h1b)
      hd = trans (nat-eq-to-≡ {d1} {d2} h2a) (nat-eq-to-≡ {d2} {d3} h2b)
      hm = trans (eqMat-to-≡ h3a) (eqMat-to-≡ h3b)
  in transport (λ s → ((s1 == s) && ((d1 == d3) && eqMat m1 m3)) ≡ True) hs
     (transport (λ d → ((s1 == s1) && ((d1 == d) && eqMat m1 m3)) ≡ True) hd
     (transport (λ m → ((s1 == s1) && ((d1 == d1) && eqMat m1 m)) ≡ True) hm
       (and-intro (nat-eq-refl s1) (and-intro (nat-eq-refl d1) (eqMat-refl m1)))))

@0 edgeInBool-cong :
  ∀ {e1 e2 : CallEdge} (g : List CallEdge) →
  eqEdge e1 e2 ≡ True →
  edgeInBool e1 g ≡ True →
  edgeInBool e2 g ≡ True
edgeInBool-cong [] _ ()
edgeInBool-cong {e1} {e2} (x ∷ xs) heq hin with bool-dec (eqEdge e1 x)
... | Right hx = or-introL (eqEdge-trans {e2} {e1} {x} (eqEdge-sym {e1} {e2} heq) hx)
... | Left  nhx rewrite nhx = or-introR (edgeInBool-cong {e1} {e2} xs heq hin)

@0 edgeInBool-here : ∀ e g → edgeInBool e (e ∷ g) ≡ True
edgeInBool-here e g = or-introL (eqEdge-refl e)

@0 edgeInBool-there : ∀ e x g → edgeInBool e g ≡ True → edgeInBool e (x ∷ g) ≡ True
edgeInBool-there e x g h = or-introR h

@0 EdgeSub : List CallEdge → List CallEdge → Set
EdgeSub g1 g2 = ∀ e → edgeInBool e g1 ≡ True → edgeInBool e g2 ≡ True

@0 edgeSub-refl : ∀ g → EdgeSub g g
edgeSub-refl _ _ h = h

@0 edgeSub-trans : ∀ {g1 g2 g3} → EdgeSub g1 g2 → EdgeSub g2 g3 → EdgeSub g1 g3
edgeSub-trans h12 h23 e h = h23 e (h12 e h)

@0 edgeSub-cons : ∀ c g → EdgeSub g (c ∷ g)
edgeSub-cons c g e h = or-introR h

@0 edgeInBool-from-inList : ∀ {e g} → InList e g → edgeInBool e g ≡ True
edgeInBool-from-inList {e} elemHere      = or-introL (eqEdge-refl e)
edgeInBool-from-inList (elemThere mem)   = or-introR (edgeInBool-from-inList mem)

@0 edgeInBool-to-exists :
  ∀ e g →
  edgeInBool e g ≡ True →
  Σ[ x ∈ CallEdge ] (InList x g × eqEdge e x ≡ True)
edgeInBool-to-exists _ [] ()
edgeInBool-to-exists e (x ∷ xs) h with bool-dec (eqEdge e x)
... | Right hx = x , elemHere , hx
... | Left nhx rewrite nhx =
      let (y , mem , hy) = edgeInBool-to-exists e xs h
      in y , elemThere mem , hy

------------------------------------------------------------------------
-- 2. Matrix dimensions & well-dimensioned call graphs

@0 MatDim : Nat → Nat → CallMat → Set
MatDim h w m = (listLen m ≡ h) × AllList (λ r → listLen r ≡ w) m

@0 listLen-replicateIdx : ∀ {A : Set} (n : Index) (v : A) → listLen (replicateIdx n v) ≡ idxToNat n
listLen-replicateIdx Zero    _ = refl
listLen-replicateIdx (Suc n) v = cong suc (listLen-replicateIdx n v)

@0 listLen-scaleRow : ∀ c r → listLen (scaleRow c r) ≡ listLen r
listLen-scaleRow _ []       = refl
listLen-scaleRow c (_ ∷ rs) = cong suc (listLen-scaleRow c rs)

@0 listLen-joinRows : ∀ {w} r1 r2 → listLen r1 ≡ w → listLen r2 ≡ w → listLen (joinRows r1 r2) ≡ w
listLen-joinRows []       r2 refl h2 = h2
listLen-joinRows (_ ∷ _)  [] ()   refl
listLen-joinRows (x ∷ xs) (y ∷ ys) refl h2 =
  cong suc (listLen-joinRows xs ys refl (suc-inj h2))
  where
    @0 suc-inj : ∀ {a b : Nat} → suc a ≡ suc b → a ≡ b
    suc-inj refl = refl

@0 listLen-mulRowMat :
  ∀ ar r2 m1 →
  AllList (λ r → listLen r ≡ idxToNat ar) m1 →
  listLen (mulRowMat ar r2 m1) ≡ idxToNat ar
listLen-mulRowMat ar []       _          _            = listLen-replicateIdx ar OUn
listLen-mulRowMat ar (_ ∷ _)  []         _            = listLen-replicateIdx ar OUn
listLen-mulRowMat ar (c ∷ cs) (r ∷ rows) (allCons hr hrows) =
  listLen-joinRows (scaleRow c r) (mulRowMat ar cs rows)
    (trans (listLen-scaleRow c r) hr)
    (listLen-mulRowMat ar cs rows hrows)

@0 matDim-mulMat :
  ∀ {h2 w1} ar m2 m1 →
  listLen m2 ≡ h2 →
  AllList (λ r → listLen r ≡ idxToNat ar) m1 →
  idxToNat ar ≡ w1 →
  MatDim h2 w1 (mulMat ar m2 m1)
matDim-mulMat _ []       _  refl _   _   = refl , allNil
matDim-mulMat ar (r ∷ rs) m1 refl hm1 eqW =
  let (hl , ha) = matDim-mulMat ar rs m1 refl hm1 eqW
  in cong suc hl ,
     allCons (trans (listLen-mulRowMat ar r m1 hm1) eqW) ha

record WellDimEdge (maxN maxH maxW : Nat) (e : CallEdge) : Set where
  constructor mkWellDimEdge
  field
    wdeSrcLt : (callSrc e < maxN) ≡ True
    wdeDstLt : (callDst e < maxN) ≡ True
    wdeH     : Nat
    wdeHLe   : (wdeH <= maxH) ≡ True
    wdeWLe   : (idxToNat (callSrcAr e) <= maxW) ≡ True
    wdeDim   : MatDim wdeH (idxToNat (callSrcAr e)) (callMat e)

open WellDimEdge public

@0 WellDimGraph : Nat → Nat → Nat → List CallEdge → Set
WellDimGraph maxN maxH maxW g = AllList (WellDimEdge maxN maxH maxW) g

@0 compEdge-preserves-wellDim :
  ∀ {maxN maxH maxW} {e1 e2 : CallEdge} →
  WellDimEdge maxN maxH maxW e1 →
  WellDimEdge maxN maxH maxW e2 →
  WellDimEdge maxN maxH maxW (compEdge e2 e1)
compEdge-preserves-wellDim {e1 = e1} {e2 = e2} w1 w2 =
  mkWellDimEdge
    (wdeSrcLt w1)
    (wdeDstLt w2)
    (wdeH w2)
    (wdeHLe w2)
    (wdeWLe w1)
    (matDim-mulMat (callSrcAr e1) (callMat e2) (callMat e1) (fst (wdeDim w2)) (snd (wdeDim w1)) refl)

------------------------------------------------------------------------
-- 3. Finite edge universe `edgeUniverse maxN maxH maxW`

allOrders : List Order
allOrders = OLt ∷ OLe ∷ OUn ∷ []

@0 in-allOrders : ∀ (o : Order) → InList o allOrders
in-allOrders OLt = elemHere
in-allOrders OLe = elemThere elemHere
in-allOrders OUn = elemThere (elemThere elemHere)

concatMapL : ∀ {A B : Set} → (A → List B) → List A → List B
concatMapL _ []       = []
concatMapL f (x ∷ xs) = f x ++ concatMapL f xs

@0 inList-appendL : ∀ {A : Set} {x : A} {xs ys : List A} → InList x xs → InList x (xs ++ ys)
inList-appendL elemHere      = elemHere
inList-appendL (elemThere m) = elemThere (inList-appendL m)

@0 inList-appendR : ∀ {A : Set} {x : A} (xs : List A) {ys : List A} → InList x ys → InList x (xs ++ ys)
inList-appendR []       m = m
inList-appendR (_ ∷ xs) m = elemThere (inList-appendR xs m)

@0 inList-concatMap :
  ∀ {A B : Set} {f : A → List B} {x : A} {y : B} {xs : List A} →
  InList x xs → InList y (f x) → InList y (concatMapL f xs)
inList-concatMap elemHere      hy = inList-appendL hy
inList-concatMap (elemThere m) hy = inList-appendR _ (inList-concatMap m hy)

@0 inList-map : ∀ {A B : Set} (f : A → B) {x : A} {xs : List A} → InList x xs → InList (f x) (map f xs)
inList-map _ elemHere      = elemHere
inList-map f (elemThere m) = elemThere (inList-map f m)

allRows : Nat → List SizeRow
allRows zero    = [] ∷ []
allRows (suc w) = concatMapL (λ o → map (λ r → o ∷ r) (allRows w)) allOrders

@0 in-allRows : ∀ {w} (r : SizeRow) → listLen r ≡ w → InList r (allRows w)
in-allRows []       refl = elemHere
in-allRows (o ∷ rs) refl =
  inList-concatMap {f = λ o' → map (λ r → o' ∷ r) (allRows (listLen rs))}
    (in-allOrders o) (inList-map (λ r → o ∷ r) (in-allRows rs refl))

allMats : Nat → Nat → List CallMat
allMats zero    _ = [] ∷ []
allMats (suc h) w = concatMapL (λ r → map (λ m → r ∷ m) (allMats h w)) (allRows w)

@0 in-allMats : ∀ {h w} (m : CallMat) → MatDim h w m → InList m (allMats h w)
in-allMats []       (refl , _) = elemHere
in-allMats (r ∷ ms) (refl , allCons hr hms) =
  inList-concatMap (in-allRows r hr) (inList-map (λ m → r ∷ m) (in-allMats ms (refl , hms)))

natRange : Nat → List Nat
natRange zero    = []
natRange (suc n) = n ∷ natRange n

@0 in-natRange : ∀ {i n : Nat} → (i < n) ≡ True → InList i (natRange n)
in-natRange {i} {zero}  ()
in-natRange {i} {suc n} h with bool-dec (i == n)
... | Right eq = transport (λ k → InList k (n ∷ natRange n)) (sym (nat-eq-to-≡ {i} {n} eq)) elemHere
... | Left  ne = elemThere (in-natRange {i} {n} (lt-suc-neq {i} {n} h ne))
  where
    @0 lt-suc-neq : ∀ {a b : Nat} → (a < suc b) ≡ True → (a == b) ≡ False → (a < b) ≡ True
    lt-suc-neq {zero}  {zero}  _  ()
    lt-suc-neq {zero}  {suc _} _  _  = refl
    lt-suc-neq {suc _} {zero}  () _
    lt-suc-neq {suc a} {suc b} h1 h2 = lt-suc-neq {a} {b} h1 h2

@0 in-natRange-≤ : ∀ {i n : Nat} → (i <= n) ≡ True → InList i (natRange (suc n))
in-natRange-≤ {i} {n} h = in-natRange {i} {suc n} (le-to-lt-suc {i} {n} h)
  where
    @0 le-to-lt-suc : ∀ {a b : Nat} → (a <= b) ≡ True → (a < suc b) ≡ True
    le-to-lt-suc {zero}  {_}     _  = refl
    le-to-lt-suc {suc _} {zero}  ()
    le-to-lt-suc {suc a} {suc b} h1 = le-to-lt-suc {a} {b} h1

allMatsUpTo : Nat → Nat → List CallMat
allMatsUpTo maxH maxW =
  concatMapL (λ h → concatMapL (λ w → allMats h w) (natRange (suc maxW))) (natRange (suc maxH))

edgeUniverse : Nat → Nat → Nat → List CallEdge
edgeUniverse maxN maxH maxW =
  concatMapL (λ s →
    concatMapL (λ d →
      map (λ m → MkCallEdge s Zero d m) (allMatsUpTo maxH maxW))
    (natRange maxN))
  (natRange maxN)

@0 wellDim-in-universe :
  ∀ {maxN maxH maxW} (e : CallEdge) →
  WellDimEdge maxN maxH maxW e →
  edgeInBool e (edgeUniverse maxN maxH maxW) ≡ True
wellDim-in-universe {maxN} {maxH} {maxW} (MkCallEdge s ar d m) wd =
  let hm : InList m (allMatsUpTo maxH maxW)
      hm = inList-concatMap (in-natRange-≤ {wdeH wd} {maxH} (wdeHLe wd))
             (inList-concatMap (in-natRange-≤ {idxToNat ar} {maxW} (wdeWLe wd))
               (in-allMats m (wdeDim wd)))
      he : InList (MkCallEdge s Zero d m) (edgeUniverse maxN maxH maxW)
      he = inList-concatMap (in-natRange {s} {maxN} (wdeSrcLt wd))
             (inList-concatMap (in-natRange {d} {maxN} (wdeDstLt wd))
               (inList-map (λ m' → MkCallEdge s Zero d m') hm))
      heq : eqEdge (MkCallEdge s ar d m) (MkCallEdge s Zero d m) ≡ True
      heq = and-intro (nat-eq-refl s) (and-intro (nat-eq-refl d) (eqMat-refl m))
  in edgeInBool-cong {MkCallEdge s Zero d m} {MkCallEdge s ar d m}
       (edgeUniverse maxN maxH maxW) (eqEdge-sym {MkCallEdge s ar d m} {MkCallEdge s Zero d m} heq) (edgeInBool-from-inList he)

------------------------------------------------------------------------
-- 4. Remaining-edges measure `missing U g`

missing : List CallEdge → List CallEdge → Nat
missing []       _ = 0
missing (u ∷ us) g = if edgeInBool u g then missing us g else suc (missing us g)

@0 missing-mono : ∀ U {g1 g2} → EdgeSub g1 g2 → (missing U g2 <= missing U g1) ≡ True
missing-mono [] _ = refl
missing-mono (u ∷ us) {g1} {g2} hsub with bool-dec (edgeInBool u g1)
... | Right h1 rewrite h1 | hsub u h1 = missing-mono us hsub
... | Left  h1 rewrite h1 with bool-dec (edgeInBool u g2)
...   | Right h2 rewrite h2 =
          nat-≤-trans {missing us g2} {missing us g1} {suc (missing us g1)}
            (missing-mono us hsub)
            (nat-<-to-≤ {missing us g1} {suc (missing us g1)}
              (nat-suc-≤-to-< {missing us g1} {suc (missing us g1)} (nat-≤-refl (suc (missing us g1)))))
...   | Left  h2 rewrite h2 = missing-mono us hsub

@0 missing-strict-drop :
  ∀ U {g1 g2} (c : CallEdge) →
  EdgeSub g1 g2 →
  edgeInBool c U ≡ True →
  edgeInBool c g1 ≡ False →
  edgeInBool c g2 ≡ True →
  (missing U g2 < missing U g1) ≡ True
missing-strict-drop [] _ _ () _ _
missing-strict-drop (u ∷ us) {g1} {g2} c hsub hinU hn1 h2 with bool-dec (eqEdge c u)
... | Right heq =
      let hu1 : edgeInBool u g1 ≡ False
          hu1 = goF (bool-dec (edgeInBool u g1))
          hu2 : edgeInBool u g2 ≡ True
          hu2 = edgeInBool-cong g2 heq h2
      in transport (λ b → ((if b then missing us g2 else suc (missing us g2))
                           < (if edgeInBool u g1 then missing us g1 else suc (missing us g1))) ≡ True)
                   (sym hu2)
         (transport (λ b → (missing us g2 < (if b then missing us g1 else suc (missing us g1))) ≡ True)
                    (sym hu1)
                    (nat-suc-≤-to-< {missing us g2} {suc (missing us g1)} (missing-mono us hsub)))
      where
        @0 goF : Either (edgeInBool u g1 ≡ False) (edgeInBool u g1 ≡ True) → edgeInBool u g1 ≡ False
        goF (Left  f) = f
        goF (Right t) with trans (sym hn1) (edgeInBool-cong {u} {c} g1 (eqEdge-sym {c} {u} heq) t)
        ... | ()
... | Left nheq rewrite nheq with bool-dec (edgeInBool u g1)
...   | Right h1 rewrite h1 | hsub u h1 =
          missing-strict-drop us c hsub hinU hn1 h2
...   | Left  h1 rewrite h1 with bool-dec (edgeInBool u g2)
...     | Right h2u rewrite h2u =
            nat-<-≤-trans {missing us g2} {missing us g1} {suc (missing us g1)}
              (missing-strict-drop us c hsub hinU hn1 h2)
              (nat-<-to-≤ {missing us g1} {suc (missing us g1)}
                (nat-suc-≤-to-< {missing us g1} {suc (missing us g1)} (nat-≤-refl (suc (missing us g1)))))
...     | Left  h2u rewrite h2u =
            missing-strict-drop us c hsub hinU hn1 h2

------------------------------------------------------------------------
-- 5. Properties of `closeWithOne`, `closeStepGo`, and `isClosedGraph`

-- Helper: `allBool` from pointwise proof
@0 allBool-from-allList : ∀ {A : Set} {p : A → Bool} {xs : List A} → AllList (λ x → p x ≡ True) xs → allBool p xs ≡ True
allBool-from-allList allNil         = refl
allBool-from-allList (allCons h hs) = and-intro h (allBool-from-allList hs)

@0 allList-mono : ∀ {A : Set} {P Q : A → Set} {xs : List A} → (∀ {x} → P x → Q x) → AllList P xs → AllList Q xs
allList-mono _ allNil         = allNil
allList-mono f (allCons h hs) = allCons (f h) (allList-mono f hs)

-- Properties of `closeWithOne`:
--   1. Output graph is a superset of input `acc`.
--   2. Preserves any `compEdge`-closed invariant `Inv` (including `WellDimEdge` and `AcyclicEdge`!).
--   3. If `snd (closeWithOne e1 g2 (acc , chg))` has `False` flag (starting from `False`),
--      then `acc' ≡ acc` AND `allBool (checkEdgeClosed acc e1) g2 ≡ True`!
--   4. If `fst` starts `False` and ends `True`, there exists a newly added edge `c`
--      with `edgeInBool c acc ≡ False`, `edgeInBool c acc' ≡ True`, and `WellDimEdge ... c`!
@0 closeWithOne-step :
  ∀ {Inv : CallEdge → Set}
  (hComp : ∀ {e1 e2} → callDst e1 ≡ callSrc e2 → Inv e1 → Inv e2 → Inv (compEdge e2 e1))
  (e1 : CallEdge) (g2 acc : List CallEdge) (chg : Bool) →
  Inv e1 → AllList Inv g2 → AllList Inv acc →
  let (acc' , chg') = closeWithOne e1 g2 (acc , chg)
  in EdgeSub acc acc'
     × (AllList Inv acc'
        × ((chg ≡ False → chg' ≡ False → (acc' ≡ acc) × (allBool (checkEdgeClosed acc e1) g2 ≡ True))
           × (chg ≡ False → chg' ≡ True →
              Σ[ c ∈ CallEdge ] (Inv c × (edgeInBool c acc ≡ False × edgeInBool c acc' ≡ True)))))
closeWithOne-step _ _ [] acc chg _ _ hAcc =
  edgeSub-refl acc , hAcc ,
  (λ _ _ → refl , refl) ,
  (λ { refl () })
closeWithOne-step {Inv = Inv} hComp e1 (e2 ∷ e2s) acc chg he1 (allCons he2 hg2) hAcc
  with bool-dec (callDst e1 == callSrc e2)
... | Left nmatch rewrite nmatch =
      let (hsub , hinv , hF , hT) = closeWithOne-step hComp e1 e2s acc chg he1 hg2 hAcc
      in hsub , hinv ,
         (λ hc hc' →
           let (eqA , hall) = hF hc hc'
           in eqA , hall) ,
         hT
... | Right match rewrite match with bool-dec (edgeInBool (compEdge e2 e1) acc)
...   | Right hin rewrite hin =
        let (hsub , hinv , hF , hT) = closeWithOne-step hComp e1 e2s acc chg he1 hg2 hAcc
        in hsub , hinv ,
           (λ hc hc' →
             let (eqA , hall) = hF hc hc'
             in eqA , hall) ,
           hT
...   | Left nhin rewrite nhin =
        let c = compEdge e2 e1
            hcInv : Inv c
            hcInv = hComp (nat-eq-to-≡ {callDst e1} {callSrc e2} match) he1 he2
            (hsub1 , (hinv1 , _)) = closeWithOne-step hComp e1 e2s (c ∷ acc) True he1 hg2 (allCons hcInv hAcc)
            hStayTrue : snd (closeWithOne e1 e2s ((c ∷ acc) , True)) ≡ True
            hStayTrue = closeWithOne-true-stays e1 e2s (c ∷ acc)
        in (λ e h → hsub1 e (edgeSub-cons c acc e h)) , (hinv1 ,
           ((λ _ hc' → ⊥-elim (true≢false (trans (sym hStayTrue) hc'))) ,
            (λ _ _ → c , (hcInv , (nhin , hsub1 c (edgeInBool-here c acc))))))
        where
          @0 true≢false : True ≡ False → ⊥
          true≢false ()
          @0 closeWithOne-true-stays : ∀ x ys a → snd (closeWithOne x ys (a , True)) ≡ True
          closeWithOne-true-stays _ [] _ = refl
          closeWithOne-true-stays x (y ∷ ys) a with bool-dec (callDst x == callSrc y)
          ... | Left  nm rewrite nm = closeWithOne-true-stays x ys a
          ... | Right m  rewrite m  with bool-dec (edgeInBool (compEdge y x) a)
          ...   | Right hi rewrite hi = closeWithOne-true-stays x ys a
          ...   | Left  nh rewrite nh = closeWithOne-true-stays x ys (compEdge y x ∷ a)

@0 closeStepGo-true-stays : ∀ g1 g2 a → snd (closeStepGo g1 g2 (a , True)) ≡ True
closeStepGo-true-stays [] _ _ = refl
closeStepGo-true-stays (e1 ∷ e1s) g2 a =
  let (a1 , c1) = closeWithOne e1 g2 (a , True)
      hc1 : c1 ≡ True
      hc1 = go e1 g2 a
  in transport (λ b → snd (closeStepGo e1s g2 (a1 , b)) ≡ True) (sym hc1)
               (closeStepGo-true-stays e1s g2 a1)
  where
    @0 go : ∀ x ys acc → snd (closeWithOne x ys (acc , True)) ≡ True
    go _ [] _ = refl
    go x (y ∷ ys) acc with bool-dec (callDst x == callSrc y)
    ... | Left nm rewrite nm = go x ys acc
    ... | Right m rewrite m with bool-dec (edgeInBool (compEdge y x) acc)
    ...   | Right hi rewrite hi = go x ys acc
    ...   | Left  nh rewrite nh = go x ys (compEdge y x ∷ acc)

@0 closeStepGo-step :
  ∀ {Inv : CallEdge → Set}
  (hComp : ∀ {e1 e2} → callDst e1 ≡ callSrc e2 → Inv e1 → Inv e2 → Inv (compEdge e2 e1))
  (g1 g2 acc : List CallEdge) (chg : Bool) →
  AllList Inv g1 → AllList Inv g2 → AllList Inv acc →
  let (acc' , chg') = closeStepGo g1 g2 (acc , chg)
  in EdgeSub acc acc'
     × (AllList Inv acc'
        × ((chg ≡ False → chg' ≡ False →
              (acc' ≡ acc) × (allBool (λ e1 → allBool (checkEdgeClosed acc e1) g2) g1 ≡ True))
           × (chg ≡ False → chg' ≡ True →
              Σ[ c ∈ CallEdge ] (Inv c × (edgeInBool c acc ≡ False × edgeInBool c acc' ≡ True)))))
closeStepGo-step _ [] _ acc _ _ _ hAcc =
  edgeSub-refl acc , hAcc ,
  (λ _ _ → refl , refl) ,
  (λ { refl () })
closeStepGo-step {Inv = Inv} hComp (e1 ∷ e1s) g2 acc chg (allCons he1 hg1) hg2 hAcc
  with closeWithOne e1 g2 (acc , chg) in eq1
... | (acc1 , chg1) =
  let (hsub1 , (hinv1 , (hF1 , hT1))) =
        transport (λ p →
          EdgeSub acc (fst p)
          × (AllList Inv (fst p)
             × ((chg ≡ False → snd p ≡ False → (fst p ≡ acc) × (allBool (checkEdgeClosed acc e1) g2 ≡ True))
                × (chg ≡ False → snd p ≡ True →
                   Σ[ c ∈ CallEdge ] (Inv c × (edgeInBool c acc ≡ False × edgeInBool c (fst p) ≡ True))))))
          eq1 (closeWithOne-step hComp e1 g2 acc chg he1 hg2 hAcc)
      (hsub2 , (hinv2 , (hF2 , hT2))) =
        closeStepGo-step hComp e1s g2 acc1 chg1 hg1 hg2 hinv1
  in (λ e h → hsub2 e (hsub1 e h)) , (hinv2 ,
     ((λ hc hc' → goF chg1 refl hc hc' hsub1 hF1 hF2) ,
      (λ hc hc' → goT chg1 refl hc hc' hsub2 hF1 hT1 hT2)))
  where
    @0 true≢false : True ≡ False → ⊥
    true≢false ()
    @0 goF : (b : Bool) → chg1 ≡ b → chg ≡ False →
             snd (closeStepGo e1s g2 (acc1 , chg1)) ≡ False →
             EdgeSub acc acc1 →
             (chg ≡ False → chg1 ≡ False → (acc1 ≡ acc) × (allBool (checkEdgeClosed acc e1) g2 ≡ True)) →
             (chg1 ≡ False → snd (closeStepGo e1s g2 (acc1 , chg1)) ≡ False →
              (fst (closeStepGo e1s g2 (acc1 , chg1)) ≡ acc1)
              × (allBool (λ x → allBool (checkEdgeClosed acc1 x) g2) e1s ≡ True)) →
             (fst (closeStepGo e1s g2 (acc1 , chg1)) ≡ acc)
             × ((allBool (checkEdgeClosed acc e1) g2 && allBool (λ x → allBool (checkEdgeClosed acc x) g2) e1s) ≡ True)
    goF True eqB _ hc' _ _ _ =
      ⊥-elim (true≢false (trans (sym (closeStepGo-true-stays e1s g2 acc1))
                                (transport (λ b → snd (closeStepGo e1s g2 (acc1 , b)) ≡ False) eqB hc')))
    goF False eqB hc hc' _ hF1' hF2' =
      let (eq1a , hall1) = hF1' hc eqB
          (eq2a , hall2) = hF2' eqB hc'
          hall2' = transport (λ a → allBool (λ x → allBool (checkEdgeClosed a x) g2) e1s ≡ True) eq1a hall2
      in trans eq2a eq1a , and-intro hall1 hall2'
    @0 goT : (b : Bool) → chg1 ≡ b → chg ≡ False →
             snd (closeStepGo e1s g2 (acc1 , chg1)) ≡ True →
             EdgeSub acc1 (fst (closeStepGo e1s g2 (acc1 , chg1))) →
             (chg ≡ False → chg1 ≡ False → (acc1 ≡ acc) × (allBool (checkEdgeClosed acc e1) g2 ≡ True)) →
             (chg ≡ False → chg1 ≡ True →
              Σ[ c ∈ CallEdge ] (Inv c × (edgeInBool c acc ≡ False × edgeInBool c acc1 ≡ True))) →
             (chg1 ≡ False → snd (closeStepGo e1s g2 (acc1 , chg1)) ≡ True →
              Σ[ c ∈ CallEdge ] (Inv c × (edgeInBool c acc1 ≡ False × edgeInBool c (fst (closeStepGo e1s g2 (acc1 , chg1))) ≡ True))) →
             Σ[ c ∈ CallEdge ] (Inv c × (edgeInBool c acc ≡ False × edgeInBool c (fst (closeStepGo e1s g2 (acc1 , chg1))) ≡ True))
    goT True eqB hc _ hsub2' _ hT1' _ =
      let (c , (hci , (hna , ha1))) = hT1' hc eqB
      in c , (hci , (hna , hsub2' c ha1))
    goT False eqB hc hc' _ hF1' _ hT2' =
      let (eq1a , _) = hF1' hc eqB
          (c , (hci , (hna1 , ha2))) = hT2' eqB hc'
      in c , (hci , (transport (λ a → edgeInBool c a ≡ False) eq1a hna1 , ha2))

------------------------------------------------------------------------
-- 6. Main Closure Convergence Theorem (`closeGraphF-converges`)

-- Helper: fuel from Nat
natToFuel : Nat → Fuel
natToFuel zero    = None
natToFuel (suc n) = More {{natToFuel n}}

-- Core induction on `m` where `missing U g ≤ m`!
@0 closeGraphF-converges-bound :
  ∀ {maxN maxH maxW} {Inv : CallEdge → Set}
  (hComp : ∀ {e1 e2} → callDst e1 ≡ callSrc e2 → Inv e1 → Inv e2 → Inv (compEdge e2 e1))
  (m : Nat) (g : List CallEdge) →
  WellDimGraph maxN maxH maxW g →
  AllList Inv g →
  (missing (edgeUniverse maxN maxH maxW) g <= m) ≡ True →
  Σ[ g* ∈ List CallEdge ]
    ((∀ fl → natToFuel (suc m) ≤Fuel fl →
        runTCM (closeGraphF {{fl = fl}} g) (MkTCEnv (sing sig) fl) ≡ Right g*)
     × (EdgeSub g g*
        × (isClosedGraph g* ≡ True
           × (WellDimGraph maxN maxH maxW g* × AllList Inv g*))))
closeGraphF-converges-bound {maxN} {maxH} {maxW} {Inv} hComp m g hWD hInv hMiss
  with closeStepGo g g (g , False) in eqStep
... | (g' , False) =
      let (hsub , (hinv' , (hF , _))) =
            transport (λ p →
              EdgeSub g (fst p)
              × (AllList (λ e → WellDimEdge maxN maxH maxW e × Inv e) (fst p)
                 × ((False ≡ False → snd p ≡ False → (fst p ≡ g) × (allBool (λ e1 → allBool (checkEdgeClosed g e1) g) g ≡ True))
                    × (False ≡ False → snd p ≡ True →
                       Σ[ c ∈ CallEdge ] ((WellDimEdge maxN maxH maxW c × Inv c) × (edgeInBool c g ≡ False × edgeInBool c (fst p) ≡ True))))))
              eqStep
              (closeStepGo-step (λ eq (w1 , i1) (w2 , i2) → compEdge-preserves-wellDim w1 w2 , hComp eq i1 i2)
                                g g g False (zipAll hWD hInv) (zipAll hWD hInv) (zipAll hWD hInv))
          (eqG , hClosed) = hF refl refl
          hClosed' = transport (λ x → isClosedGraph x ≡ True) (sym eqG) hClosed
      in g' ,
         ((λ { (More {{fl}}) (flMore _) → goStep eqStep }) ,
          (hsub , (hClosed' , (allList-mono fst hinv' , allList-mono snd hinv'))))
      where
        @0 zipAll : ∀ {A : Set} {P Q : A → Set} {xs : List A} → AllList P xs → AllList Q xs → AllList (λ x → P x × Q x) xs
        zipAll allNil         allNil         = allNil
        zipAll (allCons p ps) (allCons q qs) = allCons (p , q) (zipAll ps qs)
        @0 goStep : ∀ {fl} → closeStepGo g g (g , False) ≡ (g' , False) →
                    runTCM (closeGraphF {{fl = More {{fl}}}} g) (MkTCEnv (sing sig) (More {{fl}})) ≡ Right g'
        goStep eq rewrite eq = refl
... | (g' , True) =
      let (hsub , (hinv' , (_ , hT))) =
            transport (λ p →
              EdgeSub g (fst p)
              × (AllList (λ e → WellDimEdge maxN maxH maxW e × Inv e) (fst p)
                 × ((False ≡ False → snd p ≡ False → (fst p ≡ g) × (allBool (λ e1 → allBool (checkEdgeClosed g e1) g) g ≡ True))
                    × (False ≡ False → snd p ≡ True →
                       Σ[ c ∈ CallEdge ] ((WellDimEdge maxN maxH maxW c × Inv c) × (edgeInBool c g ≡ False × edgeInBool c (fst p) ≡ True))))))
              eqStep
              (closeStepGo-step (λ eq (w1 , i1) (w2 , i2) → compEdge-preserves-wellDim w1 w2 , hComp eq i1 i2)
                                g g g False (zipAll hWD hInv) (zipAll hWD hInv) (zipAll hWD hInv))
          (c , ((cwd , _) , (hng , hg'))) = hT refl refl
          U = edgeUniverse maxN maxH maxW
          hDrop : (missing U g' < missing U g) ≡ True
          hDrop = missing-strict-drop U c hsub (wellDim-in-universe c cwd) hng hg'
          hLtM : (missing U g' < m) ≡ True
          hLtM = nat-<-≤-trans {missing U g'} {missing U g} {m} hDrop hMiss
      in goRec m hLtM eqStep hsub (allList-mono fst hinv') (allList-mono snd hinv')
      where
        @0 zipAll : ∀ {A : Set} {P Q : A → Set} {xs : List A} → AllList P xs → AllList Q xs → AllList (λ x → P x × Q x) xs
        zipAll allNil         allNil         = allNil
        zipAll (allCons p ps) (allCons q qs) = allCons (p , q) (zipAll ps qs)
        @0 goStepT : ∀ {fl g*} → closeStepGo g g (g , False) ≡ (g' , True) →
                     runTCM (closeGraphF {{fl = fl}} g') (MkTCEnv (sing sig) (More {{fl}})) ≡ Right g* →
                     runTCM (closeGraphF {{fl = More {{fl}}}} g) (MkTCEnv (sing sig) (More {{fl}})) ≡ Right g*
        goStepT eq h rewrite eq = h
        @0 closeGraphF-env-irrel : ∀ {fl e1 e2} x →
                                   runTCM (closeGraphF {{fl = fl}} x) (MkTCEnv (sing sig) e1)
                                   ≡ runTCM (closeGraphF {{fl = fl}} x) (MkTCEnv (sing sig) e2)
        closeGraphF-env-irrel {None} _ = refl
        closeGraphF-env-irrel {More {{fl}}} x with closeStepGo x x (x , False)
        ... | (_  , False) = refl
        ... | (x' , True)  = closeGraphF-env-irrel {fl = fl} x'
        @0 goRec : (k : Nat) → (missing (edgeUniverse maxN maxH maxW) g' < k) ≡ True →
                   closeStepGo g g (g , False) ≡ (g' , True) →
                   EdgeSub g g' →
                   WellDimGraph maxN maxH maxW g' →
                   AllList Inv g' →
                   Σ[ g* ∈ List CallEdge ]
                     ((∀ fl → natToFuel (suc k) ≤Fuel fl →
                         runTCM (closeGraphF {{fl = fl}} g) (MkTCEnv (sing sig) fl) ≡ Right g*)
                      × (EdgeSub g g*
                         × (isClosedGraph g* ≡ True
                            × (WellDimGraph maxN maxH maxW g* × AllList Inv g*))))
        goRec zero () _ _ _ _
        goRec (suc k') hlt eqS hsub' hWD' hInv' =
          let (g* , (hrun , (hsub* , (hcl* , (hwd* , hinv*))))) =
                closeGraphF-converges-bound hComp k' g' hWD' hInv'
                  (nat-<-to-suc-≤ {missing (edgeUniverse maxN maxH maxW) g'} {suc k'} hlt)
          in g* ,
             ((λ { (More {{fl}}) (flMore le) →
               goStepT eqS (trans (closeGraphF-env-irrel {fl = fl} g') (hrun fl le)) }) ,
              ((λ e h → hsub* e (hsub' e h)) , (hcl* , (hwd* , hinv*))))

-- MAIN CLOSURE CONVERGENCE THEOREM (for ANY well-dimensioned graph — acyclic OR cyclic!):
@0 closeGraphF-converges :
  ∀ {maxN maxH maxW} {Inv : CallEdge → Set}
  (hComp : ∀ {e1 e2} → callDst e1 ≡ callSrc e2 → Inv e1 → Inv e2 → Inv (compEdge e2 e1))
  (g : List CallEdge) →
  WellDimGraph maxN maxH maxW g →
  AllList Inv g →
  Σ[ g* ∈ List CallEdge ]
    (EventuallyValue (λ fl → runTCM (closeGraphF {{fl = fl}} g) (MkTCEnv (sing sig) fl)) g*
     × (EdgeSub g g*
        × (isClosedGraph g* ≡ True
           × (WellDimGraph maxN maxH maxW g* × AllList Inv g*))))
closeGraphF-converges {maxN} {maxH} {maxW} hComp g hWD hInv =
  let m = missing (edgeUniverse maxN maxH maxW) g
      (g* , (hrun , (hsub , (hcl , (hwd , hinv))))) =
        closeGraphF-converges-bound hComp m g hWD hInv (nat-≤-refl m)
  in g* , ((natToFuel (suc m) , hrun) , (hsub , (hcl , (hwd , hinv))))
