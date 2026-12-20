{-# OPTIONS --erasure #-}

-- Reusable metadata consistency predicates (`EnvAligned`, `VisAligned`) and
-- decidable consistency checkers with mechanized soundness proofs, automatically
-- producing alignment evidence from actual reflection metadata and `Program`s.
import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.Discover using (Program; dependencies; forward; backward; visibilities)

module Agda.Core.Reflection.MetadataConsistency where

------------------------------------------------------------------------
-- 1. Alignment predicates across `QuoteEnv`, `UnquoteEnv`, `VisEnv`, and `pc`

-- Alignment between `QuoteEnv` and `UnquoteEnv` (lookup after inverse lookup).
record EnvAligned (qEnv : QuoteEnv) (uEnv : UnquoteEnv) : Set where
  constructor envAligned
  field
    defAligned : ∀ i nm → nthMaybe i (ueDefs uEnv) ≡ Just nm
               → lookupQName nm (qeDefs qEnv) ≡ Just i
    dataAligned : ∀ d nm → nthMaybe d (ueDatas uEnv) ≡ Just nm
                → lookupQName nm (qeDefs qEnv) ≡ Nothing
                × lookupQName nm (qeDatas qEnv) ≡ Just d
    conAligned : ∀ d c nm → (_>>=_ {{iMonadMaybe}} (nthMaybe d (ueCons uEnv)) (nthMaybe c)) ≡ Just nm
               → lookupQName nm (qeCons qEnv) ≡ Just (d , c)
    recAligned : ∀ r nm → nthMaybe r (ueRecs uEnv) ≡ Just nm
               → lookupQName nm (qeDefs qEnv) ≡ Nothing
               × (lookupQName nm (qeDatas qEnv) ≡ Nothing
               × lookupQName nm (qeRecs qEnv) ≡ Just r)
    recConAligned : ∀ r nm → nthMaybe r (ueRecCons uEnv) ≡ Just nm
                  → lookupQName nm (qeCons qEnv) ≡ Nothing
                  × lookupQName nm (qeRecCons qEnv) ≡ Just r
    projAligned : ∀ r j nm → (_>>=_ {{iMonadMaybe}} (nthMaybe r (ueProjs uEnv)) (nthMaybe j)) ≡ Just nm
                → lookupQName nm (qeDefs qEnv) ≡ Nothing
                × (lookupQName nm (qeDatas qEnv) ≡ Nothing
                × (lookupQName nm (qeRecs qEnv) ≡ Nothing
                × lookupQName nm (qeProjs qEnv) ≡ Just (r , j)))

open EnvAligned public

-- Alignment between parameter counts `pc`, `UnquoteEnv`, and `VisEnv`.
record VisAligned (pc : Nat → Nat) (uEnv : UnquoteEnv) (vEnv : VisEnv) : Set where
  constructor visAligned
  field
    defsVisLen    : listLen (veDefs vEnv) ≡ listLen (ueDefs uEnv)
    dataParsLen   : listLen (veDataPars vEnv) ≡ listLen (ueDatas uEnv)
    dataIxsLen    : listLen (veDataIxs vEnv) ≡ listLen (ueDatas uEnv)
    dataParCounts : ∀ d pvs → nthMaybe d (veDataPars vEnv) ≡ Just pvs → listLen pvs ≡ pc d
    consVisLen    : listLen (veCons vEnv) ≡ listLen (ueCons uEnv)
    consArityLen  : ∀ d cs fcs → nthMaybe d (ueCons uEnv) ≡ Just cs
                  → nthMaybe d (veCons vEnv) ≡ Just fcs → listLen fcs ≡ listLen cs
    recParsLen    : listLen (veRecPars vEnv) ≡ listLen (ueRecs uEnv)
    recConsLen    : listLen (veRecCons vEnv) ≡ listLen (ueRecCons uEnv)

open VisAligned public

------------------------------------------------------------------------
-- 2. Boolean helpers and soundness lemmas

private
  and-left : ∀ {a b} → (a && b) ≡ True → a ≡ True
  and-left {True} refl = refl

  and-right : ∀ {a b} → (a && b) ≡ True → b ≡ True
  and-right {True} eq = eq

  and-split : ∀ {a b} → (a && b) ≡ True → a ≡ True × b ≡ True
  and-split {True} eq = refl , eq

  eqNat-sound : (m n : Nat) → (m == n) ≡ True → m ≡ n
  eqNat-sound zero    zero    refl = refl
  eqNat-sound (suc m) (suc n) eq   = cong suc (eqNat-sound m n eq)

  add-zero-l : ∀ n → zero + n ≡ n
  add-zero-l _ = refl

  add-suc-r : ∀ m n → m + suc n ≡ suc m + n
  add-suc-r zero    _ = refl
  add-suc-r (suc m) n = cong suc (add-suc-r m n)

  isNothing : ∀ {A : Set} → Maybe A → Bool
  isNothing Nothing  = True
  isNothing (Just _) = False

  isNothing-sound : ∀ {A : Set} {m : Maybe A} → isNothing m ≡ True → m ≡ Nothing
  isNothing-sound {m = Nothing} refl = refl

  isJustEqNat : Maybe Nat → Nat → Bool
  isJustEqNat (Just k) n = k == n
  isJustEqNat Nothing  _ = False

  isJustEqNat-sound : ∀ {m n} → isJustEqNat m n ≡ True → m ≡ Just n
  isJustEqNat-sound {Just k} {n} eq = cong Just (eqNat-sound k n eq)

  isJustEqPair : Maybe (Nat × Nat) → Nat → Nat → Bool
  isJustEqPair (Just (a , b)) x y = (a == x) && (b == y)
  isJustEqPair Nothing        _ _ = False

  isJustEqPair-sound : ∀ {m x y} → isJustEqPair m x y ≡ True → m ≡ Just (x , y)
  isJustEqPair-sound {Just (a , b)} {x} {y} eq =
    let (p1 , p2) = and-split eq
    in cong Just (cong₂ _,_ (eqNat-sound a x p1) (eqNat-sound b y p2))

  allIndexed : ∀ {A : Set} → (Nat → A → Bool) → Nat → List A → Bool
  allIndexed _ _ []       = True
  allIndexed P k (x ∷ xs) = P k x && allIndexed P (suc k) xs

  add-zero-r : ∀ m → m + zero ≡ m
  add-zero-r zero    = refl
  add-zero-r (suc m) = cong suc (add-zero-r m)

  allIndexed-sound : ∀ {A : Set} (P : Nat → A → Bool) k xs →
    allIndexed P k xs ≡ True →
    ∀ i x → nthMaybe i xs ≡ Just x → P (k + i) x ≡ True
  allIndexed-sound P k (x ∷ xs) eq zero y eqNth with eqNth
  ... | refl rewrite add-zero-r k = and-left eq
  allIndexed-sound P k (x ∷ xs) eq (suc i) y eqNth
    rewrite add-suc-r k i = allIndexed-sound P (suc k) xs (and-right eq) i y eqNth

  allIndexed2 : ∀ {A : Set} → (Nat → Nat → A → Bool) → Nat → List (List A) → Bool
  allIndexed2 P = allIndexed (λ d xs → allIndexed (P d) zero xs)

  allIndexed2-sound : ∀ {A : Set} (P : Nat → Nat → A → Bool) xss →
    allIndexed2 P zero xss ≡ True →
    ∀ d c x → (_>>=_ {{iMonadMaybe}} (nthMaybe d xss) (nthMaybe c)) ≡ Just x → P d c x ≡ True
  allIndexed2-sound P xss eq d c x eqNth with nthMaybe d xss in eqD
  ... | Just xs =
    let eqRow = allIndexed-sound (λ d' ys → allIndexed (P d') zero ys) zero xss eq d xs eqD
    in allIndexed-sound (P d) zero xs eqRow c x eqNth

  allZip : ∀ {A B : Set} → (A → B → Bool) → List A → List B → Bool
  allZip _ []       []       = True
  allZip P (x ∷ xs) (y ∷ ys) = P x y && allZip P xs ys
  allZip _ _        _        = False

  allZip-len : ∀ {A B : Set} (P : A → B → Bool) xs ys →
    allZip P xs ys ≡ True → listLen ys ≡ listLen xs
  allZip-len _ []       []       refl = refl
  allZip-len P (_ ∷ xs) (_ ∷ ys) eq   = cong suc (allZip-len P xs ys (and-right eq))

  allZip-sound : ∀ {A B : Set} (P : A → B → Bool) xs ys →
    allZip P xs ys ≡ True →
    ∀ i x y → nthMaybe i xs ≡ Just x → nthMaybe i ys ≡ Just y → P x y ≡ True
  allZip-sound P (x ∷ xs) (y ∷ ys) eq zero _ _ refl refl = and-left eq
  allZip-sound P (_ ∷ xs) (_ ∷ ys) eq (suc i) x' y' eqX eqY =
    allZip-sound P xs ys (and-right eq) i x' y' eqX eqY

------------------------------------------------------------------------
-- 3. Decidable consistency checkers & mechanized soundness theorems

checkEnvAligned : QuoteEnv → UnquoteEnv → Bool
checkEnvAligned qEnv uEnv =
  allIndexed (λ i nm → isJustEqNat (lookupQName nm (qeDefs qEnv)) i) zero (ueDefs uEnv)
  &&
  allIndexed (λ d nm → isNothing (lookupQName nm (qeDefs qEnv))
                    && isJustEqNat (lookupQName nm (qeDatas qEnv)) d) zero (ueDatas uEnv)
  &&
  allIndexed2 (λ d c nm → isJustEqPair (lookupQName nm (qeCons qEnv)) d c) zero (ueCons uEnv)
  &&
  allIndexed (λ r nm → isNothing (lookupQName nm (qeDefs qEnv))
                    && isNothing (lookupQName nm (qeDatas qEnv))
                    && isJustEqNat (lookupQName nm (qeRecs qEnv)) r) zero (ueRecs uEnv)
  &&
  allIndexed (λ r nm → isNothing (lookupQName nm (qeCons qEnv))
                    && isJustEqNat (lookupQName nm (qeRecCons qEnv)) r) zero (ueRecCons uEnv)
  &&
  allIndexed2 (λ r j nm → isNothing (lookupQName nm (qeDefs qEnv))
                       && isNothing (lookupQName nm (qeDatas qEnv))
                       && isNothing (lookupQName nm (qeRecs qEnv))
                       && isJustEqPair (lookupQName nm (qeProjs qEnv)) r j) zero (ueProjs uEnv)

checkEnvAligned-sound : ∀ qEnv uEnv → checkEnvAligned qEnv uEnv ≡ True → EnvAligned qEnv uEnv
checkEnvAligned-sound qEnv uEnv eq =
  let (c1 , r1) = and-split eq
      (c2 , r2) = and-split r1
      (c3 , r3) = and-split r2
      (c4 , r4) = and-split r3
      (c5 , c6) = and-split r4
  in envAligned
       (λ i nm h → isJustEqNat-sound (allIndexed-sound _ zero (ueDefs uEnv) c1 i nm h))
       (λ d nm h →
         let (p1 , p2) = and-split (allIndexed-sound _ zero (ueDatas uEnv) c2 d nm h)
         in isNothing-sound p1 , isJustEqNat-sound p2)
       (λ d c nm h → isJustEqPair-sound (allIndexed2-sound (λ d' c' nm' → isJustEqPair (lookupQName nm' (qeCons qEnv)) d' c') (ueCons uEnv) c3 d c nm h))
       (λ r nm h →
         let (p1 , q1) = and-split (allIndexed-sound _ zero (ueRecs uEnv) c4 r nm h)
             (p2 , p3) = and-split q1
         in isNothing-sound p1 , (isNothing-sound p2 , isJustEqNat-sound p3))
       (λ r nm h →
         let (p1 , p2) = and-split (allIndexed-sound _ zero (ueRecCons uEnv) c5 r nm h)
         in isNothing-sound p1 , isJustEqNat-sound p2)
       (λ r j nm h →
         let (p1 , q1) = and-split (allIndexed2-sound (λ r' j' nm' → isNothing (lookupQName nm' (qeDefs qEnv)) && isNothing (lookupQName nm' (qeDatas qEnv)) && isNothing (lookupQName nm' (qeRecs qEnv)) && isJustEqPair (lookupQName nm' (qeProjs qEnv)) r' j') (ueProjs uEnv) c6 r j nm h)
             (p2 , q2) = and-split q1
             (p3 , p4) = and-split q2
         in isNothing-sound p1 , (isNothing-sound p2 , (isNothing-sound p3 , isJustEqPair-sound p4)))

checkVisAligned : (Nat → Nat) → UnquoteEnv → VisEnv → Bool
checkVisAligned pc uEnv vEnv =
  (listLen (veDefs vEnv) == listLen (ueDefs uEnv))
  &&
  (listLen (veDataPars vEnv) == listLen (ueDatas uEnv))
  &&
  (listLen (veDataIxs vEnv) == listLen (ueDatas uEnv))
  &&
  allIndexed (λ d pvs → listLen pvs == pc d) zero (veDataPars vEnv)
  &&
  allZip (λ cs fcs → listLen fcs == listLen cs) (ueCons uEnv) (veCons vEnv)
  &&
  (listLen (veRecPars vEnv) == listLen (ueRecs uEnv))
  &&
  (listLen (veRecCons vEnv) == listLen (ueRecCons uEnv))

checkVisAligned-sound : ∀ pc uEnv vEnv → checkVisAligned pc uEnv vEnv ≡ True → VisAligned pc uEnv vEnv
checkVisAligned-sound pc uEnv vEnv eq =
  let (c1 , r1) = and-split eq
      (c2 , r2) = and-split r1
      (c3 , r3) = and-split r2
      (c4 , r4) = and-split r3
      (c5 , r5) = and-split r4
      (c6 , c7) = and-split r5
  in visAligned
       (eqNat-sound _ _ c1)
       (eqNat-sound _ _ c2)
       (eqNat-sound _ _ c3)
       (λ d pvs h → eqNat-sound _ _ (allIndexed-sound _ zero (veDataPars vEnv) c4 d pvs h))
       (allZip-len _ (ueCons uEnv) (veCons vEnv) c5)
       (λ d cs fcs h1 h2 → eqNat-sound _ _ (allZip-sound _ (ueCons uEnv) (veCons vEnv) c5 d cs fcs h1 h2))
       (eqNat-sound _ _ c6)
       (eqNat-sound _ _ c7)

checkMetadataConsistent : (Nat → Nat) → QuoteEnv → UnquoteEnv → VisEnv → Bool
checkMetadataConsistent pc qEnv uEnv vEnv =
  checkEnvAligned qEnv uEnv && checkVisAligned pc uEnv vEnv

checkMetadataConsistent-sound :
  ∀ pc qEnv uEnv vEnv →
  checkMetadataConsistent pc qEnv uEnv vEnv ≡ True →
  EnvAligned qEnv uEnv × VisAligned pc uEnv vEnv
checkMetadataConsistent-sound pc qEnv uEnv vEnv eq =
  let (e1 , e2) = and-split eq
  in checkEnvAligned-sound qEnv uEnv e1 , checkVisAligned-sound pc uEnv vEnv e2

------------------------------------------------------------------------
-- 4. Automatic metadata consistency checking on discovered `Program`s

programParamCount : Program → Nat → Nat
programParamCount p d with nthMaybe d (rawDatas (dependencies p))
... | Just dt = listLen (rawDataPars dt)
... | Nothing = zero

checkProgramMetadata : Program → Bool
checkProgramMetadata p =
  checkMetadataConsistent (programParamCount p) (forward p) (backward p) (visibilities p)

checkProgramMetadata-sound :
  ∀ p → checkProgramMetadata p ≡ True →
  EnvAligned (forward p) (backward p) × VisAligned (programParamCount p) (backward p) (visibilities p)
checkProgramMetadata-sound p =
  checkMetadataConsistent-sound (programParamCount p) (forward p) (backward p) (visibilities p)
