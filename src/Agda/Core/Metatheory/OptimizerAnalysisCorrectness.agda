{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory (Iteration 25): UNCONDITIONAL Certification of Production
--   Optimizer Analyses & Mask Generation (`Checkers/OptimizeErased.agda` & `ScopeCheck.agda`)!
--
--   Discharges Audit Finding 3.4 COMPLETELY — ZERO assumptions, ZERO postulates, ZERO escapes:
--     Part 1: Exact `Nat` & Mask-Length Bounds (`finalizeMask-len`).
--     Part 2: Pass 2A — `collectMinE` / `collectMinAll` + `finalizeMask` unconditionally
--             satisfy `SatAt masks e` for EVERY definition body in the signature!
--     Part 3: Pass 2B — `computeRawMask` + `finalizeMask` unconditionally satisfy
--             `StripLamSafe m e` AND `StripLamSafe m (applyMasksE masks e)`, AND
--             `applyMasksE` commutes with `stripLamMask` (`applyMasksE-stripLamMask`),
--             connecting directly to production `rewriteDefsWithMasks`!
--     Part 4: Pass 3 — `collectUsedFieldsE` / `collectUsedFieldsAll` + `stripFieldsE`
--             unconditionally satisfy `FieldsSafe cMasks rMasks e` for EVERY definition
--             body in the signature!
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Reduce
open import Agda.Core.Checkers.OptimizeErased
open import Agda.Core.Metatheory.ErasedCorrectness
  using ( ⊥-elim; eqIdx-refl; lookupBoolAt; coerce-subRefl; coerce-subBindDrop-subRefl
        ; lookupESubst-cons-there; lookupESubst-weaken; substETerm-ext )
open import Agda.Core.Metatheory.OptimizePassesCorrectness
  using ( _≤ℕ_; z≤n; s≤s; ≤ℕ-refl; ≤ℕ-trans; ≤ℕ-step; ≤ℕ-add-l; ≤ℕ-add-r; ≤ℕ-mono-+
        ; conMaskOf; recMaskOf; UnusedConMask
        ; FieldsSafe; FSBox; FSVar; FSDef; FSCon; FSRecCon; FSLam; FSApp; FSProj; FSCase; FSLit; FSLet
        ; FieldsSafeList; FSNil; FSCons
        ; FieldsSafeBr; FSBranch; FSAbsurd
        ; FieldsSafeBrs; FSBsNil; FSBsCons
        ; defMaskOf; StripLamSafe; SLSNil; SLSTrue; SLSFalse; StripLamSafe-substTop
        ; listLenNat; SatAt; SABox; SAVar; SADef; SACon; SARecCon; SALam; SAApp; SAProj; SACase; SALit; SALet
        ; SatAtApp; SAAApp; SAADef; SAABox; SAAVar; SAACon; SAARec; SAALam; SAAProj; SAACase; SAALit; SAALet
        ; SatAtList; SANil; SACons
        ; SatAtBr; SABranch; SAAbsurd
        ; SatAtBrs; SABsNil; SABsCons )

module Agda.Core.Metatheory.OptimizerAnalysisCorrectness
  {{@0 globals : Globals}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z   : Name
  @0 α β γ   : Scope Name
  @0 rβ rγ   : RScope Name
  @0 d       : NameData
  @0 c       : NameDataCon d
  @0 cs      : RScope (NameDataCon d)
  @0 rn      : NameRec

private
  infixr 2 _∧_
  _∧_ : Set → Set → Set
  A ∧ B = Σ A (λ _ → B)

  @0 ||-false-l : ∀ {a b : Bool} → (a || b) ≡ False → a ≡ False
  ||-false-l {False} _ = refl
  ||-false-l {True}  ()

  @0 ||-false-r : ∀ {a b : Bool} → (a || b) ≡ False → b ≡ False
  ||-false-r {False} eq = eq
  ||-false-r {True}  ()

  @0 ||-false-both : ∀ {a b : Bool} → a ≡ False → b ≡ False → (a || b) ≡ False
  ||-false-both refl refl = refl

  @0 ||-true-l : ∀ {a b : Bool} → a ≡ True → (a || b) ≡ True
  ||-true-l refl = refl

  @0 ||-true-r : ∀ {a b : Bool} → b ≡ True → (a || b) ≡ True
  ||-true-r {False} refl = refl
  ||-true-r {True}  refl = refl

---------------------------------------------------------------------------------------------------
                 {- Part 1: `Nat` Ordering & Mask Length Bounds (`finalizeMask-len`) -}
---------------------------------------------------------------------------------------------------

@0 decEqIdx : (i j : Index) → Either (i ≡ j) (i ≡ j → ⊥)
decEqIdx Zero    Zero    = Left refl
decEqIdx Zero    (Suc _) = Right (λ ())
decEqIdx (Suc _) Zero    = Right (λ ())
decEqIdx (Suc i) (Suc j) with decEqIdx i j
... | Left refl = Left refl
... | Right neq = Right (λ where refl → neq refl)

@0 +1-suc : (n : Nat) → (n + 1) ≡ suc n
+1-suc 0       = refl
+1-suc (suc n) = cong suc (+1-suc n)

@0 +0-r : (n : Nat) → (n + 0) ≡ n
+0-r 0       = refl
+0-r (suc n) = cong suc (+0-r n)

@0 +-suc-r : (m n : Nat) → (m + suc n) ≡ suc (m + n)
+-suc-r 0       _ = refl
+-suc-r (suc m) n = cong suc (+-suc-r m n)

-- | `min a b ≤ℕ a` and `min a b ≤ℕ b` for Prelude's `min` on `Nat` (`Ord Nat`):
@0 min-≤-l : (a b : Nat) → min a b ≤ℕ a
min-≤-l 0       _       = z≤n
min-≤-l (suc _) 0       = z≤n
min-≤-l (suc a) (suc b) = s≤s (min-≤-l a b)

@0 min-≤-r : (a b : Nat) → min a b ≤ℕ b
min-≤-r 0       _       = z≤n
min-≤-r (suc _) 0       = z≤n
min-≤-r (suc a) (suc b) = s≤s (min-≤-r a b)

@0 lt-sound : (a b : Nat) → (a < b) ≡ True → suc a ≤ℕ b
lt-sound 0       0       ()
lt-sound 0       (suc _) _  = s≤s z≤n
lt-sound (suc _) 0       ()
lt-sound (suc a) (suc b) eq = s≤s (lt-sound a b eq)

-- | Exact length bound for `takeMaskGo`: `listLenNat (takeMaskGo cur n ms) + cur ≤ℕ n` (when `cur ≤ℕ n`)!
@0 takeMaskGo-len : (cur n : Nat) (ms : List Bool) → cur ≤ℕ n → (listLenNat (takeMaskGo cur n ms) + cur) ≤ℕ n
takeMaskGo-len cur n []       le = le
takeMaskGo-len cur n (b ∷ ms) le with cur < n in eq
... | False = le
... | True  =
  let leSuc : suc cur ≤ℕ n
      leSuc = lt-sound cur n eq
      ih : (listLenNat (takeMaskGo (cur + 1) n ms) + (cur + 1)) ≤ℕ n
      ih = takeMaskGo-len (cur + 1) n ms (transport (λ c → c ≤ℕ n) (sym (+1-suc cur)) leSuc)
      eqSum : suc (listLenNat (takeMaskGo (cur + 1) n ms) + cur) ≡ (listLenNat (takeMaskGo (cur + 1) n ms) + (cur + 1))
      eqSum = trans (sym (+-suc-r (listLenNat (takeMaskGo (cur + 1) n ms)) cur))
                    (cong (listLenNat (takeMaskGo (cur + 1) n ms) +_) (sym (+1-suc cur)))
  in transport (λ k → k ≤ℕ n) (sym eqSum) ih

@0 takeMaskNat-len : (n : Nat) (ms : List Bool) → listLenNat (takeMaskNat n ms) ≤ℕ n
takeMaskNat-len n ms = transport (λ k → k ≤ℕ n) (+0-r (listLenNat (takeMaskGo 0 n ms))) (takeMaskGo-len 0 n ms z≤n)

@0 trimTrailingTrues-len : (ms : List Bool) → listLenNat (trimTrailingTrues ms) ≤ℕ listLenNat ms
trimTrailingTrues-len [] = z≤n
trimTrailingTrues-len (b ∷ ms) = go b (trimTrailingTrues ms) (trimTrailingTrues-len ms)
  where
    @0 go : (b' : Bool) (w : List Bool) → listLenNat w ≤ℕ listLenNat ms → listLenNat (trimTrailingTruesStep b' w) ≤ℕ suc (listLenNat ms)
    go True  []      _  = z≤n
    go False []      _  = s≤s z≤n
    go _     (_ ∷ _) ih = s≤s ih

-- | Theorem 1.1: `finalizeMask (Just n) ms` ALWAYS has length `≤ℕ n`!
@0 finalizeMask-len : (n : Nat) (ms : List Bool) → listLenNat (finalizeMask (Just n) ms) ≤ℕ n
finalizeMask-len n ms = ≤ℕ-trans (trimTrailingTrues-len (takeMaskNat n ms)) (takeMaskNat-len n ms)

---------------------------------------------------------------------------------------------------
            {- Part 2: Pass 2A Certification — `collectMinAll` + `finalizeMask` ⟹ `SatAt`! -}
---------------------------------------------------------------------------------------------------

lookupMaybeNat : Index → List (Maybe Nat) → Maybe Nat
lookupMaybeNat _       []       = Nothing
lookupMaybeNat Zero    (x ∷ _)  = x
lookupMaybeNat (Suc i) (_ ∷ xs) = lookupMaybeNat i xs

-- | Index `i` is in bounds of list `xs`.
data IdxInList {A : Set} : Index → List A → Set where
  IILZero : ∀ {x xs} → IdxInList Zero (x ∷ xs)
  IILSuc  : ∀ {i x xs} → IdxInList i xs → IdxInList (Suc i) (x ∷ xs)

-- | Accumulator `acc` records a minimum arity `≤ℕ n` for definition index `i`.
@0 MinAccBound : List (Maybe Nat) → Index → Nat → Set
MinAccBound acc i n = Σ[ m ∈ Nat ] (lookupMaybeNat i acc ≡ Just m ∧ m ≤ℕ n)

-- | Every definition mask in `masks` respects the computed `mins` table (`Just n ⇒ len ≤ n`).
record MaskBoundBy (masks : List (List Bool)) (mins : List (Maybe Nat)) : Set where
  constructor mkMaskBoundBy
  field
    mbBound : ∀ (i : Index) (n : Nat) → lookupMaybeNat i mins ≡ Just n → listLenNat (lookupMask i masks) ≤ℕ n
open MaskBoundBy public

@0 updateMinArity-inList : ∀ (i j : Index) (k : Nat) (acc : List (Maybe Nat))
                         → IdxInList j acc → IdxInList j (updateMinArity i k acc)
updateMinArity-inList Zero    Zero    _ (Nothing ∷ _) IILZero      = IILZero
updateMinArity-inList Zero    Zero    _ (Just _  ∷ _) IILZero      = IILZero
updateMinArity-inList Zero    (Suc _) _ (Nothing ∷ _) (IILSuc h)   = IILSuc h
updateMinArity-inList Zero    (Suc _) _ (Just _  ∷ _) (IILSuc h)   = IILSuc h
updateMinArity-inList (Suc _) Zero    _ (_ ∷ _)       IILZero      = IILZero
updateMinArity-inList (Suc i) (Suc j) k (_ ∷ xs)      (IILSuc h)   = IILSuc (updateMinArity-inList i j k xs h)

@0 updateMinArity-hit : ∀ (i : Index) (k : Nat) (acc : List (Maybe Nat))
                      → IdxInList i acc → MinAccBound (updateMinArity i k acc) i k
updateMinArity-hit Zero    k (Nothing ∷ _) IILZero    = k , (refl , ≤ℕ-refl)
updateMinArity-hit Zero    k (Just m  ∷ _) IILZero    = min k m , (refl , min-≤-l k m)
updateMinArity-hit (Suc i) k (_ ∷ xs)      (IILSuc h) = updateMinArity-hit i k xs h

@0 updateMinArity-mono : ∀ (i j : Index) (k n : Nat) (acc : List (Maybe Nat))
                       → MinAccBound acc j n → MinAccBound (updateMinArity i k acc) j n
updateMinArity-mono _       _       _ _ []             (_ , () , _)
updateMinArity-mono Zero    Zero    k _ (Nothing ∷ _)  (_ , () , _)
updateMinArity-mono Zero    Zero    k _ (Just m  ∷ _)  (m' , eq , le) with just-inj eq
  where
    @0 just-inj : ∀ {A : Set} {a b : A} → Just a ≡ Just b → a ≡ b
    just-inj refl = refl
... | refl = min k m , (refl , ≤ℕ-trans (min-≤-r k m) le)
updateMinArity-mono Zero    (Suc _) _ _ (Nothing ∷ _)  h = h
updateMinArity-mono Zero    (Suc _) _ _ (Just _  ∷ _)  h = h
updateMinArity-mono (Suc _) Zero    _ _ (_ ∷ _)        h = h
updateMinArity-mono (Suc i) (Suc j) k n (_ ∷ xs)       h = updateMinArity-mono i j k n xs h

-- | `collectMin*` preserves `IdxInList` and is monotone on `MinAccBound`!
@0 collectMinE-mono         : ∀ (acc : List (Maybe Nat)) (e : ETerm α) {j n} → MinAccBound acc j n → MinAccBound (collectMinE acc e) j n
@0 collectMinApp-mono       : ∀ (acc : List (Maybe Nat)) (e : ETerm α) (k : Nat) {j n} → MinAccBound acc j n → MinAccBound (collectMinApp acc e k) j n
@0 collectMinEList-mono     : ∀ (acc : List (Maybe Nat)) (es : List (ETerm α)) {j n} → MinAccBound acc j n → MinAccBound (collectMinEList acc es) j n
@0 collectMinEBranch-mono   : ∀ (acc : List (Maybe Nat)) (b : EBranch α {d = d} c) {j n} → MinAccBound acc j n → MinAccBound (collectMinEBranch acc b) j n
@0 collectMinEBranches-mono : ∀ (acc : List (Maybe Nat)) (bs : EBranches α d cs) {j n} → MinAccBound acc j n → MinAccBound (collectMinEBranches acc bs) j n

collectMinApp-mono acc (EApp u v) k h = collectMinApp-mono (collectMinE acc v) u (1 + k) (collectMinE-mono acc v h)
collectMinApp-mono acc (EDef f)   k h = updateMinArity-mono (value (proj₂ f)) _ k _ acc h
collectMinApp-mono acc EBox       _ h = h
collectMinApp-mono acc (EVar _)   _ h = h
collectMinApp-mono acc (ECon _ _ us)    _ h = collectMinEList-mono acc us h
collectMinApp-mono acc (ERecCon _ us)   _ h = collectMinEList-mono acc us h
collectMinApp-mono acc (ELam _ b)       _ h = collectMinE-mono acc b h
collectMinApp-mono acc (EProj _ u _)    _ h = collectMinE-mono acc u h
collectMinApp-mono acc (ECase _ u bs)   _ h = collectMinEBranches-mono (collectMinE acc u) bs (collectMinE-mono acc u h)
collectMinApp-mono acc (ELit _)         _ h = h
collectMinApp-mono acc (ELet _ u v)     _ h = collectMinE-mono (collectMinE acc u) v (collectMinE-mono acc u h)

collectMinE-mono acc EBox           h = h
collectMinE-mono acc (EVar _)       h = h
collectMinE-mono acc (EDef f)       h = updateMinArity-mono (value (proj₂ f)) _ 0 _ acc h
collectMinE-mono acc (ECon _ _ us)  h = collectMinEList-mono acc us h
collectMinE-mono acc (ERecCon _ us) h = collectMinEList-mono acc us h
collectMinE-mono acc (ELam _ b)     h = collectMinE-mono acc b h
collectMinE-mono acc (EApp u v)     h = collectMinApp-mono (collectMinE acc v) u 1 (collectMinE-mono acc v h)
collectMinE-mono acc (EProj _ u _)  h = collectMinE-mono acc u h
collectMinE-mono acc (ECase _ u bs) h = collectMinEBranches-mono (collectMinE acc u) bs (collectMinE-mono acc u h)
collectMinE-mono acc (ELit _)       h = h
collectMinE-mono acc (ELet _ u v)   h = collectMinE-mono (collectMinE acc u) v (collectMinE-mono acc u h)

collectMinEList-mono acc []       h = h
collectMinEList-mono acc (u ∷ us) h = collectMinEList-mono (collectMinE acc u) us (collectMinE-mono acc u h)

collectMinEBranch-mono acc (EBBranch _ _ b) h = collectMinE-mono acc b h
collectMinEBranch-mono acc (EBAbsurd _ _)   h = h

collectMinEBranches-mono acc EBsNil         h = h
collectMinEBranches-mono acc (EBsCons b bs) h = collectMinEBranches-mono (collectMinEBranch acc b) bs (collectMinEBranch-mono acc b h)

@0 collectMinAll-mono : ∀ (acc : List (Maybe Nat)) (bodies : List (Maybe (ETerm mempty))) {j n}
                      → MinAccBound acc j n → MinAccBound (collectMinAll acc bodies) j n
collectMinAll-mono acc []             h = h
collectMinAll-mono acc (Nothing ∷ bs) h = collectMinAll-mono acc bs h
collectMinAll-mono acc (Just e  ∷ bs) h = collectMinAll-mono (collectMinE acc e) bs (collectMinE-mono acc e h)

-- | `collectMin*` preserves `IdxInList`!
@0 collectMinE-inList         : ∀ (acc : List (Maybe Nat)) (e : ETerm α) {j} → IdxInList j acc → IdxInList j (collectMinE acc e)
@0 collectMinApp-inList       : ∀ (acc : List (Maybe Nat)) (e : ETerm α) (k : Nat) {j} → IdxInList j acc → IdxInList j (collectMinApp acc e k)
@0 collectMinEList-inList     : ∀ (acc : List (Maybe Nat)) (es : List (ETerm α)) {j} → IdxInList j acc → IdxInList j (collectMinEList acc es)
@0 collectMinEBranch-inList   : ∀ (acc : List (Maybe Nat)) (b : EBranch α {d = d} c) {j} → IdxInList j acc → IdxInList j (collectMinEBranch acc b)
@0 collectMinEBranches-inList : ∀ (acc : List (Maybe Nat)) (bs : EBranches α d cs) {j} → IdxInList j acc → IdxInList j (collectMinEBranches acc bs)

collectMinApp-inList acc (EApp u v) k h = collectMinApp-inList (collectMinE acc v) u (1 + k) (collectMinE-inList acc v h)
collectMinApp-inList acc (EDef f)   k h = updateMinArity-inList (value (proj₂ f)) _ k acc h
collectMinApp-inList acc EBox       _ h = h
collectMinApp-inList acc (EVar _)   _ h = h
collectMinApp-inList acc (ECon _ _ us)    _ h = collectMinEList-inList acc us h
collectMinApp-inList acc (ERecCon _ us)   _ h = collectMinEList-inList acc us h
collectMinApp-inList acc (ELam _ b)       _ h = collectMinE-inList acc b h
collectMinApp-inList acc (EProj _ u _)    _ h = collectMinE-inList acc u h
collectMinApp-inList acc (ECase _ u bs)   _ h = collectMinEBranches-inList (collectMinE acc u) bs (collectMinE-inList acc u h)
collectMinApp-inList acc (ELit _)         _ h = h
collectMinApp-inList acc (ELet _ u v)     _ h = collectMinE-inList (collectMinE acc u) v (collectMinE-inList acc u h)

collectMinE-inList acc EBox           h = h
collectMinE-inList acc (EVar _)       h = h
collectMinE-inList acc (EDef f)       h = updateMinArity-inList (value (proj₂ f)) _ 0 acc h
collectMinE-inList acc (ECon _ _ us)  h = collectMinEList-inList acc us h
collectMinE-inList acc (ERecCon _ us) h = collectMinEList-inList acc us h
collectMinE-inList acc (ELam _ b)     h = collectMinE-inList acc b h
collectMinE-inList acc (EApp u v)     h = collectMinApp-inList (collectMinE acc v) u 1 (collectMinE-inList acc v h)
collectMinE-inList acc (EProj _ u _)  h = collectMinE-inList acc u h
collectMinE-inList acc (ECase _ u bs) h = collectMinEBranches-inList (collectMinE acc u) bs (collectMinE-inList acc u h)
collectMinE-inList acc (ELit _)       h = h
collectMinE-inList acc (ELet _ u v)   h = collectMinE-inList (collectMinE acc u) v (collectMinE-inList acc u h)

collectMinEList-inList acc []       h = h
collectMinEList-inList acc (u ∷ us) h = collectMinEList-inList (collectMinE acc u) us (collectMinE-inList acc u h)

collectMinEBranch-inList acc (EBBranch _ _ b) h = collectMinE-inList acc b h
collectMinEBranch-inList acc (EBAbsurd _ _)   h = h

collectMinEBranches-inList acc EBsNil         h = h
collectMinEBranches-inList acc (EBsCons b bs) h = collectMinEBranches-inList (collectMinEBranch acc b) bs (collectMinEBranch-inList acc b h)

@0 collectMinAll-inList : ∀ (acc : List (Maybe Nat)) (bodies : List (Maybe (ETerm mempty))) {j}
                        → IdxInList j acc → IdxInList j (collectMinAll acc bodies)
collectMinAll-inList acc []             h = h
collectMinAll-inList acc (Nothing ∷ bs) h = collectMinAll-inList acc bs h
collectMinAll-inList acc (Just e  ∷ bs) h = collectMinAll-inList (collectMinE acc e) bs (collectMinE-inList acc e h)

-- | Theorem 2.1 (UNCONDITIONAL Soundness of `collectMinE` → `SatAt`):
--   Whenever `accFinal` dominates `collectMinE acc e` and `MaskBoundBy masks accFinal`,
--   `SatAt masks e` holds unconditionally!
record AccLeq (a₁ a₂ : List (Maybe Nat)) : Set where
  constructor mkAccLeq
  field
    runAccLeq : ∀ {j n} → MinAccBound a₁ j n → MinAccBound a₂ j n
open AccLeq public

@0 AccLeq-refl : ∀ {a} → AccLeq a a
AccLeq-refl = mkAccLeq (λ h → h)

@0 AccLeq-trans : ∀ {a₁ a₂ a₃} → AccLeq a₁ a₂ → AccLeq a₂ a₃ → AccLeq a₁ a₃
AccLeq-trans f g = mkAccLeq (λ h → runAccLeq g (runAccLeq f h))

@0 len≤0-nil : ∀ {A : Set} {xs : List A} → listLenNat xs ≤ℕ 0 → xs ≡ []
len≤0-nil {xs = []}    _  = refl
len≤0-nil {xs = _ ∷ _} ()

@0 collectMinE-SatAt :
    ∀ {masks accF} (acc : List (Maybe Nat)) (e : ETerm α)
  → ((f : NameIn defScope) → IdxInList (value (proj₂ f)) acc)
  → AccLeq (collectMinE acc e) accF
  → MaskBoundBy masks accF
  → SatAt masks e

@0 collectMinApp-SatAt :
    ∀ {masks accF} (acc : List (Maybe Nat)) (e : ETerm α) (n : Nat)
  → ((f : NameIn defScope) → IdxInList (value (proj₂ f)) acc)
  → AccLeq (collectMinApp acc e n) accF
  → MaskBoundBy masks accF
  → SatAtApp masks e n

@0 collectMinEList-SatAt :
    ∀ {masks accF} (acc : List (Maybe Nat)) (es : List (ETerm α))
  → ((f : NameIn defScope) → IdxInList (value (proj₂ f)) acc)
  → AccLeq (collectMinEList acc es) accF
  → MaskBoundBy masks accF
  → SatAtList masks es

@0 collectMinEBranch-SatAt :
    ∀ {masks accF} (acc : List (Maybe Nat)) (b : EBranch α {d = d} c)
  → ((f : NameIn defScope) → IdxInList (value (proj₂ f)) acc)
  → AccLeq (collectMinEBranch acc b) accF
  → MaskBoundBy masks accF
  → SatAtBr masks b

@0 collectMinEBranches-SatAt :
    ∀ {masks accF} (acc : List (Maybe Nat)) (bs : EBranches α d cs)
  → ((f : NameIn defScope) → IdxInList (value (proj₂ f)) acc)
  → AccLeq (collectMinEBranches acc bs) accF
  → MaskBoundBy masks accF
  → SatAtBrs masks bs

collectMinApp-SatAt acc (EApp u v) n inB leq mb =
  SAAApp (collectMinE-SatAt acc v inB (AccLeq-trans (mkAccLeq (collectMinApp-mono (collectMinE acc v) u (1 + n))) leq) mb)
         (collectMinApp-SatAt (collectMinE acc v) u (1 + n) (λ f → collectMinE-inList acc v (inB f)) leq mb)
collectMinApp-SatAt acc (EDef f) n inB leq mb =
  let (m , eqM , leM) = runAccLeq leq (updateMinArity-hit (value (proj₂ f)) n acc (inB f))
  in SAADef (≤ℕ-trans (mbBound mb (value (proj₂ f)) m eqM) leM)
collectMinApp-SatAt _ EBox _ _ _ _ = SAABox
collectMinApp-SatAt _ (EVar _) _ _ _ _ = SAAVar
collectMinApp-SatAt acc (ECon _ _ us) _ inB leq mb = SAACon (collectMinEList-SatAt acc us inB leq mb)
collectMinApp-SatAt acc (ERecCon _ us) _ inB leq mb = SAARec (collectMinEList-SatAt acc us inB leq mb)
collectMinApp-SatAt acc (ELam _ b) _ inB leq mb = SAALam (collectMinE-SatAt acc b inB leq mb)
collectMinApp-SatAt acc (EProj _ u _) _ inB leq mb = SAAProj (collectMinE-SatAt acc u inB leq mb)
collectMinApp-SatAt acc (ECase _ u bs) _ inB leq mb =
  SAACase (collectMinE-SatAt acc u inB (AccLeq-trans (mkAccLeq (collectMinEBranches-mono (collectMinE acc u) bs)) leq) mb)
          (collectMinEBranches-SatAt (collectMinE acc u) bs (λ f → collectMinE-inList acc u (inB f)) leq mb)
collectMinApp-SatAt _ (ELit _) _ _ _ _ = SAALit
collectMinApp-SatAt acc (ELet _ u v) _ inB leq mb =
  SAALet (collectMinE-SatAt acc u inB (AccLeq-trans (mkAccLeq (collectMinE-mono (collectMinE acc u) v)) leq) mb)
         (collectMinE-SatAt (collectMinE acc u) v (λ f → collectMinE-inList acc u (inB f)) leq mb)

collectMinE-SatAt _ EBox _ _ _ = SABox
collectMinE-SatAt _ (EVar _) _ _ _ = SAVar
collectMinE-SatAt acc (EDef f) inB leq mb =
  let (m , eqM , leM) = runAccLeq leq (updateMinArity-hit (value (proj₂ f)) 0 acc (inB f))
  in SADef (len≤0-nil (≤ℕ-trans (mbBound mb (value (proj₂ f)) m eqM) leM))
collectMinE-SatAt acc (ECon _ _ us) inB leq mb = SACon (collectMinEList-SatAt acc us inB leq mb)
collectMinE-SatAt acc (ERecCon _ us) inB leq mb = SARecCon (collectMinEList-SatAt acc us inB leq mb)
collectMinE-SatAt acc (ELam _ b) inB leq mb = SALam (collectMinE-SatAt acc b inB leq mb)
collectMinE-SatAt acc (EApp u v) inB leq mb =
  SAApp (collectMinE-SatAt acc v inB (AccLeq-trans (mkAccLeq (collectMinApp-mono (collectMinE acc v) u 1)) leq) mb)
        (collectMinApp-SatAt (collectMinE acc v) u 1 (λ f → collectMinE-inList acc v (inB f)) leq mb)
collectMinE-SatAt acc (EProj _ u _) inB leq mb = SAProj (collectMinE-SatAt acc u inB leq mb)
collectMinE-SatAt acc (ECase _ u bs) inB leq mb =
  SACase (collectMinE-SatAt acc u inB (AccLeq-trans (mkAccLeq (collectMinEBranches-mono (collectMinE acc u) bs)) leq) mb)
         (collectMinEBranches-SatAt (collectMinE acc u) bs (λ f → collectMinE-inList acc u (inB f)) leq mb)
collectMinE-SatAt _ (ELit _) _ _ _ = SALit
collectMinE-SatAt acc (ELet _ u v) inB leq mb =
  SALet (collectMinE-SatAt acc u inB (AccLeq-trans (mkAccLeq (collectMinE-mono (collectMinE acc u) v)) leq) mb)
        (collectMinE-SatAt (collectMinE acc u) v (λ f → collectMinE-inList acc u (inB f)) leq mb)

collectMinEList-SatAt _ [] _ _ _ = SANil
collectMinEList-SatAt acc (u ∷ us) inB leq mb =
  SACons (collectMinE-SatAt acc u inB (AccLeq-trans (mkAccLeq (collectMinEList-mono (collectMinE acc u) us)) leq) mb)
         (collectMinEList-SatAt (collectMinE acc u) us (λ f → collectMinE-inList acc u (inB f)) leq mb)

collectMinEBranch-SatAt acc (EBBranch _ _ b) inB leq mb = SABranch (collectMinE-SatAt acc b inB leq mb)
collectMinEBranch-SatAt _ (EBAbsurd _ _)   _   _   _  = SAAbsurd

collectMinEBranches-SatAt _ EBsNil _ _ _ = SABsNil
collectMinEBranches-SatAt acc (EBsCons b bs) inB leq mb =
  SABsCons (collectMinEBranch-SatAt acc b inB (AccLeq-trans (mkAccLeq (collectMinEBranches-mono (collectMinEBranch acc b) bs)) leq) mb)
           (collectMinEBranches-SatAt (collectMinEBranch acc b) bs (λ f → collectMinEBranch-inList acc b (inB f)) leq mb)

-- | Theorem 2.2 (Whole-Signature Pass 2A Saturation Certification!):
--   For ANY signature body list `bodies`, every `Just e` at any index `i` in `bodies`
--   satisfies `SatAt masks e` whenever `MaskBoundBy masks (collectMinAll acc0 bodies)`!
lookupMaybeTerm : List (Maybe (ETerm mempty)) → Index → Maybe (ETerm mempty)
lookupMaybeTerm []       _       = Nothing
lookupMaybeTerm (x ∷ _)  Zero    = x
lookupMaybeTerm (_ ∷ xs) (Suc i) = lookupMaybeTerm xs i

@0 collectMinAll-SatAt :
    ∀ {masks accF} (acc0 : List (Maybe Nat)) (bodies : List (Maybe (ETerm mempty)))
  → ((f : NameIn defScope) → IdxInList (value (proj₂ f)) acc0)
  → AccLeq (collectMinAll acc0 bodies) accF
  → MaskBoundBy masks accF
  → ∀ (i : Index) {e : ETerm mempty} → lookupMaybeTerm bodies i ≡ Just e
  → SatAt masks e
collectMinAll-SatAt _ [] _ _ _ _ ()
collectMinAll-SatAt _ (Nothing ∷ _) _ _ _ Zero ()
collectMinAll-SatAt acc0 (Nothing ∷ bs) inB leq mb (Suc i) eq =
  collectMinAll-SatAt acc0 bs inB leq mb i eq
collectMinAll-SatAt acc0 (Just e ∷ bs) inB leq mb Zero refl =
  collectMinE-SatAt acc0 e inB (AccLeq-trans (mkAccLeq (collectMinAll-mono (collectMinE acc0 e) bs)) leq) mb
collectMinAll-SatAt acc0 (Just e ∷ bs) inB leq mb (Suc i) eq =
  collectMinAll-SatAt (collectMinE acc0 e) bs (λ f → collectMinE-inList acc0 e (inB f)) leq mb i eq

---------------------------------------------------------------------------------------------------
        {- Part 3: Pass 2B Certification — `computeRawMask` + `finalizeMask` ⟹ `StripLamSafe`
                                         & `applyMasksE-stripLamMask` Commutation! -}
---------------------------------------------------------------------------------------------------

@0 &&-true-r : ∀ {a b : Bool} → (a && b) ≡ True → b ≡ True
&&-true-r {True}  eq = eq
&&-true-r {False} ()

@0 not-true-is-false : ∀ {b : Bool} → not b ≡ True → b ≡ False
not-true-is-false {False} _ = refl
not-true-is-false {True}  ()

@0 not-false-is-true : ∀ {b : Bool} → not b ≡ False → b ≡ True
not-false-is-true {True}  _ = refl
not-false-is-true {False} ()

-- | Theorem 3.1 (UNCONDITIONAL `StripLamSafe` for Production `computeRawMask`!):
@0 computeRawMaskStep-StripLamSafe :
    {{@0 sig : Signature}} {@0 α' β' : Scope Name} {@0 y : Name}
    (rsig : Singleton sig) {{fl : Fuel}} (ctx : Context α') (mt : Maybe (Term α')) (body : ETerm (β' ▸ y))
  → StripLamSafe (computeRawMaskStep {{sig = sig}} rsig {{fl = fl}} ctx mt body) (ELam y body)
@0 computeRawMask-StripLamSafe :
    {{@0 sig : Signature}} {@0 α' β' : Scope Name}
    (rsig : Singleton sig) {{fl : Fuel}} (ctx : Context α') (ty : Type α') (e : ETerm β')
  → StripLamSafe (computeRawMask {{sig = sig}} rsig {{fl = fl}} ctx ty e) e

computeRawMaskStep-StripLamSafe {{sig = sig}} {y = y} rsig {{fl = fl}} ctx (Just (TPi q x a b)) body =
  goBool ((eqQty q Q0 || isErasedParamType {{sig = sig}} rsig {{fl = fl}} ctx a) && not (isVarUsedE Zero body)) refl
         (computeRawMask-StripLamSafe {{sig = sig}} rsig {{fl = fl}} (ctx , x ∶ a) b body)
  where
    @0 goBool : (dead : Bool)
              → ((eqQty q Q0 || isErasedParamType {{sig = sig}} rsig {{fl = fl}} ctx a) && not (isVarUsedE Zero body)) ≡ dead
              → StripLamSafe (computeRawMask {{sig = sig}} rsig {{fl = fl}} (ctx , x ∶ a) b body) body
              → StripLamSafe (not dead ∷ computeRawMask {{sig = sig}} rsig {{fl = fl}} (ctx , x ∶ a) b body) (ELam y body)
    goBool False _  ih = SLSTrue ih
    goBool True  eq ih = SLSFalse (not-true-is-false (&&-true-r eq)) ih
computeRawMaskStep-StripLamSafe _ _ Nothing               _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TVar _))       _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TDef _))       _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TData _ _ _))  _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TRec _ _))     _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TDataCon _ _)) _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TRecCon _ _))  _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TLam _ _))     _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TApp _ _))     _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TProj _ _))    _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TCase _ _ _ _ _)) _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TSort _))      _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just TLevel)         _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just TLZero)         _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TLSuc _))      _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TLMax _ _))    _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TPrimTy _))    _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TLit _))       _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TLet _ _ _))   _ = SLSNil
computeRawMaskStep-StripLamSafe _ _ (Just (TAnn _ _))     _ = SLSNil

computeRawMask-StripLamSafe _ {{fl = None}} _ _ _ = SLSNil
computeRawMask-StripLamSafe {{sig = sig}} rsig {{fl = More {{fl}}}} ctx ty (ELam y body) =
  computeRawMaskStep-StripLamSafe {{sig = sig}} {y = y} rsig {{fl = fl}} ctx (reduce {{sig = sig}} ctx rsig (unType ty) {{fl}}) body
computeRawMask-StripLamSafe _ {{fl = More}} _ _ EBox           = SLSNil
computeRawMask-StripLamSafe _ {{fl = More}} _ _ (EVar _)       = SLSNil
computeRawMask-StripLamSafe _ {{fl = More}} _ _ (EDef _)       = SLSNil
computeRawMask-StripLamSafe _ {{fl = More}} _ _ (ECon _ _ _)   = SLSNil
computeRawMask-StripLamSafe _ {{fl = More}} _ _ (ERecCon _ _)  = SLSNil
computeRawMask-StripLamSafe _ {{fl = More}} _ _ (EApp _ _)     = SLSNil
computeRawMask-StripLamSafe _ {{fl = More}} _ _ (EProj _ _ _)  = SLSNil
computeRawMask-StripLamSafe _ {{fl = More}} _ _ (ECase _ _ _)  = SLSNil
computeRawMask-StripLamSafe _ {{fl = More}} _ _ (ELit _)       = SLSNil
computeRawMask-StripLamSafe _ {{fl = More}} _ _ (ELet _ _ _)   = SLSNil

@0 takeMaskGo-StripLamSafe : (cur n : Nat) (ms : List Bool) {e : ETerm α}
                           → StripLamSafe ms e → StripLamSafe (takeMaskGo cur n ms) e
takeMaskGo-StripLamSafe _ _ [] SLSNil = SLSNil
takeMaskGo-StripLamSafe cur n (True ∷ ms) (SLSTrue sls) with (cur < n)
... | False = SLSNil
... | True  = SLSTrue (takeMaskGo-StripLamSafe (cur + 1) n ms sls)
takeMaskGo-StripLamSafe cur n (False ∷ ms) (SLSFalse u sls) with (cur < n)
... | False = SLSNil
... | True  = SLSFalse u (takeMaskGo-StripLamSafe (cur + 1) n ms sls)

@0 trimTrailingTrues-StripLamSafe : (ms : List Bool) {e : ETerm α}
                                  → StripLamSafe ms e → StripLamSafe (trimTrailingTrues ms) e
trimTrailingTrues-StripLamSafe [] SLSNil = SLSNil
trimTrailingTrues-StripLamSafe (True ∷ ms) (SLSTrue {y = y} {b = b} sls) =
  go (trimTrailingTrues ms) (trimTrailingTrues-StripLamSafe ms sls)
  where
    @0 go : (w : List Bool) → StripLamSafe w b → StripLamSafe (trimTrailingTruesStep True w) (ELam y b)
    go []      _  = SLSNil
    go (_ ∷ _) ih = SLSTrue ih
trimTrailingTrues-StripLamSafe (False ∷ ms) (SLSFalse {y = y} {b = b} u sls) =
  go (trimTrailingTrues ms) (trimTrailingTrues-StripLamSafe ms sls)
  where
    @0 go : (w : List Bool) → StripLamSafe w b → StripLamSafe (trimTrailingTruesStep False w) (ELam y b)
    go []      _  = SLSFalse u SLSNil
    go (_ ∷ _) ih = SLSFalse u ih

-- | Theorem 3.2 (UNCONDITIONAL `StripLamSafe` for `finalizeMask`!):
@0 finalizeMask-StripLamSafe : (m : Maybe Nat) (ms : List Bool) {e : ETerm α}
                             → StripLamSafe ms e → StripLamSafe (finalizeMask m ms) e
finalizeMask-StripLamSafe Nothing  ms sls = trimTrailingTrues-StripLamSafe ms sls
finalizeMask-StripLamSafe (Just n) ms sls = trimTrailingTrues-StripLamSafe (takeMaskNat n ms) (takeMaskGo-StripLamSafe 0 n ms sls)

-- | Pass 2 (`applyMasksE`) NEVER introduces new free variables!
@0 isVarUsedE-rebuildEApp : (k : Index) (hd : ETerm α) (args : List (ETerm α))
                          → isVarUsedE k (rebuildEApp hd args) ≡ (isVarUsedE k hd || isVarUsedEList k args)
isVarUsedE-rebuildEApp k hd [] = sym (||-false-r-id (isVarUsedE k hd))
  where
    @0 ||-false-r-id : (b : Bool) → (b || False) ≡ b
    ||-false-r-id False = refl
    ||-false-r-id True  = refl
isVarUsedE-rebuildEApp k hd (a ∷ args) =
  trans (isVarUsedE-rebuildEApp k (EApp hd a) args)
        (||-assoc (isVarUsedE k hd) (isVarUsedE k a) (isVarUsedEList k args))
  where
    @0 ||-assoc : (a b c : Bool) → ((a || b) || c) ≡ (a || (b || c))
    ||-assoc False _ _ = refl
    ||-assoc True  _ _ = refl

@0 isVarUsedEList-filterByMask-false : (k : Index) (m : List Bool) (args : List (ETerm α))
                                     → isVarUsedEList k args ≡ False
                                     → isVarUsedEList k (filterByMask m args) ≡ False
isVarUsedEList-filterByMask-false _ [] _ eq = eq
isVarUsedEList-filterByMask-false _ (True ∷ _) [] _ = refl
isVarUsedEList-filterByMask-false _ (False ∷ _) [] _ = refl
isVarUsedEList-filterByMask-false k (True ∷ m) (a ∷ args) eq =
  ||-false-both (||-false-l eq) (isVarUsedEList-filterByMask-false k m args (||-false-r eq))
isVarUsedEList-filterByMask-false k (False ∷ m) (_ ∷ args) eq =
  isVarUsedEList-filterByMask-false k m args (||-false-r eq)

@0 applyMasksE-unused         : (masks : List (List Bool)) (k : Index) (e : ETerm α) → isVarUsedE k e ≡ False → isVarUsedE k (applyMasksE masks e) ≡ False
@0 applyMasksApp-unused       : (masks : List (List Bool)) (k : Index) (hd : ETerm α) (args : List (ETerm α))
                              → isVarUsedE k hd ≡ False → isVarUsedEList k args ≡ False → isVarUsedE k (applyMasksApp masks hd args) ≡ False
@0 applyMasksEList-unused     : (masks : List (List Bool)) (k : Index) (es : List (ETerm α)) → isVarUsedEList k es ≡ False → isVarUsedEList k (applyMasksEList masks es) ≡ False
@0 applyMasksEBranch-unused   : (masks : List (List Bool)) (k : Index) (b : EBranch α {d = d} c) → isVarUsedEBranch k b ≡ False → isVarUsedEBranch k (applyMasksEBranch masks b) ≡ False
@0 applyMasksEBranches-unused : (masks : List (List Bool)) (k : Index) (bs : EBranches α d cs) → isVarUsedEBranches k bs ≡ False → isVarUsedEBranches k (applyMasksEBranches masks bs) ≡ False

applyMasksApp-unused masks k (EApp u v) args hu hargs =
  applyMasksApp-unused masks k u (applyMasksE masks v ∷ args) (||-false-l hu)
    (||-false-both (applyMasksE-unused masks k v (||-false-r hu)) hargs)
applyMasksApp-unused masks k (EDef f) args _ hargs =
  trans (isVarUsedE-rebuildEApp k (EDef f) (filterByMask (lookupMask (value (proj₂ f)) masks) args))
        (isVarUsedEList-filterByMask-false k (lookupMask (value (proj₂ f)) masks) args hargs)
applyMasksApp-unused masks k EBox args _ hargs =
  trans (isVarUsedE-rebuildEApp k EBox args) hargs
applyMasksApp-unused masks k (EVar y) args hu hargs =
  trans (isVarUsedE-rebuildEApp k (EVar y) args) (||-false-both hu hargs)
applyMasksApp-unused masks k (ECon d c us) args hu hargs =
  trans (isVarUsedE-rebuildEApp k (ECon d c (applyMasksEList masks us)) args)
        (||-false-both (applyMasksEList-unused masks k us hu) hargs)
applyMasksApp-unused masks k (ERecCon rn us) args hu hargs =
  trans (isVarUsedE-rebuildEApp k (ERecCon rn (applyMasksEList masks us)) args)
        (||-false-both (applyMasksEList-unused masks k us hu) hargs)
applyMasksApp-unused masks k (ELam y b) args hu hargs =
  trans (isVarUsedE-rebuildEApp k (ELam y (applyMasksE masks b)) args)
        (||-false-both (applyMasksE-unused masks (Suc k) b hu) hargs)
applyMasksApp-unused masks k (EProj rn u f) args hu hargs =
  trans (isVarUsedE-rebuildEApp k (EProj rn (applyMasksE masks u) f) args)
        (||-false-both (applyMasksE-unused masks k u hu) hargs)
applyMasksApp-unused masks k (ECase d u bs) args hu hargs =
  trans (isVarUsedE-rebuildEApp k (ECase d (applyMasksE masks u) (applyMasksEBranches masks bs)) args)
        (||-false-both (||-false-both (applyMasksE-unused masks k u (||-false-l hu)) (applyMasksEBranches-unused masks k bs (||-false-r hu))) hargs)
applyMasksApp-unused masks k (ELit lit) args _ hargs =
  trans (isVarUsedE-rebuildEApp k (ELit lit) args) hargs
applyMasksApp-unused masks k (ELet y u v) args hu hargs =
  trans (isVarUsedE-rebuildEApp k (ELet y (applyMasksE masks u) (applyMasksE masks v)) args)
        (||-false-both (||-false-both (applyMasksE-unused masks k u (||-false-l hu)) (applyMasksE-unused masks (Suc k) v (||-false-r hu))) hargs)

applyMasksE-unused _ _ EBox _ = refl
applyMasksE-unused _ _ (EVar _) eq = eq
applyMasksE-unused _ _ (EDef _) _ = refl
applyMasksE-unused masks k (ECon _ _ us) eq = applyMasksEList-unused masks k us eq
applyMasksE-unused masks k (ERecCon _ us) eq = applyMasksEList-unused masks k us eq
applyMasksE-unused masks k (ELam _ b) eq = applyMasksE-unused masks (Suc k) b eq
applyMasksE-unused masks k (EApp u v) eq =
  applyMasksApp-unused masks k u (applyMasksE masks v ∷ []) (||-false-l eq)
    (||-false-both (applyMasksE-unused masks k v (||-false-r eq)) refl)
applyMasksE-unused masks k (EProj _ u _) eq = applyMasksE-unused masks k u eq
applyMasksE-unused masks k (ECase _ u bs) eq =
  ||-false-both (applyMasksE-unused masks k u (||-false-l eq)) (applyMasksEBranches-unused masks k bs (||-false-r eq))
applyMasksE-unused _ _ (ELit _) _ = refl
applyMasksE-unused masks k (ELet _ u v) eq =
  ||-false-both (applyMasksE-unused masks k u (||-false-l eq)) (applyMasksE-unused masks (Suc k) v (||-false-r eq))

applyMasksEList-unused _ _ [] _ = refl
applyMasksEList-unused masks k (u ∷ us) eq =
  ||-false-both (applyMasksE-unused masks k u (||-false-l eq)) (applyMasksEList-unused masks k us (||-false-r eq))

applyMasksEBranch-unused masks k (EBBranch _ r b) eq = applyMasksE-unused masks (addIdx (rScopeLenIdx r) k) b eq
applyMasksEBranch-unused _ _ (EBAbsurd _ _) _ = refl

applyMasksEBranches-unused _ _ EBsNil _ = refl
applyMasksEBranches-unused masks k (EBsCons b bs) eq =
  ||-false-both (applyMasksEBranch-unused masks k b (||-false-l eq)) (applyMasksEBranches-unused masks k bs (||-false-r eq))

-- | Theorem 3.3 (UNCONDITIONAL `StripLamSafe` Preservation Under `applyMasksE`!):
@0 applyMasksE-preserves-StripLamSafe : (masks : List (List Bool)) (m : List Bool) {e : ETerm α}
                                      → StripLamSafe m e → StripLamSafe m (applyMasksE masks e)
applyMasksE-preserves-StripLamSafe _ [] SLSNil = SLSNil
applyMasksE-preserves-StripLamSafe masks (True ∷ ms) (SLSTrue sls) =
  SLSTrue (applyMasksE-preserves-StripLamSafe masks ms sls)
applyMasksE-preserves-StripLamSafe masks (False ∷ ms) (SLSFalse {b = b} u sls) =
  SLSFalse (applyMasksE-unused masks Zero b u) (applyMasksE-preserves-StripLamSafe masks ms sls)

-- | Theorem 3.4 (Commutation of `applyMasksE` with `stripLamMask` — Bridges `specSig` to Production `rewriteDefsWithMasks`!):
opaque
  unfolding ScopeThings RScope extESubstKeep

  @0 substETerm-rebuildEApp : (σ : ESubst α β) (hd : ETerm α) (args : List (ETerm α))
                            → substETerm σ (rebuildEApp hd args) ≡ rebuildEApp (substETerm σ hd) (substETermList σ args)
  substETerm-rebuildEApp _ _ [] = refl
  substETerm-rebuildEApp σ hd (a ∷ args) = substETerm-rebuildEApp σ (EApp hd a) args

  @0 substETermList-filterByMask-loc : (σ : ESubst α β) (m : List Bool) (args : List (ETerm α))
                                     → substETermList σ (filterByMask m args) ≡ filterByMask m (substETermList σ args)
  substETermList-filterByMask-loc _ [] _ = refl
  substETermList-filterByMask-loc _ (True ∷ _) [] = refl
  substETermList-filterByMask-loc _ (False ∷ _) [] = refl
  substETermList-filterByMask-loc σ (True ∷ m) (a ∷ args) = cong (substETerm σ a ∷_) (substETermList-filterByMask-loc σ m args)
  substETermList-filterByMask-loc σ (False ∷ m) (_ ∷ args) = substETermList-filterByMask-loc σ m args

  -- | `applyMasksE` commutes with ANY variable-or-box substitution (including `substETop EBox`!)!
  @0 IsVarOrBoxSubst : (σ : ESubst α β) → Set
  IsVarOrBoxSubst {α = α} σ =
    ∀ (@0 w : Name) (k : w ∈ α) → Either (lookupESubst σ w k ≡ EBox) (Σ[ z ∈ NameIn _ ] lookupESubst σ w k ≡ EVar z)

  @0 isVarOrBox-lift : {σ : ESubst α β} → IsVarOrBoxSubst σ → IsVarOrBoxSubst (liftBindESubst {x = y} σ)
  isVarOrBox-lift {y = y} _ _ (Zero ⟨ IsZero refl ⟩) = Right ((⟨ y ⟩ inHere) , refl)
  isVarOrBox-lift {y = y} {σ = σ} h w (Suc n ⟨ IsSuc k ⟩) with h w (n ⟨ k ⟩)
  ... | Left eq =
    Left (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))
                (trans (lookupESubst-weaken (subBindDrop subRefl) σ w (n ⟨ k ⟩)) (cong (weakenETerm (subBindDrop subRefl)) eq)))
  ... | Right ((⟨ v ⟩ j) , eq) =
    Right ((⟨ v ⟩ coerce (subBindDrop {y = y} subRefl) j) ,
           trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))
                 (trans (lookupESubst-weaken (subBindDrop subRefl) σ w (n ⟨ k ⟩)) (cong (weakenETerm (subBindDrop subRefl)) eq)))

  @0 isVarOrBox-extKeep : (r : Singleton rγ) {σ : ESubst α β} → IsVarOrBoxSubst σ → IsVarOrBoxSubst (extESubstKeep r σ)
  isVarOrBox-extKeep ([] ⟨ refl ⟩) h = h
  isVarOrBox-extKeep ((Erased y ∷ s) ⟨ refl ⟩) {σ = σ} h = isVarOrBox-extKeep (s ⟨ refl ⟩) (isVarOrBox-lift {y = y} {σ = σ} h)

  @0 isVarOrBox-consBox : {@0 y : Name} → IsVarOrBoxSubst (ESCons {α = α} {x = y} (ESWk subRefl) EBox)
  isVarOrBox-consBox _ (Zero ⟨ IsZero refl ⟩) = Left refl
  isVarOrBox-consBox {y = y} w (Suc n ⟨ IsSuc k ⟩) =
    Right ((⟨ w ⟩ coerce subRefl (n ⟨ k ⟩)) , lookupESubst-cons-there (ESWk subRefl) EBox w (n ⟨ k ⟩))

  @0 applyMasksE-subst-vb         : (masks : List (List Bool)) {σ : ESubst α β} → IsVarOrBoxSubst σ → (e : ETerm α)
                                  → applyMasksE masks (substETerm σ e) ≡ substETerm σ (applyMasksE masks e)
  @0 applyMasksApp-subst-vb       : (masks : List (List Bool)) {σ : ESubst α β} → IsVarOrBoxSubst σ → (hd : ETerm α) (args : List (ETerm α))
                                  → applyMasksApp masks (substETerm σ hd) (substETermList σ args) ≡ substETerm σ (applyMasksApp masks hd args)
  @0 applyMasksEList-subst-vb     : (masks : List (List Bool)) {σ : ESubst α β} → IsVarOrBoxSubst σ → (es : List (ETerm α))
                                  → applyMasksEList masks (substETermList σ es) ≡ substETermList σ (applyMasksEList masks es)
  @0 applyMasksEBranch-subst-vb   : (masks : List (List Bool)) {σ : ESubst α β} → IsVarOrBoxSubst σ → (b : EBranch α {d = d} c)
                                  → applyMasksEBranch masks (substEBranch σ b) ≡ substEBranch σ (applyMasksEBranch masks b)
  @0 applyMasksEBranches-subst-vb : (masks : List (List Bool)) {σ : ESubst α β} → IsVarOrBoxSubst σ → (bs : EBranches α d cs)
                                  → applyMasksEBranches masks (substEBranches σ bs) ≡ substEBranches σ (applyMasksEBranches masks bs)

  applyMasksApp-subst-vb masks {σ = σ} vb (EApp u v) args =
    trans (cong (λ a → applyMasksApp masks (substETerm σ u) (a ∷ substETermList σ args)) (applyMasksE-subst-vb masks vb v))
          (applyMasksApp-subst-vb masks vb u (applyMasksE masks v ∷ args))
  applyMasksApp-subst-vb masks {σ = σ} _ (EDef f) args =
    sym (trans (substETerm-rebuildEApp σ (EDef f) (filterByMask (lookupMask (value (proj₂ f)) masks) args))
               (cong (rebuildEApp (EDef f)) (substETermList-filterByMask-loc σ (lookupMask (value (proj₂ f)) masks) args)))
  applyMasksApp-subst-vb _ {σ = σ} _ EBox args = sym (substETerm-rebuildEApp σ EBox args)
  applyMasksApp-subst-vb masks {σ = σ} vb (EVar (⟨ w ⟩ k)) args with vb w k
  ... | Left eq        = trans (cong (λ h → applyMasksApp masks h (substETermList σ args)) eq)
                               (trans (cong (λ h → rebuildEApp h (substETermList σ args)) (sym eq))
                                      (sym (substETerm-rebuildEApp σ (EVar (⟨ w ⟩ k)) args)))
  ... | Right (_ , eq) = trans (cong (λ h → applyMasksApp masks h (substETermList σ args)) eq)
                               (trans (cong (λ h → rebuildEApp h (substETermList σ args)) (sym eq))
                                      (sym (substETerm-rebuildEApp σ (EVar (⟨ w ⟩ k)) args)))
  applyMasksApp-subst-vb masks {σ = σ} vb (ECon d c us) args =
    trans (cong (λ xs → rebuildEApp (ECon d c xs) (substETermList σ args)) (applyMasksEList-subst-vb masks vb us))
          (sym (substETerm-rebuildEApp σ (ECon d c (applyMasksEList masks us)) args))
  applyMasksApp-subst-vb masks {σ = σ} vb (ERecCon rn us) args =
    trans (cong (λ xs → rebuildEApp (ERecCon rn xs) (substETermList σ args)) (applyMasksEList-subst-vb masks vb us))
          (sym (substETerm-rebuildEApp σ (ERecCon rn (applyMasksEList masks us)) args))
  applyMasksApp-subst-vb masks {σ = σ} vb (ELam y b) args =
    trans (cong (λ b' → rebuildEApp (ELam y b') (substETermList σ args)) (applyMasksE-subst-vb masks (isVarOrBox-lift {y = y} {σ = σ} vb) b))
          (sym (substETerm-rebuildEApp σ (ELam y (applyMasksE masks b)) args))
  applyMasksApp-subst-vb masks {σ = σ} vb (EProj rn u f) args =
    trans (cong (λ u' → rebuildEApp (EProj rn u' f) (substETermList σ args)) (applyMasksE-subst-vb masks vb u))
          (sym (substETerm-rebuildEApp σ (EProj rn (applyMasksE masks u) f) args))
  applyMasksApp-subst-vb masks {σ = σ} vb (ECase d u bs) args =
    trans (cong₂ (λ u' bs' → rebuildEApp (ECase d u' bs') (substETermList σ args))
                 (applyMasksE-subst-vb masks vb u) (applyMasksEBranches-subst-vb masks vb bs))
          (sym (substETerm-rebuildEApp σ (ECase d (applyMasksE masks u) (applyMasksEBranches masks bs)) args))
  applyMasksApp-subst-vb _ {σ = σ} _ (ELit lit) args = sym (substETerm-rebuildEApp σ (ELit lit) args)
  applyMasksApp-subst-vb masks {σ = σ} vb (ELet y u v) args =
    trans (cong₂ (λ u' v' → rebuildEApp (ELet y u' v') (substETermList σ args))
                 (applyMasksE-subst-vb masks vb u) (applyMasksE-subst-vb masks (isVarOrBox-lift {y = y} {σ = σ} vb) v))
          (sym (substETerm-rebuildEApp σ (ELet y (applyMasksE masks u) (applyMasksE masks v)) args))

  applyMasksE-subst-vb _ _ EBox = refl
  applyMasksE-subst-vb masks {σ = σ} vb (EVar (⟨ w ⟩ k)) with lookupESubst σ w k | vb w k
  ... | EBox   | Left refl       = refl
  ... | EVar z | Right (_ , refl) = refl
  applyMasksE-subst-vb _ _ (EDef _) = refl
  applyMasksE-subst-vb masks vb (ECon d c us) = cong (ECon d c) (applyMasksEList-subst-vb masks vb us)
  applyMasksE-subst-vb masks vb (ERecCon rn us) = cong (ERecCon rn) (applyMasksEList-subst-vb masks vb us)
  applyMasksE-subst-vb masks {σ = σ} vb (ELam y b) = cong (ELam y) (applyMasksE-subst-vb masks (isVarOrBox-lift {y = y} {σ = σ} vb) b)
  applyMasksE-subst-vb masks {σ = σ} vb (EApp u v) =
    trans (cong (λ a → applyMasksApp masks (substETerm σ u) (a ∷ [])) (applyMasksE-subst-vb masks vb v))
          (applyMasksApp-subst-vb masks vb u (applyMasksE masks v ∷ []))
  applyMasksE-subst-vb masks vb (EProj rn u f) = cong (λ u' → EProj rn u' f) (applyMasksE-subst-vb masks vb u)
  applyMasksE-subst-vb masks vb (ECase d u bs) = cong₂ (ECase d) (applyMasksE-subst-vb masks vb u) (applyMasksEBranches-subst-vb masks vb bs)
  applyMasksE-subst-vb _ _ (ELit _) = refl
  applyMasksE-subst-vb masks {σ = σ} vb (ELet y u v) = cong₂ (ELet y) (applyMasksE-subst-vb masks vb u) (applyMasksE-subst-vb masks (isVarOrBox-lift {y = y} {σ = σ} vb) v)

  applyMasksEList-subst-vb _ _ [] = refl
  applyMasksEList-subst-vb masks vb (u ∷ us) = cong₂ _∷_ (applyMasksE-subst-vb masks vb u) (applyMasksEList-subst-vb masks vb us)

  applyMasksEBranch-subst-vb masks {σ = σ} vb (EBBranch rc r b) = cong (EBBranch rc r) (applyMasksE-subst-vb masks (isVarOrBox-extKeep r {σ = σ} vb) b)
  applyMasksEBranch-subst-vb _ _ (EBAbsurd _ _) = refl

  applyMasksEBranches-subst-vb _ _ EBsNil = refl
  applyMasksEBranches-subst-vb masks vb (EBsCons b bs) = cong₂ EBsCons (applyMasksEBranch-subst-vb masks vb b) (applyMasksEBranches-subst-vb masks vb bs)

  @0 applyMasksE-stripLamMask : (masks : List (List Bool)) (m : List Bool) (e : ETerm α)
                              → StripLamSafe m e
                              → applyMasksE masks (stripLamMask m e) ≡ stripLamMask m (applyMasksE masks e)
  applyMasksE-stripLamMask _ [] _ SLSNil = refl
  applyMasksE-stripLamMask masks (True ∷ ms) (ELam y b) (SLSTrue sls) =
    cong (ELam y) (applyMasksE-stripLamMask masks ms b sls)
  applyMasksE-stripLamMask masks (False ∷ ms) (ELam y b) (SLSFalse _ sls) =
    trans (applyMasksE-stripLamMask masks ms (substETop EBox b) (StripLamSafe-substTop EBox sls))
          (cong (stripLamMask ms) (applyMasksE-subst-vb masks (isVarOrBox-consBox {y = y}) b))

---------------------------------------------------------------------------------------------------
      {- Part 4: Pass 3 Certification — `collectUsedFieldsAll` + `stripFieldsE` ⟹ `FieldsSafe`! -}
---------------------------------------------------------------------------------------------------

@0 BoolLeq : Bool → Bool → Set
BoolLeq b₁ b₂ = b₁ ≡ True → b₂ ≡ True

@0 MaskLeq : List Bool → List Bool → Set
MaskLeq [] [] = ⊤
MaskLeq (a ∷ as) (b ∷ bs) = BoolLeq a b ∧ MaskLeq as bs
MaskLeq _ _ = ⊥

@0 MaskLeq-refl : ∀ (m : List Bool) → MaskLeq m m
MaskLeq-refl []       = tt
MaskLeq-refl (_ ∷ ms) = (λ h → h) , MaskLeq-refl ms

@0 MaskLeq-trans : ∀ {m₁ m₂ m₃ : List Bool} → MaskLeq m₁ m₂ → MaskLeq m₂ m₃ → MaskLeq m₁ m₃
MaskLeq-trans {[]}      {[]}      {[]}      _          _          = tt
MaskLeq-trans {_ ∷ _}   {_ ∷ _}   {_ ∷ _}   (h₁ , r₁)  (h₂ , r₂)  = (λ x → h₂ (h₁ x)) , MaskLeq-trans r₁ r₂

@0 MaskLeq-lookupBoolAt : ∀ {m₁ m₂ : List Bool} (i : Index) → MaskLeq m₁ m₂ → lookupBoolAt m₁ i ≡ True → lookupBoolAt m₂ i ≡ True
MaskLeq-lookupBoolAt {[]}    {[]}    _       _        h = h
MaskLeq-lookupBoolAt {_ ∷ _} {_ ∷ _} Zero    (h1 , _) e = h1 e
MaskLeq-lookupBoolAt {_ ∷ _} {_ ∷ _} (Suc i) (_ , r)  e = MaskLeq-lookupBoolAt i r e

@0 MaskLeq-len : ∀ {m₁ m₂ : List Bool} → MaskLeq m₁ m₂ → listLenIdx m₁ ≡ listLenIdx m₂
MaskLeq-len {[]}    {[]}    _       = refl
MaskLeq-len {_ ∷ _} {_ ∷ _} (_ , r) = cong Suc (MaskLeq-len r)

@0 setBoolAt-hit : ∀ (f : Index) (m : List Bool) → lookupBoolAt (setBoolAt f m) f ≡ True
setBoolAt-hit _       []       = refl
setBoolAt-hit Zero    (_ ∷ _)  = refl
setBoolAt-hit (Suc f) (_ ∷ ms) = setBoolAt-hit f ms

@0 setBoolAt-mono : ∀ (f : Index) (m : List Bool) → MaskLeq m (setBoolAt f m)
setBoolAt-mono _       []       = tt
setBoolAt-mono Zero    (_ ∷ ms) = (λ _ → refl) , MaskLeq-refl ms
setBoolAt-mono (Suc f) (_ ∷ ms) = (λ h → h) , setBoolAt-mono f ms

@0 RecMasksLeq : List (List Bool) → List (List Bool) → Set
RecMasksLeq rm₁ rm₂ = ∀ (r : Index) (f : Index) → lookupBoolAt (lookupMask r rm₁) f ≡ True → lookupBoolAt (lookupMask r rm₂) f ≡ True

@0 markRecFieldMask-hit : ∀ (r f : Index) (rm : List (List Bool))
                        → lookupBoolAt (lookupMask r (markRecFieldMask r f rm)) f ≡ True
markRecFieldMask-hit _       _ []       = refl
markRecFieldMask-hit Zero    f (m ∷ _)  = setBoolAt-hit f m
markRecFieldMask-hit (Suc r) f (_ ∷ ms) = markRecFieldMask-hit r f ms

@0 markRecFieldMask-mono : ∀ (r f : Index) (rm : List (List Bool)) → RecMasksLeq rm (markRecFieldMask r f rm)
markRecFieldMask-mono _       _ []       _       _  h = h
markRecFieldMask-mono Zero    f (m ∷ _)  Zero    f' h = MaskLeq-lookupBoolAt f' (setBoolAt-mono f m) h
markRecFieldMask-mono Zero    _ (_ ∷ _)  (Suc _) _  h = h
markRecFieldMask-mono (Suc _) _ (_ ∷ _)  Zero    _  h = h
markRecFieldMask-mono (Suc r) f (_ ∷ ms) (Suc j) f' h = markRecFieldMask-mono r f ms j f' h

@0 markBranchMask-mono : ∀ (b : ETerm α) (m : List Bool) → MaskLeq m (markBranchMask b m)
markBranchMask-mono _ [] = tt
markBranchMask-mono b (_ ∷ ms) = ||-true-l , markBranchMask-mono b ms

@0 ConMasksLeq : List (List (List Bool)) → List (List (List Bool)) → Set
ConMasksLeq cm₁ cm₂ = ∀ (dIdx cIdx : Index) → MaskLeq (lookupConMask dIdx cIdx cm₁) (lookupConMask dIdx cIdx cm₂)

@0 ConMasksLeq-refl : ∀ (cm : List (List (List Bool))) → ConMasksLeq cm cm
ConMasksLeq-refl cm dIdx cIdx = MaskLeq-refl (lookupConMask dIdx cIdx cm)

@0 ConMasksLeq-trans : ∀ {cm₁ cm₂ cm₃} → ConMasksLeq cm₁ cm₂ → ConMasksLeq cm₂ cm₃ → ConMasksLeq cm₁ cm₃
ConMasksLeq-trans f g dIdx cIdx = MaskLeq-trans (f dIdx cIdx) (g dIdx cIdx)

@0 updateConMaskInData-mono : ∀ (cIdx : Index) (f : List Bool → List Bool) → (∀ m → MaskLeq m (f m))
                            → (dMs : List (List Bool)) → ∀ (j : Index) → MaskLeq (lookupMask j dMs) (lookupMask j (updateConMaskInData cIdx f dMs))
updateConMaskInData-mono _        _ _  []       _       = tt
updateConMaskInData-mono Zero     f hf (m ∷ _)  Zero    = hf m
updateConMaskInData-mono Zero     _ _  (_ ∷ ms) (Suc j) = MaskLeq-refl (lookupMask j ms)
updateConMaskInData-mono (Suc _)  _ _  (m ∷ _)  Zero    = MaskLeq-refl m
updateConMaskInData-mono (Suc cI) f hf (_ ∷ ms) (Suc j) = updateConMaskInData-mono cI f hf ms j

@0 updateConMask-mono : ∀ (dIdx cIdx : Index) (f : List Bool → List Bool) → (∀ m → MaskLeq m (f m))
                      → (cm : List (List (List Bool))) → ConMasksLeq cm (updateConMask dIdx cIdx f cm)
updateConMask-mono _        _  _ _  []       _        _    = tt
updateConMask-mono Zero     cI f hf (d ∷ _)  Zero     cIdx = updateConMaskInData-mono cI f hf d cIdx
updateConMask-mono Zero     _  _ _  (_ ∷ ds) (Suc dJ) cIdx = MaskLeq-refl (lookupConMask dJ cIdx ds)
updateConMask-mono (Suc _)  _  _ _  (d ∷ _)  Zero     cIdx = MaskLeq-refl (lookupMask cIdx d)
updateConMask-mono (Suc dI) cI f hf (_ ∷ ds) (Suc dJ) cIdx = updateConMask-mono dI cI f hf ds dJ cIdx

record FieldsLeq (p₁ p₂ : List (List (List Bool)) × List (List Bool)) : Set where
  constructor mkFieldsLeq
  field
    flCon : ConMasksLeq (fst p₁) (fst p₂)
    flRec : RecMasksLeq (snd p₁) (snd p₂)
open FieldsLeq public

@0 FieldsLeq-refl : ∀ {p} → FieldsLeq p p
FieldsLeq-refl {p} = mkFieldsLeq (ConMasksLeq-refl (fst p)) (λ _ _ h → h)

@0 FieldsLeq-trans : ∀ {p₁ p₂ p₃} → FieldsLeq p₁ p₂ → FieldsLeq p₂ p₃ → FieldsLeq p₁ p₃
FieldsLeq-trans {p₁} {p₂} {p₃} (mkFieldsLeq c₁ r₁) (mkFieldsLeq c₂ r₂) =
  mkFieldsLeq (ConMasksLeq-trans {cm₁ = fst p₁} {cm₂ = fst p₂} {cm₃ = fst p₃} c₁ c₂) (λ r f h → r₂ r f (r₁ r f h))

@0 collectUsedFieldsE-mono         : ∀ acc (e : ETerm α) → FieldsLeq acc (collectUsedFieldsE acc e)
@0 collectUsedFieldsEList-mono     : ∀ acc (es : List (ETerm α)) → FieldsLeq acc (collectUsedFieldsEList acc es)
@0 collectUsedFieldsEBranch-mono   : ∀ acc dI (b : EBranch α {d = d} c) → FieldsLeq acc (collectUsedFieldsEBranch acc dI b)
@0 collectUsedFieldsEBranches-mono : ∀ acc dI (bs : EBranches α d cs) → FieldsLeq acc (collectUsedFieldsEBranches acc dI bs)

collectUsedFieldsE-mono _ EBox           = FieldsLeq-refl
collectUsedFieldsE-mono _ (EVar _)       = FieldsLeq-refl
collectUsedFieldsE-mono _ (EDef _)       = FieldsLeq-refl
collectUsedFieldsE-mono acc (ECon _ _ us)  = collectUsedFieldsEList-mono acc us
collectUsedFieldsE-mono acc (ERecCon _ us) = collectUsedFieldsEList-mono acc us
collectUsedFieldsE-mono acc (ELam _ b)     = collectUsedFieldsE-mono acc b
collectUsedFieldsE-mono acc (EApp u v)     = FieldsLeq-trans (collectUsedFieldsE-mono acc u) (collectUsedFieldsE-mono (collectUsedFieldsE acc u) v)
collectUsedFieldsE-mono (cm , rm) (EProj rn u f) =
  FieldsLeq-trans (mkFieldsLeq (ConMasksLeq-refl cm) (markRecFieldMask-mono (value (proj₂ rn)) f rm))
                  (collectUsedFieldsE-mono (cm , markRecFieldMask (value (proj₂ rn)) f rm) u)
collectUsedFieldsE-mono acc (ECase d u bs) =
  FieldsLeq-trans (collectUsedFieldsE-mono acc u)
                  (collectUsedFieldsEBranches-mono (collectUsedFieldsE acc u) (value (proj₂ d)) bs)
collectUsedFieldsE-mono _ (ELit _) = FieldsLeq-refl
collectUsedFieldsE-mono acc (ELet _ u v) =
  FieldsLeq-trans (collectUsedFieldsE-mono acc u) (collectUsedFieldsE-mono (collectUsedFieldsE acc u) v)

collectUsedFieldsEList-mono _ [] = FieldsLeq-refl
collectUsedFieldsEList-mono acc (u ∷ us) =
  FieldsLeq-trans (collectUsedFieldsE-mono acc u) (collectUsedFieldsEList-mono (collectUsedFieldsE acc u) us)

collectUsedFieldsEBranch-mono (cm , rm) dI (EBBranch (sing c) _ b) =
  let cm' = updateConMask dI (value (proj₂ c)) (markBranchMask b) cm
  in FieldsLeq-trans (mkFieldsLeq (updateConMask-mono dI (value (proj₂ c)) (markBranchMask b) (markBranchMask-mono b) cm) (λ _ _ h → h))
                     (collectUsedFieldsE-mono (cm' , rm) b)
collectUsedFieldsEBranch-mono _ _ (EBAbsurd _ _) = FieldsLeq-refl

collectUsedFieldsEBranches-mono _ _ EBsNil = FieldsLeq-refl
collectUsedFieldsEBranches-mono acc dI (EBsCons b bs) =
  FieldsLeq-trans (collectUsedFieldsEBranch-mono acc dI b)
                  (collectUsedFieldsEBranches-mono (collectUsedFieldsEBranch acc dI b) dI bs)

@0 collectUsedFieldsAll-mono : ∀ acc (bodies : List (Maybe (ETerm mempty))) → FieldsLeq acc (collectUsedFieldsAll acc bodies)
collectUsedFieldsAll-mono _ [] = FieldsLeq-refl
collectUsedFieldsAll-mono acc (Nothing ∷ bs) = collectUsedFieldsAll-mono acc bs
collectUsedFieldsAll-mono acc (Just e ∷ bs) =
  FieldsLeq-trans (collectUsedFieldsE-mono acc e) (collectUsedFieldsAll-mono (collectUsedFieldsE acc e) bs)

-- | Pass 3 (`stripFieldsE`) NEVER introduces new free variables, and `UnusedConMask` is
--   monotone in the constructor mask AND preserved by `stripFieldsE`!
opaque
  unfolding ScopeThings RScope rScopeLenIdx UnusedConMask maskRScope maskSingRScope extESubstMask extESubstKeep

  @0 UnusedConMask-mono : (r : Singleton rβ) {m₁ m₂ : List Bool} {b : ETerm (α ◂▸ rβ)}
                        → MaskLeq m₁ m₂ → UnusedConMask r m₁ b → UnusedConMask r m₂ b
  UnusedConMask-mono _ {[]} {[]} _ _ = tt
  UnusedConMask-mono ([] ⟨ refl ⟩) {_ ∷ _} {_ ∷ _} _ _ = tt
  UnusedConMask-mono ((Erased _ ∷ s) ⟨ refl ⟩) {True  ∷ m₁} {True  ∷ m₂} (_  , rm) u = UnusedConMask-mono (s ⟨ refl ⟩) rm u
  UnusedConMask-mono ((Erased _ ∷ s) ⟨ refl ⟩) {True  ∷ m₁} {False ∷ m₂} (h1 , _)  _ with h1 refl
  ... | ()
  UnusedConMask-mono ((Erased _ ∷ s) ⟨ refl ⟩) {False ∷ m₁} {True  ∷ m₂} (_  , rm) (_ , u) = UnusedConMask-mono (s ⟨ refl ⟩) rm u
  UnusedConMask-mono ((Erased _ ∷ s) ⟨ refl ⟩) {False ∷ m₁} {False ∷ m₂} (_  , rm) (un , u) = un , UnusedConMask-mono (s ⟨ refl ⟩) rm u

  @0 markBranchMask-UnusedConMask : (r : Singleton rβ) (m : List Bool) (b : ETerm (α ◂▸ rβ))
                                  → listLenIdx m ≡ rScopeLenIdx r
                                  → UnusedConMask r (markBranchMask b m) b
  markBranchMask-UnusedConMask _ [] _ _ = tt
  markBranchMask-UnusedConMask ([] ⟨ refl ⟩) (_ ∷ _) _ ()
  markBranchMask-UnusedConMask ((Erased _ ∷ s) ⟨ refl ⟩) (bit ∷ ms) b eqLen =
    let eqTail : listLenIdx ms ≡ rScopeLenIdx (s ⟨ refl ⟩)
        eqTail = suc-inj eqLen
    in goBit (bit || isVarUsedE (listLenIdx ms) b) refl eqTail
    where
      @0 suc-inj : ∀ {m n : Index} → Suc m ≡ Suc n → m ≡ n
      suc-inj refl = refl
      @0 goBit : (v : Bool) → (bit || isVarUsedE (listLenIdx ms) b) ≡ v → listLenIdx ms ≡ rScopeLenIdx (s ⟨ refl ⟩)
               → UnusedConMask ((Erased _ ∷ s) ⟨ refl ⟩) (v ∷ markBranchMask b ms) b
      goBit True  _  eqT = markBranchMask-UnusedConMask (s ⟨ refl ⟩) ms b eqT
      goBit False eq eqT =
        transport (λ idx → isVarUsedE idx b ≡ False) eqT (||-false-r eq)
        , markBranchMask-UnusedConMask (s ⟨ refl ⟩) ms b eqT

  -- | Substituting `extESubstMask r m (ESWk subRefl)` preserves unusedness of outer variables `k`!
  @0 isVarUsedE-extESubstMask-outer :
      (r : Singleton rβ) (m : List Bool) (k : Index) (b : ETerm (α ◂▸ rβ))
    → isVarUsedE (addIdx (rScopeLenIdx r) k) b ≡ False
    → isVarUsedE (addIdx (rScopeLenIdx (maskSingRScope m r)) k) (substETerm (extESubstMask r m (ESWk {α = α} subRefl)) b) ≡ False
  isVarUsedE-extESubstMask-outer {α = α} r m k b h =
    goTerm (extESubstMask r m (ESWk {α = α} subRefl)) (addIdx (rScopeLenIdx (maskSingRScope m r)) k) b
      (λ w j used → checkOuter r m (ESWk {α = α} subRefl) k k (λ w' j' eq → eqIdx-neq-false-outer j' eq) w j
                       (λ eq → true-neq-false (trans (sym used) (trans (cong (λ idx → isVarUsedE idx b) eq) h))))
    where
      @0 true-neq-false : True ≡ False → ⊥
      true-neq-false ()
      @0 eqIdx-neq-false : ∀ {a b : Index} → (a ≡ b → ⊥) → eqIdx a b ≡ False
      eqIdx-neq-false {Zero}  {Zero}  neq = ⊥-elim (neq refl)
      eqIdx-neq-false {Zero}  {Suc _} _   = refl
      eqIdx-neq-false {Suc _} {Zero}  _   = refl
      eqIdx-neq-false {Suc a} {Suc b} neq = eqIdx-neq-false (λ e → neq (cong Suc e))
      @0 eqIdx-neq-false-outer : ∀ {@0 w'} (j' : w' ∈ α) → (value j' ≡ k → ⊥) → isVarUsedE k (EVar (⟨ w' ⟩ coerce subRefl j')) ≡ False
      eqIdx-neq-false-outer j' neq = eqIdx-neq-false (λ e → neq (trans (sym (cong value (coerce-subRefl j'))) e))

      @0 addIdx-suc : (a b : Index) → addIdx a (Suc b) ≡ Suc (addIdx a b)
      addIdx-suc Zero    _ = refl
      addIdx-suc (Suc a) b = cong Suc (addIdx-suc a b)

      @0 shift-wk-unused : ∀ {@0 α' β' : Scope Name} (p : α' ⊆ β') (f : Index → Index)
                           → (∀ {@0 w} (i : w ∈ α') → value (coerce p i) ≡ f (value i))
                           → (k' : Index) → (∀ m' → eqIdx (f m') (f k') ≡ eqIdx m' k')
                           → (t : ETerm α') → isVarUsedE (f k') (weakenETerm p t) ≡ isVarUsedE k' t
      @0 shift-wkList-unused : ∀ {@0 α' β' : Scope Name} (p : α' ⊆ β') (f : Index → Index)
                               → (∀ {@0 w} (i : w ∈ α') → value (coerce p i) ≡ f (value i))
                               → (k' : Index) → (∀ m' → eqIdx (f m') (f k') ≡ eqIdx m' k')
                               → (ts : List (ETerm α')) → isVarUsedEList (f k') (weakenETermList p ts) ≡ isVarUsedEList k' ts
      @0 shift-wkBr-unused : ∀ {@0 α' β' : Scope Name} {@0 d' : NameData} {@0 c' : NameDataCon d'} (p : α' ⊆ β') (f : Index → Index)
                             → (∀ {@0 w} (i : w ∈ α') → value (coerce p i) ≡ f (value i))
                             → (k' : Index) → (∀ m' → eqIdx (f m') (f k') ≡ eqIdx m' k')
                             → (br : EBranch α' {d = d'} c') → isVarUsedEBranch (f k') (weakenEBranch p br) ≡ isVarUsedEBranch k' br
      @0 shift-wkBrs-unused : ∀ {@0 α' β' : Scope Name} {@0 d' : NameData} {@0 cs' : RScope (NameDataCon d')} (p : α' ⊆ β') (f : Index → Index)
                              → (∀ {@0 w} (i : w ∈ α') → value (coerce p i) ≡ f (value i))
                              → (k' : Index) → (∀ m' → eqIdx (f m') (f k') ≡ eqIdx m' k')
                              → (brs : EBranches α' d' cs') → isVarUsedEBranches (f k') (weakenEBranches p brs) ≡ isVarUsedEBranches k' brs

      @0 liftFn : (Index → Index) → Index → Index
      liftFn _ Zero    = Zero
      liftFn f (Suc n) = Suc (f n)

      @0 suc-sh : ∀ {@0 α' β' : Scope Name} {@0 y0} {p : α' ⊆ β'} {f : Index → Index}
                → (∀ {@0 w} (i : w ∈ α') → value (coerce p i) ≡ f (value i))
                → ∀ {@0 w} (i : w ∈ (α' ▸ y0)) → value (coerce (subBindKeep {y = y0} p) i) ≡ liftFn f (value i)
      suc-sh _ (Zero ⟨ IsZero refl ⟩) = refl
      suc-sh g (Suc n ⟨ IsSuc i ⟩)    = cong Suc (g (n ⟨ i ⟩))

      @0 suc-eqf : ∀ (f : Index → Index) {k' : Index} → (∀ m' → eqIdx (f m') (f k') ≡ eqIdx m' k')
                 → ∀ m' → eqIdx (liftFn f m') (Suc (f k')) ≡ eqIdx m' (Suc k')
      suc-eqf _ _ Zero    = refl
      suc-eqf _ e (Suc m') = e m'

      @0 ext-sh : ∀ {@0 α' β' rδ} (r' : Singleton rδ) (p : α' ⊆ β') (f : Index → Index)
                → (∀ {@0 w} (i : w ∈ α') → value (coerce p i) ≡ f (value i))
                → (k' : Index) → (∀ m' → eqIdx (f m') (f k') ≡ eqIdx m' k')
                → (t : ETerm (α' ◂▸ rδ))
                → isVarUsedE (addIdx (rScopeLenIdx r') (f k')) (weakenETerm (subExtScopeKeep r' p) t) ≡ isVarUsedE (addIdx (rScopeLenIdx r') k') t
      ext-sh ([] ⟨ refl ⟩) p f g k' e t = shift-wk-unused p f g k' e t
      ext-sh ((Erased y0 ∷ s') ⟨ refl ⟩) p f g k' e t =
        trans (cong (λ idx → isVarUsedE idx (weakenETerm (subExtScopeKeep (s' ⟨ refl ⟩) (subBindKeep {y = y0} p)) t)) (sym (addIdx-suc (rScopeLenIdx (s' ⟨ refl ⟩)) (f k'))))
              (trans (ext-sh (s' ⟨ refl ⟩) (subBindKeep {y = y0} p) (liftFn f) (suc-sh {y0 = y0} {p = p} {f = f} g) (Suc k') (suc-eqf f e) t)
                     (cong (λ idx → isVarUsedE idx t) (addIdx-suc (rScopeLenIdx (s' ⟨ refl ⟩)) k')))

      shift-wk-unused _ _ _ _ _ EBox = refl
      shift-wk-unused _ f g k' e (EVar (⟨ _ ⟩ i)) = trans (cong (λ idx → eqIdx idx (f k')) (g i)) (e (value i))
      shift-wk-unused _ _ _ _ _ (EDef _) = refl
      shift-wk-unused p f g k' e (ECon _ _ us) = shift-wkList-unused p f g k' e us
      shift-wk-unused p f g k' e (ERecCon _ us) = shift-wkList-unused p f g k' e us
      shift-wk-unused p f g k' e (ELam y0 t) = shift-wk-unused (subBindKeep {y = y0} p) (liftFn f) (suc-sh {y0 = y0} {p = p} {f = f} g) (Suc k') (suc-eqf f e) t
      shift-wk-unused p f g k' e (EApp u v) = cong₂ _||_ (shift-wk-unused p f g k' e u) (shift-wk-unused p f g k' e v)
      shift-wk-unused p f g k' e (EProj _ u _) = shift-wk-unused p f g k' e u
      shift-wk-unused p f g k' e (ECase _ u bs) = cong₂ _||_ (shift-wk-unused p f g k' e u) (shift-wkBrs-unused p f g k' e bs)
      shift-wk-unused _ _ _ _ _ (ELit _) = refl
      shift-wk-unused p f g k' e (ELet y0 u v) = cong₂ _||_ (shift-wk-unused p f g k' e u) (shift-wk-unused (subBindKeep {y = y0} p) (liftFn f) (suc-sh {y0 = y0} {p = p} {f = f} g) (Suc k') (suc-eqf f e) v)

      shift-wkList-unused _ _ _ _ _ [] = refl
      shift-wkList-unused p f g k' e (u ∷ us) = cong₂ _||_ (shift-wk-unused p f g k' e u) (shift-wkList-unused p f g k' e us)

      shift-wkBr-unused p f g k' e (EBBranch _ r' t) = ext-sh r' p f g k' e t
      shift-wkBr-unused _ _ _ _ _ (EBAbsurd _ _) = refl

      shift-wkBrs-unused _ _ _ _ _ EBsNil = refl
      shift-wkBrs-unused p f g k' e (EBsCons br brs) = cong₂ _||_ (shift-wkBr-unused p f g k' e br) (shift-wkBrs-unused p f g k' e brs)

      @0 wk-drop-unused : ∀ {@0 α' y0} (k' : Index) (t : ETerm α') → isVarUsedE k' t ≡ False
                        → isVarUsedE (Suc k') (weakenETerm (subBindDrop {y = y0} subRefl) t) ≡ False
      wk-drop-unused {y0 = y0} k' t eq =
        trans (shift-wk-unused (subBindDrop {y = y0} subRefl) Suc (λ i → cong value (coerce-subBindDrop-subRefl {y = y0} i)) k' (λ _ → refl) t) eq

      @0 lift-check : ∀ {@0 α' β' y0} (σ : ESubst α' β') (k' : Index) {P : Index → Bool}
                    → (∀ (@0 w) (j : w ∈ α') → P (Suc (value j)) ≡ True → isVarUsedE k' (lookupESubst σ w j) ≡ False)
                    → ∀ (@0 w) (j : w ∈ (α' ▸ y0)) → P (value j) ≡ True
                    → isVarUsedE (Suc k') (lookupESubst (liftBindESubst {x = y0} σ) w j) ≡ False
      lift-check _ _ _ _ (Zero ⟨ IsZero refl ⟩) _ = refl
      lift-check {y0 = y0} σ k' f w (Suc n ⟨ IsSuc j ⟩) used =
        trans (cong (isVarUsedE (Suc k'))
                    (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ y0 ⟩ inHere)) w (n ⟨ j ⟩))
                           (lookupESubst-weaken (subBindDrop subRefl) σ w (n ⟨ j ⟩))))
              (wk-drop-unused {y0 = y0} k' (lookupESubst σ w (n ⟨ j ⟩)) (f w (n ⟨ j ⟩) used))

      @0 extKeep-check : ∀ {@0 α' β' rδ} (r' : Singleton rδ) (σ : ESubst α' β') (k' : Index) {P : Index → Bool}
                       → (∀ (@0 w) (j : w ∈ α') → P (addIdx (rScopeLenIdx r') (value j)) ≡ True → isVarUsedE k' (lookupESubst σ w j) ≡ False)
                       → ∀ (@0 w) (j : w ∈ (α' ◂▸ rδ)) → P (value j) ≡ True
                       → isVarUsedE (addIdx (rScopeLenIdx r') k') (lookupESubst (extESubstKeep r' σ) w j) ≡ False
      extKeep-check ([] ⟨ refl ⟩) _ _ f = f
      extKeep-check ((Erased y0 ∷ s') ⟨ refl ⟩) σ k' {P = P} f w j used =
        transport (λ idx → isVarUsedE idx (lookupESubst (extESubstKeep (s' ⟨ refl ⟩) (liftBindESubst {x = y0} σ)) w j) ≡ False)
                  (addIdx-suc (rScopeLenIdx (s' ⟨ refl ⟩)) k')
                  (extKeep-check (s' ⟨ refl ⟩) (liftBindESubst {x = y0} σ) (Suc k') {P = P}
                    (lift-check {y0 = y0} σ k' {P = λ i → P (addIdx (rScopeLenIdx (s' ⟨ refl ⟩)) i)}
                      (λ v m' u → f v m' (transport (λ idx → P idx ≡ True) (addIdx-suc (rScopeLenIdx (s' ⟨ refl ⟩)) (value m')) u)))
                    w j used)

      @0 goTerm : ∀ {@0 α' β' : Scope Name} (σ : ESubst α' β') (k' : Index) (t : ETerm α')
                → (∀ (@0 w) (j : w ∈ α') → isVarUsedE (value j) t ≡ True → isVarUsedE k' (lookupESubst σ w j) ≡ False)
                → isVarUsedE k' (substETerm σ t) ≡ False
      @0 goList : ∀ {@0 α' β' : Scope Name} (σ : ESubst α' β') (k' : Index) (ts : List (ETerm α'))
                → (∀ (@0 w) (j : w ∈ α') → isVarUsedEList (value j) ts ≡ True → isVarUsedE k' (lookupESubst σ w j) ≡ False)
                → isVarUsedEList k' (substETermList σ ts) ≡ False
      @0 goBr   : ∀ {@0 α' β' : Scope Name} {@0 d' : NameData} {@0 c' : NameDataCon d'} (σ : ESubst α' β') (k' : Index) (br : EBranch α' {d = d'} c')
                → (∀ (@0 w) (j : w ∈ α') → isVarUsedEBranch (value j) br ≡ True → isVarUsedE k' (lookupESubst σ w j) ≡ False)
                → isVarUsedEBranch k' (substEBranch σ br) ≡ False
      @0 goBrs  : ∀ {@0 α' β' : Scope Name} {@0 d' : NameData} {@0 cs' : RScope (NameDataCon d')} (σ : ESubst α' β') (k' : Index) (brs : EBranches α' d' cs')
                → (∀ (@0 w) (j : w ∈ α') → isVarUsedEBranches (value j) brs ≡ True → isVarUsedE k' (lookupESubst σ w j) ≡ False)
                → isVarUsedEBranches k' (substEBranches σ brs) ≡ False

      goTerm _ _ EBox _ = refl
      goTerm _ _ (EVar (⟨ w ⟩ j)) f = f w j (eqIdx-refl (value j))
      goTerm _ _ (EDef _) _ = refl
      goTerm σ k' (ECon _ _ us) f = goList σ k' us f
      goTerm σ k' (ERecCon _ us) f = goList σ k' us f
      goTerm σ k' (ELam y0 t) f = goTerm (liftBindESubst {x = y0} σ) (Suc k') t (lift-check {y0 = y0} σ k' {P = λ i → isVarUsedE i t} f)
      goTerm σ k' (EApp u v) f = ||-false-both (goTerm σ k' u (λ w j e → f w j (||-true-l e))) (goTerm σ k' v (λ w j e → f w j (||-true-r e)))
      goTerm σ k' (EProj _ u _) f = goTerm σ k' u f
      goTerm σ k' (ECase _ u bs) f = ||-false-both (goTerm σ k' u (λ w j e → f w j (||-true-l e))) (goBrs σ k' bs (λ w j e → f w j (||-true-r e)))
      goTerm _ _ (ELit _) _ = refl
      goTerm σ k' (ELet y0 u v) f =
        ||-false-both (goTerm σ k' u (λ w j e → f w j (||-true-l e)))
                      (goTerm (liftBindESubst {x = y0} σ) (Suc k') v (lift-check {y0 = y0} σ k' {P = λ i → isVarUsedE i v} (λ w j e → f w j (||-true-r e))))

      goList _ _ [] _ = refl
      goList σ k' (u ∷ us) f = ||-false-both (goTerm σ k' u (λ w j e → f w j (||-true-l e))) (goList σ k' us (λ w j e → f w j (||-true-r e)))

      goBr σ k' (EBBranch _ r' t) f = goTerm (extESubstKeep r' σ) (addIdx (rScopeLenIdx r') k') t (extKeep-check r' σ k' {P = λ i → isVarUsedE i t} f)
      goBr _ _ (EBAbsurd _ _) _ = refl

      goBrs _ _ EBsNil _ = refl
      goBrs σ k' (EBsCons br brs) f = ||-false-both (goBr σ k' br (λ w j e → f w j (||-true-l e))) (goBrs σ k' brs (λ w j e → f w j (||-true-r e)))

      @0 liftOuter : ∀ {@0 a b z0} (τ : ESubst a b) (kS kD : Index)
                   → (∀ (@0 v) (j' : v ∈ a) → (value j' ≡ kS → ⊥) → isVarUsedE kD (lookupESubst τ v j') ≡ False)
                   → ∀ (@0 v) (j' : v ∈ (a ▸ z0)) → (value j' ≡ Suc kS → ⊥)
                   → isVarUsedE (Suc kD) (lookupESubst (liftBindESubst {x = z0} τ) v j') ≡ False
      liftOuter _ _ _ _ _ (Zero ⟨ IsZero refl ⟩) _ = refl
      liftOuter {z0 = z0} τ kS kD g v (Suc n ⟨ IsSuc j' ⟩) neq' =
        trans (cong (isVarUsedE (Suc kD))
                    (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) τ) (EVar (⟨ z0 ⟩ inHere)) v (n ⟨ j' ⟩))
                           (lookupESubst-weaken (subBindDrop subRefl) τ v (n ⟨ j' ⟩))))
              (wk-drop-unused {y0 = z0} kD (lookupESubst τ v (n ⟨ j' ⟩)) (g v (n ⟨ j' ⟩) (λ e → neq' (cong Suc e))))

      @0 consOuter : ∀ {@0 a b z0} (τ : ESubst a b) (kS kD : Index)
                   → (∀ (@0 v) (j' : v ∈ a) → (value j' ≡ kS → ⊥) → isVarUsedE kD (lookupESubst τ v j') ≡ False)
                   → ∀ (@0 v) (j' : v ∈ (a ▸ z0)) → (value j' ≡ Suc kS → ⊥)
                   → isVarUsedE kD (lookupESubst (ESCons {x = z0} τ EBox) v j') ≡ False
      consOuter _ _ _ _ _ (Zero ⟨ IsZero refl ⟩) _ = refl
      consOuter τ kS kD g v (Suc n ⟨ IsSuc j' ⟩) neq' =
        trans (cong (isVarUsedE kD) (lookupESubst-cons-there τ EBox v (n ⟨ j' ⟩)))
              (g v (n ⟨ j' ⟩) (λ e → neq' (cong Suc e)))

      @0 checkKeep : ∀ {@0 a b rδ'} (r0 : Singleton rδ') (τ : ESubst a b) (kS kD : Index)
                   → (∀ (@0 v) (j' : v ∈ a) → (value j' ≡ kS → ⊥) → isVarUsedE kD (lookupESubst τ v j') ≡ False)
                   → ∀ (@0 v) (j' : v ∈ (a ◂▸ rδ')) → (value j' ≡ addIdx (rScopeLenIdx r0) kS → ⊥)
                   → isVarUsedE (addIdx (rScopeLenIdx r0) kD) (lookupESubst (extESubstKeep r0 τ) v j') ≡ False
      checkKeep ([] ⟨ refl ⟩) _ _ _ g v j' neq' = g v j' neq'
      checkKeep ((Erased y1 ∷ s1) ⟨ refl ⟩) τ kS kD g v j' neq' =
        transport (λ idx → isVarUsedE idx (lookupESubst (extESubstKeep (s1 ⟨ refl ⟩) (liftBindESubst {x = y1} τ)) v j') ≡ False)
                  (addIdx-suc (rScopeLenIdx (s1 ⟨ refl ⟩)) kD)
                  (checkKeep (s1 ⟨ refl ⟩) (liftBindESubst {x = y1} τ) (Suc kS) (Suc kD) (liftOuter {z0 = y1} τ kS kD g) v j'
                    (λ eq → neq' (trans eq (addIdx-suc (rScopeLenIdx (s1 ⟨ refl ⟩)) kS))))

      @0 checkOuter : ∀ {@0 α' β' rδ} (r' : Singleton rδ) (m' : List Bool) (σ : ESubst α' β') (kS kD : Index)
                    → (∀ (@0 w) (j : w ∈ α') → (value j ≡ kS → ⊥) → isVarUsedE kD (lookupESubst σ w j) ≡ False)
                    → ∀ (@0 w) (j : w ∈ (α' ◂▸ rδ)) → (value j ≡ addIdx (rScopeLenIdx r') kS → ⊥)
                    → isVarUsedE (addIdx (rScopeLenIdx (maskSingRScope m' r')) kD) (lookupESubst (extESubstMask r' m' σ) w j) ≡ False
      checkOuter ([] ⟨ refl ⟩) _ _ _ _ f w j neq = f w j neq
      checkOuter ((Erased y0 ∷ s') ⟨ refl ⟩) [] σ kS kD f w j neq =
        transport (λ idx → isVarUsedE idx (lookupESubst (extESubstKeep (s' ⟨ refl ⟩) (liftBindESubst {x = y0} σ)) w j) ≡ False)
                  (addIdx-suc (rScopeLenIdx (s' ⟨ refl ⟩)) kD)
                  (checkKeep (s' ⟨ refl ⟩) (liftBindESubst {x = y0} σ) (Suc kS) (Suc kD) (liftOuter {z0 = y0} σ kS kD f) w j
                    (λ eq → neq (trans eq (addIdx-suc (rScopeLenIdx (s' ⟨ refl ⟩)) kS))))
      checkOuter ((Erased y0 ∷ s') ⟨ refl ⟩) (True ∷ ms') σ kS kD f w j neq =
        transport (λ idx → isVarUsedE idx (lookupESubst (extESubstMask (s' ⟨ refl ⟩) ms' (liftBindESubst {x = y0} σ)) w j) ≡ False)
                  (addIdx-suc (rScopeLenIdx (maskSingRScope ms' (s' ⟨ refl ⟩))) kD)
                  (checkOuter (s' ⟨ refl ⟩) ms' (liftBindESubst {x = y0} σ) (Suc kS) (Suc kD) (liftOuter {z0 = y0} σ kS kD f) w j
                    (λ eq → neq (trans eq (addIdx-suc (rScopeLenIdx (s' ⟨ refl ⟩)) kS))))
      checkOuter ((Erased y0 ∷ s') ⟨ refl ⟩) (False ∷ ms') σ kS kD f w j neq =
        checkOuter (s' ⟨ refl ⟩) ms' (ESCons {x = y0} σ EBox) (Suc kS) kD (consOuter {z0 = y0} σ kS kD f) w j
          (λ eq → neq (trans eq (addIdx-suc (rScopeLenIdx (s' ⟨ refl ⟩)) kS)))

  @0 stripFieldsE-unused         : (cm : List (List (List Bool))) (rm : List (List Bool)) (k : Index) (e : ETerm α)
                                 → isVarUsedE k e ≡ False → isVarUsedE k (stripFieldsE cm rm e) ≡ False
  @0 stripFieldsEList-unused     : (cm : List (List (List Bool))) (rm : List (List Bool)) (k : Index) (es : List (ETerm α))
                                 → isVarUsedEList k es ≡ False → isVarUsedEList k (stripFieldsEList cm rm es) ≡ False
  @0 stripFieldsEBranch-unused   : (cm : List (List (List Bool))) (rm : List (List Bool)) (dI : Index) (k : Index) (b : EBranch α {d = d} c)
                                 → isVarUsedEBranch k b ≡ False → isVarUsedEBranch k (stripFieldsEBranch cm rm dI b) ≡ False
  @0 stripFieldsEBranches-unused : (cm : List (List (List Bool))) (rm : List (List Bool)) (dI : Index) (k : Index) (bs : EBranches α d cs)
                                 → isVarUsedEBranches k bs ≡ False → isVarUsedEBranches k (stripFieldsEBranches cm rm dI bs) ≡ False

  stripFieldsE-unused _ _ _ EBox _ = refl
  stripFieldsE-unused _ _ _ (EVar _) eq = eq
  stripFieldsE-unused _ _ _ (EDef _) _ = refl
  stripFieldsE-unused cm rm k (ECon d c us) eq =
    isVarUsedEList-filterByMask-false k (lookupConMask (value (proj₂ d)) (value (proj₂ c)) cm) (stripFieldsEList cm rm us)
      (stripFieldsEList-unused cm rm k us eq)
  stripFieldsE-unused cm rm k (ERecCon rn us) eq =
    isVarUsedEList-filterByMask-false k (lookupMask (value (proj₂ rn)) rm) (stripFieldsEList cm rm us)
      (stripFieldsEList-unused cm rm k us eq)
  stripFieldsE-unused cm rm k (ELam _ b) eq = stripFieldsE-unused cm rm (Suc k) b eq
  stripFieldsE-unused cm rm k (EApp u v) eq =
    ||-false-both (stripFieldsE-unused cm rm k u (||-false-l eq)) (stripFieldsE-unused cm rm k v (||-false-r eq))
  stripFieldsE-unused cm rm k (EProj _ u _) eq = stripFieldsE-unused cm rm k u eq
  stripFieldsE-unused cm rm k (ECase d u bs) eq =
    ||-false-both (stripFieldsE-unused cm rm k u (||-false-l eq))
                  (stripFieldsEBranches-unused cm rm (value (proj₂ d)) k bs (||-false-r eq))
  stripFieldsE-unused _ _ _ (ELit _) _ = refl
  stripFieldsE-unused cm rm k (ELet _ u v) eq =
    ||-false-both (stripFieldsE-unused cm rm k u (||-false-l eq)) (stripFieldsE-unused cm rm (Suc k) v (||-false-r eq))

  stripFieldsEList-unused _ _ _ [] _ = refl
  stripFieldsEList-unused cm rm k (u ∷ us) eq =
    ||-false-both (stripFieldsE-unused cm rm k u (||-false-l eq)) (stripFieldsEList-unused cm rm k us (||-false-r eq))

  stripFieldsEBranch-unused cm rm dI k (EBBranch (sing c) r b) eq =
    isVarUsedE-extESubstMask-outer r (lookupConMask dI (value (proj₂ c)) cm) k (stripFieldsE cm rm b)
      (stripFieldsE-unused cm rm (addIdx (rScopeLenIdx r) k) b eq)
  stripFieldsEBranch-unused _ _ _ _ (EBAbsurd _ _) _ = refl

  stripFieldsEBranches-unused _ _ _ _ EBsNil _ = refl
  stripFieldsEBranches-unused cm rm dI k (EBsCons b bs) eq =
    ||-false-both (stripFieldsEBranch-unused cm rm dI k b (||-false-l eq))
                  (stripFieldsEBranches-unused cm rm dI k bs (||-false-r eq))

  @0 UnusedConMask-stripFieldsE : (cm : List (List (List Bool))) (rm : List (List Bool))
                                  (r : Singleton rβ) (m : List Bool) (b : ETerm (α ◂▸ rβ))
                                → UnusedConMask r m b → UnusedConMask r m (stripFieldsE cm rm b)
  UnusedConMask-stripFieldsE _ _ _ [] _ _ = tt
  UnusedConMask-stripFieldsE _ _ ([] ⟨ refl ⟩) (_ ∷ _) _ _ = tt
  UnusedConMask-stripFieldsE cm rm ((Erased _ ∷ s) ⟨ refl ⟩) (True ∷ ms) b u =
    UnusedConMask-stripFieldsE cm rm (s ⟨ refl ⟩) ms b u
  UnusedConMask-stripFieldsE cm rm ((Erased _ ∷ s) ⟨ refl ⟩) (False ∷ ms) b (hUnused , u) =
    stripFieldsE-unused cm rm (rScopeLenIdx (s ⟨ refl ⟩)) b hUnused
    , UnusedConMask-stripFieldsE cm rm (s ⟨ refl ⟩) ms b u

  -- | Exact hit lemma for `updateConMask`: at `(dI, cI)`, the updated mask is either `[]`
  --   (out-of-bounds) or `f (lookupConMask dI cI cm)`.
  @0 updateConMaskInData-hit' : ∀ (cI : Index) (f : List Bool → List Bool) (dMs : List (List Bool))
                              → Either (lookupMask cI (updateConMaskInData cI f dMs) ≡ [])
                                       (lookupMask cI (updateConMaskInData cI f dMs) ≡ f (lookupMask cI dMs))
  updateConMaskInData-hit' _        _ []        = Left refl
  updateConMaskInData-hit' Zero     _ (_ ∷ _)   = Right refl
  updateConMaskInData-hit' (Suc cI) f (_ ∷ dMs) = updateConMaskInData-hit' cI f dMs

  @0 updateConMask-hit : ∀ (dI cI : Index) (f : List Bool → List Bool) (cm : List (List (List Bool)))
                       → Either (lookupConMask dI cI (updateConMask dI cI f cm) ≡ [])
                                (lookupConMask dI cI (updateConMask dI cI f cm) ≡ f (lookupConMask dI cI cm))
  updateConMask-hit _        _  _ []        = Left refl
  updateConMask-hit Zero     cI f (d ∷ _)   = updateConMaskInData-hit' cI f d
  updateConMask-hit (Suc dI) cI f (_ ∷ ds)  = updateConMask-hit dI cI f ds

  -- | Length compatibility invariant for constructor masks: every branch's constructor mask
  --   is either `[]` (no stripping) or matches `rScopeLenIdx r`.
  --   Automatically preserved by `ConMasksLeq` (via `MaskLeq-len`)!
  @0 ConMaskCompat : List (List (List Bool)) → ETerm α → Set
  @0 ConMaskCompatList : List (List (List Bool)) → List (ETerm α) → Set
  @0 ConMaskCompatBr : List (List (List Bool)) → EBranch α {d = d} c → Set
  @0 ConMaskCompatBrs : List (List (List Bool)) → EBranches α d cs → Set

  ConMaskCompat _ EBox            = ⊤
  ConMaskCompat _ (EVar _)        = ⊤
  ConMaskCompat _ (EDef _)        = ⊤
  ConMaskCompat cm (ECon _ _ us)  = ConMaskCompatList cm us
  ConMaskCompat cm (ERecCon _ us) = ConMaskCompatList cm us
  ConMaskCompat cm (ELam _ b)     = ConMaskCompat cm b
  ConMaskCompat cm (EApp u v)     = ConMaskCompat cm u ∧ ConMaskCompat cm v
  ConMaskCompat cm (EProj _ u _)  = ConMaskCompat cm u
  ConMaskCompat cm (ECase _ u bs) = ConMaskCompat cm u ∧ ConMaskCompatBrs cm bs
  ConMaskCompat _ (ELit _)        = ⊤
  ConMaskCompat cm (ELet _ u v)   = ConMaskCompat cm u ∧ ConMaskCompat cm v

  ConMaskCompatList _ []       = ⊤
  ConMaskCompatList cm (u ∷ us) = ConMaskCompat cm u ∧ ConMaskCompatList cm us

  ConMaskCompatBr {d = d} cm (EBBranch (sing c) r b) =
    Either (lookupConMask (value (proj₂ d)) (value (proj₂ c)) cm ≡ [])
           (listLenIdx (lookupConMask (value (proj₂ d)) (value (proj₂ c)) cm) ≡ rScopeLenIdx r)
    ∧ ConMaskCompat cm b
  ConMaskCompatBr _ (EBAbsurd _ _) = ⊤

  ConMaskCompatBrs _ EBsNil        = ⊤
  ConMaskCompatBrs cm (EBsCons b bs) = ConMaskCompatBr cm b ∧ ConMaskCompatBrs cm bs

  @0 ConMaskCompat-mono     : ∀ {cm₁ cm₂} → ConMasksLeq cm₁ cm₂ → (e : ETerm α) → ConMaskCompat cm₁ e → ConMaskCompat cm₂ e
  @0 ConMaskCompatList-mono : ∀ {cm₁ cm₂} → ConMasksLeq cm₁ cm₂ → (es : List (ETerm α)) → ConMaskCompatList cm₁ es → ConMaskCompatList cm₂ es
  @0 ConMaskCompatBr-mono   : ∀ {cm₁ cm₂} → ConMasksLeq cm₁ cm₂ → (b : EBranch α {d = d} c) → ConMaskCompatBr cm₁ b → ConMaskCompatBr cm₂ b
  @0 ConMaskCompatBrs-mono  : ∀ {cm₁ cm₂} → ConMasksLeq cm₁ cm₂ → (bs : EBranches α d cs) → ConMaskCompatBrs cm₁ bs → ConMaskCompatBrs cm₂ bs

  ConMaskCompat-mono _ EBox _ = tt
  ConMaskCompat-mono _ (EVar _) _ = tt
  ConMaskCompat-mono _ (EDef _) _ = tt
  ConMaskCompat-mono leq (ECon _ _ us) h = ConMaskCompatList-mono leq us h
  ConMaskCompat-mono leq (ERecCon _ us) h = ConMaskCompatList-mono leq us h
  ConMaskCompat-mono leq (ELam _ b) h = ConMaskCompat-mono leq b h
  ConMaskCompat-mono leq (EApp u v) (hu , hv) = ConMaskCompat-mono leq u hu , ConMaskCompat-mono leq v hv
  ConMaskCompat-mono leq (EProj _ u _) hu = ConMaskCompat-mono leq u hu
  ConMaskCompat-mono leq (ECase _ u bs) (hu , hbs) = ConMaskCompat-mono leq u hu , ConMaskCompatBrs-mono leq bs hbs
  ConMaskCompat-mono _ (ELit _) _ = tt
  ConMaskCompat-mono leq (ELet _ u v) (hu , hv) = ConMaskCompat-mono leq u hu , ConMaskCompat-mono leq v hv

  ConMaskCompatList-mono _ [] _ = tt
  ConMaskCompatList-mono leq (u ∷ us) (hu , hus) = ConMaskCompat-mono leq u hu , ConMaskCompatList-mono leq us hus

  ConMaskCompatBr-mono {d = d} {cm₁ = cm₁} {cm₂ = cm₂} leq (EBBranch (sing c) r b) (hl , hb) =
    (case hl of λ where
      (Left eqNil) → Left (nil-leq (transport (λ m → MaskLeq m _) eqNil (leq (value (proj₂ d)) (value (proj₂ c)))))
      (Right eqLen) → Right (trans (sym (MaskLeq-len (leq (value (proj₂ d)) (value (proj₂ c))))) eqLen))
    , ConMaskCompat-mono leq b hb
    where
      @0 nil-leq : ∀ {m : List Bool} → MaskLeq [] m → m ≡ []
      nil-leq {[]}    _ = refl
      nil-leq {_ ∷ _} ()
  ConMaskCompatBr-mono _ (EBAbsurd _ _) _ = tt

  ConMaskCompatBrs-mono _ EBsNil _ = tt
  ConMaskCompatBrs-mono leq (EBsCons b bs) (hb , hbs) = ConMaskCompatBr-mono leq b hb , ConMaskCompatBrs-mono leq bs hbs

  -- | Theorem 4.1 (UNCONDITIONAL `FieldsSafe` for `collectUsedFieldsE`!):
  --   For ANY final masks `(cmFin, rmFin)` dominating `collectUsedFieldsE acc e`,
  --   `FieldsSafe cmFin rmFin e` holds!
  @0 collectUsedFieldsE-FieldsSafe :
      ∀ {cmFin rmFin} (acc : List (List (List Bool)) × List (List Bool)) (e : ETerm α)
    → ConMaskCompat (fst acc) e
    → FieldsLeq (collectUsedFieldsE acc e) (cmFin , rmFin)
    → FieldsSafe cmFin rmFin e
  @0 collectUsedFieldsEList-FieldsSafe :
      ∀ {cmFin rmFin} (acc : List (List (List Bool)) × List (List Bool)) (es : List (ETerm α))
    → ConMaskCompatList (fst acc) es
    → FieldsLeq (collectUsedFieldsEList acc es) (cmFin , rmFin)
    → FieldsSafeList cmFin rmFin es
  @0 collectUsedFieldsEBranch-FieldsSafe :
      ∀ {cmFin rmFin} (acc : List (List (List Bool)) × List (List Bool)) (b : EBranch α {d = d} c)
    → ConMaskCompatBr (fst acc) b
    → FieldsLeq (collectUsedFieldsEBranch acc (value (proj₂ d)) b) (cmFin , rmFin)
    → FieldsSafeBr cmFin rmFin b
  @0 collectUsedFieldsEBranches-FieldsSafe :
      ∀ {cmFin rmFin} (acc : List (List (List Bool)) × List (List Bool)) (bs : EBranches α d cs)
    → ConMaskCompatBrs (fst acc) bs
    → FieldsLeq (collectUsedFieldsEBranches acc (value (proj₂ d)) bs) (cmFin , rmFin)
    → FieldsSafeBrs cmFin rmFin bs

  collectUsedFieldsE-FieldsSafe _ EBox _ _ = FSBox
  collectUsedFieldsE-FieldsSafe _ (EVar _) _ _ = FSVar
  collectUsedFieldsE-FieldsSafe _ (EDef _) _ _ = FSDef
  collectUsedFieldsE-FieldsSafe acc (ECon _ _ us) hc h = FSCon (collectUsedFieldsEList-FieldsSafe acc us hc h)
  collectUsedFieldsE-FieldsSafe acc (ERecCon _ us) hc h = FSRecCon (collectUsedFieldsEList-FieldsSafe acc us hc h)
  collectUsedFieldsE-FieldsSafe acc (ELam _ b) hc h = FSLam (collectUsedFieldsE-FieldsSafe acc b hc h)
  collectUsedFieldsE-FieldsSafe acc (EApp u v) (hcu , hcv) h =
    let leqU = collectUsedFieldsE-mono acc u
        leqV = collectUsedFieldsE-mono (collectUsedFieldsE acc u) v
    in FSApp (collectUsedFieldsE-FieldsSafe acc u hcu (FieldsLeq-trans leqV h))
             (collectUsedFieldsE-FieldsSafe (collectUsedFieldsE acc u) v (ConMaskCompat-mono (flCon leqU) v hcv) h)
  collectUsedFieldsE-FieldsSafe {cmFin = cmFin} {rmFin = rmFin} (cm , rm) (EProj rn u f) hcu h =
    let rm1 = markRecFieldMask (value (proj₂ rn)) f rm
        leqU = collectUsedFieldsE-mono (cm , rm1) u
        keep = flRec (FieldsLeq-trans leqU h) (value (proj₂ rn)) f (markRecFieldMask-hit (value (proj₂ rn)) f rm)
    in FSProj keep (collectUsedFieldsE-FieldsSafe (cm , rm1) u hcu h)
  collectUsedFieldsE-FieldsSafe acc (ECase d u bs) (hcu , hcbs) h =
    let leqU  = collectUsedFieldsE-mono acc u
        leqBs = collectUsedFieldsEBranches-mono (collectUsedFieldsE acc u) (value (proj₂ d)) bs
    in FSCase (collectUsedFieldsE-FieldsSafe acc u hcu (FieldsLeq-trans leqBs h))
              (collectUsedFieldsEBranches-FieldsSafe (collectUsedFieldsE acc u) bs (ConMaskCompatBrs-mono (flCon leqU) bs hcbs) h)
  collectUsedFieldsE-FieldsSafe _ (ELit _) _ _ = FSLit
  collectUsedFieldsE-FieldsSafe acc (ELet _ u v) (hcu , hcv) h =
    let leqU = collectUsedFieldsE-mono acc u
        leqV = collectUsedFieldsE-mono (collectUsedFieldsE acc u) v
    in FSLet (collectUsedFieldsE-FieldsSafe acc u hcu (FieldsLeq-trans leqV h))
             (collectUsedFieldsE-FieldsSafe (collectUsedFieldsE acc u) v (ConMaskCompat-mono (flCon leqU) v hcv) h)

  collectUsedFieldsEList-FieldsSafe _ [] _ _ = FSNil
  collectUsedFieldsEList-FieldsSafe acc (u ∷ us) (hcu , hcus) h =
    let leqU  = collectUsedFieldsE-mono acc u
        leqUs = collectUsedFieldsEList-mono (collectUsedFieldsE acc u) us
    in FSCons (collectUsedFieldsE-FieldsSafe acc u hcu (FieldsLeq-trans leqUs h))
              (collectUsedFieldsEList-FieldsSafe (collectUsedFieldsE acc u) us (ConMaskCompatList-mono (flCon leqU) us hcus) h)

  collectUsedFieldsEBranch-FieldsSafe {d = d} {cmFin = cmFin} {rmFin = rmFin} (cm , rm) (EBBranch (sing c) r b) (hlen , hcb) h =
    let dI = value (proj₂ d)
        cI = value (proj₂ c)
        cm1 = updateConMask dI cI (markBranchMask b) cm
        leqStep = updateConMask-mono dI cI (markBranchMask b) (markBranchMask-mono b) cm
        leqB    = collectUsedFieldsE-mono (cm1 , rm) b
        leqFin  = flCon (FieldsLeq-trans leqB h) dI cI
        unused1 : UnusedConMask r (lookupConMask dI cI cm1) b
        unused1 = case updateConMask-hit dI cI (markBranchMask b) cm of λ where
          (Left eqNil) → transport (λ m → UnusedConMask r m b) (sym eqNil) tt
          (Right eqHit) → case hlen of λ where
            (Left eqM0) → transport (λ m → UnusedConMask r m b) (sym (trans eqHit (cong (markBranchMask b) eqM0))) tt
            (Right eqL) → transport (λ m → UnusedConMask r m b) (sym eqHit) (markBranchMask-UnusedConMask r (lookupConMask dI cI cm) b eqL)
        unusedFin : UnusedConMask r (conMaskOf cmFin d c) (stripFieldsE cmFin rmFin b)
        unusedFin = UnusedConMask-stripFieldsE cmFin rmFin r (conMaskOf cmFin d c) b
                      (UnusedConMask-mono r leqFin unused1)
    in FSBranch unusedFin (collectUsedFieldsE-FieldsSafe (cm1 , rm) b (ConMaskCompat-mono leqStep b hcb) h)
  collectUsedFieldsEBranch-FieldsSafe _ (EBAbsurd _ _) _ _ = FSAbsurd

  collectUsedFieldsEBranches-FieldsSafe _ EBsNil _ _ = FSBsNil
  collectUsedFieldsEBranches-FieldsSafe {d = d} acc (EBsCons b bs) (hcb , hcbs) h =
    let leqB  = collectUsedFieldsEBranch-mono acc (value (proj₂ d)) b
        leqBs = collectUsedFieldsEBranches-mono (collectUsedFieldsEBranch acc (value (proj₂ d)) b) (value (proj₂ d)) bs
    in FSBsCons (collectUsedFieldsEBranch-FieldsSafe acc b hcb (FieldsLeq-trans leqBs h))
                (collectUsedFieldsEBranches-FieldsSafe (collectUsedFieldsEBranch acc (value (proj₂ d)) b) bs (ConMaskCompatBrs-mono (flCon leqB) bs hcbs) h)

  @0 ConMaskCompatBodies : List (List (List Bool)) → List (Maybe (ETerm mempty)) → Set
  ConMaskCompatBodies _  []             = ⊤
  ConMaskCompatBodies cm (Nothing ∷ bs) = ConMaskCompatBodies cm bs
  ConMaskCompatBodies cm (Just e  ∷ bs) = ConMaskCompat cm e ∧ ConMaskCompatBodies cm bs

  @0 ConMaskCompatBodies-mono : ∀ {cm₁ cm₂} → ConMasksLeq cm₁ cm₂ → (bs : List (Maybe (ETerm mempty)))
                              → ConMaskCompatBodies cm₁ bs → ConMaskCompatBodies cm₂ bs
  ConMaskCompatBodies-mono _   []             _         = tt
  ConMaskCompatBodies-mono leq (Nothing ∷ bs) h         = ConMaskCompatBodies-mono leq bs h
  ConMaskCompatBodies-mono leq (Just e  ∷ bs) (he , hs) = ConMaskCompat-mono leq e he , ConMaskCompatBodies-mono leq bs hs

  @0 FieldsSafeBodies : List (List (List Bool)) → List (List Bool) → List (Maybe (ETerm mempty)) → Set
  FieldsSafeBodies _  _  []             = ⊤
  FieldsSafeBodies cm rm (Nothing ∷ bs) = FieldsSafeBodies cm rm bs
  FieldsSafeBodies cm rm (Just e  ∷ bs) = FieldsSafe cm rm e ∧ FieldsSafeBodies cm rm bs

  -- | Theorem 4.2 (UNCONDITIONAL WHOLE-PROGRAM `FieldsSafe` for `collectUsedFieldsAll`!):
  --   Running `collectUsedFieldsAll acc bodies` yields `(cmFin, rmFin)` such that EVERY
  --   definition body in `bodies` satisfies `FieldsSafe cmFin rmFin`!
  @0 collectUsedFieldsAll-FieldsSafe :
      ∀ {cmFin rmFin} (acc : List (List (List Bool)) × List (List Bool)) (bodies : List (Maybe (ETerm mempty)))
    → ConMaskCompatBodies (fst acc) bodies
    → FieldsLeq (collectUsedFieldsAll acc bodies) (cmFin , rmFin)
    → FieldsSafeBodies cmFin rmFin bodies
  collectUsedFieldsAll-FieldsSafe _ [] _ _ = tt
  collectUsedFieldsAll-FieldsSafe acc (Nothing ∷ bs) hc h = collectUsedFieldsAll-FieldsSafe acc bs hc h
  collectUsedFieldsAll-FieldsSafe acc (Just e ∷ bs) (hce , hcbs) h =
    let leqE  = collectUsedFieldsE-mono acc e
        leqBs = collectUsedFieldsAll-mono (collectUsedFieldsE acc e) bs
    in collectUsedFieldsE-FieldsSafe acc e hce (FieldsLeq-trans leqBs h)
     , collectUsedFieldsAll-FieldsSafe (collectUsedFieldsE acc e) bs (ConMaskCompatBodies-mono (flCon leqE) bs hcbs) h

  -------------------------------------------------------------------------------------------------
     {- Part 5: Unconditional `ConMaskCompat` Preservation Across Pass 1 & Pass 2 (Discharges `paConCompat`!) -}
  -------------------------------------------------------------------------------------------------

  -- | `computeTelFieldMask` always produces a mask whose length equals the telescope's RScope length!
  @0 computeTelFieldMask-len :
      ∀ {@0 α} {@0 rβ : RScope Name} (sig : Signature) (fl : Fuel) (ctx : Context α) (tel : Telescope α rβ) (r : Singleton rβ)
    → listLenIdx (computeTelFieldMask {{sig = sig}} (sig ⟨ refl ⟩) {{fl = fl}} ctx tel) ≡ rScopeLenIdx r
  computeTelFieldMask-len _   _  _   EmptyTel            ([] ⟨ refl ⟩)             = refl
  computeTelFieldMask-len sig fl ctx (ExtendTel _ _ _ t) ((Erased _ ∷ s) ⟨ refl ⟩) =
    cong Suc (computeTelFieldMask-len sig fl _ t (s ⟨ refl ⟩))

  -- | `ConMaskCompat` is preserved by weakening (`weakenETerm`).
  @0 ConMaskCompat-wk     : ∀ {cm} (p : α ⊆ β) (e : ETerm α) → ConMaskCompat cm e → ConMaskCompat cm (weakenETerm p e)
  @0 ConMaskCompatList-wk : ∀ {cm} (p : α ⊆ β) (es : List (ETerm α)) → ConMaskCompatList cm es → ConMaskCompatList cm (weakenETermList p es)
  @0 ConMaskCompatBr-wk   : ∀ {cm} (p : α ⊆ β) (b : EBranch α {d = d} c) → ConMaskCompatBr cm b → ConMaskCompatBr cm (weakenEBranch p b)
  @0 ConMaskCompatBrs-wk  : ∀ {cm} (p : α ⊆ β) (bs : EBranches α d cs) → ConMaskCompatBrs cm bs → ConMaskCompatBrs cm (weakenEBranches p bs)

  ConMaskCompat-wk _ EBox             _         = tt
  ConMaskCompat-wk _ (EVar _)         _         = tt
  ConMaskCompat-wk _ (EDef _)         _         = tt
  ConMaskCompat-wk p (ECon _ _ us)    h         = ConMaskCompatList-wk p us h
  ConMaskCompat-wk p (ERecCon _ us)   h         = ConMaskCompatList-wk p us h
  ConMaskCompat-wk p (ELam _ b)       h         = ConMaskCompat-wk (subBindKeep p) b h
  ConMaskCompat-wk p (EApp u v)       (hu , hv) = ConMaskCompat-wk p u hu , ConMaskCompat-wk p v hv
  ConMaskCompat-wk p (EProj _ u _)    hu        = ConMaskCompat-wk p u hu
  ConMaskCompat-wk p (ECase _ u bs)   (hu , hb) = ConMaskCompat-wk p u hu , ConMaskCompatBrs-wk p bs hb
  ConMaskCompat-wk _ (ELit _)         _         = tt
  ConMaskCompat-wk p (ELet _ u v)     (hu , hv) = ConMaskCompat-wk p u hu , ConMaskCompat-wk (subBindKeep p) v hv

  ConMaskCompatList-wk _ []       _         = tt
  ConMaskCompatList-wk p (u ∷ us) (hu , hs) = ConMaskCompat-wk p u hu , ConMaskCompatList-wk p us hs

  ConMaskCompatBr-wk p (EBBranch (sing _) r b) (hl , hb) = hl , ConMaskCompat-wk (subExtScopeKeep r p) b hb
  ConMaskCompatBr-wk _ (EBAbsurd _ _)   _         = tt

  ConMaskCompatBrs-wk _ EBsNil         _         = tt
  ConMaskCompatBrs-wk p (EBsCons b bs) (hb , hs) = ConMaskCompatBr-wk p b hb , ConMaskCompatBrs-wk p bs hs

  -- | `ConMaskCompat` is preserved by simultaneous substitution (`substETerm`).
  @0 ConMaskCompatSubst : List (List (List Bool)) → ESubst α β → Set
  ConMaskCompatSubst cm σ = ∀ (@0 w : Name) (k : w ∈ _) → ConMaskCompat cm (lookupESubst σ w k)

  @0 ConMaskCompatSubst-lift : ∀ {cm} {@0 y : Name} {σ : ESubst α β}
                             → ConMaskCompatSubst cm σ → ConMaskCompatSubst cm (liftBindESubst {x = y} σ)
  ConMaskCompatSubst-lift _  _ (Zero  ⟨ IsZero refl ⟩) = tt
  ConMaskCompatSubst-lift {cm = cm} {y = y} {σ = σ} hσ w (Suc n ⟨ IsSuc p ⟩) =
    transport (ConMaskCompat cm)
      (sym (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ y ⟩ inHere)) w (n ⟨ p ⟩))
                  (lookupESubst-weaken (subBindDrop subRefl) σ w (n ⟨ p ⟩))))
      (ConMaskCompat-wk (subBindDrop subRefl) (lookupESubst σ w (n ⟨ p ⟩)) (hσ w (n ⟨ p ⟩)))

  @0 ConMaskCompatSubst-extKeep : ∀ {cm} (r : Singleton rβ) {σ : ESubst α β}
                                → ConMaskCompatSubst cm σ → ConMaskCompatSubst cm (extESubstKeep r σ)
  ConMaskCompatSubst-extKeep ([] ⟨ refl ⟩)             hσ = hσ
  ConMaskCompatSubst-extKeep ((Erased y ∷ s) ⟨ refl ⟩) {σ = σ} hσ = ConMaskCompatSubst-extKeep (s ⟨ refl ⟩) (ConMaskCompatSubst-lift {y = y} {σ = σ} hσ)

  @0 ConMaskCompat-subst     : ∀ {cm} {σ : ESubst α β} → ConMaskCompatSubst cm σ → (e : ETerm α) → ConMaskCompat cm e → ConMaskCompat cm (substETerm σ e)
  @0 ConMaskCompatList-subst : ∀ {cm} {σ : ESubst α β} → ConMaskCompatSubst cm σ → (es : List (ETerm α)) → ConMaskCompatList cm es → ConMaskCompatList cm (substETermList σ es)
  @0 ConMaskCompatBr-subst   : ∀ {cm} {σ : ESubst α β} → ConMaskCompatSubst cm σ → (b : EBranch α {d = d} c) → ConMaskCompatBr cm b → ConMaskCompatBr cm (substEBranch σ b)
  @0 ConMaskCompatBrs-subst  : ∀ {cm} {σ : ESubst α β} → ConMaskCompatSubst cm σ → (bs : EBranches α d cs) → ConMaskCompatBrs cm bs → ConMaskCompatBrs cm (substEBranches σ bs)

  ConMaskCompat-subst _  EBox             _         = tt
  ConMaskCompat-subst hσ (EVar (⟨ w ⟩ k)) _         = hσ w k
  ConMaskCompat-subst _  (EDef _)         _         = tt
  ConMaskCompat-subst hσ (ECon _ _ us)    h         = ConMaskCompatList-subst hσ us h
  ConMaskCompat-subst hσ (ERecCon _ us)   h         = ConMaskCompatList-subst hσ us h
  ConMaskCompat-subst {σ = σ} hσ (ELam y b) h       = ConMaskCompat-subst (ConMaskCompatSubst-lift {y = y} {σ = σ} hσ) b h
  ConMaskCompat-subst hσ (EApp u v)       (hu , hv) = ConMaskCompat-subst hσ u hu , ConMaskCompat-subst hσ v hv
  ConMaskCompat-subst hσ (EProj _ u _)    hu        = ConMaskCompat-subst hσ u hu
  ConMaskCompat-subst hσ (ECase _ u bs)   (hu , hb) = ConMaskCompat-subst hσ u hu , ConMaskCompatBrs-subst hσ bs hb
  ConMaskCompat-subst _  (ELit _)         _         = tt
  ConMaskCompat-subst {σ = σ} hσ (ELet y u v) (hu , hv) = ConMaskCompat-subst hσ u hu , ConMaskCompat-subst (ConMaskCompatSubst-lift {y = y} {σ = σ} hσ) v hv

  ConMaskCompatList-subst _  []       _         = tt
  ConMaskCompatList-subst hσ (u ∷ us) (hu , hs) = ConMaskCompat-subst hσ u hu , ConMaskCompatList-subst hσ us hs

  ConMaskCompatBr-subst hσ (EBBranch (sing _) r b) (hl , hb) = hl , ConMaskCompat-subst (ConMaskCompatSubst-extKeep r hσ) b hb
  ConMaskCompatBr-subst _  (EBAbsurd _ _)   _         = tt

  ConMaskCompatBrs-subst _  EBsNil         _         = tt
  ConMaskCompatBrs-subst hσ (EBsCons b bs) (hb , hs) = ConMaskCompatBr-subst hσ b hb , ConMaskCompatBrs-subst hσ bs hs

  @0 ConMaskCompat-substETop-box : ∀ {@0 α} {cm} {@0 y : Name} (e : ETerm (α ▸ y)) → ConMaskCompat cm e → ConMaskCompat cm (substETop EBox e)
  ConMaskCompat-substETop-box {α = α} {cm = cm} {y = y} e h =
    ConMaskCompat-subst {cm = cm} {σ = ESCons {α = α} {β = α} {x = y} (ESWk subRefl) EBox} go e h
    where
      @0 go : ConMaskCompatSubst cm (ESCons {α = α} {β = α} {x = y} (ESWk subRefl) EBox)
      go _ (Zero  ⟨ IsZero refl ⟩) = tt
      go w (Suc n ⟨ IsSuc p ⟩)     =
        transport (ConMaskCompat cm) (sym (lookupESubst-cons-there (ESWk subRefl) EBox w (n ⟨ p ⟩))) tt

  -- | Pass 1 (`optETerm`) unconditionally preserves `ConMaskCompat`!
  @0 optETerm-ConMaskCompat         : ∀ {cm} (e : ETerm α) → ConMaskCompat cm e → ConMaskCompat cm (optETerm e)
  @0 optETermList-ConMaskCompat     : ∀ {cm} (es : List (ETerm α)) → ConMaskCompatList cm es → ConMaskCompatList cm (optETermList es)
  @0 optEBranch-ConMaskCompat       : ∀ {cm} (b : EBranch α {d = d} c) → ConMaskCompatBr cm b → ConMaskCompatBr cm (optEBranch b)
  @0 optEBranches-ConMaskCompat     : ∀ {cm} (bs : EBranches α d cs) → ConMaskCompatBrs cm bs → ConMaskCompatBrs cm (optEBranches bs)

  @0 optEApp-ConMaskCompat : ∀ {cm} (u v : ETerm α) → ConMaskCompat cm u → ConMaskCompat cm v → ConMaskCompat cm (optEApp u v)
  optEApp-ConMaskCompat EBox       _    _  _  = tt
  optEApp-ConMaskCompat (ELam _ b) EBox hb _  = ConMaskCompat-substETop-box b hb
  optEApp-ConMaskCompat (ELam _ b) (EVar _) hb hv = hb , hv
  optEApp-ConMaskCompat (ELam _ b) (EDef _) hb hv = hb , hv
  optEApp-ConMaskCompat (ELam _ b) (ECon _ _ _) hb hv = hb , hv
  optEApp-ConMaskCompat (ELam _ b) (ERecCon _ _) hb hv = hb , hv
  optEApp-ConMaskCompat (ELam _ b) (ELam _ _) hb hv = hb , hv
  optEApp-ConMaskCompat (ELam _ b) (EApp _ _) hb hv = hb , hv
  optEApp-ConMaskCompat (ELam _ b) (EProj _ _ _) hb hv = hb , hv
  optEApp-ConMaskCompat (ELam _ b) (ECase _ _ _) hb hv = hb , hv
  optEApp-ConMaskCompat (ELam _ b) (ELit _) hb hv = hb , hv
  optEApp-ConMaskCompat (ELam _ b) (ELet _ _ _) hb hv = hb , hv
  optEApp-ConMaskCompat (EVar _) _ hu hv = hu , hv
  optEApp-ConMaskCompat (EDef _) _ hu hv = hu , hv
  optEApp-ConMaskCompat (ECon _ _ _) _ hu hv = hu , hv
  optEApp-ConMaskCompat (ERecCon _ _) _ hu hv = hu , hv
  optEApp-ConMaskCompat (EApp _ _) _ hu hv = hu , hv
  optEApp-ConMaskCompat (EProj _ _ _) _ hu hv = hu , hv
  optEApp-ConMaskCompat (ECase _ _ _) _ hu hv = hu , hv
  optEApp-ConMaskCompat (ELit _) _ hu hv = hu , hv
  optEApp-ConMaskCompat (ELet _ _ _) _ hu hv = hu , hv

  @0 optEProj-ConMaskCompat : ∀ {cm} (rn : NameRec) (f : Index) (u : ETerm α) → ConMaskCompat cm u → ConMaskCompat cm (optEProj rn f u)
  optEProj-ConMaskCompat _ _ EBox _ = tt
  optEProj-ConMaskCompat _ _ (EVar _) hu = hu
  optEProj-ConMaskCompat _ _ (EDef _) hu = hu
  optEProj-ConMaskCompat _ _ (ECon _ _ _) hu = hu
  optEProj-ConMaskCompat _ _ (ERecCon _ _) hu = hu
  optEProj-ConMaskCompat _ _ (ELam _ _) hu = hu
  optEProj-ConMaskCompat _ _ (EApp _ _) hu = hu
  optEProj-ConMaskCompat _ _ (EProj _ _ _) hu = hu
  optEProj-ConMaskCompat _ _ (ECase _ _ _) hu = hu
  optEProj-ConMaskCompat _ _ (ELit _) hu = hu
  optEProj-ConMaskCompat _ _ (ELet _ _ _) hu = hu

  @0 optECase-ConMaskCompat : ∀ {cm} (d : NameData) (bs : EBranches α d (AllNameCon d)) (u : ETerm α)
                            → ConMaskCompat cm u → ConMaskCompatBrs cm bs → ConMaskCompat cm (optECase d bs u)
  optECase-ConMaskCompat _ _ EBox _ _ = tt
  optECase-ConMaskCompat _ _ (EVar _) hu hbs = hu , hbs
  optECase-ConMaskCompat _ _ (EDef _) hu hbs = hu , hbs
  optECase-ConMaskCompat _ _ (ECon _ _ _) hu hbs = hu , hbs
  optECase-ConMaskCompat _ _ (ERecCon _ _) hu hbs = hu , hbs
  optECase-ConMaskCompat _ _ (ELam _ _) hu hbs = hu , hbs
  optECase-ConMaskCompat _ _ (EApp _ _) hu hbs = hu , hbs
  optECase-ConMaskCompat _ _ (EProj _ _ _) hu hbs = hu , hbs
  optECase-ConMaskCompat _ _ (ECase _ _ _) hu hbs = hu , hbs
  optECase-ConMaskCompat _ _ (ELit _) hu hbs = hu , hbs
  optECase-ConMaskCompat _ _ (ELet _ _ _) hu hbs = hu , hbs

  @0 optELetBool-ConMaskCompat : ∀ {cm} (used : Bool) (@0 y : Name) (u : ETerm α) (v : ETerm (α ▸ y))
                               → ConMaskCompat cm u → ConMaskCompat cm v → ConMaskCompat cm (optELetBool used y u v)
  optELetBool-ConMaskCompat True  _ _ _ hu hv = hu , hv
  optELetBool-ConMaskCompat False _ _ v _  hv = ConMaskCompat-substETop-box v hv

  @0 optELet-ConMaskCompat : ∀ {cm} (@0 y : Name) (u : ETerm α) (v : ETerm (α ▸ y))
                           → ConMaskCompat cm u → ConMaskCompat cm v → ConMaskCompat cm (optELet y u v)
  optELet-ConMaskCompat _ EBox v _ hv = ConMaskCompat-substETop-box v hv
  optELet-ConMaskCompat y u@(EVar _)      v hu hv = optELetBool-ConMaskCompat (isVarUsedE Zero v) y u v hu hv
  optELet-ConMaskCompat y u@(EDef _)      v hu hv = optELetBool-ConMaskCompat (isVarUsedE Zero v) y u v hu hv
  optELet-ConMaskCompat y u@(ECon _ _ _)  v hu hv = optELetBool-ConMaskCompat (isVarUsedE Zero v) y u v hu hv
  optELet-ConMaskCompat y u@(ERecCon _ _) v hu hv = optELetBool-ConMaskCompat (isVarUsedE Zero v) y u v hu hv
  optELet-ConMaskCompat y u@(ELam _ _)    v hu hv = optELetBool-ConMaskCompat (isVarUsedE Zero v) y u v hu hv
  optELet-ConMaskCompat y u@(EApp _ _)    v hu hv = optELetBool-ConMaskCompat (isVarUsedE Zero v) y u v hu hv
  optELet-ConMaskCompat y u@(EProj _ _ _) v hu hv = optELetBool-ConMaskCompat (isVarUsedE Zero v) y u v hu hv
  optELet-ConMaskCompat y u@(ECase _ _ _) v hu hv = optELetBool-ConMaskCompat (isVarUsedE Zero v) y u v hu hv
  optELet-ConMaskCompat y u@(ELit _)      v hu hv = optELetBool-ConMaskCompat (isVarUsedE Zero v) y u v hu hv
  optELet-ConMaskCompat y u@(ELet _ _ _)  v hu hv = optELetBool-ConMaskCompat (isVarUsedE Zero v) y u v hu hv

  optETerm-ConMaskCompat EBox             _         = tt
  optETerm-ConMaskCompat (EVar _)         _         = tt
  optETerm-ConMaskCompat (EDef _)         _         = tt
  optETerm-ConMaskCompat (ECon _ _ us)    h         = optETermList-ConMaskCompat us h
  optETerm-ConMaskCompat (ERecCon _ us)   h         = optETermList-ConMaskCompat us h
  optETerm-ConMaskCompat (ELam _ b)       h         = optETerm-ConMaskCompat b h
  optETerm-ConMaskCompat (EApp u v)       (hu , hv) = optEApp-ConMaskCompat (optETerm u) (optETerm v) (optETerm-ConMaskCompat u hu) (optETerm-ConMaskCompat v hv)
  optETerm-ConMaskCompat (EProj rn u f)   hu        = optEProj-ConMaskCompat rn f (optETerm u) (optETerm-ConMaskCompat u hu)
  optETerm-ConMaskCompat (ECase d u bs)   (hu , hb) = optECase-ConMaskCompat d (optEBranches bs) (optETerm u) (optETerm-ConMaskCompat u hu) (optEBranches-ConMaskCompat bs hb)
  optETerm-ConMaskCompat (ELit _)         _         = tt
  optETerm-ConMaskCompat (ELet y u v)     (hu , hv) =
    optELet-ConMaskCompat y (optETerm u) (optETerm v) (optETerm-ConMaskCompat u hu) (optETerm-ConMaskCompat v hv)

  optETermList-ConMaskCompat []       _         = tt
  optETermList-ConMaskCompat (u ∷ us) (hu , hs) = optETerm-ConMaskCompat u hu , optETermList-ConMaskCompat us hs

  optEBranch-ConMaskCompat (EBBranch (sing _) _ b) (hl , hb) = hl , optETerm-ConMaskCompat b hb
  optEBranch-ConMaskCompat (EBAbsurd _ _)   _         = tt

  optEBranches-ConMaskCompat EBsNil         _         = tt
  optEBranches-ConMaskCompat (EBsCons b bs) (hb , hs) = optEBranch-ConMaskCompat b hb , optEBranches-ConMaskCompat bs hs

  -- | Pass 2 (`applyMasksE` + `stripLamMask` + `rewriteDefsWithMasks`) unconditionally preserves `ConMaskCompat`!
  @0 rebuildEApp-ConMaskCompat : ∀ {cm} (hd : ETerm α) (args : List (ETerm α))
                               → ConMaskCompat cm hd → ConMaskCompatList cm args → ConMaskCompat cm (rebuildEApp hd args)
  rebuildEApp-ConMaskCompat _  []       hh _         = hh
  rebuildEApp-ConMaskCompat hd (a ∷ as) hh (ha , hs) = rebuildEApp-ConMaskCompat (EApp hd a) as (hh , ha) hs

  @0 filterByMask-ConMaskCompat : ∀ {cm} (m : List Bool) (args : List (ETerm α))
                                → ConMaskCompatList cm args → ConMaskCompatList cm (filterByMask m args)
  filterByMask-ConMaskCompat []           _        h         = h
  filterByMask-ConMaskCompat (_ ∷ _)      []       _         = tt
  filterByMask-ConMaskCompat (True  ∷ ms) (a ∷ as) (ha , hs) = ha , filterByMask-ConMaskCompat ms as hs
  filterByMask-ConMaskCompat (False ∷ ms) (_ ∷ as) (_  , hs) = filterByMask-ConMaskCompat ms as hs

  @0 applyMasksE-ConMaskCompat         : ∀ {cm} (ms : List (List Bool)) (e : ETerm α) → ConMaskCompat cm e → ConMaskCompat cm (applyMasksE ms e)
  @0 applyMasksApp-ConMaskCompat       : ∀ {cm} (ms : List (List Bool)) (hd : ETerm α) (acc : List (ETerm α))
                                       → ConMaskCompat cm hd → ConMaskCompatList cm acc → ConMaskCompat cm (applyMasksApp ms hd acc)
  @0 applyMasksEList-ConMaskCompat     : ∀ {cm} (ms : List (List Bool)) (es : List (ETerm α)) → ConMaskCompatList cm es → ConMaskCompatList cm (applyMasksEList ms es)
  @0 applyMasksEBranch-ConMaskCompat   : ∀ {cm} (ms : List (List Bool)) (b : EBranch α {d = d} c) → ConMaskCompatBr cm b → ConMaskCompatBr cm (applyMasksEBranch ms b)
  @0 applyMasksEBranches-ConMaskCompat : ∀ {cm} (ms : List (List Bool)) (bs : EBranches α d cs) → ConMaskCompatBrs cm bs → ConMaskCompatBrs cm (applyMasksEBranches ms bs)

  applyMasksApp-ConMaskCompat ms (EApp u v) acc (hu , hv) hacc =
    applyMasksApp-ConMaskCompat ms u (applyMasksE ms v ∷ acc) hu (applyMasksE-ConMaskCompat ms v hv , hacc)
  applyMasksApp-ConMaskCompat {cm = cm} ms (EDef f) acc _ hacc =
    rebuildEApp-ConMaskCompat {cm = cm} (EDef f) (filterByMask (lookupMask (value (proj₂ f)) ms) acc) tt
      (filterByMask-ConMaskCompat {cm = cm} (lookupMask (value (proj₂ f)) ms) acc hacc)
  applyMasksApp-ConMaskCompat {cm = cm} ms EBox          acc hh hacc = rebuildEApp-ConMaskCompat {cm = cm} EBox acc tt hacc
  applyMasksApp-ConMaskCompat {cm = cm} ms (EVar x)      acc hh hacc = rebuildEApp-ConMaskCompat {cm = cm} (EVar x) acc tt hacc
  applyMasksApp-ConMaskCompat {cm = cm} ms (ECon d c us) acc hh hacc = rebuildEApp-ConMaskCompat {cm = cm} (applyMasksE ms (ECon d c us)) acc (applyMasksE-ConMaskCompat {cm = cm} ms (ECon d c us) hh) hacc
  applyMasksApp-ConMaskCompat {cm = cm} ms (ERecCon r u) acc hh hacc = rebuildEApp-ConMaskCompat {cm = cm} (applyMasksE ms (ERecCon r u)) acc (applyMasksE-ConMaskCompat {cm = cm} ms (ERecCon r u) hh) hacc
  applyMasksApp-ConMaskCompat {cm = cm} ms (ELam x b)    acc hh hacc = rebuildEApp-ConMaskCompat {cm = cm} (applyMasksE ms (ELam x b)) acc (applyMasksE-ConMaskCompat {cm = cm} ms (ELam x b) hh) hacc
  applyMasksApp-ConMaskCompat {cm = cm} ms (EProj r a i) acc hh hacc = rebuildEApp-ConMaskCompat {cm = cm} (applyMasksE ms (EProj r a i)) acc (applyMasksE-ConMaskCompat {cm = cm} ms (EProj r a i) hh) hacc
  applyMasksApp-ConMaskCompat {cm = cm} ms (ECase d s b) acc hh hacc = rebuildEApp-ConMaskCompat {cm = cm} (applyMasksE ms (ECase d s b)) acc (applyMasksE-ConMaskCompat {cm = cm} ms (ECase d s b) hh) hacc
  applyMasksApp-ConMaskCompat {cm = cm} ms (ELit l)      acc hh hacc = rebuildEApp-ConMaskCompat {cm = cm} (ELit l) acc tt hacc
  applyMasksApp-ConMaskCompat {cm = cm} ms (ELet x a b)  acc hh hacc = rebuildEApp-ConMaskCompat {cm = cm} (applyMasksE ms (ELet x a b)) acc (applyMasksE-ConMaskCompat {cm = cm} ms (ELet x a b) hh) hacc

  applyMasksE-ConMaskCompat _  EBox             _         = tt
  applyMasksE-ConMaskCompat _  (EVar _)         _         = tt
  applyMasksE-ConMaskCompat _  (EDef _)         _         = tt
  applyMasksE-ConMaskCompat ms (ECon _ _ us)    h         = applyMasksEList-ConMaskCompat ms us h
  applyMasksE-ConMaskCompat ms (ERecCon _ us)   h         = applyMasksEList-ConMaskCompat ms us h
  applyMasksE-ConMaskCompat ms (ELam _ b)       h         = applyMasksE-ConMaskCompat ms b h
  applyMasksE-ConMaskCompat ms (EApp u v)       (hu , hv) =
    applyMasksApp-ConMaskCompat ms u (applyMasksE ms v ∷ []) hu (applyMasksE-ConMaskCompat ms v hv , tt)
  applyMasksE-ConMaskCompat ms (EProj _ u _)    hu        = applyMasksE-ConMaskCompat ms u hu
  applyMasksE-ConMaskCompat ms (ECase _ u bs)   (hu , hb) = applyMasksE-ConMaskCompat ms u hu , applyMasksEBranches-ConMaskCompat ms bs hb
  applyMasksE-ConMaskCompat _  (ELit _)         _         = tt
  applyMasksE-ConMaskCompat ms (ELet _ u v)     (hu , hv) = applyMasksE-ConMaskCompat ms u hu , applyMasksE-ConMaskCompat ms v hv

  applyMasksEList-ConMaskCompat _  []       _         = tt
  applyMasksEList-ConMaskCompat ms (u ∷ us) (hu , hs) = applyMasksE-ConMaskCompat ms u hu , applyMasksEList-ConMaskCompat ms us hs

  applyMasksEBranch-ConMaskCompat ms (EBBranch (sing _) _ b) (hl , hb) = hl , applyMasksE-ConMaskCompat ms b hb
  applyMasksEBranch-ConMaskCompat _  (EBAbsurd _ _)   _         = tt

  applyMasksEBranches-ConMaskCompat _  EBsNil         _         = tt
  applyMasksEBranches-ConMaskCompat ms (EBsCons b bs) (hb , hs) = applyMasksEBranch-ConMaskCompat ms b hb , applyMasksEBranches-ConMaskCompat ms bs hs

  @0 stripLamMask-ConMaskCompat : ∀ {cm} (m : List Bool) (e : ETerm α) → ConMaskCompat cm e → ConMaskCompat cm (stripLamMask m e)
  stripLamMask-ConMaskCompat []           e          h = h
  stripLamMask-ConMaskCompat (True  ∷ ms) (ELam _ b) h = stripLamMask-ConMaskCompat ms b h
  stripLamMask-ConMaskCompat (False ∷ ms) (ELam _ b) h = stripLamMask-ConMaskCompat ms (substETop EBox b) (ConMaskCompat-substETop-box b h)
  stripLamMask-ConMaskCompat (True  ∷ _)  EBox          h = h
  stripLamMask-ConMaskCompat (False ∷ _)  EBox          h = h
  stripLamMask-ConMaskCompat (True  ∷ _)  (EVar _)      h = h
  stripLamMask-ConMaskCompat (False ∷ _)  (EVar _)      h = h
  stripLamMask-ConMaskCompat (True  ∷ _)  (EDef _)      h = h
  stripLamMask-ConMaskCompat (False ∷ _)  (EDef _)      h = h
  stripLamMask-ConMaskCompat (True  ∷ _)  (ECon _ _ _)  h = h
  stripLamMask-ConMaskCompat (False ∷ _)  (ECon _ _ _)  h = h
  stripLamMask-ConMaskCompat (True  ∷ _)  (ERecCon _ _) h = h
  stripLamMask-ConMaskCompat (False ∷ _)  (ERecCon _ _) h = h
  stripLamMask-ConMaskCompat (True  ∷ _)  (EApp _ _)    h = h
  stripLamMask-ConMaskCompat (False ∷ _)  (EApp _ _)    h = h
  stripLamMask-ConMaskCompat (True  ∷ _)  (EProj _ _ _) h = h
  stripLamMask-ConMaskCompat (False ∷ _)  (EProj _ _ _) h = h
  stripLamMask-ConMaskCompat (True  ∷ _)  (ECase _ _ _) h = h
  stripLamMask-ConMaskCompat (False ∷ _)  (ECase _ _ _) h = h
  stripLamMask-ConMaskCompat (True  ∷ _)  (ELit _)      h = h
  stripLamMask-ConMaskCompat (False ∷ _)  (ELit _)      h = h
  stripLamMask-ConMaskCompat (True  ∷ _)  (ELet _ _ _)  h = h
  stripLamMask-ConMaskCompat (False ∷ _)  (ELet _ _ _)  h = h

  @0 rewriteDefsWithMasks-ConMaskCompat :
      ∀ {cm} (allMasks remMasks : List (List Bool)) (bs : List (Maybe (ETerm mempty)))
    → ConMaskCompatBodies cm bs
    → ConMaskCompatBodies cm (rewriteDefsWithMasks allMasks remMasks bs)
  rewriteDefsWithMasks-ConMaskCompat _ _ [] _ = tt
  rewriteDefsWithMasks-ConMaskCompat allMs [] (Nothing ∷ bs) h =
    rewriteDefsWithMasks-ConMaskCompat allMs [] bs h
  rewriteDefsWithMasks-ConMaskCompat {cm = cm} allMs [] (Just e ∷ bs) (he , hs) =
    optETerm-ConMaskCompat {cm = cm} (applyMasksE allMs e) (applyMasksE-ConMaskCompat {cm = cm} allMs e he)
    , rewriteDefsWithMasks-ConMaskCompat {cm = cm} allMs [] bs hs
  rewriteDefsWithMasks-ConMaskCompat allMs (_ ∷ rms) (Nothing ∷ bs) h =
    rewriteDefsWithMasks-ConMaskCompat allMs rms bs h
  rewriteDefsWithMasks-ConMaskCompat {cm = cm} allMs (m ∷ rms) (Just e ∷ bs) (he , hs) =
    optETerm-ConMaskCompat {cm = cm} (applyMasksE allMs (stripLamMask m e))
      (applyMasksE-ConMaskCompat {cm = cm} allMs (stripLamMask m e) (stripLamMask-ConMaskCompat {cm = cm} m e he))
    , rewriteDefsWithMasks-ConMaskCompat {cm = cm} allMs rms bs hs

