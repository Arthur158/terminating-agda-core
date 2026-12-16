{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.CoreMetatheory
  using (minOrder-comm; minOrder-assoc; minOrder-idL; minOrder-idR; compOrder-assoc;
         compOrder-distrib-minL; compOrder-distrib-minR; compOrder-zeroR; eqOrder-refl)

module Agda.Core.Metatheory.MatrixProduct
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

data Width : Index → SizeRow → Set where
  nil : Width Zero []
  cons : ∀ {n o r} → Width n r → Width (Suc n) (o ∷ r)

data Columns (n : Index) : CallMat → Set where
  empty : Columns n []
  row : ∀ {r m} → Width n r → Columns n m → Columns n (r ∷ m)

private variable
  n : Index
  r s : SizeRow
  m : CallMat

@0 eqRow-refl : ∀ r → eqRow r r ≡ True
eqRow-refl [] = refl
eqRow-refl (a ∷ r) rewrite eqOrder-refl a = eqRow-refl r

@0 eqMat-refl : ∀ m → eqMat m m ≡ True
eqMat-refl [] = refl
eqMat-refl (r ∷ m) rewrite eqRow-refl r = eqMat-refl m

@0 unknown-width : ∀ n → Width n (unknownRow n)
unknown-width Zero = nil
unknown-width (Suc n) = cons (unknown-width n)

@0 scale-width : ∀ o → Width n r → Width n (scaleRow o r)
scale-width o nil = nil
scale-width o (cons h) = cons (scale-width o h)

@0 join-width : Width n r → Width n s → Width n (joinRows r s)
join-width nil nil = nil
join-width (cons h) (cons k) = cons (join-width h k)

@0 product-width : ∀ r → Columns n m → Width n (mulRowMat n r m)
product-width {n} [] h = unknown-width n
product-width {n} (_ ∷ _) empty = unknown-width n
product-width (o ∷ os) (row h k) = join-width (scale-width o h) (product-width os k)

@0 product-columns : ∀ a → Columns n m → Columns n (mulMat n a m)
product-columns [] h = empty
product-columns (r ∷ rs) h = row (product-width r h) (product-columns rs h)

private
  @0 neutral : Width n r → joinRows (unknownRow n) r ≡ r
  neutral nil = refl
  neutral (cons {o = o} h) rewrite minOrder-idL o | neutral h = refl

  @0 neutral-r : Width n r → joinRows r (unknownRow n) ≡ r
  neutral-r nil = refl
  neutral-r (cons {o = o} h) rewrite minOrder-idR o | neutral-r h = refl

  @0 shuffle : ∀ a b c d → minOrder (minOrder a b) (minOrder c d) ≡ minOrder (minOrder a c) (minOrder b d)
  shuffle a b c d rewrite minOrder-assoc a b (minOrder c d) | sym (minOrder-assoc b c d)
    | minOrder-comm b c | minOrder-assoc c b d | minOrder-assoc a c (minOrder b d) = refl

  @0 exchange : ∀ {a b c d} → Width n a → Width n b → Width n c → Width n d →
    joinRows (joinRows a b) (joinRows c d) ≡ joinRows (joinRows a c) (joinRows b d)
  exchange nil nil nil nil = refl
  exchange (cons {o = a} h) (cons {o = b} i) (cons {o = c} j) (cons {o = d} k)
    rewrite shuffle a b c d | exchange h i j k = refl

  @0 scale-join : ∀ a → Width n r → Width n s →
    scaleRow a (joinRows r s) ≡ joinRows (scaleRow a r) (scaleRow a s)
  scale-join a nil nil = refl
  scale-join a (cons {o = b} h) (cons {o = c} k)
    rewrite compOrder-distrib-minL a b c | scale-join a h k = refl

  @0 join-scale : ∀ a b r → scaleRow (minOrder a b) r ≡ joinRows (scaleRow a r) (scaleRow b r)
  join-scale a b [] = refl
  join-scale a b (c ∷ r) rewrite compOrder-distrib-minR a b c | join-scale a b r = refl

  @0 scale-scale : ∀ a b r → scaleRow (compOrder a b) r ≡ scaleRow a (scaleRow b r)
  scale-scale a b [] = refl
  scale-scale a b (c ∷ r) rewrite compOrder-assoc a b c | scale-scale a b r = refl

  @0 zero-scale : ∀ a n → scaleRow a (unknownRow n) ≡ unknownRow n
  zero-scale a Zero = refl
  zero-scale a (Suc n) rewrite compOrder-zeroR a | zero-scale a n = refl

  @0 scale-zero : Width n r → scaleRow OUn r ≡ unknownRow n
  scale-zero nil = refl
  scale-zero (cons h) rewrite scale-zero h = refl

  @0 zero-product : ∀ k → Columns n m → mulRowMat n (unknownRow k) m ≡ unknownRow n
  zero-product Zero h = refl
  zero-product (Suc k) empty = refl
  zero-product {n} (Suc k) (row h hs) rewrite scale-zero h | zero-product k hs =
    neutral (unknown-width n)

  @0 linear : ∀ a r → Columns n m →
    mulRowMat n (scaleRow a r) m ≡ scaleRow a (mulRowMat n r m)
  linear {n} a [] h = sym (zero-scale a n)
  linear {n} a (_ ∷ _) empty = sym (zero-scale a n)
  linear a (b ∷ r) (row {r = s} h hs) rewrite scale-scale a b s | linear a r hs =
    sym (scale-join a (scale-width b h) (product-width r hs))

  @0 additive : ∀ r s → Columns n m →
    mulRowMat n (joinRows r s) m ≡ joinRows (mulRowMat n r m) (mulRowMat n s m)
  additive [] s h = sym (neutral (product-width s h))
  additive (a ∷ r) [] h = sym (neutral-r (product-width (a ∷ r) h))
  additive {n} (a ∷ r) (b ∷ s) empty = sym (neutral (unknown-width n))
  additive (a ∷ r) (b ∷ s) (row {r = t} h hs)
    rewrite join-scale a b t | additive r s hs =
      exchange (scale-width a h) (scale-width b h) (product-width r hs) (product-width s hs)

  @0 row-assoc : ∀ k r y → Columns n m →
    mulRowMat n (mulRowMat k r y) m ≡ mulRowMat n r (mulMat n y m)
  row-assoc k [] y h = zero-product k h
  row-assoc k (_ ∷ _) [] h = zero-product k h
  row-assoc k (a ∷ r) (b ∷ y) h
    rewrite additive (scaleRow a b) (mulRowMat k r y) h | linear a b h | row-assoc k r y h = refl

-- Only the rightmost factor needs a width invariant. Padding in the
-- intermediate product contributes no information to the final result.
@0 associative : ∀ k x y → Columns n m →
  mulMat n (mulMat k x y) m ≡ mulMat n x (mulMat n y m)
associative k [] y h = refl
associative k (r ∷ rs) y h rewrite row-assoc k r y h | associative k rs y h = refl
