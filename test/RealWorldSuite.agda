{-# OPTIONS --prop #-}
module RealWorldSuite where

open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.Equality

------------------------------------------------------------------------
-- Part 1: Stdlib-style Typeclass Hierarchy (`instance`, `do`, `public`)
------------------------------------------------------------------------

record Semigroup {ℓ : Level} (A : Set ℓ) : Set ℓ where
  infixr 5 _<>_
  field
    _<>_ : A → A → A
open Semigroup {{...}} public

record Monoid {ℓ : Level} (A : Set ℓ) : Set ℓ where
  field
    overlap {{super}} : Semigroup A
    mempty : A
open Monoid {{...}} public

appendList : {ℓ : Level} {A : Set ℓ} → List A → List A → List A
appendList []       ys = ys
appendList (x ∷ xs) ys = x ∷ appendList xs ys

instance
  SemigroupNat : Semigroup Nat
  SemigroupNat = record { _<>_ = _+_ }

  MonoidNat : Monoid Nat
  MonoidNat = record { super = SemigroupNat ; mempty = 0 }

  SemigroupList : {ℓ : Level} {A : Set ℓ} → Semigroup (List A)
  SemigroupList = record { _<>_ = appendList }

  MonoidList : {ℓ : Level} {A : Set ℓ} → Monoid (List A)
  MonoidList = record { super = SemigroupList ; mempty = [] }

mconcat : {ℓ : Level} {A : Set ℓ} {{M : Monoid A}} → List A → A
mconcat []       = mempty
mconcat (x ∷ xs) = x <> mconcat xs

testMconcatNat : mconcat (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ 10
testMconcatNat = refl

record Functor {ℓ : Level} (F : Set ℓ → Set ℓ) : Set (lsuc ℓ) where
  field
    fmap : {A B : Set ℓ} → (A → B) → F A → F B
open Functor {{...}} public

record Monad {ℓ : Level} (M : Set ℓ → Set ℓ) : Set (lsuc ℓ) where
  field
    overlap {{functor}} : Functor M
    pureM : {A : Set ℓ} → A → M A
    _>>=_ : {A B : Set ℓ} → M A → (A → M B) → M B
open Monad {{...}} public

mapMaybe : {ℓ : Level} {A B : Set ℓ} → (A → B) → Maybe A → Maybe B
mapMaybe f nothing  = nothing
mapMaybe f (just x) = just (f x)

bindMaybe : {ℓ : Level} {A B : Set ℓ} → Maybe A → (A → Maybe B) → Maybe B
bindMaybe nothing  k = nothing
bindMaybe (just x) k = k x

instance
  FunctorMaybe : {ℓ : Level} → Functor {ℓ} Maybe
  FunctorMaybe = record { fmap = mapMaybe }

  MonadMaybe : {ℓ : Level} → Monad {ℓ} Maybe
  MonadMaybe = record { functor = FunctorMaybe ; pureM = just ; _>>=_ = bindMaybe }

addMaybes : Maybe Nat → Maybe Nat → Maybe Nat
addMaybes mx my = do
  x ← mx
  y ← my
  pureM (x + y)

testDoMaybe1 : addMaybes (just 3) (just 4) ≡ just 7
testDoMaybe1 = refl

testDoMaybe2 : addMaybes (just 3) nothing ≡ nothing
testDoMaybe2 = refl

------------------------------------------------------------------------
-- Part 2: Verified Insertion Sort with `Prop` Sortedness Proofs
------------------------------------------------------------------------

-- Decidable comparison `m ≤ᵇ n`
_≤ᵇ_ : Nat → Nat → Bool
zero  ≤ᵇ _     = true
suc _ ≤ᵇ zero  = false
suc m ≤ᵇ suc n = m ≤ᵇ n

-- Proof-irrelevant ordering in `Prop` (completely erased at runtime!)
data _≤ᵖ_ : Nat → Nat → Prop where
  z≤ᵖ : {n : Nat} → zero ≤ᵖ n
  s≤ᵖ : {m n : Nat} → m ≤ᵖ n → suc m ≤ᵖ suc n

-- Proof-irrelevant `AllLeq x xs` ("x ≤ every element of xs") and `Sorted xs`
data AllLeq (x : Nat) : List Nat → Prop where
  allNil  : AllLeq x []
  allCons : {y : Nat} {ys : List Nat} → x ≤ᵖ y → AllLeq x ys → AllLeq x (y ∷ ys)

data Sorted : List Nat → Prop where
  sNil  : Sorted []
  sCons : {x : Nat} {xs : List Nat} → AllLeq x xs → Sorted xs → Sorted (x ∷ xs)

≤ᵖ-trans : {a b c : Nat} → a ≤ᵖ b → b ≤ᵖ c → a ≤ᵖ c
≤ᵖ-trans z≤ᵖ       _         = z≤ᵖ
≤ᵖ-trans (s≤ᵖ p)   (s≤ᵖ q)   = s≤ᵖ (≤ᵖ-trans p q)

≤ᵇ-sound : (m n : Nat) → (m ≤ᵇ n) ≡ true → m ≤ᵖ n
≤ᵇ-sound zero    n       _ = z≤ᵖ
≤ᵇ-sound (suc m) (suc n) p = s≤ᵖ (≤ᵇ-sound m n p)

≤ᵇ-false-flip : (m n : Nat) → (m ≤ᵇ n) ≡ false → n ≤ᵖ m
≤ᵇ-false-flip (suc m) zero    _ = z≤ᵖ
≤ᵇ-false-flip (suc m) (suc n) p = s≤ᵖ (≤ᵇ-false-flip m n p)

allLeq-weaken : {x y : Nat} {xs : List Nat} → x ≤ᵖ y → AllLeq y xs → AllLeq x xs
allLeq-weaken p allNil          = allNil
allLeq-weaken p (allCons q ays) = allCons (≤ᵖ-trans p q) (allLeq-weaken p ays)

-- Executable insertion sort (clean runtime computation!)
insert : Nat → List Nat → List Nat
insert x []       = x ∷ []
insert x (y ∷ ys) with x ≤ᵇ y
... | true  = x ∷ y ∷ ys
... | false = y ∷ insert x ys

sort : List Nat → List Nat
sort []       = []
sort (x ∷ xs) = insert x (sort xs)

-- Proof-irrelevant sortedness lemmas (100% erased to □ in λ□ / Haskell!)
insert-allLeq : (z x : Nat) (xs : List Nat) → z ≤ᵖ x → AllLeq z xs → AllLeq z (insert x xs)
insert-allLeq z x []       zx allNil = allCons zx allNil
insert-allLeq z x (y ∷ ys) zx (allCons zy ays) with x ≤ᵇ y
... | true  = allCons zx (allCons zy ays)
... | false = allCons zy (insert-allLeq z x ys zx ays)

insert-sorted : (x : Nat) (xs : List Nat) → Sorted xs → Sorted (insert x xs)
insert-sorted x []       sNil            = sCons allNil sNil
insert-sorted x (y ∷ ys) (sCons ays sys) with x ≤ᵇ y in eq
... | true  =
  let xy = ≤ᵇ-sound x y eq
  in sCons (allCons xy (allLeq-weaken xy ays)) (sCons ays sys)
... | false =
  let yx = ≤ᵇ-false-flip x y eq
  in sCons (insert-allLeq y x ys yx ays) (insert-sorted x ys sys)

sort-sorted : (xs : List Nat) → Sorted (sort xs)
sort-sorted []       = sNil
sort-sorted (x ∷ xs) = insert-sorted x (sort xs) (sort-sorted xs)

testSort : sort (5 ∷ 2 ∷ 4 ∷ 1 ∷ 3 ∷ []) ≡ (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ [])
testSort = refl

------------------------------------------------------------------------
-- Part 3: Intrinsically Typed STLC Interpreter (De Bruijn GADT!)
------------------------------------------------------------------------

infixr 5 _⇒_
data Ty : Set where
  tNat  : Ty
  tBool : Ty
  _⇒_   : Ty → Ty → Ty

Ctx : Set
Ctx = List Ty

data Var : Ctx → Ty → Set where
  vz : {Γ : Ctx} {A : Ty} → Var (A ∷ Γ) A
  vs : {Γ : Ctx} {A B : Ty} → Var Γ A → Var (B ∷ Γ) A

data Tm (Γ : Ctx) : Ty → Set where
  tVar  : {A : Ty} → Var Γ A → Tm Γ A
  tLam  : {A B : Ty} → Tm (A ∷ Γ) B → Tm Γ (A ⇒ B)
  tApp  : {A B : Ty} → Tm Γ (A ⇒ B) → Tm Γ A → Tm Γ B
  tNatL : Nat → Tm Γ tNat
  tBoolL : Bool → Tm Γ tBool
  tAdd  : Tm Γ tNat → Tm Γ tNat → Tm Γ tNat
  tIf   : {A : Ty} → Tm Γ tBool → Tm Γ A → Tm Γ A → Tm Γ A

-- Semantic interpretation of types (large elimination into Set!)
⟦_⟧ᵀ : Ty → Set
⟦ tNat ⟧ᵀ    = Nat
⟦ tBool ⟧ᵀ   = Bool
⟦ A ⇒ B ⟧ᵀ   = ⟦ A ⟧ᵀ → ⟦ B ⟧ᵀ

data Env : Ctx → Set where
  eNil  : Env []
  eCons : {Γ : Ctx} {A : Ty} → ⟦ A ⟧ᵀ → Env Γ → Env (A ∷ Γ)

lookupEnv : {Γ : Ctx} {A : Ty} → Env Γ → Var Γ A → ⟦ A ⟧ᵀ
lookupEnv (eCons v _) vz     = v
lookupEnv (eCons _ e) (vs x) = lookupEnv e x

eval : {Γ : Ctx} {A : Ty} → Tm Γ A → Env Γ → ⟦ A ⟧ᵀ
eval (tVar x)     env = lookupEnv env x
eval (tLam b)     env = λ v → eval b (eCons v env)
eval (tApp f a)   env = eval f env (eval a env)
eval (tNatL n)    _   = n
eval (tBoolL b)   _   = b
eval (tAdd e1 e2) env = eval e1 env + eval e2 env
eval (tIf c t f)  env with eval c env
... | true  = eval t env
... | false = eval f env

-- Church-style twice: (λ f → λ x → f (f x)) (λ n → n + 1) 3
twiceTm : Tm [] ((tNat ⇒ tNat) ⇒ (tNat ⇒ tNat))
twiceTm = tLam (tLam (tApp (tVar (vs vz)) (tApp (tVar (vs vz)) (tVar vz))))

incTm : Tm [] (tNat ⇒ tNat)
incTm = tLam (tAdd (tVar vz) (tNatL 1))

progTwice : Tm [] tNat
progTwice = tApp (tApp twiceTm incTm) (tNatL 3)

progIf : Tm [] tNat
progIf = tIf (tBoolL true) (tNatL 4) (tNatL 9)

testEvalTwice : eval progTwice eNil ≡ 5
testEvalTwice = refl

testEvalIf : eval progIf eNil ≡ 4
testEvalIf = refl

------------------------------------------------------------------------
-- Part 4: Agda `rewrite` Arithmetic Commutativity Proofs
------------------------------------------------------------------------

add-zero-r : (n : Nat) → n + 0 ≡ n
add-zero-r zero    = refl
add-zero-r (suc n) rewrite add-zero-r n = refl

add-suc-r : (m n : Nat) → m + suc n ≡ suc (m + n)
add-suc-r zero    n = refl
add-suc-r (suc m) n rewrite add-suc-r m n = refl

add-comm : (m n : Nat) → m + n ≡ n + m
add-comm zero    n rewrite add-zero-r n = refl
add-comm (suc m) n rewrite add-comm m n | add-suc-r n m = refl
