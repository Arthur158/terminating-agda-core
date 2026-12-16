{-# OPTIONS --erasure #-}
module ErasedQty where

open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Equality

------------------------------------------------------------------------
-- 1. Basic & Higher-Order `@0` Function Arguments
------------------------------------------------------------------------

const0 : {A : Set} → A → @0 Nat → A
const0 x _ = x

apply0 : ((@0 _ : Nat) → Bool) → (@0 _ : Nat) → Bool
apply0 f x = f x

useApply0 : apply0 (λ _ → true) 99 ≡ true
useApply0 = refl

-- Top-level `@0` definition (completely erased to `□` at runtime!)
@0 ghostDouble : Nat → Nat
ghostDouble zero    = zero
ghostDouble (suc n) = suc (suc (ghostDouble n))

-- Dependent split before an `@0` parameter (tests `mkCorePi Q0` generalization!)
pick0 : (b : Bool) → (@0 n : Nat) → Nat → Nat
pick0 true  n x = const0 (x + 1) (ghostDouble n)
pick0 false n x = const0 x n

testPick0 : pick0 true 5 10 ≡ 11
testPick0 = refl

------------------------------------------------------------------------
-- 2. Length-Indexed Vectors with `@0` Length Field (Zero Runtime Index!)
------------------------------------------------------------------------

data Vec0 (A : Set) : @0 Nat → Set where
  vnil0  : Vec0 A zero
  vcons0 : {@0 n : Nat} → A → Vec0 A n → Vec0 A (suc n)

vhead0 : {@0 A : Set} {@0 n : Nat} → Vec0 A (suc n) → A
vhead0 (vcons0 x _) = x

vtail0 : {@0 A : Set} {@0 n : Nat} → Vec0 A (suc n) → Vec0 A n
vtail0 (vcons0 _ xs) = xs

vmap0 : {@0 A B : Set} {@0 n : Nat} → (A → B) → Vec0 A n → Vec0 B n
vmap0 f vnil0         = vnil0
vmap0 f (vcons0 x xs) = vcons0 (f x) (vmap0 f xs)

vappend0 : {@0 A : Set} {@0 m n : Nat} → Vec0 A m → Vec0 A n → Vec0 A (m + n)
vappend0 vnil0         ys = ys
vappend0 (vcons0 x xs) ys = vcons0 x (vappend0 xs ys)

vec12 : Vec0 Nat 2
vec12 = vcons0 1 (vcons0 2 vnil0)

vec34 : Vec0 Nat 2
vec34 = vcons0 3 (vcons0 4 vnil0)

vec1234 : Vec0 Nat 4
vec1234 = vappend0 vec12 vec34

testVec0 : vhead0 (vtail0 (vmap0 (λ n → n + 10) vec1234)) ≡ 12
testVec0 = refl

------------------------------------------------------------------------
-- 3. Record with `@0` Erased Witness Field
------------------------------------------------------------------------

record Subset0 (A : Set) (P : A → Set) : Set where
  constructor mkSubset0
  field
    val0     : A
    @0 wit0  : P val0
open Subset0

addVal0 : {@0 P : Nat → Set} → Subset0 Nat P → Nat → Nat
addVal0 s k = val0 s + k

posFive : Subset0 Nat (λ n → n ≡ 5)
posFive = mkSubset0 5 refl

testSubset0 : addVal0 posFive 2 ≡ 7
testSubset0 = refl

-- Record with LEADING `@0` field (tests `EProj` slot remapping: field 1 → slot 0!)
record Tagged0 (A : Set) : Set where
  constructor mkTagged0
  field
    @0 tag0  : Nat
    payload0 : A
open Tagged0

addTagged0 : Tagged0 Nat → Nat → Nat
addTagged0 t k = payload0 t + k

taggedTen : Tagged0 Nat
taggedTen = mkTagged0 999 10

testTagged0 : addTagged0 taggedTen 5 ≡ 15
testTagged0 = refl

------------------------------------------------------------------------
-- 4. Fully `@0`-Erased Intrinsically Typed STLC GADT Interpreter!
--    Both `Ctx` and `Ty` are `@0` everywhere: zero runtime types/contexts
--    and forced `lazyMatch` splits eliminated completely at runtime!
------------------------------------------------------------------------

infixr 5 _⇒_
data Ty : Set where
  tNat  : Ty
  tBool : Ty
  _⇒_   : Ty → Ty → Ty

Ctx : Set
Ctx = List Ty

data Var0 : @0 Ctx → @0 Ty → Set where
  vz0 : {@0 Γ : Ctx} {@0 A : Ty} → Var0 (A ∷ Γ) A
  vs0 : {@0 Γ : Ctx} {@0 A B : Ty} → Var0 Γ A → Var0 (B ∷ Γ) A

data Tm0 (@0 Γ : Ctx) : @0 Ty → Set where
  tVar0   : {@0 A : Ty} → Var0 Γ A → Tm0 Γ A
  tLam0   : {@0 A B : Ty} → Tm0 (A ∷ Γ) B → Tm0 Γ (A ⇒ B)
  tApp0   : {@0 A B : Ty} → Tm0 Γ (A ⇒ B) → Tm0 Γ A → Tm0 Γ B
  tNatL0  : Nat → Tm0 Γ tNat
  tBoolL0 : Bool → Tm0 Γ tBool
  tAdd0   : Tm0 Γ tNat → Tm0 Γ tNat → Tm0 Γ tNat
  tIf0    : {@0 A : Ty} → Tm0 Γ tBool → Tm0 Γ A → Tm0 Γ A → Tm0 Γ A

⟦_⟧ᵀ : Ty → Set
⟦ tNat ⟧ᵀ  = Nat
⟦ tBool ⟧ᵀ = Bool
⟦ A ⇒ B ⟧ᵀ = ⟦ A ⟧ᵀ → ⟦ B ⟧ᵀ

data Env0 : @0 Ctx → Set where
  eNil0  : Env0 []
  eCons0 : {@0 Γ : Ctx} {@0 A : Ty} → ⟦ A ⟧ᵀ → Env0 Γ → Env0 (A ∷ Γ)

lookupEnv0 : {@0 Γ : Ctx} {@0 A : Ty} → Env0 Γ → Var0 Γ A → ⟦ A ⟧ᵀ
lookupEnv0 (eCons0 v _) vz0     = v
lookupEnv0 (eCons0 _ e) (vs0 x) = lookupEnv0 e x

eval0 : {@0 Γ : Ctx} {@0 A : Ty} → Tm0 Γ A → Env0 Γ → ⟦ A ⟧ᵀ
eval0 (tVar0 x)     env = lookupEnv0 env x
eval0 (tLam0 b)     env = λ v → eval0 b (eCons0 v env)
eval0 (tApp0 f a)   env = eval0 f env (eval0 a env)
eval0 (tNatL0 n)    _   = n
eval0 (tBoolL0 b)   _   = b
eval0 (tAdd0 e1 e2) env = eval0 e1 env + eval0 e2 env
eval0 (tIf0 c t f)  env with eval0 c env
... | true  = eval0 t env
... | false = eval0 f env

twiceTm0 : Tm0 [] ((tNat ⇒ tNat) ⇒ (tNat ⇒ tNat))
twiceTm0 = tLam0 (tLam0 (tApp0 (tVar0 (vs0 vz0)) (tApp0 (tVar0 (vs0 vz0)) (tVar0 vz0))))

incTm0 : Tm0 [] (tNat ⇒ tNat)
incTm0 = tLam0 (tAdd0 (tVar0 vz0) (tNatL0 1))

progTwice0 : Tm0 [] tNat
progTwice0 = tApp0 (tApp0 twiceTm0 incTm0) (tNatL0 3)

progIf0 : Tm0 [] tNat
progIf0 = tIf0 (tBoolL0 true) (tNatL0 4) (tNatL0 9)

testEvalTwice0 : eval0 progTwice0 eNil0 ≡ 5
testEvalTwice0 = refl

testEvalIf0 : eval0 progIf0 eNil0 ≡ 4
testEvalIf0 = refl
