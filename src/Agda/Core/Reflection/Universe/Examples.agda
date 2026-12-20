{-# OPTIONS --erasure #-}

-- Executable end-to-end demonstrations of universe-polymorphic reflection:
--   1. Native Agda declarations reflected via `R.getType` / `R.withReconstructed`.
--   2. Translation into `Universe.Syntax` and Core `RawType` / `RawSignature`.
--   3. Core checker acceptance (`verify` / `checkCore`) on translated functions
--      and universe-polymorphic datatypes (`Option`, `Pair`).
--   4. Native reconstruction (`reconstructType`) and elaboration via `unquote`.
--   5. Negative tests for malformed universe terms and bad universe annotations.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_; Setω)
import Agda.Builtin.Reflection as R
open import Agda.Builtin.Bool using () renaming (true to btrue)
open import Agda.Builtin.String using (primStringFromList)
open import Agda.Core.Prelude hiding (const)
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection using (metaFuel)
open import Agda.Core.Reflection.Checked using (verify; Accepted; require)
open import Agda.Core.Reflection.Universe.Syntax
open import Agda.Core.Reflection.Universe.Quotation
open import Agda.Core.Reflection.Universe.Reconstruction
open import Agda.Core.Reflection.Universe.Translation

module Agda.Core.Reflection.Universe.Examples where

budget : Fuel
budget = metaFuel 96

IsLeft : ∀ {A B : Set} → Either A B → Set
IsLeft (Left _)  = ⊤
IsLeft (Right _) = ⊥

IsRight : ∀ {A B : Set} → Either A B → Set
IsRight (Left _)  = ⊥
IsRight (Right _) = ⊤

-- Macro helper: quote the native Agda type of any declaration as an `R.Term`.
macro
  reflectTypeOf : R.Name → R.Term → R.TC ⊤
  reflectTypeOf n hole = R.withReconstructed btrue (
    R.bindTC (R.getType n) λ ty →
    R.bindTC (R.quoteTC ty) (R.unify hole))

-- Macro helper: splice a reconstructed `R.Term` directly as an Agda type expression.
macro
  spliceType : Either String R.Term → R.Term → R.TC ⊤
  spliceType (Right t) hole = R.unify hole t
  spliceType (Left msg) _   = R.typeError (R.strErr (primStringFromList msg) ∷ [])

------------------------------------------------------------------------
-- 1. Realistic native Agda declarations (implicit + explicit variants)

identity : ∀ {ℓ} {A : Set ℓ} → A → A
identity x = x

identityExp : (ℓ : Level) (A : Set ℓ) → A → A
identityExp ℓ A x = x

const : ∀ {a b} {A : Set a} {B : Set b} → A → B → A
const x y = x

constExp : (a b : Level) (A : Set a) (B : Set b) → A → B → A
constExp a b A B x y = x

compose : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → (B → C) → (A → B) → A → C
compose f g x = f (g x)

composeExp : (a b c : Level) (A : Set a) (B : Set b) (C : Set c) → (B → C) → (A → B) → A → C
composeExp a b c A B C f g x = f (g x)

data Option {ℓ} (A : Set ℓ) : Set ℓ where
  absent  : Option A
  present : A → Option A

data Pair {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  pair : A → B → Pair A B

-- Functions returning types, higher universes, nested lsuc/max, mixed binders.
liftSet : (ℓ : Level) → Set (lsuc ℓ)
liftSet ℓ = Set ℓ

Endo : ∀ {ℓ} → Set ℓ → Set ℓ
Endo A = A → A

higherSet1 : Set₁
higherSet1 = Set

higherSet2 : Set₂
higherSet2 = Set₁

higherSetOmega : Setω
higherSetOmega = ∀ {ℓ} → Set ℓ

nestedSucMax : ∀ {a b} → Set (lsuc (a ⊔ lsuc b)) → Set (lsuc (a ⊔ lsuc b))
nestedSucMax X = X

mixedBindersTy : (a : Level) (A : Set a) (b : Level) → A → Set (lsuc (a ⊔ b))
mixedBindersTy a A b _ = Set (a ⊔ b)

------------------------------------------------------------------------
-- 2. Reflected native types & translation success (Stage 1)

rawRefl-identity     = reflectTypeOf identity
rawRefl-identityExp  = reflectTypeOf identityExp
rawRefl-const        = reflectTypeOf const
rawRefl-constExp     = reflectTypeOf constExp
rawRefl-compose      = reflectTypeOf compose
rawRefl-composeExp   = reflectTypeOf composeExp
rawRefl-Option       = reflectTypeOf Option
rawRefl-Pair         = reflectTypeOf Pair
rawRefl-liftSet      = reflectTypeOf liftSet
rawRefl-Endo         = reflectTypeOf Endo
rawRefl-higherSet1   = reflectTypeOf higherSet1
rawRefl-higherSet2   = reflectTypeOf higherSet2
rawRefl-higherOmega  = reflectTypeOf higherSetOmega
rawRefl-nestedSucMax = reflectTypeOf nestedSucMax
rawRefl-mixedBinders = reflectTypeOf mixedBindersTy

-- Certified quotation + formation sort inference (`quoteCheckedType`).
q-identity     = quoteCheckedType [] uEmpty rawRefl-identity
q-identityExp  = quoteCheckedType [] uEmpty rawRefl-identityExp
q-const        = quoteCheckedType [] uEmpty rawRefl-const
q-constExp     = quoteCheckedType [] uEmpty rawRefl-constExp
q-compose      = quoteCheckedType [] uEmpty rawRefl-compose
q-composeExp   = quoteCheckedType [] uEmpty rawRefl-composeExp
q-Option       = quoteCheckedType [] uEmpty rawRefl-Option
q-Pair         = quoteCheckedType [] uEmpty rawRefl-Pair
q-liftSet      = quoteCheckedType [] uEmpty rawRefl-liftSet
q-Endo         = quoteCheckedType [] uEmpty rawRefl-Endo
q-higherSet1   = quoteCheckedType [] uEmpty rawRefl-higherSet1
q-higherSet2   = quoteCheckedType [] uEmpty rawRefl-higherSet2
q-higherOmega  = quoteCheckedType [] uEmpty rawRefl-higherOmega
q-nestedSucMax = quoteCheckedType [] uEmpty rawRefl-nestedSucMax
q-mixedBinders = quoteCheckedType [] uEmpty rawRefl-mixedBinders

-- Verify translation succeeds on every reflected native declaration.
ok-identity     : IsRight q-identity
ok-identity     = tt
ok-identityExp  : IsRight q-identityExp
ok-identityExp  = tt
ok-const        : IsRight q-const
ok-const        = tt
ok-constExp     : IsRight q-constExp
ok-constExp     = tt
ok-compose      : IsRight q-compose
ok-compose      = tt
ok-composeExp   : IsRight q-composeExp
ok-composeExp   = tt
ok-Option       : IsRight q-Option
ok-Option       = tt
ok-Pair         : IsRight q-Pair
ok-Pair         = tt
ok-liftSet      : IsRight q-liftSet
ok-liftSet      = tt
ok-Endo         : IsRight q-Endo
ok-Endo         = tt
ok-higherSet1   : IsRight q-higherSet1
ok-higherSet1   = tt
ok-higherSet2   : IsRight q-higherSet2
ok-higherSet2   = tt
ok-higherOmega  : IsRight q-higherOmega
ok-higherOmega  = tt
ok-nestedSucMax : IsRight q-nestedSucMax
ok-nestedSucMax = tt
ok-mixedBinders : IsRight q-mixedBinders
ok-mixedBinders = tt

-- Exact inferred formation sorts:
--   universe-polymorphic functions live in `Setω` (`uInf 0`);
--   `Set₁ : Set₂`, `Set₂ : Set₃`, `Setω : Setω₁`.
sortOf : Either String (QuotedChecked uEmpty) → Maybe (USort 0)
sortOf (Right qc) = Just (qcSort qc)
sortOf (Left _)   = Nothing

sort-identity : sortOf q-identity ≡ Just (uInf 0)
sort-identity = refl

sort-const : sortOf q-const ≡ Just (uInf 0)
sort-const = refl

sort-compose : sortOf q-compose ≡ Just (uInf 0)
sort-compose = refl

sort-Option : sortOf q-Option ≡ Just (uInf 0)
sort-Option = refl

sort-Pair : sortOf q-Pair ≡ Just (uInf 0)
sort-Pair = refl

sort-liftSet : sortOf q-liftSet ≡ Just (uInf 0)
sort-liftSet = refl

sort-nestedSucMax : sortOf q-nestedSucMax ≡ Just (uInf 0)
sort-nestedSucMax = refl

sort-mixedBinders : sortOf q-mixedBinders ≡ Just (uInf 0)
sort-mixedBinders = refl

sort-higherSet1 : sortOf q-higherSet1 ≡ Just (uSet (uLit 2))
sort-higherSet1 = refl

sort-higherSet2 : sortOf q-higherSet2 ≡ Just (uSet (uLit 3))
sort-higherSet2 = refl

sort-higherOmega : sortOf q-higherOmega ≡ Just (uInf 1)
sort-higherOmega = refl

------------------------------------------------------------------------
-- 3. Datatype-aware quotation and translation (`Option`, `Pair`)

polyEnv : UQuoteEnv
polyEnv =
  MkDataMeta (quote Option) 0 (akLevel ∷ akType ∷ []) ∷
  MkDataMeta (quote Pair)   1 (akLevel ∷ akLevel ∷ akType ∷ akType ∷ []) ∷
  []

optionRule : DataSortRule
optionRule Γ (uArgLevel _ _ ℓ ∷ uArgType _ _ _ ∷ []) = do
  _ ← checkLevelOk Γ ℓ
  Right (uSet ℓ)
optionRule _ _ = Left "Option expects (ℓ : Level) (A : Set ℓ)"

pairRule : DataSortRule
pairRule Γ (uArgLevel _ _ a ∷ uArgLevel _ _ b ∷ uArgType _ _ _ ∷ uArgType _ _ _ ∷ []) = do
  _ ← checkLevelOk Γ a
  _ ← checkLevelOk Γ b
  Right (uSet (uMax a b))
pairRule _ _ = Left "Pair expects (a b : Level) (A : Set a) (B : Set b)"

polyRules : UDataRules
polyRules = optionRule ∷ pairRule ∷ []

-- Function types mentioning universe-polymorphic `Option` and `Pair`:
wrapOption : ∀ {ℓ} {A : Set ℓ} → A → Option A
wrapOption x = present x

swapPair : ∀ {a b} {A : Set a} {B : Set b} → Pair A B → Pair B A
swapPair (pair x y) = pair y x

rawRefl-wrapOption = reflectTypeOf wrapOption
rawRefl-swapPair   = reflectTypeOf swapPair

rawTy-wrapOption = reflectPolyType polyEnv polyRules rawRefl-wrapOption
rawTy-swapPair   = reflectPolyType polyEnv polyRules rawRefl-swapPair

ok-wrapOption : IsRight rawTy-wrapOption
ok-wrapOption = tt

ok-swapPair : IsRight rawTy-swapPair
ok-swapPair = tt

------------------------------------------------------------------------
-- 4. Core checker acceptance (`verify` / `checkCore`) on translated signatures (Stage 2)

private
  unwrapRaw : Either String (QuotedChecked uEmpty) → RawType
  unwrapRaw (Right qc) = typeOkToRaw (qcOk qc)
  unwrapRaw (Left _)   = REl (RSTyp RLZero) RLevel

  unwrapEitherRaw : Either String RawType → RawType
  unwrapEitherRaw (Right r) = r
  unwrapEitherRaw (Left _)  = REl (RSTyp RLZero) RLevel

-- Signature 1: Universe-polymorphic functions (`identity`, `const`, `compose`,
-- `liftSet`, `Endo`, `nestedSucMax`, `mixedBindersTy`) whose types come directly
-- from reflected native Agda declarations!
polyFunsSig : RawSignature
polyFunsSig = MkRawSignature
  ( MkRawDefEntry "identity" QOmega (unwrapRaw q-identity)
      (RFunctionDef (RLam (RLam (RLam (RVar 0)))))
  ∷ MkRawDefEntry "const" QOmega (unwrapRaw q-const)
      (RFunctionDef (RLam (RLam (RLam (RLam (RLam (RLam (RVar 1))))))))
  ∷ MkRawDefEntry "compose" QOmega (unwrapRaw q-compose)
      (RFunctionDef (RLam (RLam (RLam (RLam (RLam (RLam (RLam (RLam (RLam
        (RApp (RVar 2) (RApp (RVar 1) (RVar 0)))))))))))))
  ∷ MkRawDefEntry "liftSet" QOmega (unwrapRaw q-liftSet)
      (RFunctionDef (RLam (RSort (RSTyp (RVar 0)))))
  ∷ MkRawDefEntry "Endo" QOmega (unwrapRaw q-Endo)
      (RFunctionDef (RLam (RLam (RPi QOmega (REl (RSTyp (RVar 1)) (RVar 0))
                                            (REl (RSTyp (RVar 2)) (RVar 1))))))
  ∷ MkRawDefEntry "nestedSucMax" QOmega (unwrapRaw q-nestedSucMax)
      (RFunctionDef (RLam (RLam (RLam (RVar 0)))))
  ∷ MkRawDefEntry "mixedBindersTy" QOmega (unwrapRaw q-mixedBinders)
      (RFunctionDef (RLam (RLam (RLam (RLam (RSort (RSTyp (RLMax (RVar 3) (RVar 1)))))))))
  ∷ [] )
  [] []

-- Signature 2: Universe-polymorphic datatypes `Option {ℓ} A : Set ℓ` and
-- `Pair {a b} A B : Set (a ⊔ b)` together with `wrapOption` (whose type is
-- translated via `reflectPolyType` from native Agda).
polyDataSig : RawSignature
polyDataSig = MkRawSignature
  ( MkRawDefEntry "wrapOption" QOmega (unwrapEitherRaw rawTy-wrapOption)
      (RFunctionDef (RLam (RLam (RLam (RDataCon 0 1 (RVar 0 ∷ []))))))
  ∷ [] )
  ( MkRawDataEntry "Option" (RSTyp (RVar 1))
      ( (QOmega , REl (RSTyp RLZero) RLevel)
      ∷ (QOmega , REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0))))
      ∷ [] )
      []
      ( MkRawConEntry "absent" [] []
      ∷ MkRawConEntry "present" ((QOmega , REl (RSTyp (RVar 1)) (RVar 0)) ∷ []) []
      ∷ [] )
  ∷ MkRawDataEntry "Pair" (RSTyp (RLMax (RVar 3) (RVar 2)))
      ( (QOmega , REl (RSTyp RLZero) RLevel)
      ∷ (QOmega , REl (RSTyp RLZero) RLevel)
      ∷ (QOmega , REl (RSTyp (RLSuc (RVar 1))) (RSort (RSTyp (RVar 1))))
      ∷ (QOmega , REl (RSTyp (RLSuc (RVar 1))) (RSort (RSTyp (RVar 1))))
      ∷ [] )
      []
      ( MkRawConEntry "pair"
          ( (QOmega , REl (RSTyp (RVar 3)) (RVar 1))
          ∷ (QOmega , REl (RSTyp (RVar 3)) (RVar 1))
          ∷ [] )
          []
      ∷ [] )
  ∷ [] )
  []

requireAccepted : ∀ {A : Set} (x : Either String A) → IsRight x → A
requireAccepted (Right a) tt = a

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  core-accepts-polyFuns : Accepted polyFunsSig budget
  core-accepts-polyFuns = requireAccepted (verify polyFunsSig budget) tt

  core-accepts-polyData : Accepted polyDataSig budget
  core-accepts-polyData = requireAccepted (verify polyDataSig budget) tt

------------------------------------------------------------------------
-- 5. Native reconstruction & elaborator acceptance (Stage 3)

private
  reconOf : Either String (QuotedChecked uEmpty) → Either String R.Term
  reconOf (Right qc) = reconstructType [] (qcType qc)
  reconOf (Left err) = Left err

recon-identity     = reconOf q-identity
recon-const        = reconOf q-const
recon-compose      = reconOf q-compose
recon-nestedSucMax = reconOf q-nestedSucMax

-- Splice reconstructed types directly back into native Agda and verify
-- that the original functions inhabit their reconstructed types!
ReconstructedIdentityTy : Setω
ReconstructedIdentityTy = spliceType recon-identity

ReconstructedConstTy : Setω
ReconstructedConstTy = spliceType recon-const

ReconstructedComposeTy : Setω
ReconstructedComposeTy = spliceType recon-compose

ReconstructedNestedTy : Setω
ReconstructedNestedTy = spliceType recon-nestedSucMax

inhabits-identity : ReconstructedIdentityTy
inhabits-identity = identity

inhabits-const : ReconstructedConstTy
inhabits-const = const

inhabits-compose : ReconstructedComposeTy
inhabits-compose = compose

inhabits-nested : ReconstructedNestedTy
inhabits-nested {a} {b} = nestedSucMax {a} {b}

------------------------------------------------------------------------
-- 6. Negative tests: malformed universe syntax & bad Core annotations

private
  instInfo : R.ArgInfo
  instInfo = R.arg-info R.instance′ (R.modality R.relevant R.quantity-ω)

  irrelInfo : R.ArgInfo
  irrelInfo = R.arg-info R.visible (R.modality R.irrelevant R.quantity-ω)

  bname : Agda.Builtin.String.String
  bname = primStringFromList "x"

-- 6a. Quotation rejects malformed / unsupported universe expressions.
neg-unknown-sort : IsLeft (quoteSort 0 R.unknown)
neg-unknown-sort = tt

neg-unknown-level : IsLeft (quoteLevel 0 R.unknown)
neg-unknown-level = tt

neg-oob-level-var : IsLeft (quoteLevel 1 (R.var 1 []))
neg-oob-level-var = tt

neg-lsuc-zero-args : IsLeft (quoteLevel 0 (R.def (quote lsuc) []))
neg-lsuc-zero-args = tt

neg-lsuc-two-args : IsLeft (quoteLevel 0 (R.def (quote lsuc) (visArg (R.def (quote lzero) []) ∷ visArg (R.def (quote lzero) []) ∷ [])))
neg-lsuc-two-args = tt

neg-max-one-arg : IsLeft (quoteLevel 0 (R.def (quote _⊔_) (visArg (R.def (quote lzero) []) ∷ [])))
neg-max-one-arg = tt

neg-instance-pi : IsLeft (quoteType [] 0 (R.pi (R.arg instInfo (R.def (quote Level) [])) (R.abs bname (R.agda-sort (R.set (R.var 0 []))))))
neg-instance-pi = tt

neg-irrel-pi : IsLeft (quoteType [] 0 (R.pi (R.arg irrelInfo (R.def (quote Level) [])) (R.abs bname (R.agda-sort (R.set (R.var 0 []))))))
neg-irrel-pi = tt

-- 6b. Well-formedness checker rejects ill-sorted binder uses.
neg-type-as-level : IsLeft (checkLevelOk (uExt uEmpty (bType (uSet uZero))) (uVar iz))
neg-type-as-level = tt

neg-level-as-type : IsLeft (checkTypeOk (uExt uEmpty bLevel) (uTVar iz))
neg-level-as-type = tt

-- 6c. Core checker rejects incorrect universe annotations.
--     1. `Set ℓ : Set ℓ` (self-typing universe, violates predicativity!)
badSelfTypeSig : RawSignature
badSelfTypeSig = MkRawSignature
  ( MkRawDefEntry "badSelf" QOmega
      (REl (RSInf 0)
        (RPi QOmega (REl (RSTyp RLZero) RLevel)
                    (REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0))))))
      (RFunctionDef (RLam (RSort (RSTyp (RVar 0)))))
  ∷ [] )
  [] []

--     2. `identity` annotated with `Set₀` instead of `Setω` (`RSInf 0`).
badSmallPolySig : RawSignature
badSmallPolySig = MkRawSignature
  ( MkRawDefEntry "badSmall" QOmega
      (REl (RSTyp RLZero) (rawUnType (unwrapRaw q-identity)))
      (RFunctionDef (RLam (RLam (RLam (RVar 0)))))
  ∷ [] )
  [] []

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  core-rejects-self-type : IsRight (verify badSelfTypeSig budget) → ⊥
  core-rejects-self-type ()

  core-rejects-small-poly : IsRight (verify badSmallPolySig budget) → ⊥
  core-rejects-small-poly ()

-- Synthetic argument lists exercise both quantities independently of the
-- quantities Agda infers for any particular datatype declaration.
private
  nativeArgs : Qty → Qty → List (R.Arg R.Term)
  nativeArgs p q =
    R.arg (mkArgInfo uHid p) (R.def (quote lzero) []) ∷
    R.arg (mkArgInfo uVis q) (R.def (quote Level) []) ∷ []

arg-quantities : ∀ p q →
  (quoteArgs [] 0 (akLevel ∷ akType ∷ []) (nativeArgs p q) >>= reconstructArgs [])
  ≡ Right (nativeArgs p q)
arg-quantities Q0     Q0     = refl
arg-quantities Q0     QOmega = refl
arg-quantities QOmega Q0     = refl
arg-quantities QOmega QOmega = refl
