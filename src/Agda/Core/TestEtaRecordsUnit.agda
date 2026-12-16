-- This module is modelling the example test/EtaRecordsUnit.agda but in Agda Core

module Agda.Core.TestEtaRecordsUnit where

open import Agda.Core.Prelude

open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.TCM.TCM
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier

private variable
  x y : Name
  α : Scope Name

datas = mempty ▸ "_≡_"
records = mempty ▸ "EmptyRecord"

instance
  globals : Globals
  globals = record
    { defScope = mempty ▸ "etaExpandEmptyRec" ▸ "testUnitConvPositive"
    ; dataScope = datas
    ; recScope = records
    ; dataParScope = λ where
      -- _≡_
      _ -> "A" ◂ "x" ◂ mempty --(A : Set) (x : A)
    ; dataIxScope = λ where
      -- _≡_
      _ -> "y" ◂ mempty
    ; dataConstructors = λ where
      -- _≡_
      _ -> "refl" ◂ mempty
    ; dataFieldScope = λ where
      -- refl of _≡_
      _ → mempty
    ; recParScope = λ where
      -- EmptyRecord
      _ -> mempty
    ; recFieldScope = λ where
      -- EmptyRecord
      _ -> mempty
    ; recCon = λ where
      _ → "this name is irrelevant and not used in the typechecker"
    }
open module @0 G = Globals globals

instance
  {-# TERMINATING #-}
  fuel : Fuel
  fuel = More {{fuel}}

nameTestUnitConvPositive  : NameIn defScope
nameTestUnitConvPositive  = ⟨ "testUnitConvPositive" ⟩ Zero ⟨ (IsZero refl) ⟩

nameEtaExpandEmptyRec : NameIn defScope
nameEtaExpandEmptyRec = ⟨ "etaExpandEmptyRec" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

nameEquiv : NameData
nameEquiv = ⟨ "_≡_" ⟩ (Zero ⟨ IsZero refl ⟩)

nameEmptyRecord : NameRec
nameEmptyRecord = ⟨ "EmptyRecord" ⟩ (Zero ⟨ IsZero refl ⟩)


nameRefl : NameDataCon nameEquiv
nameRefl = ⟨ "refl" ⟩ (Zero ⟨ IsZeroR refl ⟩)

opaque
  unfolding ScopeThings RScope

  sigDataInstance : (d : NameData) → Datatype d
  -- _≡_
  sigDataInstance (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = record
    { dataSort = STyp TLZero
    ; dataParTel = "A" ∶ (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))) -- (A : Set)
        ◂ ("x" ∶ (El (STyp TLZero) (TVar (⟨ "A" ⟩ (Zero ⟨ IsZero refl ⟩)))) ◂ EmptyTel) -- "x : A"
    ; dataIxTel = "y" ∶ El (STyp TLZero) (TVar (⟨ "A" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩))) ◂ EmptyTel -- "y : A"
    ; dataConstructors = [] --empty because only used on the Haskell side
    }
  sigDataInstance (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

  sigConsInstance : (d : NameData) (c : NameDataCon d) → DataConstructor {d = d} c
  -- _≡_ refl
  sigConsInstance (⟨ proj₃ ⟩ (Zero ⟨ proof₁ ⟩)) (⟨ proj₄ ⟩ (Zero ⟨ proof₂ ⟩)) = record {
        conIndTel = EmptyTel
    ; conIx = TSCons (TVar (⟨ "x" ⟩ (Zero ⟨ IsZero refl ⟩))) TSNil }
  sigConsInstance (⟨ proj₃ ⟩ (Zero ⟨ proof₁ ⟩)) (⟨ proj₄ ⟩ (Suc value₁ ⟨ IsSucR () ⟩))
  sigConsInstance (⟨ proj₃ ⟩ (Suc value₁ ⟨ IsSuc () ⟩)) c

  sigRecsInstance : (recordName : NameRec) → Record recordName
  --EmptyRecord
  sigRecsInstance (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = record {
    recSort = STyp TLZero ;
    recEta = True ;
    recCoinductive = False ;
    recParTel = ⌈⌉ ;
    recConArgTel = ⌈⌉ }
  sigRecsInstance (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

  sigDefInstance : (f : NameIn defScope)  → Type mempty × SigDefinition
  --testUnitConvPositive
  sigDefInstance (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    -- (a b : EmptyRecord) → a ≡ b
    El (STyp TLZero) (TPi QOmega "a" (El (STyp TLZero) (TRec nameEmptyRecord ⌈⌉))
      (El (STyp TLZero) (TPi QOmega "b" (El (STyp TLZero) (TRec nameEmptyRecord ⌈⌉))
        (El (STyp TLZero) (TData nameEquiv
          (TSCons (TRec nameEmptyRecord ⌈⌉) (TSCons (TVar (⟨ "a" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩))) TSNil))
          (TSCons (TVar (⟨ "b" ⟩ (Zero ⟨ IsZero refl ⟩))) TSNil))))))
    ,
    -- λ a b → refl
    FunctionDef (TLam "a" (TLam "b" (TDataCon {d = nameEquiv} nameRefl ⌈⌉)))
  --etaExpandEmptyRec
  sigDefInstance (⟨ _ ⟩ (Suc Zero ⟨ IsSuc proof ⟩)) =
    --(a : EmptyRecord) → (a ≡ EmptyRecord.constructor)
    El (STyp TLZero) (TPi QOmega "a" (El (STyp TLZero) (TRec nameEmptyRecord ⌈⌉))
      (El (STyp TLZero) (TData nameEquiv
        (TSCons (TRec nameEmptyRecord ⌈⌉) (TSCons (TVar (⟨ "a" ⟩ (Zero ⟨ IsZero refl ⟩))) TSNil))
        (TSCons (TRecCon nameEmptyRecord ⌈⌉) TSNil))))
    ,
    -- λ a → refl
    FunctionDef (TLam "a" (TDataCon {d = nameEquiv} nameRefl ⌈⌉))
  sigDefInstance (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))


instance
  sig : Signature
  sig .sigData = sigDataInstance
  sig .sigDefs n = sigDefInstance n
  sig .sigDefQty _ = QOmega
  sig .sigRecs = sigRecsInstance
  sig .sigCons d c = sigConsInstance d c

module TestTypechecker (@0 x y z : Name) where
  opaque
    unfolding ScopeThings AllNameCon rScopeToRScopeNameInR extendEnvironment addTel subToSubst substExtScope caseBsNil caseBsCons caseTermSNil caseTermSCons termSrepeat sigRecsInstance lookupNameRinTel etaProjTermS

    -- λ a → refl [body of etaExpandEmptyRec]
    testTerm₁ : Term α
    testTerm₁ = (TLam "a" (TDataCon {d = nameEquiv} nameRefl ⌈⌉))

    -- (a : EmptyRecord) → (a ≡ EmptyRecord.constructor) [type of etaExpandEmptyRec]
    testType₁ : Type α
    testType₁ = El (STyp TLZero) (TPi QOmega "a" (El (STyp TLZero) (TRec nameEmptyRecord ⌈⌉))
      (El (STyp TLZero) (TData nameEquiv
        (TSCons (TRec nameEmptyRecord ⌈⌉) (TSCons (TVar (⟨ "a" ⟩ (Zero ⟨ IsZero refl ⟩))) TSNil))
        (TSCons (TRecCon nameEmptyRecord ⌈⌉) TSNil))))

    testTC₁ : Either TCError (CtxEmpty ⊢ testTerm₁ ∶ testType₁)
    testTC₁ = runTCM (checkType CtxEmpty testTerm₁ testType₁) (MkTCEnv (sing sig) fuel)

    @0 testTC₁Prop : Set
    proofOftestTC₁Prop : testTC₁Prop

    -- Type-directed η-conversion handles empty (unit) η-records cleanly!
    testTC₁Prop = testTC₁ ≡ Right _
    proofOftestTC₁Prop = refl

    -- (a b : EmptyRecord) → a ≡ b [body and type of testUnitConvPositive]
    testTerm₂ : Term α
    testTerm₂ = TLam "a" (TLam "b" (TDataCon {d = nameEquiv} nameRefl ⌈⌉))

    testType₂ : Type α
    testType₂ = El (STyp TLZero) (TPi QOmega "a" (El (STyp TLZero) (TRec nameEmptyRecord ⌈⌉))
      (El (STyp TLZero) (TPi QOmega "b" (El (STyp TLZero) (TRec nameEmptyRecord ⌈⌉))
        (El (STyp TLZero) (TData nameEquiv
          (TSCons (TRec nameEmptyRecord ⌈⌉) (TSCons (TVar (⟨ "a" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩))) TSNil))
          (TSCons (TVar (⟨ "b" ⟩ (Zero ⟨ IsZero refl ⟩))) TSNil))))))

    testTC₂ : Either TCError (CtxEmpty ⊢ testTerm₂ ∶ testType₂)
    testTC₂ = runTCM (checkType CtxEmpty testTerm₂ testType₂) (MkTCEnv (sing sig) fuel)

    @0 testTC₂Prop : Set
    proofOftestTC₂Prop : testTC₂Prop
    testTC₂Prop = testTC₂ ≡ Right _
    proofOftestTC₂Prop = refl
