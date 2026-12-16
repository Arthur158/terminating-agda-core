-- Positive and negative tests for Whole-Signature Well-Formedness,
-- Universe Level Soundness, and Strict Positivity (including alias unfolding).

module Agda.Core.TestWellFormed where

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.TCM.TCM
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Positivity
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Checkers.WellFormed

private variable
  α : Scope Name

-- Datatypes:
-- 0: Tree   (positive W-like branching tree: leaf : Tree, node : (Bool → Tree) → Tree)
-- 1: BadPos (negative occurrence: mkBad : (BadPos → Bool) → BadPos)
-- 2: BadAli (hidden negative occurrence via alias Neg : Set → Set, Neg A = A → Bool)
-- 3: BadUni (universe violation: mkBox : Set → BadUni where BadUni : Set)
-- 4: Bool   (true, false)
datas   = mempty ▸ "Bool" ▸ "BadUni" ▸ "BadAli" ▸ "BadPos" ▸ "Tree"
records = mempty ▸ "BadRec" ▸ "GoodRec"
defs    = mempty ▸ "Neg"

instance
  globals : Globals
  globals = record
    { defScope  = defs
    ; dataScope = datas
    ; recScope  = records
    ; dataParScope = λ _ → mempty
    ; dataIxScope  = λ _ → mempty
    ; dataConstructors = λ where
        -- Tree
        (⟨ _ ⟩ (Zero ⟨ _ ⟩)) → "leaf" ◂ "node" ◂ mempty
        -- BadPos
        (⟨ _ ⟩ (Suc Zero ⟨ _ ⟩)) → "mkBad" ◂ mempty
        -- BadAli
        (⟨ _ ⟩ (Suc (Suc Zero) ⟨ _ ⟩)) → "mkAli" ◂ mempty
        -- BadUni
        (⟨ _ ⟩ (Suc (Suc (Suc Zero)) ⟨ _ ⟩)) → "mkBox" ◂ mempty
        -- Bool
        _ → "true" ◂ "false" ◂ mempty
    ; dataFieldScope = λ where
        -- Tree.leaf
        {d = ⟨ _ ⟩ (Zero ⟨ _ ⟩)} (⟨ _ ⟩ (Zero ⟨ _ ⟩)) → mempty
        -- Tree.node
        {d = ⟨ _ ⟩ (Zero ⟨ _ ⟩)} (⟨ _ ⟩ (Suc Zero ⟨ _ ⟩)) → "children" ◂ mempty
        -- BadPos.mkBad
        {d = ⟨ _ ⟩ (Suc Zero ⟨ _ ⟩)} _ → "f" ◂ mempty
        -- BadAli.mkAli
        {d = ⟨ _ ⟩ (Suc (Suc Zero) ⟨ _ ⟩)} _ → "f" ◂ mempty
        -- BadUni.mkBox
        {d = ⟨ _ ⟩ (Suc (Suc (Suc Zero)) ⟨ _ ⟩)} _ → "ty" ◂ mempty
        -- Bool
        _ → mempty
    ; recParScope = λ _ → mempty
    ; recFieldScope = λ _ → "fld" ◂ mempty
    ; recCon = λ _ → "mk"
    }
open module @0 G = Globals globals

nameTree : NameData
nameTree = ⟨ "Tree" ⟩ (Zero ⟨ IsZero refl ⟩)

nameBadPos : NameData
nameBadPos = ⟨ "BadPos" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

nameBadAli : NameData
nameBadAli = ⟨ "BadAli" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)

nameBadUni : NameData
nameBadUni = ⟨ "BadUni" ⟩ (Suc (Suc (Suc Zero)) ⟨ IsSuc (IsSuc (IsSuc (IsZero refl))) ⟩)

nameBool : NameData
nameBool = ⟨ "Bool" ⟩ (Suc (Suc (Suc (Suc Zero))) ⟨ IsSuc (IsSuc (IsSuc (IsSuc (IsZero refl)))) ⟩)

nameGoodRec : NameRec
nameGoodRec = ⟨ "GoodRec" ⟩ (Zero ⟨ IsZero refl ⟩)

nameBadRec : NameRec
nameBadRec = ⟨ "BadRec" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

nameNeg : NameIn defScope
nameNeg = ⟨ "Neg" ⟩ (Zero ⟨ IsZero refl ⟩)

nameNode : NameDataCon nameTree
nameNode = ⟨ "node" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

nameMkBad : NameDataCon nameBadPos
nameMkBad = ⟨ "mkBad" ⟩ (Zero ⟨ IsZeroR refl ⟩)

nameMkAli : NameDataCon nameBadAli
nameMkAli = ⟨ "mkAli" ⟩ (Zero ⟨ IsZeroR refl ⟩)

nameMkBox : NameDataCon nameBadUni
nameMkBox = ⟨ "mkBox" ⟩ (Zero ⟨ IsZeroR refl ⟩)

instance
  {-# TERMINATING #-}
  fuel : Fuel
  fuel = More {{fuel}}

opaque
  unfolding ScopeThings RScope

  sigDataInst : (d : NameData) → Datatype d
  sigDataInst _ = record { dataSort = STyp TLZero ; dataParTel = EmptyTel ; dataIxTel = EmptyTel ; dataConstructors = [] }

  sigConsInst : (d : NameData) (c : NameDataCon d) → DataConstructor {d = d} c
  -- Tree.leaf : Tree
  sigConsInst (⟨ _ ⟩ (Zero ⟨ _ ⟩)) (⟨ _ ⟩ (Zero ⟨ _ ⟩)) =
    record { conIndTel = EmptyTel ; conIx = TSNil }
  -- Tree.node : (Bool → Tree) → Tree  (strictly positive!)
  sigConsInst (⟨ _ ⟩ (Zero ⟨ _ ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ _ ⟩)) =
    record
      { conIndTel = "children" ∶ El (STyp TLZero)
          (TPi QOmega "b" (El (STyp TLZero) (TData nameBool TSNil TSNil))
                   (El (STyp TLZero) (TData nameTree TSNil TSNil)))
          ◂ EmptyTel
      ; conIx = TSNil
      }
  -- BadPos.mkBad : (BadPos → Bool) → BadPos  (NON-strictly-positive!)
  sigConsInst (⟨ _ ⟩ (Suc Zero ⟨ _ ⟩)) (⟨ _ ⟩ (Zero ⟨ _ ⟩)) =
    record
      { conIndTel = "f" ∶ El (STyp TLZero)
          (TPi QOmega "x" (El (STyp TLZero) (TData nameBadPos TSNil TSNil))
                   (El (STyp TLZero) (TData nameBool TSNil TSNil)))
          ◂ EmptyTel
      ; conIx = TSNil
      }
  -- BadAli.mkAli : Neg BadAli → BadAli  (hidden negative occurrence via alias!)
  sigConsInst (⟨ _ ⟩ (Suc (Suc Zero) ⟨ _ ⟩)) (⟨ _ ⟩ (Zero ⟨ _ ⟩)) =
    record
      { conIndTel = "f" ∶ El (STyp TLZero)
          (TApp (TDef nameNeg) (TData nameBadAli TSNil TSNil))
          ◂ EmptyTel
      ; conIx = TSNil
      }
  -- BadUni.mkBox : Set → BadUni  (universe level 1 > 0 violation!)
  sigConsInst (⟨ _ ⟩ (Suc (Suc (Suc Zero)) ⟨ _ ⟩)) (⟨ _ ⟩ (Zero ⟨ _ ⟩)) =
    record
      { conIndTel = "ty" ∶ El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)) ◂ EmptyTel
      ; conIx = TSNil
      }
  -- Bool.true, Bool.false
  sigConsInst (⟨ _ ⟩ (Suc (Suc (Suc (Suc Zero))) ⟨ _ ⟩)) (⟨ _ ⟩ (Zero ⟨ _ ⟩)) =
    record { conIndTel = EmptyTel ; conIx = TSNil }
  sigConsInst (⟨ _ ⟩ (Suc (Suc (Suc (Suc Zero))) ⟨ _ ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ _ ⟩)) =
    record { conIndTel = EmptyTel ; conIx = TSNil }
  -- absurd cases
  sigConsInst (⟨ _ ⟩ (Zero ⟨ _ ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
  sigConsInst (⟨ _ ⟩ (Suc Zero ⟨ _ ⟩)) (⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩))
  sigConsInst (⟨ _ ⟩ (Suc (Suc Zero) ⟨ _ ⟩)) (⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩))
  sigConsInst (⟨ _ ⟩ (Suc (Suc (Suc Zero)) ⟨ _ ⟩)) (⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩))
  sigConsInst (⟨ _ ⟩ (Suc (Suc (Suc (Suc Zero))) ⟨ _ ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
  sigConsInst (⟨ _ ⟩ (Suc (Suc (Suc (Suc (Suc _)))) ⟨ IsSuc (IsSuc (IsSuc (IsSuc (IsSuc ())))) ⟩)) _

  sigRecInst : (rn : NameRec) → Record rn
  -- GoodRec : Set { fld : Bool }
  sigRecInst (⟨ _ ⟩ (Zero ⟨ _ ⟩)) =
    record { recSort = STyp TLZero ; recEta = True ; recCoinductive = False ; recParTel = EmptyTel
           ; recConArgTel = "fld" ∶ El (STyp TLZero) (TData nameBool TSNil TSNil) ◂ EmptyTel }
  -- BadRec : Set { fld : Set }  (universe violation!)
  sigRecInst (⟨ _ ⟩ (Suc Zero ⟨ _ ⟩)) =
    record { recSort = STyp TLZero ; recEta = True ; recCoinductive = False ; recParTel = EmptyTel
           ; recConArgTel = "fld" ∶ El (STyp (TLSuc TLZero)) (TSort (STyp TLZero)) ◂ EmptyTel }
  sigRecInst (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))

  sigDefInst : (f : NameIn defScope) → Type mempty × SigDefinition
  -- Neg : Set → Set ; Neg = λ A → A → Bool
  sigDefInst (⟨ _ ⟩ (Zero ⟨ _ ⟩)) =
    El (STyp (TLSuc TLZero)) (TPi QOmega "A" (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))) (El (STyp (TLSuc TLZero)) (TSort (STyp TLZero))))
    , FunctionDef (TLam "A" (TPi QOmega "x" (El (STyp TLZero) (TVar (⟨ "A" ⟩ (Zero ⟨ IsZero refl ⟩))))
                                     (El (STyp TLZero) (TData nameBool TSNil TSNil))))
  sigDefInst (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

instance
  sig : Signature
  sig .sigData = sigDataInst
  sig .sigDefs = sigDefInst
  sig .sigDefQty _ = QOmega
  sig .sigRecs = sigRecInst
  sig .sigCons = sigConsInst

module Tests where
  opaque
    unfolding ScopeThings RScope subToSubst caseTermSNil caseTermSCons sigDataInst sigConsInst sigRecInst sigDefInst

    isRight : ∀ {a b : Set} → Either a b → Bool
    isRight (Left _)  = False
    isRight (Right _) = True

    tcEnv : TCEnv
    tcEnv = MkTCEnv (sing sig) fuel

    -- Ranks: Tree=1, BadPos=1, BadAli=1, BadUni=1, Bool=0; GoodRec=1, BadRec=1
    testPR : PosRanks
    testPR = MkPosRanks (1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ []) (1 ∷ 1 ∷ []) (0 ∷ 0 ∷ [])

    -- 1. Strictly positive branching constructor Tree.node PASSES!
    resNode : Either TCError (WfDataConstructor testPR {d = nameTree} nameNode)
    resNode = runTCM (checkWfDataConstructor testPR nameTree nameNode) tcEnv

    @0 propNode : Set
    propNode = isRight resNode ≡ True
    proofNode : propNode
    proofNode = refl

    -- 2. Direct negative occurrence BadPos.mkBad REJECTED!
    resBadPos : Either TCError (WfDataConstructor testPR {d = nameBadPos} nameMkBad)
    resBadPos = runTCM (checkWfDataConstructor testPR nameBadPos nameMkBad) tcEnv

    @0 propBadPos : Set
    propBadPos = resBadPos ≡ Left "negative or disallowed occurrence of datatype in its own constructor"
    proofBadPos : propBadPos
    proofBadPos = refl

    -- 3. Hidden negative occurrence through alias Neg BadAli REJECTED!
    resBadAli : Either TCError (WfDataConstructor testPR {d = nameBadAli} nameMkAli)
    resBadAli = runTCM (checkWfDataConstructor testPR nameBadAli nameMkAli) tcEnv

    @0 propBadAli : Set
    propBadAli = resBadAli ≡ Left "negative or disallowed occurrence of datatype in its own constructor"
    proofBadAli : propBadAli
    proofBadAli = refl

    -- 4. Universe violation BadUni.mkBox (Set : Set₁ inside Set₀) REJECTED!
    resBadUni : Either TCError (WfDataConstructor testPR {d = nameBadUni} nameMkBox)
    resBadUni = runTCM (checkWfDataConstructor testPR nameBadUni nameMkBox) tcEnv

    @0 propBadUni : Set
    propBadUni = resBadUni ≡ Left "level inequality failed"
    proofBadUni : propBadUni
    proofBadUni = refl

    -- 5. GoodRec PASSES, BadRec REJECTED!
    resGoodRec : Either TCError (WfRecord testPR nameGoodRec)
    resGoodRec = runTCM (checkWfRecord testPR nameGoodRec) tcEnv

    @0 propGoodRec : Set
    propGoodRec = isRight resGoodRec ≡ True
    proofGoodRec : propGoodRec
    proofGoodRec = refl

    resBadRec : Either TCError (WfRecord testPR nameBadRec)
    resBadRec = runTCM (checkWfRecord testPR nameBadRec) tcEnv

    @0 propBadRec : Set
    propBadRec = resBadRec ≡ Left "level inequality failed"
    proofBadRec : propBadRec
    proofBadRec = refl

    -- 6. Function definition Neg (both type AND body!) PASSES!
    resNeg : Either TCError (WfDef nameNeg)
    resNeg = runTCM (checkWfDef nameNeg) tcEnv

    @0 propNeg : Set
    propNeg = isRight resNeg ≡ True
    proofNeg : propNeg
    proofNeg = refl
