{-# OPTIONS --erasure #-}

-- Translation of well-scoped universe-polymorphic syntax into both:
--   1. Raw Agda Core (`Agda.Core.Raw`), for direct execution with `ScopeCheck` / `TypeCheck`.
--   2. Intrinsically scoped Agda Core (`Agda.Core.Syntax.Term`), for mechanized metatheory.
import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Reflection.Universe.Syntax
open import Agda.Core.Reflection.Universe.Quotation

module Agda.Core.Reflection.Universe.Translation where

------------------------------------------------------------------------
-- 1. Raw Core translation (levels, sorts, types, and standalone entry point)

levelToRaw : ∀ {n} → ULevel n → RawTerm
levelToRaw (uVar i)   = RVar (ixToNat i)
levelToRaw uZero      = RLZero
levelToRaw (uSuc l)   = RLSuc (levelToRaw l)
levelToRaw (uMax a b) = RLMax (levelToRaw a) (levelToRaw b)

sortToRaw : ∀ {n} → USort n → RawSort
sortToRaw (uSet l)     = RSTyp (levelToRaw l)
sortToRaw (uProp l)    = RSProp (levelToRaw l)
sortToRaw (uInf k)     = RSInf k
sortToRaw (uPropInf k) = RSPropInf k

-- Total raw translation driven by a certified `TypeOk` derivation.
typeOkToRawTerm : ∀ {n} {Γ : UCtx n} {A : UType n} {s : USort n} → TypeOk Γ A s → RawTerm
typeOkToRawTerm tokLevel       = RLevel
typeOkToRawTerm (tokSort {s} _) = RSort (sortToRaw s)
typeOkToRawTerm (tokTVar {i} _) = RVar (ixToNat i)
typeOkToRawTerm (tokPi {q = q} {k = k} {l = l} sk sl pA pB) =
  RPi q (REl (sortToRaw k) (typeOkToRawTerm pA)) (REl (sortToRaw l) (typeOkToRawTerm pB))

typeOkToRaw : ∀ {n} {Γ : UCtx n} {A : UType n} {s : USort n} → TypeOk Γ A s → RawType
typeOkToRaw {s = s} p = REl (sortToRaw s) (typeOkToRawTerm p)

-- Signature-aware raw translation supporting universe-polymorphic datatypes.
-- Each datatype slot supplies a sort rule computing its result sort from its
-- arguments (e.g. `Option ℓ A ↦ uSet ℓ`, `Pair a b A B ↦ uSet (uMax a b)`).
DataSortRule : Set
DataSortRule = ∀ {n} → UCtx n → List (UArg n) → Either String (USort n)

UDataRules : Set
UDataRules = List DataSortRule

lookupDataRule : Nat → UDataRules → Either String DataSortRule
lookupDataRule zero    (r ∷ _)  = Right r
lookupDataRule (suc k) (_ ∷ rs) = lookupDataRule k rs
lookupDataRule _       []       = Left "universe translation: missing datatype sort rule"

mutual
  translateArgRaw : ∀ {n} → UDataRules → UCtx n → UArg n → Either String RawTerm
  translateArgRaw _ Γ (uArgLevel _ _ l) = do
    _ ← checkLevelOk Γ l
    Right (levelToRaw l)
  translateArgRaw rules Γ (uArgType _ _ A) = do
    (_ , rA) ← translateTypeRaw rules Γ A
    Right (rawUnType rA)

  translateArgsRaw : ∀ {n} → UDataRules → UCtx n → List (UArg n) → Either String (List RawTerm)
  translateArgsRaw _     _ []       = Right []
  translateArgsRaw rules Γ (a ∷ as) = _∷_ <$> translateArgRaw rules Γ a <*> translateArgsRaw rules Γ as

  translateTypeRaw : ∀ {n} → UDataRules → UCtx n → UType n → Either String (USort n × RawType)
  translateTypeRaw _ _ uLevelTy = Right (uSet uZero , REl (RSTyp RLZero) RLevel)
  translateTypeRaw _ Γ (uSortTy s) = do
    _ ← checkSortOk Γ s
    let rs = uSucSort s
    Right (rs , REl (sortToRaw rs) (RSort (sortToRaw s)))
  translateTypeRaw _ Γ (uTVar i) with lookupUCtx Γ i
  ... | bType s = Right (s , REl (sortToRaw s) (RVar (ixToNat i)))
  ... | bLevel  = Left "universe translation: level variable used in type position"
  ... | bOther  = Left "universe translation: term variable used in type position"
  translateTypeRaw rules Γ (uDataTy d as) = do
    rule ← lookupDataRule d rules
    s    ← rule Γ as
    ras  ← translateArgsRaw rules Γ as
    Right (s , REl (sortToRaw s) (RData d ras []))
  translateTypeRaw rules Γ (uPi _ q A B) = do
    (k , rA) ← translateTypeRaw rules Γ A
    (l , rB) ← translateTypeRaw rules (uExt Γ (binderFor A)) B
    let ps = uPiSort k l
    Right (ps , REl (sortToRaw ps) (RPi q rA rB))

-- Standalone alternative entry point: quote a closed native `R.Term` type and
-- translate it directly into Core `RawType`.
reflectPolyType : UQuoteEnv → UDataRules → R.Term → Either String RawType
reflectPolyType env rules t = do
  u ← quoteType env 0 t
  (_ , r) ← translateTypeRaw rules uEmpty u
  Right r

------------------------------------------------------------------------
-- 2. Intrinsically scoped Core translation (`Agda.Core.Syntax.Term`)

module Scoped {{@0 globals : Globals}} where
  open import Agda.Core.Syntax.Term
  open import Agda.Core.Syntax.Weakening

  private variable
    @0 α β : Scope Name

  weakenNameIn : α ⊆ β → NameIn α → NameIn β
  weakenNameIn p (⟨ x ⟩ k) = ⟨ x ⟩ coerce p k

  -- A scope environment maps every well-scoped index `Ix n` to a Core `NameIn α`.
  ScopeEnv : Nat → @0 Scope Name → Set
  ScopeEnv n α = Ix n → NameIn α

  emptyScopeEnv : ScopeEnv zero mempty
  emptyScopeEnv ()

  weakenScopeEnv : ∀ {n} → α ⊆ β → ScopeEnv n α → ScopeEnv n β
  weakenScopeEnv p ρ i = weakenNameIn p (ρ i)

  extScopeEnv : ∀ {n} → (@0 x : Name) → ScopeEnv n α → ScopeEnv (suc n) (α ▸ x)
  extScopeEnv x _ iz     = ⟨ x ⟩ inHere
  extScopeEnv _ ρ (is i) = weakenNameIn (subBindDrop subRefl) (ρ i)

  levelToCore : ∀ {n} → ScopeEnv n α → ULevel n → Term α
  levelToCore ρ (uVar i)   = TVar (ρ i)
  levelToCore _ uZero      = TLZero
  levelToCore ρ (uSuc l)   = TLSuc (levelToCore ρ l)
  levelToCore ρ (uMax a b) = TLMax (levelToCore ρ a) (levelToCore ρ b)

  sortToCore : ∀ {n} → ScopeEnv n α → USort n → Sort α
  sortToCore ρ (uSet l)     = STyp (levelToCore ρ l)
  sortToCore ρ (uProp l)    = SProp (levelToCore ρ l)
  sortToCore _ (uInf k)     = SInf k
  sortToCore _ (uPropInf k) = SPropInf k

  -- Fixed erased binder name used when introducing Core `TPi` binders.
  @0 defaultBinderName : Name
  defaultBinderName = "x"

  typeToCore : ∀ {n} {Γ : UCtx n} {A : UType n} {s : USort n}
             → ScopeEnv n α → TypeOk Γ A s → Term α
  typeToCore _ tokLevel        = TLevel
  typeToCore ρ (tokSort {s} _) = TSort (sortToCore ρ s)
  typeToCore ρ (tokTVar {i} _) = TVar (ρ i)
  typeToCore ρ (tokPi {q = q} {k = k} {l = l} sk sl pA pB) =
    TPi q defaultBinderName
      (El (sortToCore ρ k) (typeToCore ρ pA))
      (El (sortToCore (extScopeEnv defaultBinderName ρ) l) (typeToCore (extScopeEnv defaultBinderName ρ) pB))

  typeElToCore : ∀ {n} {Γ : UCtx n} {A : UType n} {s : USort n}
               → ScopeEnv n α → TypeOk Γ A s → Type α
  typeElToCore {s = s} ρ p = El (sortToCore ρ s) (typeToCore ρ p)
