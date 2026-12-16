{-# OPTIONS --erasure #-}

-- | Verified Unscoped Core-Haskell Target AST (`HExpr`, `HAlt`, `HThunk`, `HVal`, `HEnv`, `lowerToH`).
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`!
--
--   A genuinely UNSCOPED, flat integer-tag target language strictly below `RuntimeIR`:
--     • ZERO dependent scopes (`α : Scope Name`), ZERO `NameIn` / `NameInR` / `RScope` proofs!
--     • Local variables are flat de Bruijn `Index` (`HVar Index`) looked up in `HEnv = List HThunk`.
--     • Top-level definitions are flat global IDs (`HGlobal Index`) looked up in `HSig = Index → Maybe HExpr`.
--     • Constructors & records are flat integer tags (`HCon dTag cTag args`, `HRec rTag fs`).
--     • Case dispatch matches flat integer constructor tags (`HAlt cTag arity rhs`) with flat arity push.
--     • Erased proofs/types/levels/`@0` become Haskell unit `HUnit` (`()`); absurd branches become `HError`.
--
--   This is Agda Core's counterpart to MetaRocq's Malfunction target IR:
--   `CoreHaskellCorrectness.agda` proves 100% UNCONDITIONAL simulation (`EvalR → EvalH`) and
--   deep observable preservation (`EvalRObs → EvalHObs`), composing directly with
--   `RuntimeIRCorrectness.agda` and `ProductionCorrectness.agda`!
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Syntax.Erased
open import Agda.Core.Syntax.RuntimeIR

module Agda.Core.Syntax.CoreHaskell
  {{@0 globals : Globals}}
  where

private open module @0 G = Globals globals

private variable
  @0 x   : Name
  @0 α   : Scope Name
  @0 r   : RScope Name
  @0 d   : NameData
  @0 c   : NameDataCon d
  @0 cs  : RScope (NameDataCon d)

---------------------------------------------------------------------------------------------------
                 {- Part 1: Unscoped Core-Haskell AST (`HExpr`, `HAlt`, `HSig`) -}
---------------------------------------------------------------------------------------------------

data HExpr : Set
data HAlt  : Set

-- | Unscoped Core-Haskell expression (zero dependent scopes, flat integer indices & tags).
data HExpr where
  HVar    : Index → HExpr
  HGlobal : Index → HExpr
  HLam    : HExpr → HExpr
  HApp    : HExpr → HExpr → HExpr
  HCon    : Index → Index → List HExpr → HExpr
  HRec    : Index → List HExpr → HExpr
  HProj   : Index → HExpr → Index → HExpr
  HCase   : Index → HExpr → List HAlt → HExpr
  HLit    : Literal → HExpr
  HLet    : HExpr → HExpr → HExpr
  HUnit   : HExpr
  HError  : HExpr
{-# COMPILE AGDA2HS HExpr deriving Show #-}

-- | Flat case alternative: `(conTag, fieldArity, rhs)` (no `Singleton`, no `NameDataCon`).
data HAlt where
  MkHAlt : Index → Index → HExpr → HAlt
{-# COMPILE AGDA2HS HAlt deriving Show #-}

-- | Flat global function table indexed by raw `Index`.
HSig : Set
HSig = Index → Maybe HExpr

---------------------------------------------------------------------------------------------------
            {- Part 2: Unscoped Lazy-Thunk Machine Values (`HThunk`, `HVal`, `HEnv`) -}
---------------------------------------------------------------------------------------------------

data HThunk : Set
data HVal   : Set

HEnv : Set
HEnv = List HThunk

-- | Unscoped lazy thunk: flat environment list + unscoped `HExpr`.
data HThunk where
  MkHThunk : HEnv → HExpr → HThunk

-- | Unscoped Core-Haskell WHNF values.
data HVal where
  HVUnit : HVal
  HVLit  : Literal → HVal
  HVCon  : Index → Index → List HThunk → HVal
  HVRec  : Index → List HThunk → HVal
  HVClos : HEnv → HExpr → HVal
  HVNeut : HVal

-- | Total flat environment lookup by raw `Index`.
lookupHEnv : HEnv → Index → HThunk
lookupHEnv []       _       = MkHThunk [] HUnit
lookupHEnv (t ∷ _)  Zero    = t
lookupHEnv (_ ∷ ts) (Suc n) = lookupHEnv ts n

-- | Push `arity` constructor field thunks onto the flat environment (padding with `HUnit`).
extHEnvN : Index → List HThunk → HEnv → HEnv
extHEnvN Zero    _        ρ = ρ
extHEnvN (Suc n) []       ρ = extHEnvN n [] (MkHThunk [] HUnit ∷ ρ)
extHEnvN (Suc n) (t ∷ ts) ρ = extHEnvN n ts (t ∷ ρ)

-- | Total slot lookup for record projections.
listNthHT : Index → List HThunk → HThunk
listNthHT _       []       = MkHThunk [] HUnit
listNthHT Zero    (t ∷ _)  = t
listNthHT (Suc n) (_ ∷ ts) = listNthHT n ts

-- | Wrap a list of `HExpr`s as lazy thunks capturing flat environment `ρ`.
mkHThunks : HEnv → List HExpr → List HThunk
mkHThunks _ []       = []
mkHThunks ρ (e ∷ es) = MkHThunk ρ e ∷ mkHThunks ρ es

-- | Decidable raw `Index` equality (for flat constructor-tag case dispatch).
eqIdx : Index → Index → Bool
eqIdx Zero    Zero    = True
eqIdx (Suc m) (Suc n) = eqIdx m n
eqIdx _       _       = False

-- | Flat tag-based case alternative lookup.
lookupHAlt : Index → List HAlt → Maybe (Index × HExpr)
lookupHAlt _ [] = Nothing
lookupHAlt cTag (MkHAlt tag arity rhs ∷ alts) =
  if eqIdx cTag tag
    then Just (arity , rhs)
    else lookupHAlt cTag alts

---------------------------------------------------------------------------------------------------
                 {- Part 3: Certified Lowering (`RTerm` → Unscoped `HExpr`) -}
---------------------------------------------------------------------------------------------------

-- | Erase scope proofs to raw `Index`.
nameInIdx : NameIn α → Index
nameInIdx (⟨ _ ⟩ (n ⟨ _ ⟩)) = n
{-# COMPILE AGDA2HS nameInIdx #-}

nameInRIdx : NameInR r → Index
nameInRIdx (⟨ _ ⟩ (n ⟨ _ ⟩)) = n
{-# COMPILE AGDA2HS nameInRIdx #-}

opaque
  unfolding ScopeThings RScope

  -- | Compute flat integer arity from a runtime `Singleton r`.
  rScopeArity : Singleton r → Index
  rScopeArity ([] ⟨ refl ⟩)            = Zero
  rScopeArity ((Erased _ ∷ s) ⟨ refl ⟩) = Suc (rScopeArity (s ⟨ refl ⟩))
  {-# COMPILE AGDA2HS rScopeArity #-}

  -- | Total index-to-`NameIn` decoder given a scope singleton (for `lowerSigToH`).
  lookupNameInByIdx : Singleton α → Index → Maybe (NameIn α)
  lookupNameInByIdx ([] ⟨ refl ⟩)             _       = Nothing
  lookupNameInByIdx ((Erased x ∷ _) ⟨ refl ⟩) Zero    = Just (⟨ x ⟩ inHere)
  lookupNameInByIdx ((Erased _ ∷ s) ⟨ refl ⟩) (Suc n) =
    (λ where (⟨ y ⟩ yp) → ⟨ y ⟩ (inThere yp)) <$> lookupNameInByIdx (s ⟨ refl ⟩) n

-- | Lower `RTerm α` (scoped Closure IR) to completely unscoped `HExpr`!
lowerToH         : RTerm α → HExpr
lowerToHList     : List (RTerm α) → List HExpr
lowerToHBranch   : ∀ {@0 α} {@0 d : NameData} {@0 c : NameDataCon d} → RBranch α c → HAlt
lowerToHBranches : ∀ {@0 α} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} → RBranches α d cs → List HAlt

lowerToH (RVar x)        = HVar (nameInIdx x)
lowerToH (RDef f)        = HGlobal (nameInIdx f)
lowerToH (RClos _ body)  = HLam (lowerToH body)
lowerToH (RApp f a)      = HApp (lowerToH f) (lowerToH a)
lowerToH (RCon d c args) = HCon (nameInIdx d) (nameInRIdx c) (lowerToHList args)
lowerToH (RRec rn fs)    = HRec (nameInIdx rn) (lowerToHList fs)
lowerToH (RProj rn u i)  = HProj (nameInIdx rn) (lowerToH u) i
lowerToH (RCase d s bs)  = HCase (nameInIdx d) (lowerToH s) (lowerToHBranches bs)
lowerToH (RLit l)        = HLit l
lowerToH (RLet _ u v)    = HLet (lowerToH u) (lowerToH v)
lowerToH RBox            = HUnit
{-# COMPILE AGDA2HS lowerToH #-}

lowerToHList []       = []
lowerToHList (r ∷ rs) = lowerToH r ∷ lowerToHList rs
{-# COMPILE AGDA2HS lowerToHList #-}

lowerToHBranch (RBBranch (sing c) r body) = MkHAlt (nameInRIdx c) (rScopeArity r) (lowerToH body)
lowerToHBranch (RBAbsurd (sing c) r)      = MkHAlt (nameInRIdx c) (rScopeArity r) HError
{-# COMPILE AGDA2HS lowerToHBranch #-}

lowerToHBranches RBsNil         = []
lowerToHBranches (RBsCons b bs) = lowerToHBranch b ∷ lowerToHBranches bs
{-# COMPILE AGDA2HS lowerToHBranches #-}

-- | Lower a scoped `RuntimeIR` signature to a completely unscoped `HSig = Index → Maybe HExpr`.
lowerSigToH : Singleton defScope → (NameIn defScope → Maybe (RTerm mempty)) → HSig
lowerSigToH rdefs rsig idx =
  lookupNameInByIdx rdefs idx >>= λ f → lowerToH <$> rsig f
