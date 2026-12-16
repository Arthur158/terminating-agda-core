{-# OPTIONS --erasure #-}

-- | Verified Runtime IR (`RTerm`, `RVal`, `REnv`, `lowerToR`) — Section 8C of Roadmap.
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`!
--
--   A small, precisely specified target language below optimized `λ□` (`ETerm`)
--   with explicit:
--     • Runtime closures (`RClos` → `RVClos env body`)
--     • Runtime constructors (`RCon` → `RVCon d c vs`)
--     • Runtime records (`RRec` → `RVRec rn fs`) & slot projections (`RProj`)
--     • Applications (`RApp`), case dispatch (`RCase`), let-bindings (`RLet`),
--       erased unit boxes (`RBox` → `RVBox`), and primitive literals (`RLit` → `RVLit`).
--   Evaluated by an environment-passing closure machine (`EvalR`) with NO runtime
--   substitution (`RuntimeIRCorrectness.agda`).
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Syntax.Erased

module Agda.Core.Syntax.RuntimeIR
  {{@0 globals : Globals}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y : Name
  @0 α β : Scope Name
  @0 d   : NameData
  @0 c   : NameDataCon d
  @0 cs  : RScope (NameDataCon d)

---------------------------------------------------------------------------------------------------
                               {- Part 1: Runtime IR Syntax (`RTerm`) -}
---------------------------------------------------------------------------------------------------

data RTerm     (@0 α : Scope Name) : Set
data RBranch   (@0 α : Scope Name) {@0 d : NameData} (@0 c : NameDataCon d) : Set
data RBranches (@0 α : Scope Name) (@0 d : NameData) : @0 RScope (NameDataCon d) → Set

data RTerm α where
  RVar  : NameIn α → RTerm α
  RDef  : NameIn defScope → RTerm α
  RClos : (@0 x : Name) → RTerm (α ▸ x) → RTerm α
  RApp  : RTerm α → RTerm α → RTerm α
  RCon  : (d : NameData) (c : NameDataCon d) → List (RTerm α) → RTerm α
  RRec  : (rn : NameRec) → List (RTerm α) → RTerm α
  RProj : (rn : NameRec) → RTerm α → Index → RTerm α
  RCase : (d : NameData) → RTerm α → RBranches α d (AllNameCon d) → RTerm α
  RLit  : Literal → RTerm α
  RLet  : (@0 x : Name) → RTerm α → RTerm (α ▸ x) → RTerm α
  RBox  : RTerm α
{-# COMPILE AGDA2HS RTerm deriving Show #-}

data RBranch α c where
  RBBranch : Singleton c → {@0 r : RScope Name} → Singleton r
           → RTerm (α ◂▸ r) → RBranch α c
  RBAbsurd : Singleton c → {@0 r : RScope Name} → Singleton r
           → RBranch α c
{-# COMPILE AGDA2HS RBranch deriving Show #-}

data RBranches α d where
  RBsNil  : RBranches α d mempty
  RBsCons : {@0 c : NameDataCon d} {@0 cs : RScope (NameDataCon d)}
          → RBranch α c → RBranches α d cs → RBranches α d (c ◂ cs)
{-# COMPILE AGDA2HS RBranches deriving Show #-}

---------------------------------------------------------------------------------------------------
            {- Part 2: Lazy Thunk & Closure-Machine Values (`RThunk`, `RVal`, `REnv`) -}
---------------------------------------------------------------------------------------------------

data RThunk : Set
data RVal   : Set
data REnv   : @0 Scope Name → Set

-- | Explicit lazy thunk (STG-style): a runtime environment paired with an `RTerm`.
data RThunk where
  MkThunk : {@0 α : Scope Name} → REnv α → RTerm α → RThunk

-- | Explicit runtime WHNF values (closures, constructors, records, literals, erased box, stuck neutral).
data RVal where
  RVBox  : RVal
  RVLit  : Literal → RVal
  RVCon  : (d : NameData) (c : NameDataCon d) → List RThunk → RVal
  RVRec  : (rn : NameRec) → List RThunk → RVal
  RVClos : {@0 α : Scope Name} (@0 x : Name) → REnv α → RTerm (α ▸ x) → RVal
  RVNeut : RVal

data REnv where
  RENil  : REnv mempty
  RECons : ∀ {@0 α} {@0 x : Name} → RThunk → REnv α → REnv (α ▸ x)

opaque
  unfolding ScopeThings RScope

  -- | Scope-safe environment lookup (total, zero bounds checks!).
  lookupREnv : ∀ {@0 α} → REnv α → NameIn α → RThunk
  lookupREnv RENil         x                              = nameInEmptyCase x
  lookupREnv (RECons t _)  (⟨ _ ⟩ (Zero  ⟨ IsZero refl ⟩)) = t
  lookupREnv (RECons _ ρ)  (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))     = lookupREnv ρ (⟨ _ ⟩ (n ⟨ p ⟩))

  -- | Extend a runtime environment with a list of constructor field thunks matching `Singleton r`.
  extREnvList : ∀ {@0 α} {@0 r : RScope Name} → Singleton r → List RThunk → REnv α → REnv (α ◂▸ r)
  extREnvList ([] ⟨ refl ⟩)             _        ρ = ρ
  extREnvList ((Erased _ ∷ s) ⟨ refl ⟩) []       ρ = extREnvList (s ⟨ refl ⟩) [] (RECons (MkThunk RENil RBox) ρ)
  extREnvList ((Erased _ ∷ s) ⟨ refl ⟩) (t ∷ ts) ρ = extREnvList (s ⟨ refl ⟩) ts (RECons t ρ)

-- | Total slot lookup for record projections (matching `listNthE`).
listNthT : Index → List RThunk → RThunk
listNthT _       []       = MkThunk RENil RBox
listNthT Zero    (t ∷ _)  = t
listNthT (Suc n) (_ ∷ ts) = listNthT n ts

-- | Wrap a list of `RTerm`s as lazy thunks capturing environment `ρ`.
mkThunks : ∀ {@0 α} → REnv α → List (RTerm α) → List RThunk
mkThunks _ []       = []
mkThunks ρ (r ∷ rs) = MkThunk ρ r ∷ mkThunks ρ rs

-- | Lookup a branch by constructor name in `RBranches`.
lookupRBranch : ∀ {@0 α} {d : NameData} {@0 cs : RScope (NameDataCon d)}
              → (c : NameDataCon d) → RBranches α d cs → Maybe (RBranch α c)
lookupRBranch _ RBsNil = Nothing
lookupRBranch c (RBsCons (RBBranch (sing c') r body) rest) =
  ifDec (decNamesInR c c')
    (λ where {{refl}} → Just (RBBranch (sing c') r body))
    (lookupRBranch c rest)
lookupRBranch c (RBsCons (RBAbsurd (sing c') r) rest) =
  ifDec (decNamesInR c c')
    (λ where {{refl}} → Just (RBAbsurd (sing c') r))
    (lookupRBranch c rest)

---------------------------------------------------------------------------------------------------
                      {- Part 3: Certified Lowering (`ETerm` → `RTerm`) -}
---------------------------------------------------------------------------------------------------

lowerToR         : ETerm α → RTerm α
lowerToRList     : List (ETerm α) → List (RTerm α)
lowerToRBranch   : ∀ {@0 α} {@0 d : NameData} {@0 c : NameDataCon d} → EBranch α c → RBranch α c
lowerToRBranches : ∀ {@0 α} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} → EBranches α d cs → RBranches α d cs

lowerToR (EVar x)         = RVar x
lowerToR (EDef f)         = RDef f
lowerToR (ELam x body)    = RClos x (lowerToR body)
lowerToR (EApp f a)       = RApp (lowerToR f) (lowerToR a)
lowerToR (ECon d c args)  = RCon d c (lowerToRList args)
lowerToR (ERecCon rn fs)  = RRec rn (lowerToRList fs)
lowerToR (EProj rn u i)   = RProj rn (lowerToR u) i
lowerToR (ECase d s bs)   = RCase d (lowerToR s) (lowerToRBranches bs)
lowerToR (ELit l)         = RLit l
lowerToR (ELet x u v)     = RLet x (lowerToR u) (lowerToR v)
lowerToR EBox             = RBox
{-# COMPILE AGDA2HS lowerToR #-}

lowerToRList []       = []
lowerToRList (e ∷ es) = lowerToR e ∷ lowerToRList es
{-# COMPILE AGDA2HS lowerToRList #-}

lowerToRBranch (EBBranch c r body) = RBBranch c r (lowerToR body)
lowerToRBranch (EBAbsurd c r)      = RBAbsurd c r
{-# COMPILE AGDA2HS lowerToRBranch #-}

lowerToRBranches EBsNil         = RBsNil
lowerToRBranches (EBsCons b bs) = RBsCons (lowerToRBranch b) (lowerToRBranches bs)
{-# COMPILE AGDA2HS lowerToRBranches #-}

-- | Lower a whole erased signature to a runtime IR signature.
lowerSig : (NameIn defScope → Maybe (ETerm mempty)) → (NameIn defScope → Maybe (RTerm mempty))
lowerSig esig f with esig f
... | Nothing = Nothing
... | Just e  = Just (lowerToR e)
