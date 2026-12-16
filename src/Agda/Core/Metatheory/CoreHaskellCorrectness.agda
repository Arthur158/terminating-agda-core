{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory — Verified Unscoped Core-Haskell Lowering Correctness!
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`, ZERO ASSUMPTIONS!
--
--   Proves UNCONDITIONALLY that lowering scoped Closure IR (`RuntimeIR`) to the
--   completely UNSCOPED, flat integer-tag Core-Haskell AST (`CoreHaskell`: `HExpr`,
--   `HAlt`, `HSig`, `HEnv = List HThunk`, `HVal`, `EvalH`, `EvalHObs`) preserves:
--     1. Full big-step lazy-thunk evaluation (`lowerToH-sim : EvalR → EvalH`),
--     2. Arbitrary deep observable values (`lowerToH-preserves-obs : EvalRObs → EvalHObs`),
--     3. Composed `λ□ → RuntimeIR → CoreHaskell` observable preservation
--        (`eTerm-to-core-haskell-preserves-obs : EvalEObs → EvalHObs`)!
--
--   This is Agda Core's counterpart to MetaRocq's verified Malfunction backend lowering.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Syntax.Signature using (Signature)
open import Agda.Core.Syntax.Erased
open import Agda.Core.Syntax.RuntimeIR
open import Agda.Core.Syntax.CoreHaskell
open import Agda.Core.Metatheory.ObservableCorrectness
  using ( ObsVal; OVErased; OVLit; OVCon; OVRec; EvalEObs )
open import Agda.Core.Metatheory.RuntimeIRCorrectness
  using ( EvalR; EvRBox; EvRLit; EvRClos; EvRCon; EvRRec
        ; EvRVar; EvRDefSome; EvRDefNone
        ; EvRAppBeta; EvRAppBox; EvRAppNeut
        ; EvRProjHit; EvRProjBox; EvRProjNeut
        ; EvRCaseBranch; EvRCaseAbsurd; EvRCaseBox; EvRCaseNeut; EvRLet
        ; EvalRObs; EvalRObsList; ORErased; ORLit; ORCon; ORRec; ORNil; ORCons
        ; lowerToR-preserves-obs )

module Agda.Core.Metatheory.CoreHaskellCorrectness
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x   : Name
  @0 α   : Scope Name
  @0 r   : RScope Name
  @0 d   : NameData
  @0 c   : NameDataCon d
  @0 cs  : RScope (NameDataCon d)
  @0 rn  : NameRec

---------------------------------------------------------------------------------------------------
            {- Part 1: Unscoped Core-Haskell Big-Step & Observable Semantics (`EvalH`) -}
---------------------------------------------------------------------------------------------------

-- | Unscoped Core-Haskell lazy-thunk big-step operational semantics.
--   Zero dependent scopes, flat `List HThunk` environments, integer constructor tag matching!
data EvalH (hsig : HSig) : HEnv → HExpr → HVal → Set where

  EvHUnit : ∀ {ρ : HEnv} → EvalH hsig ρ HUnit HVUnit
  EvHLit  : ∀ {ρ : HEnv} {l : Literal} → EvalH hsig ρ (HLit l) (HVLit l)
  EvHLam  : ∀ {ρ : HEnv} {body : HExpr} → EvalH hsig ρ (HLam body) (HVClos ρ body)
  EvHCon  : ∀ {ρ : HEnv} {dTag cTag : Index} {args : List HExpr}
          → EvalH hsig ρ (HCon dTag cTag args) (HVCon dTag cTag (mkHThunks ρ args))
  EvHRec  : ∀ {ρ : HEnv} {rTag : Index} {fs : List HExpr}
          → EvalH hsig ρ (HRec rTag fs) (HVRec rTag (mkHThunks ρ fs))

  EvHVar  : ∀ {ρ ρ' : HEnv} {i : Index} {e' : HExpr} {v : HVal}
          → lookupHEnv ρ i ≡ MkHThunk ρ' e'
          → EvalH hsig ρ' e' v
          → EvalH hsig ρ (HVar i) v

  EvHGlobalSome : ∀ {ρ : HEnv} {g : Index} {body : HExpr} {v : HVal}
                → hsig g ≡ Just body
                → EvalH hsig [] body v
                → EvalH hsig ρ (HGlobal g) v

  EvHGlobalNone : ∀ {ρ : HEnv} {g : Index}
                → hsig g ≡ Nothing
                → EvalH hsig ρ (HGlobal g) HVNeut

  EvHAppBeta : ∀ {ρ ρ' : HEnv} {f a body : HExpr} {v : HVal}
             → EvalH hsig ρ f (HVClos ρ' body)
             → EvalH hsig (MkHThunk ρ a ∷ ρ') body v
             → EvalH hsig ρ (HApp f a) v

  EvHAppUnit : ∀ {ρ : HEnv} {f a : HExpr}
             → EvalH hsig ρ f HVUnit
             → EvalH hsig ρ (HApp f a) HVUnit

  EvHAppNeut : ∀ {ρ : HEnv} {f a : HExpr} {vf : HVal}
             → EvalH hsig ρ f vf
             → EvalH hsig ρ (HApp f a) HVNeut

  EvHProjHit : ∀ {ρ ρ' : HEnv} {u e' : HExpr} {rTag i : Index} {ts : List HThunk} {v : HVal}
             → EvalH hsig ρ u (HVRec rTag ts)
             → listNthHT i ts ≡ MkHThunk ρ' e'
             → EvalH hsig ρ' e' v
             → EvalH hsig ρ (HProj rTag u i) v

  EvHProjUnit : ∀ {ρ : HEnv} {u : HExpr} {rTag i : Index}
              → EvalH hsig ρ u HVUnit
              → EvalH hsig ρ (HProj rTag u i) HVUnit

  EvHProjNeut : ∀ {ρ : HEnv} {u : HExpr} {rTag i : Index} {vu : HVal}
              → EvalH hsig ρ u vu
              → EvalH hsig ρ (HProj rTag u i) HVNeut

  EvHCaseAlt : ∀ {ρ : HEnv} {s body : HExpr} {alts : List HAlt}
                 {dTag cTag arity : Index} {ts : List HThunk} {v : HVal}
             → EvalH hsig ρ s (HVCon dTag cTag ts)
             → lookupHAlt cTag alts ≡ Just (arity , body)
             → EvalH hsig (extHEnvN arity ts ρ) body v
             → EvalH hsig ρ (HCase dTag s alts) v

  EvHCaseError : ∀ {ρ : HEnv} {s : HExpr} {alts : List HAlt}
                   {dTag cTag arity : Index} {ts : List HThunk}
               → EvalH hsig ρ s (HVCon dTag cTag ts)
               → lookupHAlt cTag alts ≡ Just (arity , HError)
               → EvalH hsig ρ (HCase dTag s alts) HVUnit

  EvHCaseUnit : ∀ {ρ : HEnv} {dTag : Index} {s : HExpr} {alts : List HAlt}
              → EvalH hsig ρ s HVUnit
              → EvalH hsig ρ (HCase dTag s alts) HVUnit

  EvHCaseNeut : ∀ {ρ : HEnv} {dTag : Index} {s : HExpr} {alts : List HAlt} {vs : HVal}
              → EvalH hsig ρ s vs
              → EvalH hsig ρ (HCase dTag s alts) HVNeut

  EvHLet : ∀ {ρ : HEnv} {u v : HExpr} {val : HVal}
         → EvalH hsig (MkHThunk ρ u ∷ ρ) v val
         → EvalH hsig ρ (HLet u v) val

-- | Unscoped deep observable values (flat integer tags + literals + nested data/records).
data HObsVal : Set where
  HOVUnit : HObsVal
  HOVLit  : Literal → HObsVal
  HOVCon  : Index → Index → List HObsVal → HObsVal
  HOVRec  : Index → List HObsVal → HObsVal

lowerObs     : ObsVal → HObsVal
lowerObsList : List ObsVal → List HObsVal

lowerObs OVErased       = HOVUnit
lowerObs (OVLit l)      = HOVLit l
lowerObs (OVCon d c os) = HOVCon (nameInIdx d) (nameInRIdx c) (lowerObsList os)
lowerObs (OVRec rn os)  = HOVRec (nameInIdx rn) (lowerObsList os)

lowerObsList []       = []
lowerObsList (o ∷ os) = lowerObs o ∷ lowerObsList os

-- | Deep observable evaluation in unscoped Core-Haskell.
data EvalHObs (hsig : HSig) : HEnv → HExpr → HObsVal → Set
data EvalHObsList (hsig : HSig) : List HThunk → List HObsVal → Set

data EvalHObs hsig where
  OHUnit : ∀ {ρ : HEnv} {e : HExpr} → EvalHObs hsig ρ e HOVUnit
  OHLit  : ∀ {ρ : HEnv} {e : HExpr} {l : Literal}
         → EvalH hsig ρ e (HVLit l) → EvalHObs hsig ρ e (HOVLit l)
  OHCon  : ∀ {ρ : HEnv} {e : HExpr} {dTag cTag : Index} {ts : List HThunk} {ovs : List HObsVal}
         → EvalH hsig ρ e (HVCon dTag cTag ts)
         → EvalHObsList hsig ts ovs
         → EvalHObs hsig ρ e (HOVCon dTag cTag ovs)
  OHRec  : ∀ {ρ : HEnv} {e : HExpr} {rTag : Index} {ts : List HThunk} {ovs : List HObsVal}
         → EvalH hsig ρ e (HVRec rTag ts)
         → EvalHObsList hsig ts ovs
         → EvalHObs hsig ρ e (HOVRec rTag ovs)

data EvalHObsList hsig where
  OHNil  : EvalHObsList hsig [] []
  OHCons : ∀ {ρ : HEnv} {e : HExpr} {ov : HObsVal} {ts : List HThunk} {ovs : List HObsVal}
         → EvalHObs hsig ρ e ov
         → EvalHObsList hsig ts ovs
         → EvalHObsList hsig (MkHThunk ρ e ∷ ts) (ov ∷ ovs)

---------------------------------------------------------------------------------------------------
                 {- Part 2: Lowering Environments, Thunks & Values (`REnv` → `HEnv`) -}
---------------------------------------------------------------------------------------------------

lowerThunk  : RThunk → HThunk
lowerThunks : List RThunk → List HThunk
lowerEnv    : ∀ {@0 α} → REnv α → HEnv
lowerVal    : RVal → HVal

lowerThunk (MkThunk ρ r) = MkHThunk (lowerEnv ρ) (lowerToH r)

lowerThunks []       = []
lowerThunks (t ∷ ts) = lowerThunk t ∷ lowerThunks ts

lowerEnv RENil        = []
lowerEnv (RECons t ρ) = lowerThunk t ∷ lowerEnv ρ

lowerVal RVBox            = HVUnit
lowerVal (RVLit l)        = HVLit l
lowerVal (RVCon d c ts)   = HVCon (nameInIdx d) (nameInRIdx c) (lowerThunks ts)
lowerVal (RVRec rn ts)    = HVRec (nameInIdx rn) (lowerThunks ts)
lowerVal (RVClos _ ρ b)   = HVClos (lowerEnv ρ) (lowerToH b)
lowerVal RVNeut           = HVNeut

---------------------------------------------------------------------------------------------------
            {- Part 3: Unconditional Scope-Erasure & Lookup Commutation Lemmas -}
---------------------------------------------------------------------------------------------------

@0 eqIdx-refl : ∀ (n : Index) → eqIdx n n ≡ True
eqIdx-refl Zero    = refl
eqIdx-refl (Suc n) = eqIdx-refl n

@0 eqIdx-sound : ∀ {m n : Index} → eqIdx m n ≡ True → m ≡ n
eqIdx-sound {Zero}  {Zero}  _  = refl
eqIdx-sound {Suc m} {Suc n} eq = cong Suc (eqIdx-sound eq)

@0 eqIdx-neq : ∀ {m n : Index} → (m ≡ n → ⊥) → eqIdx m n ≡ False
eqIdx-neq {Zero}  {Zero}  neq with neq refl
... | ()
eqIdx-neq {Zero}  {Suc _} _   = refl
eqIdx-neq {Suc _} {Zero}  _   = refl
eqIdx-neq {Suc m} {Suc n} neq = eqIdx-neq (λ eq → neq (cong Suc eq))

opaque
  unfolding ScopeThings RScope lookupNameInByIdx rScopeArity lookupREnv extREnvList

  -- | Index equality on `NameInR` implies full `NameInR` equality (uniqueness of `r ∋ x`).
  @0 inR-idx-inj : ∀ {@0 r : RScope Name} {x y : NameInR r}
                 → nameInRIdx x ≡ nameInRIdx y → x ≡ y
  inR-idx-inj {r = []}             {x = x} _ = nameInRemptyCase x
  inR-idx-inj {r = Erased _ ∷ _}   {x = ⟨ _ ⟩ (Zero  ⟨ IsZeroR refl ⟩)} {y = ⟨ _ ⟩ (Zero  ⟨ IsZeroR refl ⟩)} refl = refl
  inR-idx-inj {r = Erased _ ∷ r'}  {x = ⟨ a ⟩ (Suc m ⟨ IsSucR p ⟩)}     {y = ⟨ b ⟩ (Suc n ⟨ IsSucR q ⟩)} eq =
    cong (λ where (⟨ z ⟩ zp) → ⟨ z ⟩ (inRThere zp))
         (inR-idx-inj {r = r'} {x = ⟨ a ⟩ (m ⟨ p ⟩)} {y = ⟨ b ⟩ (n ⟨ q ⟩)} (cong (λ where Zero → Zero; (Suc k) → k) eq))

  -- | Round-trip: decoding `nameInIdx f` via `lookupNameInByIdx` ALWAYS recovers `Just f`!
  @0 lookupNameInByIdx-roundtrip
    : ∀ (rα : Singleton α) (f : NameIn α)
    → lookupNameInByIdx rα (nameInIdx f) ≡ Just f
  lookupNameInByIdx-roundtrip ([] ⟨ refl ⟩)             f                                = nameInEmptyCase f
  lookupNameInByIdx-roundtrip ((Erased _ ∷ _) ⟨ refl ⟩) (⟨ _ ⟩ (Zero  ⟨ IsZero refl ⟩))  = refl
  lookupNameInByIdx-roundtrip ((Erased _ ∷ s) ⟨ refl ⟩) (⟨ y ⟩ (Suc n ⟨ IsSuc p ⟩)) =
    cong ((λ where (⟨ z ⟩ zp) → ⟨ z ⟩ (inThere zp)) <$>_)
         (lookupNameInByIdx-roundtrip (s ⟨ refl ⟩) (⟨ y ⟩ (n ⟨ p ⟩)))

  -- | Flat environment lookup commutes with `lowerEnv`!
  @0 lookupREnv-lower
    : ∀ (ρ : REnv α) (x : NameIn α)
    → lookupHEnv (lowerEnv ρ) (nameInIdx x) ≡ lowerThunk (lookupREnv ρ x)
  lookupREnv-lower RENil        x                                = nameInEmptyCase x
  lookupREnv-lower (RECons _ _) (⟨ _ ⟩ (Zero  ⟨ IsZero refl ⟩))  = refl
  lookupREnv-lower (RECons _ ρ) (⟨ y ⟩ (Suc n ⟨ IsSuc p ⟩))      = lookupREnv-lower ρ (⟨ y ⟩ (n ⟨ p ⟩))

  -- | Flat arity environment extension commutes with `lowerEnv`!
  @0 extREnvList-lower
    : ∀ (sr : Singleton r) (ts : List RThunk) (ρ : REnv α)
    → lowerEnv (extREnvList sr ts ρ) ≡ extHEnvN (rScopeArity sr) (lowerThunks ts) (lowerEnv ρ)
  extREnvList-lower ([] ⟨ refl ⟩)             _        _ = refl
  extREnvList-lower ((Erased _ ∷ s) ⟨ refl ⟩) []       ρ = extREnvList-lower (s ⟨ refl ⟩) [] (RECons (MkThunk RENil RBox) ρ)
  extREnvList-lower ((Erased _ ∷ s) ⟨ refl ⟩) (t ∷ ts) ρ = extREnvList-lower (s ⟨ refl ⟩) ts (RECons t ρ)

@0 listNthT-lower : ∀ (i : Index) (ts : List RThunk)
                  → listNthHT i (lowerThunks ts) ≡ lowerThunk (listNthT i ts)
listNthT-lower _       []       = refl
listNthT-lower Zero    (_ ∷ _)  = refl
listNthT-lower (Suc n) (_ ∷ ts) = listNthT-lower n ts

@0 mkThunks-lower : ∀ (ρ : REnv α) (rs : List (RTerm α))
                  → lowerThunks (mkThunks ρ rs) ≡ mkHThunks (lowerEnv ρ) (lowerToHList rs)
mkThunks-lower _ []       = refl
mkThunks-lower ρ (r ∷ rs) = cong (MkHThunk (lowerEnv ρ) (lowerToH r) ∷_) (mkThunks-lower ρ rs)

-- | Flat constructor-tag case dispatch commutes with `lookupRBranch` (normal branch)!
@0 lookupRBranch-lower-branch
  : ∀ {d : NameData} {@0 cs : RScope (NameDataCon d)}
      (c : NameDataCon d) (bs : RBranches α d cs)
      {@0 r : RScope Name} {sr : Singleton r} {body : RTerm (α ◂▸ r)}
  → lookupRBranch c bs ≡ Just (RBBranch (sing c) sr body)
  → lookupHAlt (nameInRIdx c) (lowerToHBranches bs) ≡ Just (rScopeArity sr , lowerToH body)
lookupRBranch-lower-branch _ RBsNil ()
lookupRBranch-lower-branch c (RBsCons (RBBranch (sing c') sr' body') rest) eq
  with decNamesInR c c'
... | True  ⟨ refl ⟩ with eq
...   | refl rewrite eqIdx-refl (nameInRIdx c) = refl
lookupRBranch-lower-branch c (RBsCons (RBBranch (sing c') _ _) rest) eq
  | False ⟨ neq ⟩
  rewrite eqIdx-neq (λ idxEq → neq (inR-idx-inj idxEq))
  = lookupRBranch-lower-branch c rest eq
lookupRBranch-lower-branch c (RBsCons (RBAbsurd (sing c') _) rest) eq
  with decNamesInR c c'
... | True  ⟨ refl ⟩ with eq
...   | ()
lookupRBranch-lower-branch c (RBsCons (RBAbsurd (sing c') _) rest) eq
  | False ⟨ neq ⟩
  rewrite eqIdx-neq (λ idxEq → neq (inR-idx-inj idxEq))
  = lookupRBranch-lower-branch c rest eq

-- | Flat constructor-tag case dispatch commutes with `lookupRBranch` (absurd branch)!
@0 lookupRBranch-lower-absurd
  : ∀ {d : NameData} {@0 cs : RScope (NameDataCon d)}
      (c : NameDataCon d) (bs : RBranches α d cs)
      {@0 r : RScope Name} {sr : Singleton r}
  → lookupRBranch c bs ≡ Just (RBAbsurd (sing c) sr)
  → lookupHAlt (nameInRIdx c) (lowerToHBranches bs) ≡ Just (rScopeArity sr , HError)
lookupRBranch-lower-absurd _ RBsNil ()
lookupRBranch-lower-absurd c (RBsCons (RBBranch (sing c') _ _) rest) eq
  with decNamesInR c c'
... | True  ⟨ refl ⟩ with eq
...   | ()
lookupRBranch-lower-absurd c (RBsCons (RBBranch (sing c') _ _) rest) eq
  | False ⟨ neq ⟩
  rewrite eqIdx-neq (λ idxEq → neq (inR-idx-inj idxEq))
  = lookupRBranch-lower-absurd c rest eq
lookupRBranch-lower-absurd c (RBsCons (RBAbsurd (sing c') sr') rest) eq
  with decNamesInR c c'
... | True  ⟨ refl ⟩ with eq
...   | refl rewrite eqIdx-refl (nameInRIdx c) = refl
lookupRBranch-lower-absurd c (RBsCons (RBAbsurd (sing c') _) rest) eq
  | False ⟨ neq ⟩
  rewrite eqIdx-neq (λ idxEq → neq (inR-idx-inj idxEq))
  = lookupRBranch-lower-absurd c rest eq

-- | Unscoped global signature lookup commutes with `lowerSigToH`!
@0 lowerSigToH-some
  : ∀ (rdefs : Singleton defScope) (rsig : NameIn defScope → Maybe (RTerm mempty))
      (f : NameIn defScope) (body : RTerm mempty)
  → rsig f ≡ Just body
  → lowerSigToH rdefs rsig (nameInIdx f) ≡ Just (lowerToH body)
lowerSigToH-some rdefs rsig f body eq
  rewrite lookupNameInByIdx-roundtrip rdefs f | eq = refl

@0 lowerSigToH-none
  : ∀ (rdefs : Singleton defScope) (rsig : NameIn defScope → Maybe (RTerm mempty))
      (f : NameIn defScope)
  → rsig f ≡ Nothing
  → lowerSigToH rdefs rsig (nameInIdx f) ≡ Nothing
lowerSigToH-none rdefs rsig f eq
  rewrite lookupNameInByIdx-roundtrip rdefs f | eq = refl

---------------------------------------------------------------------------------------------------
      {- Part 4: Master Theorem 1 — UNCONDITIONAL Big-Step Simulation (`EvalR` → `EvalH`) -}
---------------------------------------------------------------------------------------------------

-- | Master Theorem 1 (UNCONDITIONAL, 0 assumptions, 0 postulates!):
--   EVERY big-step evaluation in the scoped Closure IR (`EvalR`) is simulated
--   step-for-step by the completely unscoped, flat integer-tag Core-Haskell
--   operational semantics (`EvalH`)!
@0 lowerToH-sim
  : ∀ (rdefs : Singleton defScope) {rsig : NameIn defScope → Maybe (RTerm mempty)}
      {@0 α} {ρ : REnv α} {r : RTerm α} {v : RVal}
  → EvalR rsig ρ r v
  → EvalH (lowerSigToH rdefs rsig) (lowerEnv ρ) (lowerToH r) (lowerVal v)
lowerToH-sim _ EvRBox  = EvHUnit
lowerToH-sim _ EvRLit  = EvHLit
lowerToH-sim _ EvRClos = EvHLam
lowerToH-sim _ (EvRCon {ρ = ρ} {d = d} {c = c} {args = args}) =
  transport (λ ts → EvalH _ _ _ (HVCon (nameInIdx d) (nameInRIdx c) ts))
            (sym (mkThunks-lower ρ args))
            EvHCon
lowerToH-sim _ (EvRRec {ρ = ρ} {rn = rn} {fs = fs}) =
  transport (λ ts → EvalH _ _ _ (HVRec (nameInIdx rn) ts))
            (sym (mkThunks-lower ρ fs))
            EvHRec
lowerToH-sim rdefs (EvRVar {ρ = ρ} {x = x} lk ev) =
  EvHVar (trans (lookupREnv-lower ρ x) (cong lowerThunk lk)) (lowerToH-sim rdefs ev)
lowerToH-sim rdefs {rsig = rsig} (EvRDefSome {f = f} {body = body} eq ev) =
  EvHGlobalSome (lowerSigToH-some rdefs rsig f body eq) (lowerToH-sim rdefs ev)
lowerToH-sim rdefs {rsig = rsig} (EvRDefNone {f = f} eq) =
  EvHGlobalNone (lowerSigToH-none rdefs rsig f eq)
lowerToH-sim rdefs (EvRAppBeta evf evb) =
  EvHAppBeta (lowerToH-sim rdefs evf) (lowerToH-sim rdefs evb)
lowerToH-sim rdefs (EvRAppBox evf) =
  EvHAppUnit (lowerToH-sim rdefs evf)
lowerToH-sim rdefs (EvRAppNeut evf) =
  EvHAppNeut (lowerToH-sim rdefs evf)
lowerToH-sim rdefs (EvRProjHit {i = i} {ts = ts} evu lk evr) =
  EvHProjHit (lowerToH-sim rdefs evu) (trans (listNthT-lower i ts) (cong lowerThunk lk)) (lowerToH-sim rdefs evr)
lowerToH-sim rdefs (EvRProjBox evu) =
  EvHProjUnit (lowerToH-sim rdefs evu)
lowerToH-sim rdefs (EvRProjNeut evu) =
  EvHProjNeut (lowerToH-sim rdefs evu)
lowerToH-sim rdefs (EvRCaseBranch {ρ = ρ} {c = c} {bs = bs} {ts = ts} {sr = sr} evs lb evb) =
  EvHCaseAlt
    (lowerToH-sim rdefs evs)
    (lookupRBranch-lower-branch c bs lb)
    (transport (λ e → EvalH _ e _ _) (extREnvList-lower sr ts ρ) (lowerToH-sim rdefs evb))
lowerToH-sim rdefs (EvRCaseAbsurd {c = c} {bs = bs} evs lb) =
  EvHCaseError (lowerToH-sim rdefs evs) (lookupRBranch-lower-absurd c bs lb)
lowerToH-sim rdefs (EvRCaseBox evs) =
  EvHCaseUnit (lowerToH-sim rdefs evs)
lowerToH-sim rdefs (EvRCaseNeut evs) =
  EvHCaseNeut (lowerToH-sim rdefs evs)
lowerToH-sim rdefs (EvRLet evv) =
  EvHLet (lowerToH-sim rdefs evv)

---------------------------------------------------------------------------------------------------
     {- Part 5: Master Theorems 2 & 3 — UNCONDITIONAL Deep Observable Preservation -}
---------------------------------------------------------------------------------------------------

@0 lowerToH-preserves-obs
  : ∀ (rdefs : Singleton defScope) {rsig : NameIn defScope → Maybe (RTerm mempty)}
      {@0 α} {ρ : REnv α} {r : RTerm α} {ov : ObsVal}
  → EvalRObs rsig ρ r ov
  → EvalHObs (lowerSigToH rdefs rsig) (lowerEnv ρ) (lowerToH r) (lowerObs ov)
@0 lowerToH-preserves-obs-list
  : ∀ (rdefs : Singleton defScope) {rsig : NameIn defScope → Maybe (RTerm mempty)}
      {ts : List RThunk} {ovs : List ObsVal}
  → EvalRObsList rsig ts ovs
  → EvalHObsList (lowerSigToH rdefs rsig) (lowerThunks ts) (lowerObsList ovs)

lowerToH-preserves-obs _ ORErased = OHUnit
lowerToH-preserves-obs rdefs (ORLit ev) = OHLit (lowerToH-sim rdefs ev)
lowerToH-preserves-obs rdefs (ORCon ev obsL) =
  OHCon (lowerToH-sim rdefs ev) (lowerToH-preserves-obs-list rdefs obsL)
lowerToH-preserves-obs rdefs (ORRec ev obsL) =
  OHRec (lowerToH-sim rdefs ev) (lowerToH-preserves-obs-list rdefs obsL)

lowerToH-preserves-obs-list _ ORNil = OHNil
lowerToH-preserves-obs-list rdefs (ORCons obs obsL) =
  OHCons (lowerToH-preserves-obs rdefs obs) (lowerToH-preserves-obs-list rdefs obsL)

-- | Master Theorem 3 (UNCONDITIONAL, 0 assumptions, 0 postulates!):
--   Full composed lowering from optimized `λ□` (`ETerm`) through Closure IR (`RuntimeIR`)
--   all the way to UNSCOPED, flat integer-tag Core-Haskell (`HExpr`, `EvalHObs`)!
@0 eTerm-to-core-haskell-preserves-obs
  : ∀ (rdefs : Singleton defScope) {esig : NameIn defScope → Maybe (ETerm mempty)}
      {e : ETerm mempty} {ov : ObsVal}
  → EvalEObs esig e ov
  → EvalHObs (lowerSigToH rdefs (lowerSig esig)) [] (lowerToH (lowerToR e)) (lowerObs ov)
eTerm-to-core-haskell-preserves-obs rdefs obs =
  lowerToH-preserves-obs rdefs (lowerToR-preserves-obs obs)
