-- | Proof-relevant unification checker producing verified `UnificationSteps` or `UnificationStops`
--   derivations for indexed dependent pattern matching.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Syntax.VarInTerm
open import Agda.Core.Reduce
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Converter

module Agda.Core.Checkers.Unifier
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z e₀ : Name
  @0 α α' α'' β : Scope Name
  @0 rβ rβ' : RScope Name
  @0 d : NameData

---------------------------------------------------------------------------------------------------
-- 1. Free Context Variable Witness & Index Comparison
---------------------------------------------------------------------------------------------------

opaque
  unfolding ScopeThings
  checkIsCtxVar : (ctx : Context α) → (xp : x ∈ α) → Maybe (IsCtxVar ctx xp)
  checkIsCtxVar (CtxExtend _ _ _)   (Zero ⟨ IsZero refl ⟩) = Just IsVarHere
  checkIsCtxVar (CtxExtend ctx _ _) (Suc n ⟨ IsSuc p ⟩)    = IsVarThereExt <$> checkIsCtxVar ctx (n ⟨ p ⟩)
  checkIsCtxVar (CtxLet _ _ _ _)    (Zero ⟨ IsZero refl ⟩) = Nothing
  checkIsCtxVar (CtxLet ctx _ _ _)  (Suc n ⟨ IsSuc p ⟩)    = IsVarThereLet <$> checkIsCtxVar ctx (n ⟨ p ⟩)
  {-# COMPILE AGDA2HS checkIsCtxVar #-}

-- | True when `xp` has a strictly smaller de Bruijn index than `yp` (i.e. `xp` is bound later).
indexLtRaw : Index → Index → Bool
indexLtRaw Zero    (Suc _) = True
indexLtRaw (Suc m) (Suc n) = indexLtRaw m n
indexLtRaw _       _       = False
{-# COMPILE AGDA2HS indexLtRaw #-}

indexLt : x ∈ α → y ∈ α → Bool
indexLt (m ⟨ _ ⟩) (n ⟨ _ ⟩) = indexLtRaw m n
{-# COMPILE AGDA2HS indexLt #-}

---------------------------------------------------------------------------------------------------
-- 2. Verified Context Reordering (emitting `RSwapSeq` / `USwap` steps!)
---------------------------------------------------------------------------------------------------

-- | A verified sequence of adjacent context swaps carrying concrete intermediate contexts.
data RSwapSeq : {@0 α α' : Scope Name} → @0 Context α → @0 Context α' → Set where
  RSNil  : {@0 ctx : Context α} → RSwapSeq ctx ctx
  RSCons : {@0 ctx : Context α} {@0 ctx₂ : Context α''}
         → (pos : SwapPos α α')
         → (ctx₁ : Context α')
         → CtxSwap pos ctx ctx₁
         → RSwapSeq ctx₁ ctx₂
         → RSwapSeq ctx ctx₂
{-# COMPILE AGDA2HS RSwapSeq #-}

rSwapSeqRen : {@0 ctx : Context α} {@0 ctx' : Context α'}
            → RSwapSeq ctx ctx' → z ∈ α → z ∈ α'
rSwapSeqRen RSNil                 zp = zp
rSwapSeqRen (RSCons pos _ _ rest) zp = rSwapSeqRen rest (swapPosRen pos zp)
{-# COMPILE AGDA2HS rSwapSeqRen #-}

rSwapSeqAppend : {@0 ctx : Context α} {@0 ctx₁ : Context α'} {@0 ctx₂ : Context α''}
               → RSwapSeq ctx ctx₁ → RSwapSeq ctx₁ ctx₂ → RSwapSeq ctx ctx₂
rSwapSeqAppend RSNil                   ys = ys
rSwapSeqAppend (RSCons pos c1 sw rest) ys = RSCons pos c1 sw (rSwapSeqAppend rest ys)
{-# COMPILE AGDA2HS rSwapSeqAppend #-}

liftRSwapExt : (ctx : Context α) {@0 ctx' : Context α'} (az : Type α)
             → RSwapSeq ctx ctx'
             → Σ[ az' ∈ Type α' ] RSwapSeq (CtxExtend ctx z az) (CtxExtend ctx' z az')
liftRSwapExt _ az RSNil = az , RSNil
liftRSwapExt ctx az (RSCons pos ctx1 sw rest) =
  let az1 = subst (swapPosSubst (singScope ctx) pos) az
      (az2 , rest') = liftRSwapExt ctx1 az1 rest
  in az2 , RSCons (SPBind pos) (CtxExtend ctx1 _ az1) (SwapExt sw) rest'
{-# COMPILE AGDA2HS liftRSwapExt #-}

liftRSwapLet : (ctx : Context α) {@0 ctx' : Context α'} (uz : Term α) (az : Type α)
             → RSwapSeq ctx ctx'
             → Σ[ uza ∈ (Term α' × Type α') ] RSwapSeq (CtxLet ctx z uz az) (CtxLet ctx' z (fst uza) (snd uza))
liftRSwapLet _ uz az RSNil = (uz , az) , RSNil
liftRSwapLet ctx uz az (RSCons pos ctx1 sw rest) =
  let s   = swapPosSubst (singScope ctx) pos
      uz1 = subst s uz
      az1 = subst s az
      (uza2 , rest') = liftRSwapLet ctx1 uz1 az1 rest
  in uza2 , RSCons (SPBind pos) (CtxLet ctx1 _ uz1 az1) (SwapLet sw) rest'
{-# COMPILE AGDA2HS liftRSwapLet #-}

data RSwapResult (@0 α : Scope Name) (@0 ctx : Context α) : Set where
  MkRSwap : {@0 α' : Scope Name}
          → (ctx' : Context α')
          → RSwapSeq ctx ctx'
          → RSwapResult α ctx
{-# COMPILE AGDA2HS RSwapResult #-}

-- | Convert an `RSwapSeq` into `UnificationSteps` (`USwap` chain) + transformed equations!
data AppliedSwaps (@0 α : Scope Name) (@0 rβ : RScope Name)
                  (@0 ctx : Context α) (@0 eqs : TelescopicEq α rβ)
                  (@0 α' : Scope Name) (@0 ctx' : Context α') : Set where
  MkAppliedSwaps : (eqs' : TelescopicEq α' rβ)
                 → UnificationSteps ctx eqs ctx' eqs'
                 → AppliedSwaps α rβ ctx eqs α' ctx'
{-# COMPILE AGDA2HS AppliedSwaps #-}

-- Keep the intermediate equations paired with the trace that produces them.
prefixSwap : {@0 ctx : Context α} {@0 ctx₁ : Context α'} {@0 ctx₂ : Context α''}
           → {@0 eqs : TelescopicEq α rβ} {@0 eqs₁ : TelescopicEq α' rβ}
           → UnificationStep ctx eqs ctx₁ eqs₁
           → AppliedSwaps α' rβ ctx₁ eqs₁ α'' ctx₂ → AppliedSwaps α rβ ctx eqs α'' ctx₂
prefixSwap st (MkAppliedSwaps eqs₂ steps) = MkAppliedSwaps eqs₂ (UStepsCons st steps)
{-# COMPILE AGDA2HS prefixSwap #-}

applyRSwapSeq : (ctx : Context α) → (eqs : TelescopicEq α rβ)
              → {@0 ctx' : Context α'} → RSwapSeq ctx ctx'
              → AppliedSwaps α rβ ctx eqs α' ctx'
applyRSwapSeq _ eqs RSNil = MkAppliedSwaps eqs UStepsNil
applyRSwapSeq ctx eqs (RSCons pos ctx1 sw rest) =
  let eqs1 = substTelescopicEq (swapPosSubst (singScope ctx) pos) eqs
  in prefixSwap (USwap pos sw) (applyRSwapSeq ctx1 eqs1 rest)
{-# COMPILE AGDA2HS applyRSwapSeq #-}

opaque
  unfolding ScopeThings
  swapTwoLast : (ctx : Context (α ▸ y ▸ x))
              → Maybe (RSwapResult (α ▸ y ▸ x) ctx)
  swapTwoLast (CtxExtend (CtxExtend ctx y ay) x ax) =
    caseMaybe (strengthenType (subBindDrop subRefl) ax)
      (λ ax' {{eq}} →
        let ctx' = CtxExtend (CtxExtend ctx x ax') y (weakenType (subBindDrop subRefl) ay)
        in Just (MkRSwap ctx' (RSCons SPTop ctx' (SwapTop eq) RSNil)))
      Nothing
  swapTwoLast _ = Nothing
  {-# COMPILE AGDA2HS swapTwoLast #-}

  -- | Try to move the top variable `x` past `y` (which sits at depth `yp` in `α`)
  --   by emitting a valid sequence of adjacent `CtxSwap`s.
  swapHighest : {{fl : Index}} → (ctx : Context (α ▸ x)) → (yp : y ∈ α)
              → Maybe (RSwapResult (α ▸ x) ctx)
  swapHighest (CtxExtend (CtxExtend ctx0 y ay) x ax) (Zero ⟨ IsZero refl ⟩) =
    swapTwoLast (CtxExtend (CtxExtend ctx0 y ay) x ax)
  swapHighest {{Suc fl}} (CtxExtend (CtxExtend ctx0 z az) x ax) (Suc val ⟨ IsSuc prf ⟩) =
    let ctx  = CtxExtend (CtxExtend ctx0 z az) x ax
        yInA = val ⟨ prf ⟩
        tryDirect : Maybe (RSwapResult _ ctx)
        tryDirect =
          caseMaybe (strengthenType (subBindDrop subRefl) ax)
            (λ ax' {{eq}} →
              let ctx1 = CtxExtend ctx0 x ax'
                  ctx1z = CtxExtend ctx1 z (weakenType (subBindDrop subRefl) az)
                  sw0  = RSCons SPTop ctx1z (SwapTop eq) RSNil
              in caseMaybe (swapHighest {{fl}} ctx1 yInA)
                (λ where
                  (MkRSwap ctx2 ss1) →
                    let (az2 , ss1') = liftRSwapExt ctx1 (weakenType (subBindDrop subRefl) az) ss1
                        ctx3 = CtxExtend ctx2 z az2
                    in Just (MkRSwap ctx3 (rSwapSeqAppend sw0 ss1')))
                Nothing)
            Nothing
        tryOther : Maybe (RSwapResult _ ctx)
        tryOther =
          let ctx0z = CtxExtend ctx0 z az
          in caseMaybe (swapHighest {{fl}} ctx0z yInA)
            (λ where
              (MkRSwap ctx1 ss1) →
                let (ax1 , ss1') = liftRSwapExt ctx0z ax ss1
                    ctx1x = CtxExtend ctx1 x ax1
                    yp1 = rSwapSeqRen ss1 (inThere yInA)
                in caseMaybe (swapHighest {{fl}} ctx1x yp1)
                  (λ where
                    (MkRSwap ctx2 ss2) →
                      Just (MkRSwap ctx2 (rSwapSeqAppend ss1' ss2)))
                  Nothing)
            Nothing
    in caseMaybe tryDirect (λ r → Just r) tryOther
  swapHighest {{Zero}} (CtxExtend (CtxExtend _ _ _) _ _) (Suc _ ⟨ _ ⟩) = Nothing
  swapHighest _ _ = Nothing
  {-# COMPILE AGDA2HS swapHighest #-}

  -- | Swap variable `xp` (bound later) to sit BEFORE variable `yp` (bound earlier).
  --   Returns `Right (Just res)` if swapped, `Right Nothing` if blocked by dependency,
  --   `Left True` if `xp == yp`, `Left False` if `yp` is already after `xp` (no swap needed).
  swapVars : (ctx : Context α) → (xp : x ∈ α) → (yp : y ∈ α)
           → Either Bool (Maybe (RSwapResult α ctx))
  swapVars _   (Zero ⟨ _ ⟩)  (Zero ⟨ _ ⟩)  = Left True
  swapVars ctx (Zero ⟨ IsZero refl ⟩) (Suc v ⟨ IsSuc p ⟩) =
    Right (swapHighest {{v}} ctx (v ⟨ p ⟩))
  swapVars _   (Suc _ ⟨ _ ⟩) (Zero ⟨ _ ⟩)  = Left False
  swapVars (CtxExtend ctx z az) (Suc vx ⟨ IsSuc px ⟩) (Suc vy ⟨ IsSuc py ⟩) =
    case swapVars ctx (vx ⟨ px ⟩) (vy ⟨ py ⟩) of λ where
      (Left b) → Left b
      (Right Nothing) → Right Nothing
      (Right (Just (MkRSwap ctx' ss))) →
        let (az' , ss') = liftRSwapExt ctx az ss
        in Right (Just (MkRSwap (CtxExtend ctx' z az') ss'))
  swapVars (CtxLet ctx z uz az) (Suc vx ⟨ IsSuc px ⟩) (Suc vy ⟨ IsSuc py ⟩) =
    case swapVars ctx (vx ⟨ px ⟩) (vy ⟨ py ⟩) of λ where
      (Left b) → Left b
      (Right Nothing) → Right Nothing
      (Right (Just (MkRSwap ctx' ss))) →
        let ((uz' , az') , ss') = liftRSwapLet ctx uz az ss
        in Right (Just (MkRSwap (CtxLet ctx' z uz' az') ss'))
  {-# COMPILE AGDA2HS swapVars #-}

  -- | Move every variable in `vs` that is bound after `xp` to sit BEFORE `xp`!
  --   Uses a composed renaming `ren` so recursion is strictly structural on `vs`
  --   (no `map`, no fuel needed!).
  swapVarListGo : (ctx : Context α) → (xp : x ∈ α)
                → (∀ {@0 w} → w ∈ β → w ∈ α) → List (NameIn β)
                → Maybe (RSwapResult α ctx)
  swapVarListGo ctx _ _ [] = Just (MkRSwap ctx RSNil)
  swapVarListGo ctx xp ren ((⟨ _ ⟩ yp0) ∷ vs) =
    case swapVars ctx (ren yp0) xp of λ where
      (Left True)  → Nothing
      (Left False) → swapVarListGo ctx xp ren vs
      (Right Nothing) → Nothing
      (Right (Just (MkRSwap ctx1 ss1))) →
        let xp1 = rSwapSeqRen ss1 xp
            ren1 : ∀ {@0 w} → w ∈ _ → w ∈ _
            ren1 wp = rSwapSeqRen ss1 (ren wp)
        in caseMaybe (swapVarListGo ctx1 xp1 ren1 vs)
          (λ where (MkRSwap ctx2 ss2) → Just (MkRSwap ctx2 (rSwapSeqAppend ss1 ss2)))
          Nothing
  {-# COMPILE AGDA2HS swapVarListGo #-}

  swapVarTerm : (ctx : Context α) → (xp : x ∈ α) → Term α → Maybe (RSwapResult α ctx)
  swapVarTerm ctx xp u = swapVarListGo ctx xp id (varInTerm u)
  {-# COMPILE AGDA2HS swapVarTerm #-}

---------------------------------------------------------------------------------------------------
-- 3. Cycle Detection (`findCycle`)
---------------------------------------------------------------------------------------------------

findInTermS : (x : NameIn α) → (us : TermS α rβ) → Maybe (InTermS (TVar x) us)
findInTermS _ ⌈⌉ = Nothing
findInTermS x (y ↦ TVar z ◂ us) =
  ifDec (decNamesIn x z)
    (λ where {{refl}} → Just DirectInTermS)
    (RecInTermS <$> findInTermS x us)
findInTermS x (y ↦ _ ◂ us) = RecInTermS <$> findInTermS x us
{-# COMPILE AGDA2HS findInTermS #-}

findCycle : (x : NameIn α) → (u : Term α) → Maybe (CycleProof x u)
findCycleInTermS : (x : NameIn α) → (us : TermS α rβ)
                 → Maybe (Σ0 (Term α) λ v → CycleProof x v × InTermS v us)

findCycle x (TDataCon c us) =
  caseMaybe (findInTermS x us)
    (λ p → Just (BasicCycle c p))
    (caseMaybe (findCycleInTermS x us)
      (λ where (⟨ _ ⟩ (cp , inp)) → Just (SubCycle c cp inp))
      Nothing)
findCycle _ _ = Nothing

findCycleInTermS _ ⌈⌉ = Nothing
findCycleInTermS x (y ↦ u ◂ us) =
  caseMaybe (findCycle x u)
    (λ cp → Just (⟨ u ⟩ (cp , DirectInTermS)))
    (caseMaybe (findCycleInTermS x us)
      (λ where (⟨ v ⟩ (cp , inp)) → Just (⟨ v ⟩ (cp , RecInTermS inp)))
      Nothing)

{-# COMPILE AGDA2HS findCycle #-}
{-# COMPILE AGDA2HS findCycleInTermS #-}

---------------------------------------------------------------------------------------------------
-- 4. Main Unification Engine (`unify`)
---------------------------------------------------------------------------------------------------

data UnifyOutcome (@0 α : Scope Name) (@0 rβ : RScope Name)
                  (@0 ctx : Context α) (@0 eqs : TelescopicEq α rβ) : Set where
  UnifySolved : {@0 α' : Scope Name}
              → (ctx' : Context α')
              → UnificationSteps ctx eqs ctx' (TelEq ⌈⌉ ⌈⌉ EmptyTel)
              → UnifyOutcome α rβ ctx eqs
  UnifyAbsurd : UnificationStops ctx eqs
              → UnifyOutcome α rβ ctx eqs
  UnifyStuck  : String
              → UnifyOutcome α rβ ctx eqs
{-# COMPILE AGDA2HS UnifyOutcome #-}

prependStepOutcome : {@0 ctx : Context α} {@0 ctx₁ : Context α'}
                     {@0 eqs : TelescopicEq α rβ} {@0 eqs₁ : TelescopicEq α' rβ'}
                   → UnificationStep ctx eqs ctx₁ eqs₁
                   → UnifyOutcome α' rβ' ctx₁ eqs₁
                   → UnifyOutcome α rβ ctx eqs
prependStepOutcome st (UnifySolved ctx' rest)      = UnifySolved ctx' (UStepsCons st rest)
prependStepOutcome st (UnifyAbsurd (UStop rs stp)) = UnifyAbsurd (UStop (UStepsCons st rs) stp)
prependStepOutcome _  (UnifyStuck err)             = UnifyStuck err
{-# COMPILE AGDA2HS prependStepOutcome #-}

prependStepsOutcome : {@0 ctx : Context α} {@0 ctx₁ : Context α'}
                      {@0 eqs : TelescopicEq α rβ} {@0 eqs₁ : TelescopicEq α' rβ'}
                    → UnificationSteps ctx eqs ctx₁ eqs₁
                    → UnifyOutcome α' rβ' ctx₁ eqs₁
                    → UnifyOutcome α rβ ctx eqs
prependStepsOutcome ss (UnifySolved ctx' rest)      = UnifySolved ctx' (appendSteps ss rest)
prependStepsOutcome ss (UnifyAbsurd (UStop rs stp)) = UnifyAbsurd (UStop (appendSteps ss rs) stp)
prependStepsOutcome _  (UnifyStuck err)             = UnifyStuck err
{-# COMPILE AGDA2HS prependStepsOutcome #-}

unify : {{fl : Fuel}} → (ctx : Context α) → (eqs : TelescopicEq α rβ)
      → TCM (UnifyOutcome α rβ ctx eqs)

-- Both orientations resume on the full permuted problem at the same fuel.
resumeSwaps : {{fl : Fuel}} {@0 ctx : Context α} {@0 eqs : TelescopicEq α rβ}
            → (ctx₁ : Context α') → AppliedSwaps α rβ ctx eqs α' ctx₁
            → TCM (Maybe (UnifyOutcome α rβ ctx eqs))
resumeSwaps {{fl}} ctx₁ (MkAppliedSwaps eqs₁ steps) = do
  out ← unify {{fl}} ctx₁ eqs₁
  return (Just (prependStepsOutcome steps out))
{-# COMPILE AGDA2HS resumeSwaps #-}

-- | Try solving `TVar xp ≟ v` (left=True) or `u ≟ TVar xp` (left=False), using swaps if needed.
trySolveVarL : {{fl : Fuel}} {@0 e₀ : Name} → (ctx : Context α)
             → (xp : x ∈ α) → (v : Term α)
             → (d1 d2 : TermS α rβ) → (tel : Telescope α (e₀ ◂ rβ))
             → @0 headProp tel ≡ False
             → TCM (Maybe (UnifyOutcome α (e₀ ◂ rβ) ctx (TelEq (e₀ ↦ TVar (⟨ x ⟩ xp) ◂ d1) (e₀ ↦ v ◂ d2) tel)))
trySolveVarL {{fl}} {e₀ = e₀} ctx xp v d1 d2 tel np =
  caseMaybe (checkIsCtxVar ctx xp)
    (λ iv →
      caseMaybe (findCycle (⟨ _ ⟩ xp) v)
        (λ cp → return (Just (UnifyAbsurd (UStop UStepsNil (UCycleL xp iv np cp)))))
        (caseMaybe (strengthenTerm subCutDrop v)
          (λ v0 {{veq}} → do
            let rSig = shrinkFromCut (singScope ctx) xp v0
                ctx' = shrinkContext ctx rSig
                eqs1 = TelEq d1 d2 (telescopeDrop (singScope ctx) tel v)
                eqs' = substTelescopicEq (shrinkSubstToSubst rSig) eqs1
                st   = USolutionL xp iv v0 np veq
            out ← unify {{fl}} ctx' eqs'
            return (Just (prependStepOutcome st out)))
          (caseMaybe (swapVarTerm ctx xp v)
            (λ where
              (MkRSwap ctx1 ss) →
                let eqs0 = TelEq (e₀ ↦ TVar (⟨ _ ⟩ xp) ◂ d1) (e₀ ↦ v ◂ d2) tel
                in resumeSwaps {{fl}} ctx1 (applyRSwapSeq ctx eqs0 ss))
            (return Nothing))))
    (return Nothing)

trySolveVarR : {{fl : Fuel}} {@0 e₀ : Name} → (ctx : Context α)
             → (u : Term α) → (xp : x ∈ α)
             → (d1 d2 : TermS α rβ) → (tel : Telescope α (e₀ ◂ rβ))
             → @0 headProp tel ≡ False
             → TCM (Maybe (UnifyOutcome α (e₀ ◂ rβ) ctx (TelEq (e₀ ↦ u ◂ d1) (e₀ ↦ TVar (⟨ x ⟩ xp) ◂ d2) tel)))
trySolveVarR {{fl}} {e₀ = e₀} ctx u xp d1 d2 tel np =
  caseMaybe (checkIsCtxVar ctx xp)
    (λ iv →
      caseMaybe (findCycle (⟨ _ ⟩ xp) u)
        (λ cp → return (Just (UnifyAbsurd (UStop UStepsNil (UCycleR xp iv np cp)))))
        (caseMaybe (strengthenTerm subCutDrop u)
          (λ u0 {{ueq}} → do
            let rSig = shrinkFromCut (singScope ctx) xp u0
                ctx' = shrinkContext ctx rSig
                eqs1 = TelEq d1 d2 (telescopeDrop (singScope ctx) tel u)
                eqs' = substTelescopicEq (shrinkSubstToSubst rSig) eqs1
                st   = USolutionR xp iv u0 np ueq
            out ← unify {{fl}} ctx' eqs'
            return (Just (prependStepOutcome st out)))
          (caseMaybe (swapVarTerm ctx xp u)
            (λ where
              (MkRSwap ctx1 ss) →
                let eqs0 = TelEq (e₀ ↦ u ◂ d1) (e₀ ↦ TVar (⟨ _ ⟩ xp) ◂ d2) tel
                in resumeSwaps {{fl}} ctx1 (applyRSwapSeq ctx eqs0 ss))
            (return Nothing))))
    (return Nothing)

-- | Fallback: check definitional convertibility (`UDeletion`).
unifyFallback : {{fl : Fuel}} {@0 e₀ : Name} → (ctx : Context α)
              → (q : Qty) → (u v : Term α) → (sa : Sort α) → (ta : Term α)
              → (d1 d2 : TermS α rβ) → (tel : Telescope (α ▸ e₀) rβ)
              → TCM (UnifyOutcome α (e₀ ◂ rβ) ctx (TelEq (e₀ ↦ u ◂ d1) (e₀ ↦ v ◂ d2) (ExtendTel q e₀ (El sa ta) tel)))
unifyFallback {{fl}} {e₀ = e₀} ctx q u v sa ta d1 d2 tel =
  tryTCM (do
    conv ← convertTermCheck ctx u v (El sa ta)
    let eqs' = TelEq d1 d2 (telescopeDrop (singScope ctx) (ExtendTel q e₀ (El sa ta) tel) u)
    out ← unify {{fl}} ctx eqs'
    return (prependStepOutcome (UDeletion conv) out))
    (return (UnifyStuck "unification stuck: terms are not convertible"))

-- | Dispatch on a WHNF head equation `u ≟ v : El sa ta` (direct LHS pattern matching
--   so Agda refines `u`, `v`, `ta` in the dependent `UnifyOutcome` type!).
unifyHead : {{fl : Fuel}} {@0 e₀ : Name} → (ctx : Context α)
          → (q : Qty) → (u v : Term α) → (sa : Sort α) → (ta : Term α)
          → (d1 d2 : TermS α rβ) → (tel : Telescope (α ▸ e₀) rβ)
          → @0 isPropSort sa ≡ False
          → TCM (UnifyOutcome α (e₀ ◂ rβ) ctx (TelEq (e₀ ↦ u ◂ d1) (e₀ ↦ v ◂ d2) (ExtendTel q e₀ (El sa ta) tel)))

-- 1. Constructor vs Constructor at Datatype
unifyHead {{fl}} {e₀ = e₀} ctx q (TDataCon {d = d1'} c1 s1) (TDataCon {d = d2'} c2 s2) sa (TData d ps is) d1 d2 tel np =
  ifDec (decNamesIn d1' d)
    (λ where
      {{refl}} → ifDec (decNamesIn d2' d)
        (λ where
          {{refl}} → ifDec (decNamesInR c1 c2) (λ where
            {{refl}} → do
              con ⟨ ceq ⟩ ← tcmGetConstructor c1
              let rG   = singTermS s1
                  sigT = instConIndTel con ps
                  sigE = e₀ ↦ TDataCon c1 (termSrepeat rG) ◂ ⌈⌉
                  tau0 = extSubst (substExtScope rG (idSubst (singScope ctx))) sigE
                  tau  = subst0 (λ ψ → ψ ⇒ (_ ◂▸ dataFieldScope c1)) (trans extScopeBind extScopeEmpty) tau0
                  telG = substTelescope tau tel
                  eqs' = TelEq (concatTermS s1 d1) (concatTermS s2 d2) (addTel sigT telG)
                  st   = uInjectivity' d c1 con (sym ceq) np
              out ← unify {{fl}} ctx eqs'
              return (prependStepOutcome st out))
            (λ {{neq}} → return (UnifyAbsurd (UStop UStepsNil (UConflictCon d c1 c2 np neq)))))
        (unifyFallback {{fl}} {e₀ = e₀} ctx q (TDataCon c1 s1) (TDataCon c2 s2) sa (TData d ps is) d1 d2 tel))
    (unifyFallback {{fl}} {e₀ = e₀} ctx q (TDataCon c1 s1) (TDataCon c2 s2) sa (TData d ps is) d1 d2 tel)

-- 2. Record Constructor vs Record Constructor at Record
unifyHead {{fl}} {e₀ = e₀} ctx q (TRecCon rn1 s1) (TRecCon rn2 s2) sa (TRec rn ps) d1 d2 tel np =
  ifDec (decNamesIn rn1 rn)
    (λ where
      {{refl}} → ifDec (decNamesIn rn2 rn)
        (λ where
          {{refl}} → do
            recD ⟨ req ⟩ ← tcmGetRecord rn
            let rG   = singTermS s1
                sigT = instRecConArgTel recD ps
                sigE = e₀ ↦ TRecCon rn (termSrepeat rG) ◂ ⌈⌉
                tau0 = extSubst (substExtScope rG (idSubst (singScope ctx))) sigE
                tau  = subst0 (λ ψ → ψ ⇒ (_ ◂▸ recFieldScope rn)) (trans extScopeBind extScopeEmpty) tau0
                telG = substTelescope tau tel
                eqs' = TelEq (concatTermS s1 d1) (concatTermS s2 d2) (addTel sigT telG)
                st   = uInjectivityRec' rn recD (sym req) np
            out ← unify {{fl}} ctx eqs'
            return (prependStepOutcome st out))
        (unifyFallback {{fl}} {e₀ = e₀} ctx q (TRecCon rn1 s1) (TRecCon rn2 s2) sa (TRec rn ps) d1 d2 tel))
    (unifyFallback {{fl}} {e₀ = e₀} ctx q (TRecCon rn1 s1) (TRecCon rn2 s2) sa (TRec rn ps) d1 d2 tel)

-- 3. Variable vs Variable (eliminate later-bound variable first → 0 swaps!)
unifyHead {{fl}} {e₀ = e₀} ctx q (TVar (⟨ x ⟩ xp)) (TVar (⟨ y ⟩ yp)) sa ta d1 d2 tel np =
  let fullTel = ExtendTel q e₀ (El sa ta) tel
      fb = unifyFallback {{fl}} {e₀ = e₀} ctx q (TVar (⟨ x ⟩ xp)) (TVar (⟨ y ⟩ yp)) sa ta d1 d2 tel
  in ifDec (decIn xp yp)
    (λ where
      {{refl}} → do
        let eqs' = TelEq d1 d2 (telescopeDrop (singScope ctx) fullTel (TVar (⟨ x ⟩ xp)))
        out ← unify {{fl}} ctx eqs'
        return (prependStepOutcome (UDeletion CRefl) out))
    (if indexLt xp yp
      then (do
        m1 ← trySolveVarL {{fl}} {e₀ = e₀} ctx xp (TVar (⟨ y ⟩ yp)) d1 d2 fullTel np
        caseMaybe m1 (λ r → return r) (do
          m2 ← trySolveVarR {{fl}} {e₀ = e₀} ctx (TVar (⟨ x ⟩ xp)) yp d1 d2 fullTel np
          caseMaybe m2 (λ r → return r) fb))
      else (do
        m2 ← trySolveVarR {{fl}} {e₀ = e₀} ctx (TVar (⟨ x ⟩ xp)) yp d1 d2 fullTel np
        caseMaybe m2 (λ r → return r) (do
          m1 ← trySolveVarL {{fl}} {e₀ = e₀} ctx xp (TVar (⟨ y ⟩ yp)) d1 d2 fullTel np
          caseMaybe m1 (λ r → return r) fb)))

-- 4. Variable on Left
unifyHead {{fl}} {e₀ = e₀} ctx q (TVar (⟨ x ⟩ xp)) v sa ta d1 d2 tel np = do
  m ← trySolveVarL {{fl}} {e₀ = e₀} ctx xp v d1 d2 (ExtendTel q e₀ (El sa ta) tel) np
  caseMaybe m (λ r → return r) (unifyFallback {{fl}} {e₀ = e₀} ctx q (TVar (⟨ x ⟩ xp)) v sa ta d1 d2 tel)

-- 5. Variable on Right
unifyHead {{fl}} {e₀ = e₀} ctx q u (TVar (⟨ y ⟩ yp)) sa ta d1 d2 tel np = do
  m ← trySolveVarR {{fl}} {e₀ = e₀} ctx u yp d1 d2 (ExtendTel q e₀ (El sa ta) tel) np
  caseMaybe m (λ r → return r) (unifyFallback {{fl}} {e₀ = e₀} ctx q u (TVar (⟨ y ⟩ yp)) sa ta d1 d2 tel)

-- 6. General fallback: definitional conversion (`UDeletion`)
unifyHead {{fl}} {e₀ = e₀} ctx q u v sa ta d1 d2 tel np =
  unifyFallback {{fl}} {e₀ = e₀} ctx q u v sa ta d1 d2 tel

unify {{None}} _ _ = return (UnifyStuck "unify: out of fuel")
unify {{More {{fl}}}} ctx (TelEq lhs rhs EmptyTel) =
  caseTermSNil lhs (λ where
    {{refl}} → caseTermSNil rhs (λ where
      {{refl}} → return (UnifySolved ctx UStepsNil)))
unify {{More {{fl}}}} ctx (TelEq lhs rhs (ExtendTel q e₀ (El sa ta) tel)) =
  caseTermSCons lhs (λ u d1 → λ where
    {{refl}} → caseTermSCons rhs (λ v d2 → λ where
      {{refl}} →
        ifDec ((isPropSort sa == False) ⟨ isEquality (isPropSort sa) False ⟩)
          (λ {{np}} → do
            u'  ⟨ ru ⟩ ← reduceTo ctx u
            v'  ⟨ rv ⟩ ← reduceTo ctx v
            ta' ⟨ rt ⟩ ← reduceTo ctx ta
            out ← unifyHead {{fl}} {e₀ = e₀} ctx q u' v' sa ta' d1 d2 tel np
            return (prependStepOutcome (URedL ru)
                   (prependStepOutcome (URedR rv)
                   (prependStepOutcome (UTyRed rt) out))))
          (unifyFallback {{fl}} {e₀ = e₀} ctx q u v sa ta d1 d2 tel)))

{-# COMPILE AGDA2HS trySolveVarL #-}
{-# COMPILE AGDA2HS trySolveVarR #-}
{-# COMPILE AGDA2HS unifyFallback #-}
{-# COMPILE AGDA2HS unifyHead #-}
{-# COMPILE AGDA2HS unify #-}
