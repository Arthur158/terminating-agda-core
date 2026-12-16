open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Reduce

-- | Certified Scope-Safe `λ□` Optimization Pass (MetaRocq `EOptimizePropBoxes` +
--   Type-Guided Dead-Box Arity Specialization).
--
--   1. `optETerm`: bottom-up local `λ□` simplifier:
--        - `EApp EBox _`         ↦ `EBox`
--        - `EApp (ELam _ b) EBox` ↦ `b[□/x]`
--        - `EProj _ EBox _`      ↦ `EBox`
--        - `ECase _ EBox _`      ↦ `EBox`
--        - `ELet _ EBox b`       ↦ `b[□/x]`
--        - `ELet _ u b` (x ∉ b)  ↦ `b[□/x]`
--   2. `optimizeErasedList`: whole-signature Type-Guided Dead-Box Arity Specialization:
--        For every definition `f`, identifies leading erased parameters (`Level`, `TSort`, `Prop`)
--        that are unused in `f`'s erased body and saturated at every syntactic call site
--        (`length mask ≤ minArity f`), strips those `ELam` binders from `f`, and removes the
--        corresponding `EBox` arguments at every call site of `f`!
--   All transformations are intrinsically scope-checked (`ETerm α → ETerm α`) by Agda.
module Agda.Core.Checkers.OptimizeErased
    {{@0 globals : Globals}}
  where

private open module @0 G = Globals globals

private variable
  @0 x      : Name
  @0 α      : Scope Name
  @0 rβ     : RScope Name
  @0 d      : NameData
  @0 c      : NameDataCon d
  @0 cs     : RScope (NameDataCon d)

---------------------------------------------------------------------------------------------------
                               {- Scope-Safe Index & Free-Var Helpers -}
---------------------------------------------------------------------------------------------------

eqIdx : Index → Index → Bool
eqIdx Zero    Zero    = True
eqIdx (Suc m) (Suc n) = eqIdx m n
eqIdx _       _       = False
{-# COMPILE AGDA2HS eqIdx #-}

addIdx : Index → Index → Index
addIdx Zero    n = n
addIdx (Suc m) n = Suc (addIdx m n)
{-# COMPILE AGDA2HS addIdx #-}

opaque
  unfolding ScopeThings RScope

  rScopeLenIdx : Singleton rβ → Index
  rScopeLenIdx (sing rβ) =
    caseRScope rβ
      (λ where {{refl}} → Zero)
      (λ _ ys → λ where {{refl}} → Suc (rScopeLenIdx (sing ys)))
  {-# COMPILE AGDA2HS rScopeLenIdx #-}

isVarUsedE         : Index → ETerm α → Bool
isVarUsedEList     : Index → List (ETerm α) → Bool
isVarUsedEBranch   : Index → EBranch α {d = d} c → Bool
isVarUsedEBranches : Index → EBranches α d cs → Bool

isVarUsedE _ EBox             = False
isVarUsedE k (EVar (⟨ _ ⟩ p)) = eqIdx (value p) k
isVarUsedE _ (EDef _)         = False
isVarUsedE k (ECon _ _ us)    = isVarUsedEList k us
isVarUsedE k (ERecCon _ us)   = isVarUsedEList k us
isVarUsedE k (ELam _ b)       = isVarUsedE (Suc k) b
isVarUsedE k (EApp u v)       = isVarUsedE k u || isVarUsedE k v
isVarUsedE k (EProj _ u _)    = isVarUsedE k u
isVarUsedE k (ECase _ u bs)   = isVarUsedE k u || isVarUsedEBranches k bs
isVarUsedE _ (ELit _)         = False
isVarUsedE k (ELet _ u v)     = isVarUsedE k u || isVarUsedE (Suc k) v

isVarUsedEList _ []       = False
isVarUsedEList k (u ∷ us) = isVarUsedE k u || isVarUsedEList k us

isVarUsedEBranch k (EBBranch _ r body) = isVarUsedE (addIdx (rScopeLenIdx r) k) body
isVarUsedEBranch _ (EBAbsurd _ _)      = False

isVarUsedEBranches _ EBsNil         = False
isVarUsedEBranches k (EBsCons b bs) = isVarUsedEBranch k b || isVarUsedEBranches k bs

{-# COMPILE AGDA2HS isVarUsedE         #-}
{-# COMPILE AGDA2HS isVarUsedEList     #-}
{-# COMPILE AGDA2HS isVarUsedEBranch   #-}
{-# COMPILE AGDA2HS isVarUsedEBranches #-}

---------------------------------------------------------------------------------------------------
                   {- Pass 1: Local `λ□` Box-Absorption & Dead-Let Simplifier -}
---------------------------------------------------------------------------------------------------

optEApp : ETerm α → ETerm α → ETerm α
optEApp EBox       _    = EBox
optEApp (ELam _ b) EBox = substETop EBox b
optEApp u'         v'   = EApp u' v'
{-# COMPILE AGDA2HS optEApp #-}

optEProj : NameRec → Index → ETerm α → ETerm α
optEProj _  _ EBox = EBox
optEProj rn f u'   = EProj rn u' f
{-# COMPILE AGDA2HS optEProj #-}

optECase : (d : NameData) → EBranches α d (AllNameCon d) → ETerm α → ETerm α
optECase _ _  EBox = EBox
optECase d bs u'   = ECase d u' bs
{-# COMPILE AGDA2HS optECase #-}

optELetBool : Bool → (@0 y : Name) → ETerm α → ETerm (α ▸ y) → ETerm α
optELetBool True  y u' v' = ELet y u' v'
optELetBool False _ _  v' = substETop EBox v'
{-# COMPILE AGDA2HS optELetBool #-}

optELet : (@0 y : Name) → ETerm α → ETerm (α ▸ y) → ETerm α
optELet _ EBox v' = substETop EBox v'
optELet y u'   v' = optELetBool (isVarUsedE Zero v') y u' v'
{-# COMPILE AGDA2HS optELet #-}

optETerm     : ETerm α → ETerm α
optETermList : List (ETerm α) → List (ETerm α)
optEBranch   : EBranch α {d = d} c → EBranch α {d = d} c
optEBranches : EBranches α d cs → EBranches α d cs

optETerm EBox             = EBox
optETerm (EVar x)         = EVar x
optETerm (EDef f)         = EDef f
optETerm (ECon d c us)    = ECon d c (optETermList us)
optETerm (ERecCon rn us)  = ERecCon rn (optETermList us)
optETerm (ELam y b)       = ELam y (optETerm b)
optETerm (EApp u v)       = optEApp (optETerm u) (optETerm v)
optETerm (EProj rn u f)   = optEProj rn f (optETerm u)
optETerm (ECase d u bs)   = optECase d (optEBranches bs) (optETerm u)
optETerm (ELit lit)       = ELit lit
optETerm (ELet y u v)     = optELet y (optETerm u) (optETerm v)

optETermList []       = []
optETermList (u ∷ us) = optETerm u ∷ optETermList us

optEBranch (EBBranch rc r body) = EBBranch rc r (optETerm body)
optEBranch (EBAbsurd rc r)      = EBAbsurd rc r

optEBranches EBsNil         = EBsNil
optEBranches (EBsCons b bs) = EBsCons (optEBranch b) (optEBranches bs)

{-# COMPILE AGDA2HS optETerm     #-}
{-# COMPILE AGDA2HS optETermList #-}
{-# COMPILE AGDA2HS optEBranch   #-}
{-# COMPILE AGDA2HS optEBranches #-}

---------------------------------------------------------------------------------------------------
                 {- Pass 2: Type-Guided Dead-Box Arity Specialization -}
---------------------------------------------------------------------------------------------------

rebuildEApp : ETerm α → List (ETerm α) → ETerm α
rebuildEApp hd []         = hd
rebuildEApp hd (a ∷ args) = rebuildEApp (EApp hd a) args
{-# COMPILE AGDA2HS rebuildEApp #-}

updateMinArity : Index → Nat → List (Maybe Nat) → List (Maybe Nat)
updateMinArity _       _ []             = []
updateMinArity Zero    k (Nothing ∷ xs) = Just k ∷ xs
updateMinArity Zero    k (Just m  ∷ xs) = Just (min k m) ∷ xs
updateMinArity (Suc i) k (x ∷ xs)       = x ∷ updateMinArity i k xs
{-# COMPILE AGDA2HS updateMinArity #-}

collectMinE         : List (Maybe Nat) → ETerm α → List (Maybe Nat)
collectMinApp       : List (Maybe Nat) → ETerm α → Nat → List (Maybe Nat)
collectMinEList     : List (Maybe Nat) → List (ETerm α) → List (Maybe Nat)
collectMinEBranch   : List (Maybe Nat) → EBranch α {d = d} c → List (Maybe Nat)
collectMinEBranches : List (Maybe Nat) → EBranches α d cs → List (Maybe Nat)

collectMinApp acc (EApp u v) n = collectMinApp (collectMinE acc v) u (1 + n)
collectMinApp acc (EDef f)   n = updateMinArity (value (proj₂ f)) n acc
collectMinApp acc hd         _ = collectMinE acc hd

collectMinE acc EBox             = acc
collectMinE acc (EVar _)         = acc
collectMinE acc (EDef f)         = updateMinArity (value (proj₂ f)) 0 acc
collectMinE acc (ECon _ _ us)    = collectMinEList acc us
collectMinE acc (ERecCon _ us)   = collectMinEList acc us
collectMinE acc (ELam _ b)       = collectMinE acc b
collectMinE acc (EApp u v)       = collectMinApp (collectMinE acc v) u 1
collectMinE acc (EProj _ u _)    = collectMinE acc u
collectMinE acc (ECase _ u bs)   = collectMinEBranches (collectMinE acc u) bs
collectMinE acc (ELit _)         = acc
collectMinE acc (ELet _ u v)     = collectMinE (collectMinE acc u) v

collectMinEList acc []       = acc
collectMinEList acc (u ∷ us) = collectMinEList (collectMinE acc u) us

collectMinEBranch acc (EBBranch _ _ body) = collectMinE acc body
collectMinEBranch acc (EBAbsurd _ _)      = acc

collectMinEBranches acc EBsNil         = acc
collectMinEBranches acc (EBsCons b bs) = collectMinEBranches (collectMinEBranch acc b) bs

{-# COMPILE AGDA2HS collectMinE         #-}
{-# COMPILE AGDA2HS collectMinApp       #-}
{-# COMPILE AGDA2HS collectMinEList     #-}
{-# COMPILE AGDA2HS collectMinEBranch   #-}
{-# COMPILE AGDA2HS collectMinEBranches #-}

collectMinAll : List (Maybe Nat) → List (Maybe (ETerm mempty)) → List (Maybe Nat)
collectMinAll acc []             = acc
collectMinAll acc (Nothing ∷ xs) = collectMinAll acc xs
collectMinAll acc (Just e  ∷ xs) = collectMinAll (collectMinE acc e) xs
{-# COMPILE AGDA2HS collectMinAll #-}

initMinArities : {a : Set} → List a → List (Maybe Nat)
initMinArities []       = []
initMinArities (_ ∷ xs) = Nothing ∷ initMinArities xs
{-# COMPILE AGDA2HS initMinArities #-}

isErasedParamType : {{@0 sig : Signature}} → Singleton sig → {{fl : Fuel}} → Context α → Type α → Bool
isErasedParamType {{sig = sig}} rsig {{fl = fl}} ctx a =
  if isPropSort (typeSort a)
    then True
    else (case reduce {{sig = sig}} ctx rsig (unType a) {{fl}} of λ where
      (Just (TSort _)) → True
      (Just TLevel)    → True
      _                → False)
{-# COMPILE AGDA2HS isErasedParamType #-}

computeRawMaskStep : {{@0 sig : Signature}} → {@0 α β : Scope Name} {@0 y : Name}
                   → Singleton sig → {{fl : Fuel}} → Context α → Maybe (Term α) → ETerm (β ▸ y) → List Bool
computeRawMask     : {{@0 sig : Signature}} → {@0 α β : Scope Name}
                   → Singleton sig → {{fl : Fuel}} → Context α → Type α → ETerm β → List Bool

computeRawMaskStep {{sig = sig}} rsig {{fl = fl}} ctx (Just (TPi q x a b)) body =
  let dead = (eqQty q Q0 || isErasedParamType {{sig = sig}} rsig {{fl = fl}} ctx a) && not (isVarUsedE Zero body)
  in (not dead) ∷ computeRawMask {{sig = sig}} rsig {{fl = fl}} (ctx , x ∶ a) b body
computeRawMaskStep _ _ _ _ = []
{-# COMPILE AGDA2HS computeRawMaskStep #-}

computeRawMask _ {{fl = None}} _ _ _ = []
computeRawMask {{sig = sig}} rsig {{fl = More {{fl}}}} ctx ty (ELam _ body) =
  computeRawMaskStep {{sig = sig}} rsig {{fl = fl}} ctx (reduce {{sig = sig}} ctx rsig (unType ty) {{fl}}) body
computeRawMask _ _ _ _ = []
{-# COMPILE AGDA2HS computeRawMask #-}

takeMaskGo : Nat → Nat → List Bool → List Bool
takeMaskGo _   _ []       = []
takeMaskGo cur n (b ∷ bs) = if cur < n then b ∷ takeMaskGo (cur + 1) n bs else []
{-# COMPILE AGDA2HS takeMaskGo #-}

takeMaskNat : Nat → List Bool → List Bool
takeMaskNat n bs = takeMaskGo 0 n bs
{-# COMPILE AGDA2HS takeMaskNat #-}

trimTrailingTruesStep : Bool → List Bool → List Bool
trimTrailingTruesStep b     (x ∷ xs) = b ∷ x ∷ xs
trimTrailingTruesStep True  []       = []
trimTrailingTruesStep False []       = False ∷ []
{-# COMPILE AGDA2HS trimTrailingTruesStep #-}

trimTrailingTrues : List Bool → List Bool
trimTrailingTrues []       = []
trimTrailingTrues (b ∷ bs) = trimTrailingTruesStep b (trimTrailingTrues bs)
{-# COMPILE AGDA2HS trimTrailingTrues #-}

finalizeMask : Maybe Nat → List Bool → List Bool
finalizeMask Nothing  ms = trimTrailingTrues ms
finalizeMask (Just n) ms = trimTrailingTrues (takeMaskNat n ms)
{-# COMPILE AGDA2HS finalizeMask #-}

stripLamMask : List Bool → ETerm α → ETerm α
stripLamMask []            t          = t
stripLamMask (True  ∷ ms)  (ELam y b) = ELam y (stripLamMask ms b)
stripLamMask (False ∷ ms)  (ELam _ b) = stripLamMask ms (substETop EBox b)
stripLamMask _             t          = t
{-# COMPILE AGDA2HS stripLamMask #-}

lookupMask : Index → List (List Bool) → List Bool
lookupMask _       []       = []
lookupMask Zero    (m ∷ _)  = m
lookupMask (Suc i) (_ ∷ ms) = lookupMask i ms
{-# COMPILE AGDA2HS lookupMask #-}

filterByMask : List Bool → List (ETerm α) → List (ETerm α)
filterByMask []           args       = args
filterByMask _            []         = []
filterByMask (True  ∷ ms) (a ∷ args) = a ∷ filterByMask ms args
filterByMask (False ∷ ms) (_ ∷ args) = filterByMask ms args
{-# COMPILE AGDA2HS filterByMask #-}

applyMasksE         : List (List Bool) → ETerm α → ETerm α
applyMasksApp       : List (List Bool) → ETerm α → List (ETerm α) → ETerm α
applyMasksEList     : List (List Bool) → List (ETerm α) → List (ETerm α)
applyMasksEBranch   : List (List Bool) → EBranch α {d = d} c → EBranch α {d = d} c
applyMasksEBranches : List (List Bool) → EBranches α d cs → EBranches α d cs

applyMasksApp ms (EApp u v) argsAcc = applyMasksApp ms u (applyMasksE ms v ∷ argsAcc)
applyMasksApp ms (EDef f)   argsAcc =
  let fMask = lookupMask (value (proj₂ f)) ms
  in rebuildEApp (EDef f) (filterByMask fMask argsAcc)
applyMasksApp ms hd         argsAcc = rebuildEApp (applyMasksE ms hd) argsAcc

applyMasksE _  EBox             = EBox
applyMasksE _  (EVar x)         = EVar x
applyMasksE _  (EDef f)         = EDef f
applyMasksE ms (ECon d c us)    = ECon d c (applyMasksEList ms us)
applyMasksE ms (ERecCon rn us)  = ERecCon rn (applyMasksEList ms us)
applyMasksE ms (ELam y b)       = ELam y (applyMasksE ms b)
applyMasksE ms (EApp u v)       = applyMasksApp ms u (applyMasksE ms v ∷ [])
applyMasksE ms (EProj rn u f)   = EProj rn (applyMasksE ms u) f
applyMasksE ms (ECase d u bs)   = ECase d (applyMasksE ms u) (applyMasksEBranches ms bs)
applyMasksE _  (ELit lit)       = ELit lit
applyMasksE ms (ELet y u v)     = ELet y (applyMasksE ms u) (applyMasksE ms v)

applyMasksEList _  []       = []
applyMasksEList ms (u ∷ us) = applyMasksE ms u ∷ applyMasksEList ms us

applyMasksEBranch ms (EBBranch rc r body) = EBBranch rc r (applyMasksE ms body)
applyMasksEBranch _  (EBAbsurd rc r)      = EBAbsurd rc r

applyMasksEBranches _  EBsNil         = EBsNil
applyMasksEBranches ms (EBsCons b bs) = EBsCons (applyMasksEBranch ms b) (applyMasksEBranches ms bs)

{-# COMPILE AGDA2HS applyMasksE         #-}
{-# COMPILE AGDA2HS applyMasksApp       #-}
{-# COMPILE AGDA2HS applyMasksEList     #-}
{-# COMPILE AGDA2HS applyMasksEBranch   #-}
{-# COMPILE AGDA2HS applyMasksEBranches #-}

-- | Rewrite all definitions given their finalized dead-box parameter masks!
rewriteDefsWithMasks : List (List Bool) → List (List Bool) → List (Maybe (ETerm mempty)) → List (Maybe (ETerm mempty))
rewriteDefsWithMasks _        _        []             = []
rewriteDefsWithMasks allMasks []       (Nothing ∷ rest) = Nothing ∷ rewriteDefsWithMasks allMasks [] rest
rewriteDefsWithMasks allMasks []       (Just e  ∷ rest) = Just (optETerm (applyMasksE allMasks e)) ∷ rewriteDefsWithMasks allMasks [] rest
rewriteDefsWithMasks allMasks (_ ∷ ms) (Nothing ∷ rest) = Nothing ∷ rewriteDefsWithMasks allMasks ms rest
rewriteDefsWithMasks allMasks (m ∷ ms) (Just e  ∷ rest) = Just (optETerm (applyMasksE allMasks (stripLamMask m e))) ∷ rewriteDefsWithMasks allMasks ms rest
{-# COMPILE AGDA2HS rewriteDefsWithMasks #-}

---------------------------------------------------------------------------------------------------
      {- Pass 3: Certified Scope-Safe Constructor & Record Field Arity Stripping -}
---------------------------------------------------------------------------------------------------

-- | Compute candidate keep-mask (`True` = runtime relevant, `False` = `@0`/`Prop`/`Type`/`Level`)
--   for every field of a constructor or record telescope.
computeTelFieldMask : {{@0 sig : Signature}} → Singleton sig → {{fl : Fuel}}
                    → Context α → Telescope α rβ → List Bool
computeTelFieldMask _ _ EmptyTel = []
computeTelFieldMask {{sig = sig}} rsig {{fl = fl}} ctx (ExtendTel q y a tel) =
  let keep = not (eqQty q Q0 || isErasedParamType {{sig = sig}} rsig {{fl = fl}} ctx a)
  in keep ∷ computeTelFieldMask {{sig = sig}} rsig {{fl = fl}} (ctx , y ∶ a) tel
{-# COMPILE AGDA2HS computeTelFieldMask #-}

listLenIdx : {a : Set} → List a → Index
listLenIdx []       = Zero
listLenIdx (_ ∷ xs) = Suc (listLenIdx xs)
{-# COMPILE AGDA2HS listLenIdx #-}

setBoolAt : Index → List Bool → List Bool
setBoolAt _       []       = []
setBoolAt Zero    (_ ∷ bs) = True ∷ bs
setBoolAt (Suc i) (b ∷ bs) = b ∷ setBoolAt i bs
{-# COMPILE AGDA2HS setBoolAt #-}

markRecFieldMask : Index → Index → List (List Bool) → List (List Bool)
markRecFieldMask _       _ []       = []
markRecFieldMask Zero    f (m ∷ ms) = setBoolAt f m ∷ ms
markRecFieldMask (Suc r) f (m ∷ ms) = m ∷ markRecFieldMask r f ms
{-# COMPILE AGDA2HS markRecFieldMask #-}

markBranchMask : ETerm α → List Bool → List Bool
markBranchMask _    []       = []
markBranchMask body (b ∷ bs) = (b || isVarUsedE (listLenIdx bs) body) ∷ markBranchMask body bs
{-# COMPILE AGDA2HS markBranchMask #-}

updateConMaskInData : Index → (List Bool → List Bool) → List (List Bool) → List (List Bool)
updateConMaskInData _       _ []       = []
updateConMaskInData Zero    f (m ∷ ms) = f m ∷ ms
updateConMaskInData (Suc c) f (m ∷ ms) = m ∷ updateConMaskInData c f ms
{-# COMPILE AGDA2HS updateConMaskInData #-}

updateConMask : Index → Index → (List Bool → List Bool) → List (List (List Bool)) → List (List (List Bool))
updateConMask _       _ _ []       = []
updateConMask Zero    c f (d ∷ ds) = updateConMaskInData c f d ∷ ds
updateConMask (Suc d) c f (x ∷ ds) = x ∷ updateConMask d c f ds
{-# COMPILE AGDA2HS updateConMask #-}

-- | Belt-and-suspenders whole-signature scan: forces any constructor branch field or record
--   projection still referenced anywhere in `λ□` to stay `True` (kept).
collectUsedFieldsE         : (List (List (List Bool)) × List (List Bool)) → ETerm α → (List (List (List Bool)) × List (List Bool))
collectUsedFieldsEList     : (List (List (List Bool)) × List (List Bool)) → List (ETerm α) → (List (List (List Bool)) × List (List Bool))
collectUsedFieldsEBranch   : (List (List (List Bool)) × List (List Bool)) → Index → EBranch α {d = d} c → (List (List (List Bool)) × List (List Bool))
collectUsedFieldsEBranches : (List (List (List Bool)) × List (List Bool)) → Index → EBranches α d cs → (List (List (List Bool)) × List (List Bool))

collectUsedFieldsE acc EBox             = acc
collectUsedFieldsE acc (EVar _)         = acc
collectUsedFieldsE acc (EDef _)         = acc
collectUsedFieldsE acc (ECon _ _ us)    = collectUsedFieldsEList acc us
collectUsedFieldsE acc (ERecCon _ us)   = collectUsedFieldsEList acc us
collectUsedFieldsE acc (ELam _ b)       = collectUsedFieldsE acc b
collectUsedFieldsE acc (EApp u v)       = collectUsedFieldsE (collectUsedFieldsE acc u) v
collectUsedFieldsE (cm , rm) (EProj rn u f) =
  collectUsedFieldsE (cm , markRecFieldMask (value (proj₂ rn)) f rm) u
collectUsedFieldsE acc (ECase d u bs)   =
  collectUsedFieldsEBranches (collectUsedFieldsE acc u) (value (proj₂ d)) bs
collectUsedFieldsE acc (ELit _)         = acc
collectUsedFieldsE acc (ELet _ u v)     = collectUsedFieldsE (collectUsedFieldsE acc u) v

collectUsedFieldsEList acc []       = acc
collectUsedFieldsEList acc (u ∷ us) = collectUsedFieldsEList (collectUsedFieldsE acc u) us

collectUsedFieldsEBranch (cm , rm) dIdx (EBBranch (sing c) _ body) =
  let cm' = updateConMask dIdx (value (proj₂ c)) (markBranchMask body) cm
  in collectUsedFieldsE (cm' , rm) body
collectUsedFieldsEBranch acc _ (EBAbsurd _ _) = acc

collectUsedFieldsEBranches acc _ EBsNil         = acc
collectUsedFieldsEBranches acc d (EBsCons b bs) =
  collectUsedFieldsEBranches (collectUsedFieldsEBranch acc d b) d bs

{-# COMPILE AGDA2HS collectUsedFieldsE         #-}
{-# COMPILE AGDA2HS collectUsedFieldsEList     #-}
{-# COMPILE AGDA2HS collectUsedFieldsEBranch   #-}
{-# COMPILE AGDA2HS collectUsedFieldsEBranches #-}

collectUsedFieldsAll : (List (List (List Bool)) × List (List Bool))
                     → List (Maybe (ETerm mempty))
                     → (List (List (List Bool)) × List (List Bool))
collectUsedFieldsAll acc []             = acc
collectUsedFieldsAll acc (Nothing ∷ xs) = collectUsedFieldsAll acc xs
collectUsedFieldsAll acc (Just e  ∷ xs) = collectUsedFieldsAll (collectUsedFieldsE acc e) xs
{-# COMPILE AGDA2HS collectUsedFieldsAll #-}

lookupConMask : Index → Index → List (List (List Bool)) → List Bool
lookupConMask _       _ []       = []
lookupConMask Zero    c (d ∷ _)  = lookupMask c d
lookupConMask (Suc d) c (_ ∷ ds) = lookupConMask d c ds
{-# COMPILE AGDA2HS lookupConMask #-}

remapProjIdx : List Bool → Index → Index
remapProjIdx []           i       = i
remapProjIdx (True  ∷ _)  Zero    = Zero
remapProjIdx (False ∷ _)  Zero    = Zero
remapProjIdx (True  ∷ ms) (Suc i) = Suc (remapProjIdx ms i)
remapProjIdx (False ∷ ms) (Suc i) = remapProjIdx ms i
{-# COMPILE AGDA2HS remapProjIdx #-}

stripFieldsE         : List (List (List Bool)) → List (List Bool) → ETerm α → ETerm α
stripFieldsEList     : List (List (List Bool)) → List (List Bool) → List (ETerm α) → List (ETerm α)
stripFieldsEBranch   : List (List (List Bool)) → List (List Bool) → Index → EBranch α {d = d} c → EBranch α {d = d} c
stripFieldsEBranches : List (List (List Bool)) → List (List Bool) → Index → EBranches α d cs → EBranches α d cs

stripFieldsE _  _  EBox            = EBox
stripFieldsE _  _  (EVar x)        = EVar x
stripFieldsE _  _  (EDef f)        = EDef f
stripFieldsE cm rm (ECon d c us)   =
  let m = lookupConMask (value (proj₂ d)) (value (proj₂ c)) cm
  in ECon d c (filterByMask m (stripFieldsEList cm rm us))
stripFieldsE cm rm (ERecCon rn us) =
  let m = lookupMask (value (proj₂ rn)) rm
  in ERecCon rn (filterByMask m (stripFieldsEList cm rm us))
stripFieldsE cm rm (ELam y b)      = ELam y (stripFieldsE cm rm b)
stripFieldsE cm rm (EApp u v)      = EApp (stripFieldsE cm rm u) (stripFieldsE cm rm v)
stripFieldsE cm rm (EProj rn u f)  =
  let m = lookupMask (value (proj₂ rn)) rm
  in EProj rn (stripFieldsE cm rm u) (remapProjIdx m f)
stripFieldsE cm rm (ECase d u bs)  =
  ECase d (stripFieldsE cm rm u) (stripFieldsEBranches cm rm (value (proj₂ d)) bs)
stripFieldsE _  _  (ELit lit)      = ELit lit
stripFieldsE cm rm (ELet y u v)    = ELet y (stripFieldsE cm rm u) (stripFieldsE cm rm v)

stripFieldsEList _  _  []       = []
stripFieldsEList cm rm (u ∷ us) = stripFieldsE cm rm u ∷ stripFieldsEList cm rm us

stripFieldsEBranch cm rm dIdx (EBBranch (sing c) rF body) =
  let m     = lookupConMask dIdx (value (proj₂ c)) cm
      rF'   = maskSingRScope m rF
      body1 = stripFieldsE cm rm body
      body2 = substETerm (extESubstMask rF m (ESWk subRefl)) body1
  in EBBranch (sing c) rF' body2
stripFieldsEBranch _ _ _ (EBAbsurd rc rF) = EBAbsurd rc rF

stripFieldsEBranches _  _  _ EBsNil         = EBsNil
stripFieldsEBranches cm rm d (EBsCons b bs) =
  EBsCons (stripFieldsEBranch cm rm d b) (stripFieldsEBranches cm rm d bs)

{-# COMPILE AGDA2HS stripFieldsE         #-}
{-# COMPILE AGDA2HS stripFieldsEList     #-}
{-# COMPILE AGDA2HS stripFieldsEBranch   #-}
{-# COMPILE AGDA2HS stripFieldsEBranches #-}

stripFieldsDefs : List (List (List Bool)) → List (List Bool)
                → List (Maybe (ETerm mempty)) → List (Maybe (ETerm mempty))
stripFieldsDefs _  _  []             = []
stripFieldsDefs cm rm (Nothing ∷ xs) = Nothing ∷ stripFieldsDefs cm rm xs
stripFieldsDefs cm rm (Just e  ∷ xs) = Just (optETerm (stripFieldsE cm rm e)) ∷ stripFieldsDefs cm rm xs
{-# COMPILE AGDA2HS stripFieldsDefs #-}

-- | Lookup in a plain `List (Maybe (ETerm mempty))` by `NameIn defScope` (for `evalEVal`!).
lookupOptList : List (Maybe (ETerm mempty)) → Index → Maybe (ETerm mempty)
lookupOptList []       _       = Nothing
lookupOptList (x ∷ _)  Zero    = x
lookupOptList (_ ∷ xs) (Suc i) = lookupOptList xs i
{-# COMPILE AGDA2HS lookupOptList #-}
